#!/usr/bin/env python3
"""Check the dependency reports for the declarations in CLAIM_MAP.tsv."""
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

ROLES = {"row", "support", "compared"}
INPUT_ROLES = ("compared, given inputs", "row, given inputs")
EXPECTED_COMPARED = 5


def known_role(role):
    return role in ROLES or role in INPUT_ROLES


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    rows = [item for item in rows if item["declaration"] != "-"]
    names = [item["declaration"] for item in rows]
    config = json.loads((ROOT / "comparator.json").read_text())
    compared = [item["declaration"] for item in rows if item["role"].startswith("compared")]
    if len(compared) != EXPECTED_COMPARED or set(compared) != set(config["theorem_names"]):
        sys.exit("The listed comparison targets and Comparator configuration must agree.")
    if set(config["permitted_axioms"]) != STANDARD:
        sys.exit("Unexpected permitted axioms.")
    if len(names) != len(set(names)):
        sys.exit("Duplicate declaration in the map.")
    for item in rows:
        path = ROOT / (item["module"].replace(".", "/") + ".lean")
        if not path.is_file() or not known_role(item["role"]):
            sys.exit(f"Check the module or role of {item['declaration']}.")
    return names, compared


def check_reports(names, text):
    results = REPORT.findall(text)
    if [name for name, _ in results] != names:
        sys.exit("The Lean reports do not exactly match the requested declaration list.")
    for name, entries in results:
        extra = {entry.strip() for entry in entries.split(",") if entry.strip()} - STANDARD
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")


def main():
    names, compared = claims()
    for probe in ("PrintAxioms.lean", "Audit.lean"):
        expected = re.findall(r"^#print axioms (\S+)$", (ROOT / probe).read_text(), re.M)
        if probe == "Audit.lean" and expected != names:
            sys.exit("Audit.lean and CLAIM_MAP.tsv differ.")
        if not set(compared) <= set(expected) <= set(names):
            sys.exit(f"Unexpected selection in {probe}.")
        result = subprocess.run(["lake", "env", "lean", probe], cwd=ROOT,
                                stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        check_reports(expected, result.stdout)
    print(f"Verified {len(names)} mapped declarations, including all {len(compared)} comparison targets.")


if __name__ == "__main__":
    main()
