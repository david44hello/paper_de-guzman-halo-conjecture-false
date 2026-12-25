# De Guzmán's (1975) Halo Conjecture Is False

Lean 4 proofs of both parts of Theorem 1.1 (for $`d = 1`$ and $`d = 2`$) and all 22 numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25142367](https://doi.org/10.5281/zenodo.25142367), [Hexagon 2612.01576](https://hexagonmath.org/2612.01576)). No step of this paper's own proof is assumed. Two classical textbook results are passed as explicit theorem inputs: Hardy–Littlewood cube maximal bounds (for $`d = 1`$ and $`d = 2`$) and the planar Jordan Curve Theorem with straight-line winding-number homotopy invariance (for $`d = 2`$ only).

For every finite exponent $`p > 1`$, we construct a homothecy-invariant (translation- and dilation-invariant) Busemann–Feller density basis of bounded open sets—real-analytic rational-trigonometric Jordan domains in the plane $`\mathbb{R}^2`$, and disconnected finite unions of bounded open intervals on the line $`\mathbb{R}`$—whose indicator halo satisfies $`c_p u^p \le \varphi(u) \le C_p u^p`$ for all $`u \ge 1`$, and whose exact rearrangement differentiation threshold on $`(0,1)^d`$ is the Lorentz space $`L^{p,1}`$. A single compactly supported nonnegative witness in $`\bigcap_{1 < r \le \infty} L^{p,r}((0,1)^d) \subset L^p((0,1)^d)`$ with $`\int \varphi(|f|) < \infty`$ has infinite upper limit of shrinking averages almost everywhere on $`(0,1)^d`$, separating restricted weak type $`(p,p)`$ from weak type $`(p,p)`$ and disproving de Guzmán's (1975) Halo Conjecture.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 proofs. The page there says what is proved, what is assumed, and what is not in Lean.

## Check it

```bash
cd lean
bash scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
