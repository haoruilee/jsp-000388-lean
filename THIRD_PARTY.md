# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000388** ("Erdős Problem #477": existence of a polynomial `f : ℤ[X]` of degree at least `2` whose value set admits an additive tiling complement in `ℤ`, proved for `f(X) = X ^ 101`).

## Dependencies

1. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`)
   - License: Apache License 2.0

No external Lean libraries (`formal-papers`, `TauCeti`, `cslib`, etc.) or third-party proof code are used or vendored.

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/477.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0

## Proof Overview (Clean-Room Elementary Proof for `k = 101`)

- `JSP000388/Greedy.lean`: greedy enumeration criterion reducing existence of a tiling complement to a sublinear avoidance bound `O_c(T ^ α)` (`α < 1`) for each `c ∉ ℤ ^ 101`.
- `JSP000388/DetMethod.lean`: Leibniz determinant `q ^ E`-divisibility, Hadamard/factorial upper bound, rank-kernel height bound, 1D/2D Hensel lifting modulo `q ^ E`.
- `JSP000388/CurveBound.lean`: iterated Bertrand primes, elementary divisor bound `τ(n) ≤ C n^(1/40)`, bivariate resultant/Bézout bounds, uniform hyperbola bound `O(X^(51/100))`, and uniform 1D determinant-method bound `O_d(X^(51/100))` for irreducible plane curves.
- `JSP000388/SurfaceBound.lean`: Eisenstein irreducibility of `y^p - P(x)` from a simple complex root, line bound on `x^101 + y^101 + z^101 + c = 0`, irreducibility of the diagonal surface, 2D determinant method (`D_surf = 4000`, `p ∈ (⌈X^(17/100)⌉, 2⌈X^(17/100)⌉]`), and box reduction yielding `O_c(T^(8585/10000))`.
- `JSP000388/Main.lean`, `Challenge.lean`, `Solution.lean`, `verification/SemanticBridge.lean`: exact `Erdos477.erdos_477` and `Erdos477.erdos_477.variants.monomial` statements and standard-axiom verification.
