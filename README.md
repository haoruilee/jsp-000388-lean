# JSP-000388 — Formal Proof of Erdős Problem #477 (`f(X) = X^101`)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #477** (`JSP-000388`, Sekanina's polynomial tiling problem):

> Does there exist a polynomial $f : \mathbb{Z}[X]$ of degree at least $2$ and a subset $A \subseteq \mathbb{Z}$ such that every integer $z \in \mathbb{Z}$ is uniquely written as $z = a + f(n)$ with $a \in A$ and $n \in \mathbb{Z}$?

The answer is **yes**, proved unconditionally here for the **odd monomial $f(X) = X^{101}$** using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`). It also resolves Sekanina's monomial variant `Erdos477.erdos_477.variants.monomial`.

## Main Theorems

In [`JSP000388/Main.lean`](JSP000388/Main.lean) (re-exported by [`JSP000388.lean`](JSP000388.lean)), [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) and `FormalConjectures/ErdosProblems/477.lean` verbatim), and [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean):

```lean
theorem Erdos477.erdos_477 :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2

theorem Erdos477.erdos_477.variants.monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f : ℤ[X] := Polynomial.X ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2
```

## Proof Architecture (Elementary Clean-Room Proof for `k = 101`)

| Module | Lines | Role |
|---|---:|---|
| `JSP000388/Greedy.lean` | 210 | Greedy enumeration finite-avoidance criterion reducing existence of a tiling complement to a sublinear avoidance bound $O_c(T^\alpha)$ ($\alpha < 1$) for each $c \notin \mathbb{Z}^{101}$. |
| `JSP000388/DetMethod.lean` | 1,385 | Leibniz determinant $q^E$-divisibility, factorial/Hadamard upper bound, rank-kernel height bound, and 1D/2D Hensel power-series lifting modulo $q^E$. |
| `JSP000388/CurveBound.lean` | 2,537 | Iterated Bertrand primes, elementary divisor bound $\tau(n) \le C n^{1/40}$, bivariate resultant/Bézout bounds, uniform hyperbola bound $O(X^{51/100})$, and uniform 1D determinant-method curve bound $O_d(X^{51/100})$. |
| `JSP000388/SurfaceBound.lean` | 2,543 | Eisenstein irreducibility of $y^p - P(x)$ from a simple complex root, uniform line bound on $x^{101} + y^{101} + z^{101} + c = 0$, irreducibility of the diagonal surface, 2D determinant method ($D_{\mathrm{surf}} = 4000$, $K_{\mathrm{tri}} = 39000$, $E_{\mathrm{surf}} = 19772987000000$, prime $p \in (\lceil X^{17/100}\rceil, 2\lceil X^{17/100}\rceil]$), and box reduction yielding $O_c(T^{8585/10000})$. |
| `JSP000388/Main.lean` / `JSP000388.lean` | 59 / 13 | Combines `Greedy` and `SurfaceBound` to prove `JSP000388.erdos_477` and `JSP000388.erdos_477_monomial`. |
| `verification/SemanticBridge.lean` | 43 | Pure-Mathlib audit aliases `JSP000388Audit.ambient_erdos_477` and `JSP000388Audit.ambient_erdos_477_monomial` with `#guard_msgs in #print axioms`. |
| `Challenge.lean` / `Solution.lean` | 43 / 42 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) matching `FormalConjectures/ErdosProblems/477.lean` verbatim. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in both `lakefile.toml` and `lake-manifest.json`
- **Immutable Proof Commit A**: `ffb615b32b40d9d6e6ec08b95d1dc8eeedef84ab` (PR #1 server-signed merge `6309d72094d022ac43f5605fd2a78d839cbc64a6`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000388-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000388 Challenge Solution verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000388.lean verification/SemanticBridge.lean Solution.lean
```

All four target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (7/7 leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`54,030` declarations, `58.87s`), and `nanoda_bin 0.4.17` (`56,079` declarations, `31.89s`, 0 typechecker errors).

## Attribution

- **Problem origin**: M. Sekanina (1959) / Erdős Problem #477 (`https://www.erdosproblems.com/477`); statement aligned with `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/477.lean`).
- **Lean 4 formalization & elementary `k = 101` proof**: `@haoruilee` (clean-room pure-Mathlib formalization; zero external proof repos imported or vendored).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
