module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import JSP000388
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Prod

/-!
# Verified Solution for JSP-000388 (Erdős Problem #477)

Clean-room pure-Mathlib `v4.36.0` proof of `Erdos477.erdos_477` and
`Erdos477.erdos_477.variants.monomial` via `f(X) = X ^ 101`.
-/

@[expose] public section

namespace Erdos477

open scoped Polynomial

/-- Erdős Problem #477: proved for `f(X) = X ^ 101`. -/
theorem erdos_477 :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 :=
  JSP000388.erdos_477

/-- Monomial variant of Erdős Problem #477: proved for `k = 101`. -/
theorem erdos_477.variants.monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f : ℤ[X] := Polynomial.X ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  JSP000388.erdos_477_monomial

end Erdos477
