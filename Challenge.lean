module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Prod

/-!
# Challenge Statements for JSP-000388 (Erdős Problem #477)

Matches `FormalConjectures/ErdosProblems/477.lean` verbatim using pure Mathlib `v4.36.0`.
-/

@[expose] public section

namespace Erdos477

open scoped Polynomial

/-- Erdős Problem #477: Does there exist a polynomial `f : ℤ[X]` of degree at least `2`
and a set `A ⊆ ℤ` such that every integer `z` is uniquely written as `a + f(n)`
with `a ∈ A` and `n ∈ ℤ`? -/
theorem erdos_477 :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 := by
  sorry

/-- Monomial variant of Erdős Problem #477: For some `k ≥ 2`, `X ^ k` admits a tiling
complement in `ℤ`. -/
theorem erdos_477.variants.monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f : ℤ[X] := Polynomial.X ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

end Erdos477
