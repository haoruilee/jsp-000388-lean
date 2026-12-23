module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import JSP000388.Greedy
public import JSP000388.SurfaceBound

/-!
# Main Theorems for JSP-000388 (Erdős Problem #477)

Combines the greedy finite-avoidance criterion (`Greedy.lean`) with the elementary
determinant-method sublinear bound on `x ^ 101 + y ^ 101 + z ^ 101 + c = 0` (`SurfaceBound.lean`)
to prove that `f(X) = X ^ 101 ∈ ℤ[X]` admits an additive tiling complement `A ⊆ ℤ`.
-/

@[expose] public section

namespace JSP000388

open Polynomial

/-- `f(X) = X ^ 101` has an additive tiling complement `A : Set ℤ`. -/
theorem exists_tiling_complement_101 :
    ∃ A : Set ℤ,
      ∀ z : ℤ, ∃! ab ∈ A ×ˢ (Set.range (Polynomial.X ^ 101 : Polynomial ℤ).eval),
        z = ab.1 + ab.2 := by
  have hrange : Set.range (Polynomial.X ^ 101 : Polynomial ℤ).eval =
      Set.range (fun m : ℤ => m ^ 101) := by
    ext y; simp [Polynomial.eval_pow, Polynomial.eval_X]
  rw [hrange]
  refine exists_tiling_complement _ (finite_avoidance_of_sublinear 101 fun c hc => ?_)
  obtain ⟨K, hK, hbd⟩ := bad_count_sublinear_101 c hc
  exact ⟨K, 8585 / 10000, hK, by norm_num, hbd⟩

/-- Exact proof of Erdős Problem #477 (`Erdos477.erdos_477`). -/
theorem erdos_477 :
    ∃ f : Polynomial ℤ, 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 := by
  refine ⟨Polynomial.X ^ 101, ?_, exists_tiling_complement_101⟩
  rw [Polynomial.degree_X_pow]
  norm_num

/-- Exact proof of `Erdos477.erdos_477.variants.monomial`. -/
theorem erdos_477_monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f : Polynomial ℤ := Polynomial.X ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  intro hall
  obtain ⟨A, hA⟩ := exists_tiling_complement_101
  obtain ⟨z, hz⟩ := hall 101 (by norm_num) A
  exact hz (hA z)

end JSP000388
