module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Shared Determinant-Method Primitives

Provides:
1. `pow_dvd_det_of_expansion`: Leibniz-determinant divisibility in `ZMod (q ^ E)` (shared by
   both the 1D curve and 2D surface determinant methods).
2. `abs_det_le_factorial_mul_prod_col`: Leibniz upper bound on `|A.det|` from column bounds.
3. `exists_nonzero_int_kernel`: vanishing of all maximal minors yields a nonzero integer kernel
   vector.
4. `exists_indep_kernel_or_height_bound`: Cramer/minor height bound for a primitive integer kernel
   vector.
5. `isUnit_zmod_pow_of_not_dvd` / `isUnit_zmod_pow_of_sub_dvd`: lifting units modulo `q` to
   `ZMod (q ^ E)`.
6. `exists_lift_1d`: Hensel power-series lifting mod `q ^ E` for a smooth curve point `f(x, y) = 0`.
7. `exists_lift_2d_fermat`: Hensel power-series lifting mod `p ^ E` for `x^k + y^k + z^k + c = 0`.
-/

@[expose] public section

namespace JSP000388

open scoped BigOperators
open Polynomial Matrix

/-! ### 1. Leibniz-determinant divisibility and upper bound -/

/-- If `A : Matrix ι ι ℤ` reduces modulo `q ^ E` to
`∑ t : τ, (q ^ (w t) * u i t) * B t j` where every injective `f : ι → τ` satisfies
`E ≤ ∑ i, w (f i)`, then `(q : ℤ) ^ E ∣ A.det`. -/
theorem pow_dvd_det_of_expansion
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (q E : ℕ) (A : Matrix ι ι ℤ) (w : τ → ℕ)
    (u : ι → τ → ZMod (q ^ E)) (B : τ → ι → ZMod (q ^ E))
    (hred : ∀ i j, (A i j : ZMod (q ^ E)) =
      ∑ t : τ, ((q : ZMod (q ^ E)) ^ (w t) * u i t) * B t j)
    (hw : ∀ f : ι → τ, Function.Injective f → E ≤ ∑ i : ι, w (f i)) :
    (q : ℤ) ^ E ∣ A.det := by
  have hdvd_cast : ((q ^ E : ℕ) : ℤ) ∣ A.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((A.det : ℤ) : ZMod (q ^ E)) =
        (A.map (Int.castRingHom (ZMod (q ^ E)))).det := by
      simpa using (Int.castRingHom (ZMod (q ^ E))).map_det A
    rw [hcast]
    have hdet_eq :
        (A.map (Int.castRingHom (ZMod (q ^ E)))).det =
          ∑ f : ι → τ,
            (∏ i : ι, (q : ZMod (q ^ E)) ^ (w (f i)) * u i (f i)) *
              (Matrix.of fun i j => B (f i) j).det := by
      rw [Matrix.det_apply]
      simp_rw [Matrix.map_apply, Int.coe_castRingHom, hred]
      calc ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
              ∏ i : ι, ∑ t : τ, ((q : ZMod (q ^ E)) ^ (w t) * u (σ i) t) * B t i
          = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
              ∑ g : ι → τ,
                ∏ i : ι, (((q : ZMod (q ^ E)) ^ (w (g i)) * u (σ i) (g i)) * B (g i) i) := by
            congr 1; ext σ; congr 1
            exact Fintype.prod_sum fun i t => ((q : ZMod (q ^ E)) ^ (w t) * u (σ i) t) * B t i
        _ = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
              ∑ f : ι → τ,
                ∏ i : ι, (((q : ZMod (q ^ E)) ^ (w (f (σ i))) * u (σ i) (f (σ i))) *
                  B (f (σ i)) i) := by
            congr 1; ext σ; congr 1
            refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl τ))
              (fun f => ∏ i : ι, (((q : ZMod (q ^ E)) ^ (w (f (σ i))) * u (σ i) (f (σ i))) *
                B (f (σ i)) i))
              (fun g => ∏ i : ι, (((q : ZMod (q ^ E)) ^ (w (g i)) * u (σ i) (g i)) *
                B (g i) i))
              fun f => ?_).symm
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [Equiv.arrowCongr]
        _ = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
              ∑ f : ι → τ,
                (∏ i : ι, ((q : ZMod (q ^ E)) ^ (w (f i)) * u i (f i))) *
                  ∏ i : ι, B (f (σ i)) i := by
            congr 1; ext σ; congr 1
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            exact Equiv.prod_comp σ (fun i => (q : ZMod (q ^ E)) ^ (w (f i)) * u i (f i))
        _ = ∑ f : ι → τ,
              (∏ i : ι, ((q : ZMod (q ^ E)) ^ (w (f i)) * u i (f i))) *
                ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, B (f (σ i)) i := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            congr 1; ext f
            rw [Finset.mul_sum]
            congr 1; ext σ
            rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
            ring
        _ = ∑ f : ι → τ,
              (∏ i : ι, ((q : ZMod (q ^ E)) ^ (w (f i)) * u i (f i))) *
                (Matrix.of fun i j => B (f i) j).det := by
            congr 1; ext f; congr 1
            rw [Matrix.det_apply]
            simp [Matrix.of_apply]
    rw [hdet_eq]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hinj : Function.Injective f
    · have hsum : E ≤ ∑ i : ι, w (f i) := hw f hinj
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hqE : (q : ZMod (q ^ E)) ^ E = 0 := by
        have h : ((q ^ E : ℕ) : ZMod (q ^ E)) = 0 := ZMod.natCast_self (q ^ E)
        rw [Nat.cast_pow] at h
        exact h
      rw [pow_eq_zero_of_le hsum hqE, zero_mul, zero_mul]
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i₁, i₂, hf_eq, hne⟩ := hinj
      have hzero : (Matrix.of fun i j => B (f i) j).det = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hf_eq])
      rw [hzero, mul_zero]
  simpa using hdvd_cast

/-- Elementary Leibniz upper bound on `|A.det|` from column bounds. -/
theorem abs_det_le_factorial_mul_prod_col
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℕ)
    (hb : ∀ i j, |A i j| ≤ b j) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ j : ι, (b j : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i : ι, (b i : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hsm : Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i =
            ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : ι, A (σ i) i :=
          zsmul_eq_mul _ _
        have habs_p : ∀ (t : Finset ι), |∏ i ∈ t, A (σ i) i| = ∏ i ∈ t, |A (σ i) i| := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih => rw [Finset.prod_insert hat, abs_mul, ih, Finset.prod_insert hat]
        rw [hsm, abs_mul, hsign, one_mul, habs_p Finset.univ]
        gcongr with i
        exact hb (σ i) i
    _ = (Fintype.card ι).factorial * ∏ j : ι, (b j : ℤ) := by
        simp [Fintype.card_perm]

/-! ### 2. Rank deficiency and integer kernel / Cramer height bound -/

/-- Clear denominators of a nonzero rational vector to obtain a nonzero integer vector. -/
theorem clear_denoms_nonzero {ι : Type*} [Fintype ι] (v : ι → ℚ) (hv : v ≠ 0) :
    ∃ (w : ι → ℤ) (D : ℕ), 0 < D ∧ w ≠ 0 ∧ ∀ i, (w i : ℚ) = (D : ℚ) * v i := by
  let D : ℕ := ∏ i : ι, (v i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (v i).den_nz
  have hdvd : ∀ i : ι, (v i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (f := fun j => (v j).den) (Finset.mem_univ i)
  let w : ι → ℤ := fun i => (v i).num * ((D / (v i).den : ℕ) : ℤ)
  have hrel : ∀ i, (w i : ℚ) = (D : ℚ) * v i := by
    intro i
    dsimp [w]
    have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
    have hmul : ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (D : ℚ) := by
      have := Nat.div_mul_cancel (hdvd i)
      exact_mod_cast this
    have hrat : v i = (v i).num / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
    push_cast
    calc ((v i).num : ℚ) * ((D / (v i).den : ℕ) : ℚ)
        = ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) * ((v i).num / ((v i).den : ℚ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]
      _ = (D : ℚ) * v i := by rw [hmul, ← hrat]
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv
    funext i
    have hi : (D : ℚ) * v i = 0 := by rw [← hrel i, hw]; simp
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    exact (mul_eq_zero.mp hi).resolve_left hD_ne
  exact ⟨w, D, hD, hw_ne, hrel⟩

/-- If the rows of a square matrix over a field are linearly independent, its determinant is
nonzero. -/
theorem det_ne_zero_of_li_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (hli : LinearIndependent ℚ A.row) : A.det ≠ 0 := by
  intro hdet
  have hli_t : LinearIndependent ℚ A.transpose.col := hli
  have hnot_inj : ¬ Function.Injective A.transpose.mulVecLin := by
    intro hinj
    have hsurj : Function.Surjective A.transpose.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨B, hB⟩ := LinearMap.exists_rightInverse_of_surjective A.transpose.mulVecLin
      (LinearMap.range_eq_top.mpr hsurj)
    have hmul : A.transpose * LinearMap.toMatrix' B = 1 := by
      ext i j
      have := congr_fun (congr_arg (fun f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) => f (Pi.single j 1)) hB) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply,
        Matrix.one_apply, LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply] at this ⊢
      rw [← this]
    have hne : A.transpose.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hmul
    rw [Matrix.det_transpose] at hne
    exact hne hdet
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v₁, v₂, hEq, hne⟩ := hnot_inj
  have hsub : A.transpose.mulVecLin (v₁ - v₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  rw [Fintype.linearIndependent_iff] at hli_t
  have h0 : v₁ - v₂ = 0 := funext fun j => hli_t (v₁ - v₂) (by
    ext i
    have hi := congr_fun hsub i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hi ⊢
    rw [← hi]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _) j
  exact hne (sub_eq_zero.mp h0)

/-- Row-span finrank equals `Matrix.rank` over `ℚ`. -/
theorem finrank_rowSpan_eq_rank {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (A : Matrix α ι ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range A.row)) = A.rank := by
  have hspan : Submodule.span ℚ (Set.range A.row) = LinearMap.range A.transpose.mulVecLin := by
    ext v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩
        refine ⟨Pi.single a 1, ?_⟩
        ext j; simp [Matrix.row]
      · exact ⟨0, by simp⟩
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    · rintro ⟨w, rfl⟩
      have hw : A.transpose.mulVecLin w = ∑ a : α, w a • A.row a := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hw]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [hspan, ← Matrix.rank, Matrix.rank_transpose]

/-- If every `|ι| × |ι|` submatrix of `E : Matrix α ι ℤ` has determinant `0`, then there exists
a nonzero integer vector `v : ι → ℤ` in the right kernel of `E`. -/
theorem exists_nonzero_int_kernel
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (E : Matrix α ι ℤ)
    (hdet0 : ∀ r : ι → α, (Matrix.of fun i j => E (r i) j).det = 0) :
    ∃ v : ι → ℤ, v ≠ 0 ∧ ∀ a : α, ∑ j : ι, E a j * v j = 0 := by
  let Eq : Matrix α ι ℚ := E.map (Int.castRingHom ℚ)
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective Eq.mulVecLin := by
    intro v₁ v₂ hv
    by_contra hne
    have hsub : Eq.mulVec (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using hv
    obtain ⟨w, D, _, hw_ne, hw_rel⟩ := clear_denoms_nonzero (v₁ - v₂) (sub_ne_zero.mpr hne)
    obtain ⟨a, ha⟩ := hnone w hw_ne
    apply ha
    have h0 : ∑ j : ι, (E a j : ℚ) * (w j : ℚ) = 0 := by
      calc ∑ j : ι, (E a j : ℚ) * (w j : ℚ)
          = ∑ j : ι, (E a j : ℚ) * ((D : ℚ) * (v₁ - v₂) j) := by
            congr 1; ext j; rw [hw_rel j]
        _ = (D : ℚ) * ∑ j : ι, Eq a j * (v₁ - v₂) j := by
            rw [Finset.mul_sum]; congr 1; ext j; simp [Eq]; ring
        _ = (D : ℚ) * Eq.mulVec (v₁ - v₂) a := rfl
        _ = 0 := by rw [hsub]; simp
    exact_mod_cast h0
  have hrank_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range Eq.row)) = Fintype.card ι := by
    rw [finrank_rowSpan_eq_rank, Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have htop : Submodule.span ℚ (Set.range Eq.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank_eq, Module.finrank_pi])
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range Eq.row)
  have hsp : Submodule.span ℚ (Set.range ((↑) : s → ι → ℚ)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, htop]
  let b := Module.Basis.mk hs_li hsp.ge
  classical
  have : Fintype s := ((Set.finite_range Eq.row).subset hs_sub).fintype
  have hcard_eq : Fintype.card ι = Fintype.card s := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h
    exact h
  let e : ι ≃ s := Fintype.equivOfCardEq hcard_eq
  have hrow_ex : ∀ i : ι, ∃ a : α, Eq.row a = (e i).1 := fun i => hs_sub (e i).2
  choose r hr using hrow_ex
  have hli_r : LinearIndependent ℚ (Matrix.of fun i' j => Eq (r i') j).row := by
    have heq : (Matrix.of fun i' j => Eq (r i') j).row = (fun x : s => x.1) ∘ e := by
      ext i j
      have := congr_fun (hr i) j
      simpa [Matrix.row] using this
    rw [heq]
    exact hs_li.comp e e.injective
  have hdet_ne : (Matrix.of fun i j => Eq (r i) j).det ≠ 0 :=
    det_ne_zero_of_li_rows _ hli_r
  apply hdet_ne
  have hm : (Matrix.of fun i j => Eq (r i) j) =
      (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j => E (r i) j) := by
    ext i j; simp [Eq]
  rw [hm, ← RingHom.map_det, hdet0 r, map_zero]

/-- Cramer/minor height bound for a primitive integer kernel vector:
given `E : Matrix α ι ℤ` with `1 ≤ H` and `|E a j| ≤ H` and a primitive nonzero `v : ι → ℤ` in
the right kernel of `E`, either there exists `w : ι → ℤ` NOT `ℚ`-proportional to `v` in the
right kernel of `E`, or every entry satisfies `|v j| ≤ (Fintype.card ι).factorial * H ^ |ι|`. -/
theorem exists_indep_kernel_or_height_bound
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (E : Matrix α ι ℤ) (H : ℕ) (hH_pos : 1 ≤ H) (hH : ∀ a j, |E a j| ≤ H)
    (v : ι → ℤ) (hv_ne : v ≠ 0)
    (hv_prim : ∀ d : ℕ, 1 < d → ¬ ∀ j, (d : ℤ) ∣ v j)
    (hv_ker : ∀ a : α, ∑ j : ι, E a j * v j = 0) :
    (∃ w : ι → ℤ, (∀ q : ℚ, (fun j => (w j : ℚ)) ≠ q • (fun j => (v j : ℚ))) ∧
      ∀ a : α, ∑ j : ι, E a j * w j = 0) ∨
    (∀ j : ι, |v j| ≤ (Fintype.card ι).factorial * (H : ℤ) ^ (Fintype.card ι)) := by
  let M := Fintype.card ι
  have hM_pos : 0 < M := by
    obtain ⟨j₀, _⟩ := Function.ne_iff.mp hv_ne
    exact Fintype.card_pos_iff.mpr ⟨j₀⟩
  let Eq : Matrix α ι ℚ := E.map (Int.castRingHom ℚ)
  let vq : ι → ℚ := fun j => (v j : ℚ)
  have hvq_ne : vq ≠ 0 := by
    intro h0; apply hv_ne; funext j
    have : (v j : ℚ) = 0 := congr_fun h0 j
    exact_mod_cast this
  have hvq_mem : vq ∈ LinearMap.ker Eq.mulVecLin := by
    rw [LinearMap.mem_ker]; ext a
    have h0q : ∑ j : ι, (E a j : ℚ) * (v j : ℚ) = 0 := by exact_mod_cast hv_ker a
    simpa [Eq, vq, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0q
  by_cases hdim : Module.finrank ℚ (LinearMap.ker Eq.mulVecLin) ≤ 1
  · right
    have hker1 : Module.finrank ℚ (LinearMap.ker Eq.mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℚ (LinearMap.ker Eq.mulVecLin) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨vq, hvq_mem⟩, by
          intro h; exact hvq_ne (congr_arg Subtype.val h)⟩
      omega
    have hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range Eq.row)) = M - 1 := by
      rw [finrank_rowSpan_eq_rank, Matrix.rank]
      have h2 := LinearMap.finrank_range_add_finrank_ker Eq.mulVecLin
      rw [Module.finrank_pi, hker1] at h2
      omega
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range Eq.row)
    classical
    have : Fintype s := ((Set.finite_range Eq.row).subset hs_sub).fintype
    have hcard_s : Fintype.card s = M - 1 := by
      have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range ((↑) : s → ι → ℚ))) = Fintype.card s :=
        finrank_span_eq_card hs_li
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hrank] at h1
      exact h1.symm
    let eIdx : Fin (M - 1) ≃ s := Fintype.equivOfCardEq (by simp [hcard_s])
    have hrow_ex : ∀ i : Fin (M - 1), ∃ a : α, Eq.row a = (eIdx i).1 :=
      fun i => hs_sub (eIdx i).2
    choose r hr using hrow_ex
    let eι : Fin M ≃ ι := Fintype.equivOfCardEq (by simp [M])
    let R : Matrix (Fin (M - 1)) (Fin M) ℤ := fun i j => E (r i) (eι j)
    let mkMat (row : Fin M → ℤ) : Matrix (Fin M) (Fin M) ℤ :=
      fun i j => if h : i.1 < M - 1 then R ⟨i.1, h⟩ j else row j
    let last : Fin M := ⟨M - 1, by omega⟩
    let w' : Fin M → ℤ := fun j => (mkMat (Pi.single j 1)).det
    have hupdate : ∀ f : Fin M → ℤ, mkMat f = (mkMat 0).updateRow last f := by
      intro f; ext i' j'
      by_cases h : i'.1 < M - 1
      · have hne : i' ≠ last := fun he => by
          have := congr_arg Fin.val he; dsimp [last] at this; omega
        rw [Matrix.updateRow_ne hne]
        change (if h' : i'.1 < M - 1 then R ⟨i'.1, h'⟩ j' else f j') =
          (if h' : i'.1 < M - 1 then R ⟨i'.1, h'⟩ j' else (0 : Fin M → ℤ) j')
        simp [h]
      · have he : i' = last := Fin.ext (by dsimp [last]; omega)
        subst he; rw [Matrix.updateRow_self]; dsimp [mkMat, last]
        simp
    have hw'_ker_R : ∀ i : Fin (M - 1), ∑ j : Fin M, R i j * w' j = 0 := by
      intro i
      have hdet0 : (mkMat (R i)).det = 0 := by
        refine Matrix.det_zero_of_row_eq (i := ⟨i.1, by omega⟩) (j := last) (by
          intro h; have := congr_arg Fin.val h; dsimp [last] at this; omega) ?_
        ext j; simp [mkMat, last, i.isLt]
      have hdecomp : R i = ∑ j : Fin M, R i j • (Pi.single j (1 : ℤ)) := by
        ext k; simp [Pi.single_apply]
      have hlin : (mkMat (R i)).det = ∑ j : Fin M, R i j * w' j := by
        rw [hupdate (R i), hdecomp]
        have hsum : ∀ (t : Finset (Fin M)),
            ((mkMat 0).updateRow last (∑ j ∈ t, R i j • (Pi.single j (1 : ℤ)))).det =
              ∑ j ∈ t, R i j * w' j := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            exact Matrix.det_eq_zero_of_row_eq_zero last (by simp)
          | @insert j t hjt ih =>
            rw [Finset.sum_insert hjt, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih,
              Finset.sum_insert hjt]
            simp only [add_left_inj]
            congr 1
            exact congr_arg Matrix.det (hupdate (Pi.single j (1 : ℤ))).symm
        simpa [Pi.single_apply] using hsum Finset.univ
      rw [← hlin, hdet0]
    let w : ι → ℤ := fun j => w' (eι.symm j)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hli_R : LinearIndependent ℚ (fun i : Fin (M - 1) =>
          fun j : Fin M => (R i j : ℚ)) := by
        have hcomp : LinearIndependent ℚ (fun i : Fin (M - 1) => Eq.row (r i)) := by
          have := hs_li.comp eIdx eIdx.injective
          have heq_f : (fun i : Fin (M - 1) => Eq.row (r i)) = ((↑) : s → ι → ℚ) ∘ eIdx :=
            funext fun i => hr i
          rw [heq_f]; exact this
        rw [Fintype.linearIndependent_iff] at hcomp ⊢
        intro g hg j
        have h' : ∑ i : Fin (M - 1), g i • Eq.row (r i) = 0 := by
          ext k
          have hk := congr_fun hg (eι.symm k)
          simpa [R, Eq] using hk
        exact hcomp g h' j
      let S_R : Submodule ℚ (Fin M → ℚ) :=
        Submodule.span ℚ (Set.range fun i : Fin (M - 1) => fun j : Fin M => (R i j : ℚ))
      have hfinS : Module.finrank ℚ S_R < Module.finrank ℚ (Fin M → ℚ) := by
        have h1 : Module.finrank ℚ S_R = M - 1 := by
          simpa [S_R] using finrank_span_eq_card hli_R
        rw [h1, Module.finrank_pi, Fintype.card_fin]
        omega
      have hex_j : ∃ j : Fin M, (Pi.single j (1 : ℚ)) ∉ S_R := by
        by_contra hall; push Not at hall
        have htop : S_R = ⊤ := eq_top_iff.mpr fun x _ => by
          have : x = ∑ j : Fin M, x j • Pi.single j (1 : ℚ) := by ext k; simp [Pi.single_apply]
          rw [this]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hall j)
        rw [htop, finrank_top] at hfinS
        exact lt_irrefl _ hfinS
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hdet_ne : ((mkMat (Pi.single j₀ 1)).map (Int.castRingHom ℚ)).det ≠ 0 := by
        refine det_ne_zero_of_li_rows _ ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have huniv : (Finset.univ : Finset (Fin M)) =
            insert last (Finset.univ.image fun i : Fin (M - 1) => ⟨i.1, by omega⟩) := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          by_cases hx : x.1 < M - 1
          · right; exact ⟨⟨x.1, hx⟩, rfl⟩
          · left; exact Fin.ext (by dsimp [last]; omega)
        have hlast_not : last ∉ Finset.univ.image (fun i : Fin (M - 1) => (⟨i.1, by omega⟩ : Fin M)) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i he; have := congr_arg Fin.val he; dsimp [last] at this; omega
        have hlast_zero : g last = 0 := by
          by_contra hne
          apply hj₀
          have hsum : g last • Pi.single j₀ (1 : ℚ) =
              - ∑ i : Fin (M - 1), g ⟨i.1, by omega⟩ • (fun j : Fin M => (R i j : ℚ)) := by
            ext k
            have hmap_e : ∀ (i : Fin M),
                ((mkMat (Pi.single j₀ 1)).map (Int.castRingHom ℚ)) i k =
                if h : i.1 < M - 1 then (R ⟨i.1, h⟩ k : ℚ)
                else if k = j₀ then (1 : ℚ) else 0 := by
              intro i; rw [Matrix.map_apply, Int.coe_castRingHom]
              by_cases h : i.1 < M - 1
              · simp [mkMat, h]
              · by_cases hkj : k = j₀ <;> simp [mkMat, h, hkj]
            have hk : ∑ i : Fin M, g i * ((mkMat (Pi.single j₀ 1)).map (Int.castRingHom ℚ)) i k = 0 := by
              simpa [Matrix.row] using congr_fun hg k
            simp_rw [hmap_e] at hk
            rw [huniv, Finset.sum_insert hlast_not] at hk
            rw [Finset.sum_image (f := fun i : Fin M => g i *
                if h : i.1 < M - 1 then (R ⟨i.1, h⟩ k : ℚ) else if k = j₀ then 1 else 0)
              (g := fun i : Fin (M - 1) => (⟨i.1, by omega⟩ : Fin M))
              (fun i₁ _ i₂ _ he => Fin.ext (by simpa using congr_arg Fin.val he))] at hk
            have hk' : g last * (if k = j₀ then (1 : ℚ) else 0) +
                ∑ i : Fin (M - 1), g ⟨i.1, by omega⟩ * (R i k : ℚ) = 0 := by
              have h1 : g last * (if h : last.1 < M - 1 then (R ⟨last.1, h⟩ k : ℚ) else if k = j₀ then 1 else 0) =
                  g last * (if k = j₀ then (1 : ℚ) else 0) := by
                rw [dite_eq_right (show ¬ last.1 < M - 1 by dsimp [last]; omega)]
              have h2 : ∑ i : Fin (M - 1), g ⟨i.1, by omega⟩ *
                  (if h : i.1 < M - 1 then (R ⟨i.1, h⟩ k : ℚ) else if k = j₀ then 1 else 0) =
                  ∑ i : Fin (M - 1), g ⟨i.1, by omega⟩ * (R i k : ℚ) :=
                Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.isLt]
              rwa [h1, h2] at hk
            have hgoal := eq_neg_of_add_eq_zero_left hk'
            simpa [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.neg_apply, Finset.sum_apply]
              using hgoal
          have : Pi.single j₀ (1 : ℚ) = (g last)⁻¹ • (g last • Pi.single j₀ 1) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [this, hsum]
          exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
        have hprev : ∀ i : Fin (M - 1), g ⟨i.1, by omega⟩ = 0 := by
          rw [Fintype.linearIndependent_iff] at hli_R
          refine hli_R (fun i => g ⟨i.1, by omega⟩) ?_
          ext k
          have hk : ∑ i : Fin M, g i * ((mkMat (Pi.single j₀ 1)).map (Int.castRingHom ℚ)) i k = 0 := by
            simpa [Matrix.row] using congr_fun hg k
          rw [huniv, Finset.sum_insert hlast_not] at hk
          rw [Finset.sum_image (f := fun i : Fin M => g i * ((mkMat (Pi.single j₀ 1)).map (Int.castRingHom ℚ)) i k)
            (g := fun i : Fin (M - 1) => (⟨i.1, by omega⟩ : Fin M))
            (fun i₁ _ i₂ _ he => Fin.ext (by simpa using congr_arg Fin.val he))] at hk
          simp only [hlast_zero, zero_mul, zero_add, mkMat, Int.coe_castRingHom] at hk
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [← hk]
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          change (R x k : ℚ) = (((if h : x.1 < M - 1 then R ⟨x.1, h⟩ k else (Pi.single j₀ (1 : ℤ) : Fin M → ℤ) k) : ℤ) : ℚ)
          rw [dite_eq_left x.isLt]
        intro i
        by_cases hi : i.1 < M - 1
        · exact hprev ⟨i.1, hi⟩
        · have : i = last := Fin.ext (by dsimp [last]; omega)
          rw [this, hlast_zero]
      have hw0_j : w' j₀ = 0 := by simpa [w] using congr_fun hw0 (eι j₀)
      exact hdet_ne (by
        change ((Int.castRingHom ℚ).mapMatrix (mkMat (Pi.single j₀ 1))).det = 0
        rw [← RingHom.map_det, show (mkMat (Pi.single j₀ 1)).det = w' j₀ from rfl, hw0_j, map_zero])
    have hw_ker : (fun j => (w j : ℚ)) ∈ LinearMap.ker Eq.mulVecLin := by
      rw [LinearMap.mem_ker]; ext a
      have ha_mem : Eq.row a ∈ Submodule.span ℚ (Set.range fun i : Fin (M - 1) => Eq.row (r i)) := by
        have h1 : Eq.row a ∈ Submodule.span ℚ (Set.range Eq.row) :=
          Submodule.subset_span ⟨a, rfl⟩
        rw [← hs_span] at h1
        refine Submodule.span_mono ?_ h1
        intro x hx
        exact ⟨eIdx.symm ⟨x, hx⟩, by simpa using hr (eIdx.symm ⟨x, hx⟩)⟩
      have hdot_zero : ∀ row ∈ Submodule.span ℚ (Set.range fun i : Fin (M - 1) => Eq.row (r i)),
          ∑ j : ι, row j * (w j : ℚ) = 0 := by
        intro row hrow
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hrow
        · rintro _ ⟨i, rfl⟩
          have h0q : ∑ j : Fin M, (R i j : ℚ) * (w' j : ℚ) = 0 := by exact_mod_cast hw'_ker_R i
          rw [← eι.sum_comp]
          simpa [R, w, Eq, Matrix.row] using h0q
        · simp
        · intro x y _ _ hx hy
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
        · intro c x _ hx
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hdot_zero (Eq.row a) ha_mem
    have hspan_v : Submodule.span ℚ {vq} = LinearMap.ker Eq.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvq_mem)) ?_
      rw [hker1, finrank_span_singleton hvq_ne]
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (hspan_v.symm ▸ hw_ker)
    have hq_ne : q ≠ 0 := by
      intro hq0; subst hq0; apply hw_ne; funext j
      have : (w j : ℚ) = 0 := by simpa using (congr_fun hq j).symm
      exact_mod_cast this
    have hden_one : q.den = 1 := by
      by_contra hne
      have hd_gt : 1 < q.den := by have := q.pos; omega
      refine hv_prim q.den hd_gt fun j => ?_
      have hj : (w j : ℚ) = q * (v j : ℚ) := by
        simpa [vq, Pi.smul_apply, smul_eq_mul] using (congr_fun hq j).symm
      have hmul_int : (w j : ℤ) * (q.den : ℤ) = q.num * v j := by
        have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have : ((w j : ℤ) : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (v j : ℚ) := by
          calc ((w j : ℤ) : ℚ) * (q.den : ℚ)
              = ((q.num : ℚ) / (q.den : ℚ)) * (v j : ℚ) * (q.den : ℚ) := by rw [hj, ← hq_eq]
            _ = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) * (v j : ℚ) := by ring
            _ = (q.num : ℚ) * (v j : ℚ) := by rw [div_mul_cancel₀ _ hden_ne]
        exact_mod_cast this
      have hcop : IsCoprime (q.den : ℤ) q.num :=
        Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact q.reduced.symm)
      exact hcop.dvd_of_dvd_mul_left ⟨w j, by rw [← hmul_int]; ring⟩
    have hq_int : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hden_one]; simp
    have hqnum_ne : q.num ≠ 0 := by intro hz; apply hq_ne; rw [hq_int, hz]; simp
    have hqnum_ge : (1 : ℤ) ≤ |q.num| := Int.one_le_abs hqnum_ne
    intro j
    have hj_eq : w j = q.num * v j := by
      have h1 : (q.num : ℚ) * (v j : ℚ) = (w j : ℚ) := by
        have h := congr_fun hq j
        change q * (v j : ℚ) = (w j : ℚ) at h
        rwa [hq_int] at h
      exact_mod_cast h1.symm
    have hv_le_w : |v j| ≤ |w j| := by
      rw [hj_eq, abs_mul]
      calc |v j| = 1 * |v j| := (one_mul _).symm
        _ ≤ |q.num| * |v j| := mul_le_mul_of_nonneg_right hqnum_ge (abs_nonneg _)
    have hw_le : |w j| ≤ (M.factorial : ℤ) * (H : ℤ) ^ M := by
      have hdet_bd := abs_det_le_factorial_mul_prod_col
        (mkMat (Pi.single (eι.symm j) 1)) (fun _ => H) (fun i₁ j₁ => by
          dsimp [mkMat]
          split_ifs with h
          · exact hH (r ⟨i₁.1, h⟩) (eι j₁)
          · by_cases hj' : j₁ = eι.symm j
            · subst hj'; simp; exact_mod_cast hH_pos
            · simp [Pi.single_eq_of_ne hj'])
      simpa [w, w', M] using hdet_bd
    exact hv_le_w.trans hw_le
  · left
    have hge2 : 2 ≤ Module.finrank ℚ (LinearMap.ker Eq.mulVecLin) := by omega
    have hex_u : ∃ u ∈ LinearMap.ker Eq.mulVecLin, u ∉ Submodule.span ℚ {vq} := by
      by_contra hall; push Not at hall
      have h1 : Module.finrank ℚ (LinearMap.ker Eq.mulVecLin) ≤
          Module.finrank ℚ (Submodule.span ℚ {vq}) := Submodule.finrank_mono hall
      rw [finrank_span_singleton hvq_ne] at h1
      omega
    obtain ⟨u, hu_mem, hu_not⟩ := hex_u
    have hu_ne : u ≠ 0 := fun h0 => hu_not (h0 ▸ Submodule.zero_mem _)
    obtain ⟨w, D, hD, _, hw_rel⟩ := clear_denoms_nonzero u hu_ne
    refine ⟨w, ?_, ?_⟩
    · intro q hq
      apply hu_not
      refine Submodule.mem_span_singleton.mpr ⟨(D : ℚ)⁻¹ * q, ?_⟩
      ext j
      have hj := congr_fun hq j
      simp only [Pi.smul_apply, smul_eq_mul, hw_rel j] at hj
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      simp only [Pi.smul_apply, smul_eq_mul, vq]
      field_simp [hD_ne]
      linarith
    · intro a
      have h0 : ∑ j : ι, Eq a j * u j = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
          congr_fun (LinearMap.mem_ker.mp hu_mem) a
      have h0q : ∑ j : ι, (E a j : ℚ) * (w j : ℚ) = 0 := by
        calc ∑ j : ι, (E a j : ℚ) * (w j : ℚ)
            = (D : ℚ) * ∑ j : ι, Eq a j * u j := by
              rw [Finset.mul_sum]; congr 1; ext j; rw [hw_rel j]; simp [Eq]; ring
          _ = 0 := by rw [h0, mul_zero]
      exact_mod_cast h0q

/-! ### 3. Units and Hensel Lifting in `ZMod (q ^ E)` -/

/-- If `a : ZMod (q ^ E)` satisfies `¬ q ∣ a.val` with `q` prime, then `a` is a unit. -/
theorem isUnit_zmod_pow_of_not_dvd {q E : ℕ} (hq : q.Prime) (_hE : 1 ≤ E)
    (a : ZMod (q ^ E)) (hndvd : ¬ q ∣ a.val) : IsUnit a := by
  have : NeZero (q ^ E) := ⟨(pow_pos hq.pos E).ne'⟩
  have hcop : Nat.Coprime a.val (q ^ E) := (hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right E
  rw [← ZMod.natCast_zmod_val a]
  exact (ZMod.isUnit_iff_coprime a.val (q ^ E)).mpr hcop

/-- If `a ≡ b (mod q)` in `ZMod (q ^ E)` and `IsUnit b`, then `IsUnit a`. -/
theorem isUnit_zmod_pow_of_sub_dvd {q E : ℕ} (hq : q.Prime) (hE : 1 ≤ E)
    {a b : ZMod (q ^ E)} (hb : IsUnit b) (hdvd : (q : ZMod (q ^ E)) ∣ a - b) :
    IsUnit a := by
  have : NeZero (q ^ E) := ⟨(pow_pos hq.pos E).ne'⟩
  have hcast : ∀ x : ZMod (q ^ E),
      (q : ZMod (q ^ E)) ∣ x → ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) x = 0 := by
    rintro x ⟨c, hc⟩
    rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have heq : ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) a =
      ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) b := by
    rw [← sub_eq_zero, ← map_sub]
    exact hcast (a - b) hdvd
  have hbu : IsUnit (ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) b) := hb.map _
  rw [← heq] at hbu
  apply isUnit_zmod_pow_of_not_dvd hq hE a
  intro hd
  have h0 : ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) a = 0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  rw [h0] at hbu
  have : Fact q.Prime := ⟨hq⟩
  exact not_isUnit_zero hbu

/-- Taylor-remainder identity for any polynomial `p : Polynomial R` over a commutative ring `R`. -/
theorem poly_eval_add_taylor {R : Type*} [CommRing R] (p : Polynomial R) (u d : R) :
    ∃ r : R, p.eval (u + d) = p.eval u + p.derivative.eval u * d + d ^ 2 * r := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁
    obtain ⟨r₂, hr₂⟩ := ih₂
    exact ⟨r₁ + r₂, by simp only [Polynomial.eval_add, Polynomial.derivative_add, hr₁, hr₂]; ring⟩
  | monomial n c =>
    have hbin : ∀ n : ℕ, ∃ r : R, (u + d) ^ n = u ^ n + (n : R) * u ^ (n - 1) * d + d ^ 2 * r := by
      intro n
      induction n with
      | zero => exact ⟨0, by ring⟩
      | succ n ihn =>
        obtain ⟨rn, hrn⟩ := ihn
        cases n with
        | zero => exact ⟨0, by ring⟩
        | succ n =>
          refine ⟨(u + d) * rn + (n + 1 : R) * u ^ n, ?_⟩
          calc (u + d) ^ (n + 2)
              = (u + d) * (u + d) ^ (n + 1) := by ring
            _ = (u + d) * (u ^ (n + 1) + (n + 1 : R) * u ^ n * d + d ^ 2 * rn) := by
                rw [hrn]; push_cast; ring
            _ = u ^ (n + 2) + ((n + 2 : ℕ) : R) * u ^ (n + 1) * d +
                d ^ 2 * ((u + d) * rn + (n + 1 : R) * u ^ n) := by
                push_cast; ring
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ n =>
      obtain ⟨rb, hrb⟩ := hbin (n + 1)
      refine ⟨c * rb, ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hrb]
      have : n + 1 - 1 = n := rfl
      rw [this]; push_cast; ring

/-- Linearized factor identity: `p(u + d) = p(u) + d * (p'(u) + d * r)`. -/
theorem poly_eval_sub_eq_mul_deriv {R : Type*} [CommRing R] (p : Polynomial R) (u d : R) :
    ∃ r : R, p.eval (u + d) = p.eval u + d * (p.derivative.eval u + d * r) := by
  obtain ⟨r, hr⟩ := poly_eval_add_taylor p u d
  exact ⟨r, by rw [hr]; ring⟩

/-- Univariate Hensel root lifting in `ZMod (q ^ E)` for any polynomial `g : Polynomial ℤ`. -/
theorem exists_hensel_root_zmod_pow {q : ℕ} (hq : q.Prime) (g : Polynomial ℤ) (y₀ : ℤ)
    (hroot : (q : ℤ) ∣ g.eval y₀) (hderiv : ¬ (q : ℤ) ∣ (Polynomial.derivative g).eval y₀) :
    ∀ E : ℕ, 1 ≤ E →
      ∃ c₀ : ZMod (q ^ E),
        g.eval₂ (Int.castRingHom (ZMod (q ^ E))) c₀ = 0 ∧
        (q : ZMod (q ^ E)) ∣ c₀ - (y₀ : ZMod (q ^ E)) := by
  intro E hE
  have hind : ∀ m : ℕ, 1 ≤ m →
      ∃ y : ℤ, (q : ℤ) ^ m ∣ g.eval y ∧ (q : ℤ) ∣ y - y₀ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · exact ⟨y₀, by simpa using hroot, by simp⟩
      · obtain ⟨y, hgy, hsub⟩ := ih hpos
        obtain ⟨a, ha⟩ := hgy
        have hdy : ¬ (q : ℤ) ∣ (Polynomial.derivative g).eval y := by
          intro hd
          apply hderiv
          have hmod : (((Polynomial.derivative g).eval y : ℤ) : ZMod q) =
              (((Polynomial.derivative g).eval y₀ : ℤ) : ZMod q) := by
            have hy_eq : (y : ZMod q) = (y₀ : ZMod q) := by
              have hz : ((y - y₀ : ℤ) : ZMod q) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd (y - y₀) q).mpr hsub
              rw [Int.cast_sub] at hz
              exact sub_eq_zero.mp hz
            have h1 : ∀ (p : Polynomial ℤ) (z : ℤ), ((p.eval z : ℤ) : ZMod q) =
                p.eval₂ (Int.castRingHom (ZMod q)) (z : ZMod q) := fun p z => by
              induction p using Polynomial.induction_on' with
              | add p₁ p₂ ih₁ ih₂ =>
                rw [Polynomial.eval_add, Int.cast_add, Polynomial.eval₂_add, ih₁, ih₂]
              | monomial n a =>
                rw [Polynomial.eval_monomial, Polynomial.eval₂_monomial, Int.cast_mul, Int.cast_pow]
                rfl
            rw [h1 (Polynomial.derivative g) y, h1 (Polynomial.derivative g) y₀, hy_eq]
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hd
        have : Fact q.Prime := ⟨hq⟩
        let dy : ℤ := (Polynomial.derivative g).eval y
        have hdy_ne : (dy : ZMod q) ≠ 0 := by
          rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hdy_unit : IsUnit (dy : ZMod q) := by
          have hnd : ¬ q ∣ (dy : ZMod q).val := by
            intro hdvd
            apply hdy_ne
            rw [← ZMod.natCast_zmod_val (dy : ZMod q), ZMod.natCast_eq_zero_iff]
            exact hdvd
          have hcop : Nat.Coprime (dy : ZMod q).val q := (hq.coprime_iff_not_dvd.mpr hnd).symm
          rw [← ZMod.natCast_zmod_val (dy : ZMod q)]
          exact (ZMod.isUnit_iff_coprime (dy : ZMod q).val q).mpr hcop
        let inv_dy : ZMod q := ↑(hdy_unit.unit⁻¹)
        let t_mod : ZMod q := -inv_dy * (a : ZMod q)
        let t : ℤ := (t_mod.val : ℤ)
        have ht_cast : (t : ZMod q) = t_mod := by simp [t]
        have hqt : (q : ℤ) ∣ a + dy * t := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ht_cast]
          dsimp [t_mod]
          have hinv : (dy : ZMod q) * inv_dy = 1 := by
            simp [inv_dy]
          rw [show (a : ZMod q) + (dy : ZMod q) * (-inv_dy * (a : ZMod q)) =
              (a : ZMod q) - ((dy : ZMod q) * inv_dy) * (a : ZMod q) by ring, hinv]
          ring
        let y' : ℤ := y + t * (q : ℤ) ^ m
        refine ⟨y', ?_, ?_⟩
        · obtain ⟨r, hr⟩ := poly_eval_add_taylor g y (t * (q : ℤ) ^ m)
          rw [hr, ha]
          have h1 : (q : ℤ) ^ (m + 1) ∣ (q : ℤ) ^ m * (a + (Polynomial.derivative g).eval y * t) := by
            rw [pow_succ]; exact mul_dvd_mul_left _ hqt
          have h2 : (q : ℤ) ^ (m + 1) ∣ (t * (q : ℤ) ^ m) ^ 2 * r := by
            have hle : m + 1 ≤ 2 * m := by omega
            have hd : (q : ℤ) ^ (m + 1) ∣ (q : ℤ) ^ (2 * m) := pow_dvd_pow (q : ℤ) hle
            exact hd.trans ⟨t ^ 2 * r, by ring⟩
          convert dvd_add h1 h2 using 1
          ring
        · have : y' - y₀ = (y - y₀) + t * (q : ℤ) ^ m := by dsimp [y']; ring
          rw [this]
          exact dvd_add hsub (dvd_mul_of_dvd_right (dvd_pow_self (q : ℤ) (by omega)) t)
  obtain ⟨y, hgy, hsub⟩ := hind E hE
  refine ⟨(y : ZMod (q ^ E)), ?_, ?_⟩
  · have h0 : ((g.eval y : ℤ) : ZMod (q ^ E)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hgy)
    have h1 : ((g.eval y : ℤ) : ZMod (q ^ E)) =
        g.eval₂ (Int.castRingHom (ZMod (q ^ E))) (y : ZMod (q ^ E)) := by
      induction g using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp
      | monomial n a => simp
    rwa [← h1]
  · obtain ⟨k, hk⟩ := hsub
    refine ⟨(k : ZMod (q ^ E)), ?_⟩
    have : ((y - y₀ : ℤ) : ZMod (q ^ E)) = (q : ZMod (q ^ E)) * (k : ZMod (q ^ E)) := by
      rw [hk]; push_cast; rfl
    simpa using this

/-- Evaluate a bivariate polynomial `f : Polynomial (Polynomial ℤ)` at `(x, y)` in a ring `R`. -/
noncomputable def evalBiv {R : Type*} [CommRing R] (f : Polynomial (Polynomial ℤ)) (x y : R) : R :=
  f.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y

/-- Formal `y`-derivative of `f : Polynomial (Polynomial ℤ)`. -/
noncomputable def derivY (f : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  f.derivative

/-- Substitute `x ↦ x₀ + t` and `y ↦ P(t)` into `f : Polynomial (Polynomial ℤ)`, giving a
polynomial in `t` over `R`. -/
noncomputable def subst1D {R : Type*} [CommRing R] (f : Polynomial (Polynomial ℤ))
    (x₀ : R) (P : Polynomial R) : Polynomial R :=
  f.eval₂ (Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom R))
    (Polynomial.C x₀ + Polynomial.X)) P

theorem evalBiv_intCast {R : Type*} [CommRing R] (f : Polynomial (Polynomial ℤ)) (x y : ℤ) :
    ((evalBiv f x y : ℤ) : R) = evalBiv f (x : R) (y : R) := by
  unfold evalBiv
  change Int.castRingHom R (f.eval₂ _ y) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

theorem eval_subst1D {R : Type*} [CommRing R] (f : Polynomial (Polynomial ℤ))
    (x₀ : R) (P : Polynomial R) (t : R) :
    (subst1D f x₀ P).eval t = evalBiv f (x₀ + t) (P.eval t) := by
  unfold subst1D evalBiv
  change (Polynomial.evalRingHom t) (f.eval₂ _ P) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp [Polynomial.coe_evalRingHom]

/-- 1D Hensel power-series lift modulo `q ^ E` for a smooth point `(x₀, y₀)` on `f(x, y) = 0`. -/
theorem exists_lift_1d {q E : ℕ} (hq : q.Prime) (hE : 1 ≤ E)
    (f : Polynomial (Polynomial ℤ)) (x₀ y₀ : ℤ)
    (hroot : (q : ℤ) ∣ evalBiv f x₀ y₀)
    (hderiv : ¬ (q : ℤ) ∣ evalBiv (derivY f) x₀ y₀) :
    ∃ P : Polynomial (ZMod (q ^ E)),
      ∀ x y : ℤ, (q : ℤ) ∣ x - x₀ → (q : ℤ) ∣ y - y₀ → evalBiv f x y = 0 →
        (y : ZMod (q ^ E)) =
          ∑ r ∈ Finset.range E,
            P.coeff r * ((q : ZMod (q ^ E)) ^ r * (((x - x₀) / q : ℤ) : ZMod (q ^ E)) ^ r) := by
  let R := ZMod (q ^ E)
  let g : Polynomial ℤ := f.map (Polynomial.evalRingHom x₀)
  have hg_eval : ∀ z : ℤ, g.eval z = evalBiv f x₀ z := by
    intro z; simp [g, evalBiv, Polynomial.eval_map]; rfl
  have hg_deriv : (Polynomial.derivative g).eval y₀ = evalBiv (derivY f) x₀ y₀ := by
    simp [g, derivY, evalBiv, Polynomial.derivative_map, Polynomial.eval_map]; rfl
  obtain ⟨c₀, hc₀_root, hc₀_sub⟩ := exists_hensel_root_zmod_pow hq g y₀
    (by simpa [hg_eval] using hroot) (by simpa [hg_deriv] using hderiv) E hE
  have hfy_unit : IsUnit (evalBiv (derivY f) (x₀ : R) c₀) := by
    have hbase : IsUnit (evalBiv (derivY f) (x₀ : R) (y₀ : R)) := by
      apply isUnit_zmod_pow_of_not_dvd hq hE
      intro hd
      apply hderiv
      let d_int : ℤ := evalBiv (derivY f) x₀ y₀
      have hcast_eq : (d_int : R) = evalBiv (derivY f) (x₀ : R) (y₀ : R) :=
        evalBiv_intCast (R := R) (derivY f) x₀ y₀
      rw [← hcast_eq] at hd
      have : NeZero (q ^ E) := ⟨(pow_pos hq.pos E).ne'⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change (d_int : ZMod q) = 0
      have h1 : (d_int : ZMod q) =
          ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) (d_int : R) := by simp
      rw [h1, ← ZMod.natCast_zmod_val (d_int : R), map_natCast, ZMod.natCast_eq_zero_iff]
      exact hd
    let pf : Polynomial R := f.derivative.map (Polynomial.eval₂RingHom (Int.castRingHom R) (x₀ : R))
    have hp_eval : ∀ z : R, pf.eval z = evalBiv (derivY f) (x₀ : R) z := by
      intro z; simp [pf, derivY, evalBiv, Polynomial.eval_map]
    obtain ⟨r, hr⟩ := poly_eval_sub_eq_mul_deriv pf (y₀ : R) (c₀ - (y₀ : R))
    have hdiff : (q : R) ∣ evalBiv (derivY f) (x₀ : R) c₀ - evalBiv (derivY f) (x₀ : R) (y₀ : R) := by
      rw [← hp_eval c₀, ← hp_eval (y₀ : R), show c₀ = (y₀ : R) + (c₀ - (y₀ : R)) by ring, hr]
      have he : pf.eval (y₀ : R) + (c₀ - (y₀ : R)) * (pf.derivative.eval (y₀ : R) + (c₀ - (y₀ : R)) * r) -
          pf.eval (y₀ : R) = (c₀ - (y₀ : R)) * (pf.derivative.eval (y₀ : R) + (c₀ - (y₀ : R)) * r) := by
        ring
      rw [he]
      exact dvd_mul_of_dvd_left hc₀_sub _
    exact isUnit_zmod_pow_of_sub_dvd hq hE hbase hdiff
  let uinv : R := ↑(hfy_unit.unit⁻¹)
  have huinv : uinv * evalBiv (derivY f) (x₀ : R) c₀ = 1 := by
    simp [uinv]
  have hlift : ∀ m : ℕ, 1 ≤ m →
      ∃ P : Polynomial R, P.coeff 0 = c₀ ∧
        ∀ j < m, (subst1D f (x₀ : R) P).coeff j = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · refine ⟨Polynomial.C c₀, by simp, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [Polynomial.coeff_zero_eq_eval_zero, eval_subst1D]
        simp only [add_zero, Polynomial.eval_C]
        have : evalBiv f (x₀ : R) c₀ = g.eval₂ (Int.castRingHom R) c₀ := by
          unfold evalBiv
          dsimp [g]
          rw [Polynomial.eval₂_map]
          congr 1; apply Polynomial.ringHom_ext <;> simp
        exact this.trans hc₀_root
      · obtain ⟨P, hP0, hPv⟩ := ih hpos
        let am : R := (subst1D f (x₀ : R) P).coeff m
        let cm : R := -(uinv * am)
        let P' : Polynomial R := P + Polynomial.monomial m cm
        refine ⟨P', ?_, ?_⟩
        · simp [P', hP0, show m ≠ 0 by omega]
        · let Fp : Polynomial (Polynomial R) :=
            f.map (Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom R))
              (Polynomial.C (x₀ : R) + Polynomial.X))
          have hsub_eq : ∀ Q : Polynomial R, subst1D f (x₀ : R) Q = Fp.eval Q := by
            intro Q; simp [subst1D, Fp, Polynomial.eval_map]
          obtain ⟨rP, hrP⟩ := poly_eval_add_taylor Fp P (Polynomial.monomial m cm)
          have hcoeff_eq : subst1D f (x₀ : R) P' =
              subst1D f (x₀ : R) P + Polynomial.monomial m cm * (subst1D (derivY f) (x₀ : R) P) +
              (Polynomial.monomial m cm) ^ 2 * rP := by
            rw [hsub_eq P', hsub_eq P, hrP]
            have hderiv_eq : Fp.derivative.eval P = subst1D (derivY f) (x₀ : R) P := by
              simp [Fp, derivY, subst1D, Polynomial.derivative_map, Polynomial.eval_map]
            rw [hderiv_eq]; ring
          intro j hj
          rw [hcoeff_eq, Polynomial.coeff_add, Polynomial.coeff_add]
          have hsq0 : ((Polynomial.monomial m cm) ^ 2 * rP).coeff j = 0 := by
            rw [Polynomial.monomial_pow, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            split_ifs with hle
            · omega
            · simp
          rw [hsq0, add_zero, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          by_cases hjm : j < m
          · simp [show ¬ m ≤ j by omega, hPv j hjm]
          · have hj_eq : j = m := by omega
            subst hj_eq
            simp only [le_refl, ↓reduceIte, tsub_self]
            have hc0_d : (subst1D (derivY f) (x₀ : R) P).coeff 0 =
                evalBiv (derivY f) (x₀ : R) c₀ := by
              rw [Polynomial.coeff_zero_eq_eval_zero, eval_subst1D, add_zero,
                ← Polynomial.coeff_zero_eq_eval_zero, hP0]
            rw [hc0_d]
            change am + cm * evalBiv (derivY f) (x₀ : R) c₀ = 0
            dsimp [cm]
            calc am + -(uinv * am) * evalBiv (derivY f) (x₀ : R) c₀
                = am - am * (uinv * evalBiv (derivY f) (x₀ : R) c₀) := by ring
              _ = am - am * 1 := by rw [huinv]
              _ = 0 := by ring
  obtain ⟨P, hP0, hPv⟩ := hlift E hE
  refine ⟨P, fun x y hqx hqy hxy => ?_⟩
  let u : ℤ := (x - x₀) / q
  have hx_eq : x - x₀ = q * u := (Int.mul_ediv_cancel' hqx).symm
  let t : R := (x - x₀ : ℤ)
  have ht_eq : t = (q : R) * (u : R) := by dsimp [t]; rw [hx_eq]; push_cast; rfl
  have ht_pow : t ^ E = 0 := by
    rw [ht_eq, mul_pow]
    have hqE : (q : R) ^ E = 0 := by
      have h : ((q ^ E : ℕ) : R) = 0 := ZMod.natCast_self (q ^ E)
      rw [Nat.cast_pow] at h; exact h
    rw [hqE, zero_mul]
  have hPeval_f0 : evalBiv f (x : R) (P.eval t) = 0 := by
    have hx_add : (x₀ : R) + t = (x : R) := by dsimp [t]; push_cast; ring
    rw [← hx_add, ← eval_subst1D, Polynomial.eval_eq_sum_range]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j < E
    · rw [hPv j hj, zero_mul]
    · rw [pow_eq_zero_of_le (by omega : E ≤ j) ht_pow, mul_zero]
  let δ : R := (y : R) - P.eval t
  have hq_t : (q : R) ∣ t := ⟨(u : R), ht_eq⟩
  have hq_δ : (q : R) ∣ δ := by
    have hPt_sub : (q : R) ∣ P.eval t - c₀ := by
      rw [show c₀ = P.eval 0 by rw [← Polynomial.coeff_zero_eq_eval_zero, hP0]]
      obtain ⟨r, hr⟩ := poly_eval_sub_eq_mul_deriv P 0 t
      rw [show t = 0 + t by ring, hr]
      have he : P.eval 0 + t * (P.derivative.eval 0 + t * r) - P.eval 0 =
          t * (P.derivative.eval 0 + t * r) := by ring
      rw [he]
      exact dvd_mul_of_dvd_left hq_t _
    have hqyR : (q : R) ∣ (y : R) - (y₀ : R) := by
      obtain ⟨k, hk⟩ := hqy
      exact ⟨(k : R), by have := congr_arg (Int.cast (R := R)) hk; simpa using this⟩
    have : δ = ((y : R) - (y₀ : R)) - (c₀ - (y₀ : R)) - (P.eval t - c₀) := by dsimp [δ]; ring
    rw [this]
    exact dvd_sub (dvd_sub hqyR hc₀_sub) hPt_sub
  let fx : Polynomial R := f.map (Polynomial.eval₂RingHom (Int.castRingHom R) (x : R))
  have hfx_eval : ∀ z : R, fx.eval z = evalBiv f (x : R) z := by
    intro z; simp [fx, evalBiv, Polynomial.eval_map]
  have hfx_y : fx.eval (y : R) = 0 := by
    rw [hfx_eval, ← evalBiv_intCast f x y, hxy]; simp
  obtain ⟨rδ, hrδ⟩ := poly_eval_sub_eq_mul_deriv fx (P.eval t) δ
  have hmul0 : (fx.derivative.eval (P.eval t) + δ * rδ) * δ = 0 := by
    rw [show P.eval t + δ = (y : R) by dsimp [δ]; ring, hfx_y, hfx_eval, hPeval_f0, zero_add] at hrδ
    rw [mul_comm]; exact hrδ.symm
  have hU_unit : IsUnit (fx.derivative.eval (P.eval t) + δ * rδ) := by
    apply isUnit_zmod_pow_of_sub_dvd hq hE hfy_unit
    have h1 : (q : R) ∣ (fx.derivative.eval (P.eval t) + δ * rδ) - fx.derivative.eval (P.eval t) := by
      ring_nf; exact dvd_mul_of_dvd_left hq_δ _
    have h2 : (q : R) ∣ fx.derivative.eval (P.eval t) - evalBiv (derivY f) (x₀ : R) c₀ := by
      have hfd_eq : fx.derivative.eval (P.eval t) = evalBiv (derivY f) (x : R) (P.eval t) := by
        simp [fx, derivY, evalBiv, Polynomial.derivative_map, Polynomial.eval_map]
      rw [hfd_eq]
      let g1 : Polynomial R := subst1D (derivY f) (x₀ : R) P
      have hga : g1.eval t = evalBiv (derivY f) (x : R) (P.eval t) := by
        rw [eval_subst1D]; simp [show (x₀ : R) + t = (x : R) by dsimp [t]; push_cast; ring]
      have hgb : g1.eval 0 = evalBiv (derivY f) (x₀ : R) c₀ := by
        rw [eval_subst1D, add_zero, ← Polynomial.coeff_zero_eq_eval_zero, hP0]
      rw [← hga, ← hgb]
      obtain ⟨rg, hrg⟩ := poly_eval_sub_eq_mul_deriv g1 0 t
      rw [show t = 0 + t by ring, hrg]
      have he : g1.eval 0 + t * (g1.derivative.eval 0 + t * rg) - g1.eval 0 =
          t * (g1.derivative.eval 0 + t * rg) := by ring
      rw [he]
      exact dvd_mul_of_dvd_left hq_t _
    have := dvd_add h1 h2
    ring_nf at this ⊢
    exact this
  have hδ0 : δ = 0 := hU_unit.mul_right_eq_zero.mp hmul0
  have hy_eq_Pt : (y : R) = P.eval t := sub_eq_zero.mp hδ0
  rw [hy_eq_Pt, Polynomial.eval_eq_sum_range' (lt_max_of_lt_left (Nat.lt_succ_self P.natDegree)),
    show (∑ r ∈ Finset.range (max (P.natDegree + 1) E), P.coeff r * t ^ r) =
      ∑ r ∈ Finset.range E, P.coeff r * t ^ r by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_).symm
      intro r _ hr_not
      simp only [Finset.mem_range, not_lt] at hr_not
      rw [pow_eq_zero_of_le hr_not ht_pow, mul_zero]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ht_eq, mul_pow]

/-- Homogeneous degree-`m` truncation of a bivariate polynomial in `MvPolynomial (Fin 2) R`. -/
noncomputable def homPart2 {R : Type*} [CommRing R] (m : ℕ) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = m), MvPolynomial.monomial d (P.coeff d)

theorem coeff_homPart2 {R : Type*} [CommRing R] (m : ℕ) (P : MvPolynomial (Fin 2) R)
    (d : Fin 2 →₀ ℕ) :
    (homPart2 m P).coeff d = if d 0 + d 1 = m then P.coeff d else 0 := by
  classical
  unfold homPart2
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : d 0 + d 1 = m
  · simp only [hm, ↓reduceIte]
    by_cases hmem : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hm⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ d := fun he => hmem (he ▸ (Finset.mem_filter.mp hb).1)
      simp [hne]
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ d := fun he => hm (he ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]

/-- If `A` has no nonzero terms of degree `< m` and `B` has no nonzero terms of degree `< n`,
then `A * B` has no nonzero terms of degree `< m + n`. -/
theorem coeff_mul_eq_zero_of_lt2 {R : Type*} [CommRing R] {m n : ℕ}
    {A B : MvPolynomial (Fin 2) R}
    (hA : ∀ d, d 0 + d 1 < m → A.coeff d = 0)
    (hB : ∀ d, d 0 + d 1 < n → B.coeff d = 0)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 < m + n) :
    (A * B).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 0 + x.1 1 + (x.2 0 + x.2 1) = d 0 + d 1 := by
    have h := Finset.mem_antidiagonal.mp hx
    have h0 : x.1 0 + x.2 0 = d 0 := by simpa using congr_arg (fun f => f 0) h
    have h1 : x.1 1 + x.2 1 = d 1 := by simpa using congr_arg (fun f => f 1) h
    omega
  by_cases h1 : x.1 0 + x.1 1 < m
  · rw [hA x.1 h1, zero_mul]
  · rw [hB x.2 (by omega), mul_zero]

/-- 2D Hensel power-series lift modulo `p ^ E` for the diagonal surface
`x ^ k + y ^ k + z ^ k + c = 0` around a point `(x₀, y₀, z₀)` with `p ∤ k * z₀ ^ (k - 1)`. -/
theorem exists_lift_2d_fermat {p E k : ℕ} (hp : p.Prime) (hE : 1 ≤ E) (_hk : 1 ≤ k)
    (x₀ y₀ z₀ c : ℤ)
    (hroot : (p : ℤ) ∣ x₀ ^ k + y₀ ^ k + z₀ ^ k + c)
    (hderiv : ¬ (p : ℤ) ∣ (k : ℤ) * z₀ ^ (k - 1)) :
    ∃ coeff : (Fin E × Fin E) → ZMod (p ^ E),
      ∀ x y z : ℤ,
        (p : ℤ) ∣ x - x₀ → (p : ℤ) ∣ y - y₀ → (p : ℤ) ∣ z - z₀ →
        x ^ k + y ^ k + z ^ k + c = 0 →
        (z : ZMod (p ^ E)) =
          ∑ rs : Fin E × Fin E,
            coeff rs * ((p : ZMod (p ^ E)) ^ (rs.1.1 + rs.2.1) *
              ((((x - x₀) / p : ℤ) : ZMod (p ^ E)) ^ rs.1.1 *
               (((y - y₀) / p : ℤ) : ZMod (p ^ E)) ^ rs.2.1)) := by
  let R := ZMod (p ^ E)
  let g : Polynomial ℤ := Polynomial.X ^ k + Polynomial.C (x₀ ^ k + y₀ ^ k + c)
  have hg_root : (p : ℤ) ∣ g.eval z₀ := by
    simp only [g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    convert hroot using 1; ring
  have hg_deriv : ¬ (p : ℤ) ∣ (Polynomial.derivative g).eval z₀ := by
    simpa [g, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C]
      using hderiv
  obtain ⟨c₀, hc₀_root, hc₀_sub⟩ := exists_hensel_root_zmod_pow hp g z₀ hg_root hg_deriv E hE
  have hc₀_eq : (x₀ : R) ^ k + (y₀ : R) ^ k + c₀ ^ k + (c : R) = 0 := by
    have h1 : c₀ ^ k + (Int.castRingHom R) (x₀ ^ k + y₀ ^ k + c) = 0 := by
      dsimp [g] at hc₀_root
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        at hc₀_root
      exact hc₀_root
    simp only [map_add, map_pow, Int.coe_castRingHom] at h1
    linear_combination h1
  let gz : Polynomial R := Polynomial.X ^ k
  have hunit_base : IsUnit ((k : R) * (z₀ : R) ^ (k - 1)) := by
    apply isUnit_zmod_pow_of_not_dvd hp hE
    intro hd
    apply hderiv
    have hcast : (((k : ℤ) * z₀ ^ (k - 1) : ℤ) : R) = (k : R) * (z₀ : R) ^ (k - 1) := by
      push_cast; rfl
    rw [← hcast] at hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let m_int : ℤ := (k : ℤ) * z₀ ^ (k - 1)
    have : NeZero (p ^ E) := ⟨(pow_pos hp.pos E).ne'⟩
    have h1 : (m_int : ZMod p) =
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (m_int : R) := by simp
    change (m_int : ZMod p) = 0
    rw [h1, ← ZMod.natCast_zmod_val (m_int : R), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  have hunit_c₀ : IsUnit ((k : R) * c₀ ^ (k - 1)) := by
    apply isUnit_zmod_pow_of_sub_dvd hp hE hunit_base
    obtain ⟨r, hr⟩ := poly_eval_sub_eq_mul_deriv gz.derivative (z₀ : R) (c₀ - (z₀ : R))
    have heq : (k : R) * c₀ ^ (k - 1) = gz.derivative.eval (c₀ : R) := by
      simp [gz, Polynomial.derivative_X_pow]
    have heq0 : (k : R) * (z₀ : R) ^ (k - 1) = gz.derivative.eval (z₀ : R) := by
      simp [gz, Polynomial.derivative_X_pow]
    rw [heq, heq0, show c₀ = (z₀ : R) + (c₀ - (z₀ : R)) by ring, hr]
    have hsub : gz.derivative.eval (z₀ : R) + (c₀ - (z₀ : R)) *
        (gz.derivative.derivative.eval (z₀ : R) + (c₀ - (z₀ : R)) * r) -
        gz.derivative.eval (z₀ : R) =
        (c₀ - (z₀ : R)) * (gz.derivative.derivative.eval (z₀ : R) + (c₀ - (z₀ : R)) * r) := by ring
    rw [hsub]
    exact dvd_mul_of_dvd_left hc₀_sub _
  let uinv : R := ↑(hunit_c₀.unit⁻¹)
  have huinv : uinv * ((k : R) * c₀ ^ (k - 1)) = 1 := by
    simp [uinv]
  let evalF (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
    (MvPolynomial.C (x₀ : R) + MvPolynomial.X 0) ^ k +
    (MvPolynomial.C (y₀ : R) + MvPolynomial.X 1) ^ k +
    P ^ k + MvPolynomial.C (c : R)
  have hlift : ∀ m : ℕ, 1 ≤ m →
      ∃ P : MvPolynomial (Fin 2) R,
        P.coeff 0 = c₀ ∧
        (∀ d, d 0 + d 1 < m → (evalF P).coeff d = 0) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · refine ⟨MvPolynomial.C c₀, by simp, ?_⟩
        intro d hd
        have hd0 : d = 0 := by ext i; fin_cases i <;> simp at hd ⊢ <;> omega
        subst hd0
        rw [← MvPolynomial.constantCoeff_eq]
        have hev0 : MvPolynomial.constantCoeff (evalF (MvPolynomial.C c₀)) =
            MvPolynomial.eval 0 (evalF (MvPolynomial.C c₀)) := by
          simp
        rw [hev0]
        simp [evalF, hc₀_eq]
      · obtain ⟨P, hP0, hPv⟩ := ih hpos
        let Hm : MvPolynomial (Fin 2) R := homPart2 m (evalF P)
        let Δ : MvPolynomial (Fin 2) R := MvPolynomial.C (-uinv) * Hm
        let P' : MvPolynomial (Fin 2) R := P + Δ
        have hΔ_lt : ∀ d, d 0 + d 1 < m → Δ.coeff d = 0 := by
          intro d hd
          dsimp [Δ, Hm]; rw [MvPolynomial.coeff_C_mul, coeff_homPart2, ite_eq_right (by omega), mul_zero]
        refine ⟨P', ?_, ?_⟩
        · rw [show (P + Δ).coeff 0 = P.coeff 0 + Δ.coeff 0 from by
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]]
          rw [hP0, hΔ_lt 0 (by simp; omega), add_zero]
        · obtain ⟨rP, hrP⟩ :=
            poly_eval_add_taylor (Polynomial.X ^ k : Polynomial (MvPolynomial (Fin 2) R)) P Δ
          have heval_eq : evalF P' =
              evalF P + MvPolynomial.C (k : R) * P ^ (k - 1) * Δ + Δ ^ 2 * rP := by
            simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
              Polynomial.eval_mul, Polynomial.eval_C] at hrP
            dsimp [evalF, P']
            rw [hrP]
            have : (MvPolynomial.C (k : R) : MvPolynomial (Fin 2) R) =
                (k : MvPolynomial (Fin 2) R) := map_natCast _ k
            rw [this]; ring
          intro d hd
          simp only [heval_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hsq0 : (Δ ^ 2 * rP).coeff d = 0 := by
            rw [sq]
            exact coeff_mul_eq_zero_of_lt2 (m := 2 * m) (n := 0)
              (fun e he => coeff_mul_eq_zero_of_lt2 hΔ_lt hΔ_lt e (by omega))
              (fun _ he => by omega) d (by omega)
          rw [hsq0, add_zero]
          by_cases hdm : d 0 + d 1 < m
          · have h1 : (evalF P).coeff d = 0 := hPv d hdm
            have h2 : (MvPolynomial.C (k : R) * P ^ (k - 1) * Δ).coeff d = 0 :=
              coeff_mul_eq_zero_of_lt2 (m := 0) (fun _ h => by omega) hΔ_lt d (by omega)
            rw [h1, h2, add_zero]
          · have hdeq : d 0 + d 1 = m := by omega
            have hterm : (MvPolynomial.C (k : R) * P ^ (k - 1) * Δ).coeff d =
                ((k : R) * c₀ ^ (k - 1)) * Δ.coeff d := by
              rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, d)]
              · have h0coeff : (MvPolynomial.C (k : R) * P ^ (k - 1)).coeff 0 =
                    (k : R) * c₀ ^ (k - 1) := by
                  rw [← MvPolynomial.constantCoeff_eq]
                  simp [map_mul, map_pow, MvPolynomial.constantCoeff_eq, hP0]
                rw [h0coeff]
              · intro x hx hne
                have hxsum := Finset.mem_antidiagonal.mp hx
                have h2ne0 : x.1 ≠ 0 := by
                  intro hx1; apply hne; exact Prod.ext hx1 (by simpa [hx1] using hxsum)
                have hlt : x.2 0 + x.2 1 < m := by
                  have h0 : x.1 0 + x.2 0 = d 0 := by simpa using congr_arg (fun f => f 0) hxsum
                  have h1 : x.1 1 + x.2 1 = d 1 := by simpa using congr_arg (fun f => f 1) hxsum
                  have hpos1 : 0 < x.1 0 + x.1 1 := by
                    by_contra hc; push Not at hc
                    apply h2ne0; ext i; fin_cases i <;> simp at hc ⊢ <;> omega
                  omega
                rw [hΔ_lt x.2 hlt, mul_zero]
              · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot
            rw [hterm]
            simp only [Δ, MvPolynomial.coeff_C_mul, Hm, coeff_homPart2, hdeq, ↓reduceIte]
            calc (evalF P).coeff d + (k : R) * c₀ ^ (k - 1) * (-uinv * (evalF P).coeff d)
                = (evalF P).coeff d * (1 - uinv * ((k : R) * c₀ ^ (k - 1))) := by ring
              _ = (evalF P).coeff d * (1 - 1) := by rw [huinv]
              _ = 0 := by ring
  obtain ⟨P, hP0, hPv⟩ := hlift E hE
  let toExp (rs : Fin E × Fin E) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 rs.1.1 + Finsupp.single 1 rs.2.1
  let coeff : (Fin E × Fin E) → R := fun rs =>
    if rs.1.1 + rs.2.1 < E then P.coeff (toExp rs) else 0
  refine ⟨coeff, fun x y z hpx hpy hpz hxyz => ?_⟩
  let u : ℤ := (x - x₀) / p
  let v : ℤ := (y - y₀) / p
  have hx_eq : x - x₀ = p * u := (Int.mul_ediv_cancel' hpx).symm
  have hy_eq : y - y₀ = p * v := (Int.mul_ediv_cancel' hpy).symm
  let s : R := (x - x₀ : ℤ)
  let t : R := (y - y₀ : ℤ)
  have hs_eq : s = (p : R) * (u : R) := by dsimp [s]; rw [hx_eq]; push_cast; rfl
  have ht_eq : t = (p : R) * (v : R) := by dsimp [t]; rw [hy_eq]; push_cast; rfl
  have hpE : (p : R) ^ E = 0 := by
    have h : ((p ^ E : ℕ) : R) = 0 := ZMod.natCast_self (p ^ E)
    rw [Nat.cast_pow] at h; exact h
  have hst_zero : ∀ d : Fin 2 →₀ ℕ, E ≤ d 0 + d 1 → s ^ d 0 * t ^ d 1 = 0 := by
    intro d hd
    rw [hs_eq, ht_eq, mul_pow, mul_pow]
    have hfactor : (p : R) ^ d 0 * (u : R) ^ d 0 * ((p : R) ^ d 1 * (v : R) ^ d 1) =
        (p : R) ^ (d 0 + d 1) * ((u : R) ^ d 0 * (v : R) ^ d 1) := by rw [pow_add]; ring
    rw [hfactor, pow_eq_zero_of_le hd hpE, zero_mul]
  let pt : R := MvPolynomial.eval (Fin.cases s (fun _ => t)) P
  have hconv : ∀ d : Fin 2 →₀ ℕ,
      ∏ i ∈ d.support, (Fin.cases s (fun _ => t) i : R) ^ d i = s ^ d 0 * t ^ d 1 := fun d => by
    calc ∏ i ∈ d.support, (Fin.cases s (fun _ => t) i : R) ^ d i
        = ∏ i : Fin 2, (Fin.cases s (fun _ => t) i : R) ^ d i :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
            have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
            rw [h0, pow_zero]
      _ = s ^ d 0 * t ^ d 1 := by rw [Fin.prod_univ_two, Fin.cases_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
  have hF_zero : (x : R) ^ k + (y : R) ^ k + pt ^ k + (c : R) = 0 := by
    have hx_add : (x₀ : R) + s = (x : R) := by dsimp [s]; push_cast; ring
    have hy_add : (y₀ : R) + t = (y : R) := by dsimp [t]; push_cast; ring
    have hev : MvPolynomial.eval (Fin.cases s (fun _ => t)) (evalF P) =
        (x : R) ^ k + (y : R) ^ k + pt ^ k + (c : R) := by
      dsimp [evalF]
      simp only [map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fin.cases_zero, hx_add]
      have h1 : Fin.cases s (fun _ => t) (1 : Fin 2) = t := by
        change Fin.cases s (fun _ => t) (Fin.succ 0) = t; exact Fin.cases_succ 0
      rw [h1, hy_add]
    rw [← hev, MvPolynomial.eval_eq]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d 0 + d 1 < E
    · rw [hPv d hd, zero_mul]
    · rw [hconv d, hst_zero d (by omega), mul_zero]
  have hp_s : (p : R) ∣ s := ⟨(u : R), hs_eq⟩
  have hp_t : (p : R) ∣ t := ⟨(v : R), ht_eq⟩
  have hp_pt : (p : R) ∣ pt - c₀ := by
    have hsum : pt - c₀ = ∑ d ∈ P.support.erase 0, P.coeff d * (s ^ d 0 * t ^ d 1) := by
      have hval : pt = ∑ d ∈ P.support, P.coeff d * (s ^ d 0 * t ^ d 1) := by
        rw [show pt = _ from MvPolynomial.eval_eq _ _]
        simp_rw [hconv]
      rw [hval]
      by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ P.support
      · rw [← Finset.add_sum_erase _ _ h0]; simp [hP0]
      · rw [Finset.erase_eq_of_notMem h0]
        have h0c : P.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
        rw [← hP0, h0c, sub_zero]
    rw [hsum]
    refine Finset.dvd_sum fun d hd => ?_
    have hne : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hd_dvd : (p : R) ∣ s ^ d 0 * t ^ d 1 := by
      by_cases h0 : d 0 ≠ 0
      · exact dvd_mul_of_dvd_left (dvd_trans hp_s (dvd_pow_self s h0)) _
      · have h1 : d 1 ≠ 0 := by intro h1; apply hne; ext i; fin_cases i <;> simp_all
        exact dvd_mul_of_dvd_right (dvd_trans hp_t (dvd_pow_self t h1)) _
    exact dvd_mul_of_dvd_right hd_dvd _
  let δ : R := (z : R) - pt
  have hp_δ : (p : R) ∣ δ := by
    have hpzR : (p : R) ∣ (z : R) - (z₀ : R) := by
      obtain ⟨m, hm⟩ := hpz
      exact ⟨(m : R), by have := congr_arg (Int.cast (R := R)) hm; simpa using this⟩
    have : δ = ((z : R) - (z₀ : R)) - (c₀ - (z₀ : R)) - (pt - c₀) := by dsimp [δ]; ring
    rw [this]
    exact dvd_sub (dvd_sub hpzR hc₀_sub) hp_pt
  have hz_k : (z : R) ^ k = pt ^ k := by
    have h1 : (x : R) ^ k + (y : R) ^ k + (z : R) ^ k + (c : R) = 0 := by
      have := congr_arg (Int.cast (R := R)) hxyz; simpa using this
    linear_combination h1 - hF_zero
  obtain ⟨rδ, hrδ⟩ := poly_eval_sub_eq_mul_deriv gz pt δ
  have hmul0 : (gz.derivative.eval pt + δ * rδ) * δ = 0 := by
    simp only [gz, Polynomial.eval_pow, Polynomial.eval_X, show pt + δ = (z : R) by dsimp [δ]; ring]
      at hrδ
    rw [hz_k] at hrδ
    linear_combination -hrδ
  have hU_unit : IsUnit (gz.derivative.eval pt + δ * rδ) := by
    apply isUnit_zmod_pow_of_sub_dvd hp hE hunit_c₀
    have h1 : (p : R) ∣ (gz.derivative.eval pt + δ * rδ) - gz.derivative.eval pt := by
      ring_nf; exact dvd_mul_of_dvd_left hp_δ _
    have h2 : (p : R) ∣ gz.derivative.eval pt - (k : R) * c₀ ^ (k - 1) := by
      rw [show (k : R) * c₀ ^ (k - 1) = gz.derivative.eval c₀ by
        simp [gz, Polynomial.derivative_X_pow]]
      obtain ⟨r2, hr2⟩ := poly_eval_sub_eq_mul_deriv gz.derivative c₀ (pt - c₀)
      rw [show pt = c₀ + (pt - c₀) by ring, hr2]
      have he : gz.derivative.eval c₀ + (pt - c₀) *
          (gz.derivative.derivative.eval c₀ + (pt - c₀) * r2) -
          gz.derivative.eval c₀ = (pt - c₀) *
          (gz.derivative.derivative.eval c₀ + (pt - c₀) * r2) := by ring
      rw [he]
      exact dvd_mul_of_dvd_left hp_pt _
    have := dvd_add h1 h2
    ring_nf at this ⊢
    exact this
  have hz_eq_pt : (z : R) = pt := sub_eq_zero.mp (hU_unit.mul_right_eq_zero.mp hmul0)
  rw [hz_eq_pt]
  have hpt_eq : pt = ∑ d ∈ P.support.filter (fun d => d 0 + d 1 < E),
      P.coeff d * (s ^ d 0 * t ^ d 1) := by
    rw [show pt = _ from MvPolynomial.eval_eq _ _]
    simp_rw [hconv]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => by
      simp only [Finset.mem_filter, not_and, not_lt] at hnot
      rw [hst_zero d (hnot hd), mul_zero]).symm
  rw [hpt_eq]
  have hinj_toExp : Function.Injective toExp := fun a b hab => by
    have h0 := congr_arg (fun f => f 0) hab
    have h1 := congr_arg (fun f => f 1) hab
    simp [toExp] at h0 h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hsum_eq : ∑ d ∈ P.support.filter (fun d => d 0 + d 1 < E),
      P.coeff d * (s ^ d 0 * t ^ d 1) =
      ∑ rs : Fin E × Fin E, coeff rs * (s ^ rs.1.1 * t ^ rs.2.1) := by
    calc ∑ d ∈ P.support.filter (fun d => d 0 + d 1 < E), P.coeff d * (s ^ d 0 * t ^ d 1)
        = ∑ d ∈ Finset.univ.image toExp,
            (if d 0 + d 1 < E then P.coeff d else 0) * (s ^ d 0 * t ^ d 1) := by
          have hsub : P.support.filter (fun d => d 0 + d 1 < E) ⊆ Finset.univ.image toExp := by
            intro d hd
            have hlt := (Finset.mem_filter.mp hd).2
            refine Finset.mem_image.mpr ⟨(⟨d 0, by omega⟩, ⟨d 1, by omega⟩), Finset.mem_univ _, ?_⟩
            ext i; fin_cases i <;> simp [toExp]
          calc ∑ d ∈ P.support.filter (fun d => d 0 + d 1 < E), P.coeff d * (s ^ d 0 * t ^ d 1)
              = ∑ d ∈ P.support.filter (fun d => d 0 + d 1 < E),
                  (if d 0 + d 1 < E then P.coeff d else 0) * (s ^ d 0 * t ^ d 1) :=
                Finset.sum_congr rfl fun d hd => by simp [(Finset.mem_filter.mp hd).2]
            _ = ∑ d ∈ Finset.univ.image toExp,
                  (if d 0 + d 1 < E then P.coeff d else 0) * (s ^ d 0 * t ^ d 1) :=
                Finset.sum_subset hsub fun d _ hnot => by
                  by_cases hlt : d 0 + d 1 < E
                  · have hns : d ∉ P.support := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hlt⟩)
                    simp [hlt, MvPolynomial.notMem_support_iff.mp hns]
                  · simp [hlt]
      _ = ∑ rs : Fin E × Fin E, coeff rs * (s ^ rs.1.1 * t ^ rs.2.1) := by
          rw [Finset.sum_image (fun a _ b _ hab => hinj_toExp hab)]
          refine Finset.sum_congr rfl fun rs _ => ?_
          simp [coeff, toExp]
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun rs _ => ?_
  rw [hs_eq, ht_eq, mul_pow, mul_pow, pow_add]
  ring

end JSP000388
