module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import JSP000388.DetMethod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FLT.MasonStothers
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Uniform 1D Plane Curve Point-Count Bound (`O_d(X ^ (51/100))`)

Proves:
1. `exists_primes_in_range`: `S` distinct primes in `(Q, 2 ^ S * Q]`.
2. `card_divisors_le_rpow`: elementary bound `τ(n) ≤ C * n ^ (1/40)` for all `n ≥ 1`.
3. `totalDeg`, `bivToQ`, `swapBiv`, and `resultant_ne_zero_of_irred_lt`.
4. `card_int_points_res_ne_zero`: Bézout intersection bound via `Polynomial.resultant`.
5. `card_int_points_hyperbola_le`: `O(X ^ (51/100))` bound for irreducible `a xy + bx + cy + e = 0`.
6. `card_int_points_irred_curve_le`: `O_d(X ^ (51/100))` bound for primitive `f ∈ ℤ[x][y]`
   irreducible in `ℚ[x][y]` with `totalDeg f ≤ d` and `2 ≤ f.natDegree` (uniform in `f`!).
7. `card_int_points_line_fermat_le`: `O(X ^ (51/100))` bound for points on
   `x ^ 101 + y ^ 101 + z ^ 101 + c = 0` (`c ∉ ℤ^101`) intersected with any line `a x + b y + e = 0`,
   via `Polynomial.abc` (Mason–Stothers).
-/

@[expose] public section

namespace JSP000388

open scoped BigOperators
open Polynomial Matrix

/-! ### 1. Prime family and elementary divisor bound -/

/-- By iterating Bertrand's postulate, for any `Q ≥ 1` and `S : ℕ` there exist `S` strictly
increasing primes in `(Q, 2 ^ S * Q]`. -/
theorem exists_primes_in_range (Q S : ℕ) (hQ : 1 ≤ Q) :
    ∃ q : Fin S → ℕ,
      (∀ i, (q i).Prime) ∧
      StrictMono q ∧
      (∀ i, Q < q i ∧ q i ≤ 2 ^ S * Q) := by
  induction S with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ S ih =>
    obtain ⟨q, hqp, hqmono, hqbd⟩ := ih
    let prev : ℕ := if h : 0 < S then q ⟨S - 1, by omega⟩ else Q
    have hprev_pos : prev ≠ 0 := by
      dsimp [prev]; split_ifs with h
      · exact (hqp _).ne_zero
      · omega
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul prev hprev_pos
    have hprev_le : prev ≤ 2 ^ S * Q := by
      dsimp [prev]; split_ifs with h
      · exact (hqbd _).2
      · exact Nat.le_mul_of_pos_left Q (by positivity)
    let q' : Fin (S + 1) → ℕ := fun i =>
      if hi : i.1 < S then q ⟨i.1, hi⟩ else p
    refine ⟨q', ?_, ?_, ?_⟩
    · intro i; dsimp [q']; split_ifs with hi
      · exact hqp _
      · exact hp
    · intro i j hij
      dsimp [q']
      by_cases hj : j.1 < S
      · have hi : i.1 < S := by omega
        simp only [hi, hj, ↓reduceDIte]
        exact hqmono (Fin.mk_lt_mk.mpr hij)
      · have hj_eq : j.1 = S := by omega
        have hi : i.1 < S := by omega
        simp only [hi, hj, ↓reduceDIte]
        have hSpos : 0 < S := by omega
        have hle_last : q ⟨i.1, hi⟩ ≤ prev := by
          dsimp [prev]; rw [dite_eq_left hSpos]
          exact hqmono.monotone (by simp [Fin.le_def]; omega)
        exact lt_of_le_of_lt hle_last hlt
    · intro i; dsimp [q']; split_ifs with hi
      · obtain ⟨h1, h2⟩ := hqbd ⟨i.1, hi⟩
        refine ⟨h1, h2.trans ?_⟩
        rw [pow_succ]
        have : 2 ^ S ≤ 2 ^ S * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
        exact Nat.mul_le_mul_right Q this
      · have hprev_ge : Q ≤ prev := by
          dsimp [prev]; split_ifs with h
          · exact (hqbd _).1.le
          · exact le_rfl
        have h1 : Q < p := lt_of_le_of_lt hprev_ge hlt
        have h2 : p ≤ 2 ^ (S + 1) * Q :=
          hle.trans (by rw [pow_succ]; calc 2 * prev ≤ 2 * (2 ^ S * Q) := Nat.mul_le_mul_left 2 hprev_le
            _ = 2 ^ S * 2 * Q := by ring)
        exact ⟨h1, h2⟩

/-- If `0 < |N| < Q ^ S` and `q : Fin S → ℕ` are distinct primes `> Q`, then some `q i ∤ N`. -/
theorem exists_prime_not_dvd {S Q : ℕ} {q : Fin S → ℕ}
    (hqp : ∀ i, (q i).Prime) (hqmono : StrictMono q) (hgt : ∀ i, Q < q i)
    {N : ℤ} (hN_ne : N ≠ 0) (hN_lt : |N| < (Q : ℤ) ^ S) :
    ∃ i : Fin S, ¬ (q i : ℤ) ∣ N := by
  by_contra hall
  push Not at hall
  have hdvd_nat : ∀ i : Fin S, q i ∣ N.natAbs := fun i =>
    Int.natCast_dvd.mp (by simpa [Int.dvd_natAbs] using hall i)
  have hprod_dvd : (∏ i : Fin S, q i) ∣ N.natAbs := by
    have haux : ∀ s : Finset (Fin S), (∏ i ∈ s, q i) ∣ N.natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has]
        have hcop : Nat.Coprime (q a) (∏ i ∈ s, q i) :=
          Nat.Coprime.prod_right fun j hj =>
            (Nat.coprime_primes (hqp a) (hqp j)).mpr fun he =>
              has (hqmono.injective he ▸ hj)
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_nat a) ih
    exact haux Finset.univ
  have hle : ∏ i : Fin S, q i ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN_ne) hprod_dvd
  have hgt_prod : Q ^ S ≤ ∏ i : Fin S, q i := by
    calc Q ^ S = ∏ _i : Fin S, Q := by simp
      _ ≤ ∏ i : Fin S, q i := Finset.prod_le_prod fun i _ => (hgt i).le
  have hnat_lt : N.natAbs < Q ^ S := by
    have : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
    exact_mod_cast (this.symm ▸ hN_lt)
  omega

/-- Elementary divisor bound: `∃ C ≥ 1, ∀ n ≥ 1, τ(n) ≤ C * n ^ (1 / 40 : ℝ)`. -/
theorem card_divisors_le_rpow :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 40 : ℝ) := by
  -- For `e : ℕ`, `e + 1 ≤ 400 * 2 ^ (e / 40)`.
  have hexp_nat : ∀ m : ℕ, 10 ≤ m → 80 * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hlocal : ∀ (p e : ℕ), p.Prime →
      ((e + 1 : ℕ) : ℝ) ≤ (if p < 2 ^ 40 then (400 : ℝ) else 1) * (p : ℝ) ^ ((e : ℝ) / 40) := by
    intro p e hp
    by_cases hsmall : p < 2 ^ 40
    · simp only [hsmall, ↓reduceIte]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have h2_le : (2 : ℝ) ^ ((e : ℝ) / 40) ≤ (p : ℝ) ^ ((e : ℝ) / 40) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      by_cases he : e < 400
      · have h1 : ((e + 1 : ℕ) : ℝ) ≤ 400 := by exact_mod_cast (show e + 1 ≤ 400 by omega)
        have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((e : ℝ) / 40) :=
          Real.one_le_rpow (by linarith) (by positivity)
        nlinarith
      · let m : ℕ := e / 40
        have hm10 : 10 ≤ m := by omega
        have he_le : e + 1 ≤ 80 * m := by omega
        have hm_pow : 80 * m ≤ 2 ^ m := hexp_nat m hm10
        have hcast : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast he_le.trans hm_pow
        have hm_le : (m : ℝ) ≤ (e : ℝ) / 40 := by
          have : m * 40 ≤ e := Nat.div_mul_le_self e 40
          have : (m : ℝ) * 40 ≤ (e : ℝ) := by exact_mod_cast this
          linarith
        have h3 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ((e : ℝ) / 40) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
        have h4 : (2 : ℝ) ^ ((e : ℝ) / 40) ≤ 400 * (p : ℝ) ^ ((e : ℝ) / 40) := by
          have : (0 : ℝ) ≤ (p : ℝ) ^ ((e : ℝ) / 40) := by positivity
          linarith
        linarith
    · simp only [hsmall, ↓reduceIte, one_mul]
      have hge : (2 : ℝ) ^ (40 : ℝ) ≤ (p : ℝ) := by
        rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast (show 2 ^ 40 ≤ p by omega)
      have h2e : (2 : ℝ) ^ e ≤ (p : ℝ) ^ ((e : ℝ) / 40) := by
        calc (2 : ℝ) ^ e = (2 : ℝ) ^ (e : ℝ) := (Real.rpow_natCast 2 e).symm
          _ = ((2 : ℝ) ^ (40 : ℝ)) ^ ((e : ℝ) / 40) := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (p : ℝ) ^ ((e : ℝ) / 40) :=
              Real.rpow_le_rpow (by positivity) hge (by positivity)
      have he1_nat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
        intro k; induction k with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := k); linarith
      have he1 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he1_nat e
      exact he1.trans h2e
  let C : ℝ := (400 : ℝ) ^ (2 ^ 40)
  have hC1 : 1 ≤ C := one_le_pow₀ (by norm_num)
  refine ⟨C, hC1, fun n hn => ?_⟩
  have hfac : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    simpa [Nat.factorization_def] using Nat.card_divisors (by omega : n ≠ 0)
  rw [hfac, Nat.cast_prod]
  have hprod_le : (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      (∏ p ∈ n.primeFactors, (if p < 2 ^ 40 then (400 : ℝ) else 1)) *
      (∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) / 40)) := by
    rw [← Finset.prod_mul_distrib]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ∏ p ∈ s, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ s, ((if p < 2 ^ 40 then (400 : ℝ) else 1) * (p : ℝ) ^ ((n.factorization p : ℝ) / 40)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        exact mul_le_mul (hlocal a (n.factorization a) (hs a (Finset.mem_insert_self a s)))
          (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun _ _ => by positivity)
          (by split_ifs <;> positivity)
    exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hconst_le : (∏ p ∈ n.primeFactors, (if p < 2 ^ 40 then (400 : ℝ) else 1)) ≤ C := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by simp))
  have hpow_eq : (∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) / 40)) =
      (n : ℝ) ^ (1 / 40 : ℝ) := by
    have hneq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      have := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using this.symm
    have hreal : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [hneq]
      push_cast; rfl
    have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
        (∏ p ∈ s, f p) ^ (1 / 40 : ℝ) = ∏ p ∈ s, (f p) ^ (1 / 40 : ℝ) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has,
          Real.mul_rpow (hf a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp)),
          ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
    rw [hreal, hprod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hpow_eq] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))

/-! ### 2. Bivariate polynomial helpers: `totalDeg`, `bivToQ`, `swapBiv`, `resultant` -/

/-- Total degree of `f : Polynomial (Polynomial ℤ)` (outer var `y`, inner var `x`). -/
noncomputable def totalDeg (f : Polynomial (Polynomial ℤ)) : ℕ :=
  f.support.sup fun b => (f.coeff b).natDegree + b

theorem natDegree_le_totalDeg (f : Polynomial (Polynomial ℤ)) : f.natDegree ≤ totalDeg f := by
  by_cases hf : f = 0
  · simp [hf, totalDeg]
  · exact le_trans (le_add_self) (Finset.le_sup (f := fun b => (f.coeff b).natDegree + b)
      (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)))

theorem coeff_natDegree_add_le_totalDeg (f : Polynomial (Polynomial ℤ)) (b : ℕ) :
    (f.coeff b).natDegree + b ≤ totalDeg f ∨ f.coeff b = 0 := by
  by_cases hb : b ∈ f.support
  · left; exact Finset.le_sup (f := fun b => (f.coeff b).natDegree + b) hb
  · right; exact Polynomial.notMem_support_iff.mp hb

theorem coeff_natDegree_le_totalDeg (f : Polynomial (Polynomial ℤ)) (b : ℕ) :
    (f.coeff b).natDegree ≤ totalDeg f := by
  rcases coeff_natDegree_add_le_totalDeg f b with h | h
  · omega
  · simp [h]

/-- Map `ℤ[x][y]` to `ℚ[x][y]`. -/
noncomputable def bivToQ : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem bivToQ_injective : Function.Injective bivToQ := by
  refine Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)

theorem evalBiv_eq_zero_iff_bivToQ (f : Polynomial (Polynomial ℤ)) (x y : ℤ) :
    evalBiv f x y = 0 ↔
      (bivToQ f).eval₂ (Polynomial.eval₂RingHom (RingHom.id ℚ) (x : ℚ)) (y : ℚ) = 0 := by
  have hcast : ((evalBiv f x y : ℤ) : ℚ) =
      (bivToQ f).eval₂ (Polynomial.eval₂RingHom (RingHom.id ℚ) (x : ℚ)) (y : ℚ) := by
    unfold evalBiv bivToQ
    change Int.castRingHom ℚ (f.eval₂ _ y) = _
    rw [Polynomial.hom_eval₂, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
    congr 1; apply Polynomial.ringHom_ext <;> simp
  rw [← Int.cast_eq_zero (α := ℚ), hcast]

/-- Swap `x` and `y` in `ℤ[x][y]`. -/
noncomputable def swapBiv : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℤ) :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

theorem evalBiv_swapBiv {R : Type*} [CommRing R] (f : Polynomial (Polynomial ℤ)) (x y : R) :
    evalBiv (swapBiv f) y x = evalBiv f x y := by
  unfold evalBiv swapBiv
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) y) x)
    (f.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · apply Polynomial.ringHom_ext <;> simp
  · simp

theorem swapBiv_swapBiv (f : Polynomial (Polynomial ℤ)) : swapBiv (swapBiv f) = f := by
  have heq : swapBiv.comp swapBiv = RingHom.id (Polynomial (Polynomial ℤ)) := by
    refine Polynomial.ringHom_ext' ?_ (by simp [swapBiv])
    refine Polynomial.ringHom_ext' ?_ (by simp [swapBiv])
    ext a; simp [swapBiv]
  exact congr_arg (fun φ : _ →+* _ => φ f) heq

theorem swapBiv_monomial (a b : ℕ) (c : ℤ) :
    swapBiv (Polynomial.C (Polynomial.C c * Polynomial.X ^ a) * Polynomial.X ^ b) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ b) * Polynomial.X ^ a := by
  simp only [swapBiv, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  change Polynomial.C (Polynomial.C c) * Polynomial.X ^ a * Polynomial.C Polynomial.X ^ b =
    Polynomial.C (Polynomial.C c) * Polynomial.C Polynomial.X ^ b * Polynomial.X ^ a
  rw [mul_assoc, mul_assoc,
    mul_comm ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ a) (Polynomial.C Polynomial.X ^ b)]

theorem swapBiv_coeff_coeff (f : Polynomial (Polynomial ℤ)) (a b : ℕ) :
    ((swapBiv f).coeff a).coeff b = (f.coeff b).coeff a := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, Polynomial.coeff_add, ih₁, ih₂]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, swapBiv_monomial,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
      have h1 : ∀ (x y r s : ℕ),
          ((Polynomial.C (Polynomial.C c * Polynomial.X ^ r) * Polynomial.X ^ s).coeff x).coeff y =
            if s = x ∧ r = y then c else 0 := by
        intro x y r s
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hs : s = x
        · rw [ite_eq_left hs.symm, Polynomial.coeff_C_mul_X_pow]
          by_cases hr : r = y
          · rw [ite_eq_left hr.symm, ite_eq_left ⟨hs, hr⟩]
          · rw [ite_eq_right (Ne.symm hr), ite_eq_right (fun h => hr h.2)]
        · rw [ite_eq_right (Ne.symm hs), Polynomial.coeff_zero, ite_eq_right (fun h => hs h.1)]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        h1 a b n m, h1 b a m n]
      simp [and_comm]

theorem totalDeg_swapBiv_le (f : Polynomial (Polynomial ℤ)) :
    totalDeg (swapBiv f) ≤ totalDeg f := by
  unfold totalDeg
  refine Finset.sup_le fun a ha => ?_
  have hca_ne : (swapBiv f).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
  have hdeg_mem : ((swapBiv f).coeff a).natDegree ∈ ((swapBiv f).coeff a).support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hca_ne)
  set b := ((swapBiv f).coeff a).natDegree
  have hne : (f.coeff b).coeff a ≠ 0 := by
    rw [← swapBiv_coeff_coeff]; exact Polynomial.mem_support_iff.mp hdeg_mem
  have hfb_mem : b ∈ f.support :=
    Polynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0])
  have ha_le : a ≤ (f.coeff b).natDegree :=
    Polynomial.le_natDegree_of_mem_supp a (Polynomial.mem_support_iff.mpr hne)
  have hsup := Finset.le_sup (f := fun j => (f.coeff j).natDegree + j) hfb_mem
  omega

theorem totalDeg_swapBiv (f : Polynomial (Polynomial ℤ)) : totalDeg (swapBiv f) = totalDeg f :=
  le_antisymm (totalDeg_swapBiv_le f) (by
    simpa [swapBiv_swapBiv] using totalDeg_swapBiv_le (swapBiv f))

/-- Swapping `x` and `y` in `ℚ[x][y]`. -/
noncomputable def swapBivQ : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

theorem swapBivQ_swapBivQ (f : Polynomial (Polynomial ℚ)) : swapBivQ (swapBivQ f) = f := by
  have heq : swapBivQ.comp swapBivQ = RingHom.id (Polynomial (Polynomial ℚ)) := by
    refine Polynomial.ringHom_ext' ?_ (by simp [swapBivQ])
    refine Polynomial.ringHom_ext' ?_ (by simp [swapBivQ])
    exact RingHom.ext fun a => by simp [swapBivQ]
  exact congr_arg (fun φ : _ →+* _ => φ f) heq

theorem bivToQ_swapBiv (f : Polynomial (Polynomial ℤ)) : bivToQ (swapBiv f) = swapBivQ (bivToQ f) := by
  have heq : bivToQ.comp swapBiv = swapBivQ.comp bivToQ := by
    refine Polynomial.ringHom_ext' ?_ (by simp [bivToQ, swapBiv, swapBivQ])
    refine Polynomial.ringHom_ext' ?_ (by simp [bivToQ, swapBiv, swapBivQ])
    exact RingHom.ext fun a => by simp [bivToQ, swapBiv, swapBivQ]
  exact congr_arg (fun φ : _ →+* _ => φ f) heq

theorem irreducible_bivToQ_swapBiv (f : Polynomial (Polynomial ℤ)) :
    Irreducible (bivToQ (swapBiv f)) ↔ Irreducible (bivToQ f) := by
  rw [bivToQ_swapBiv]
  let e : Polynomial (Polynomial ℚ) ≃+* Polynomial (Polynomial ℚ) :=
    { toFun := swapBivQ, invFun := swapBivQ,
      left_inv := swapBivQ_swapBivQ, right_inv := swapBivQ_swapBivQ,
      map_mul' := swapBivQ.map_mul, map_add' := swapBivQ.map_add }
  exact ⟨fun h => by simpa [e, swapBivQ_swapBivQ] using (MulEquiv.irreducible_iff e.toMulEquiv).mpr h,
    fun h => (MulEquiv.irreducible_iff e.toMulEquiv).mpr h⟩

/-- If `f : ℤ[x][y]` has `bivToQ f` irreducible in `ℚ[x][y]` with `1 ≤ f.natDegree`, and
`g : ℤ[x][y]` is nonzero with `g.natDegree < f.natDegree`, then `Polynomial.resultant f g ≠ 0`. -/
theorem resultant_ne_zero_of_irred_lt {f g : Polynomial (Polynomial ℤ)}
    (hf_irr : Irreducible (bivToQ f)) (hf_deg : 1 ≤ f.natDegree)
    (hg_ne : g ≠ 0) (hg_lt : g.natDegree < f.natDegree) :
    Polynomial.resultant f g ≠ 0 := by
  let fQ := bivToQ f
  let gQ := bivToQ g
  have hfQ_deg : fQ.natDegree = f.natDegree := by
    apply Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective)
  have hgQ_deg : gQ.natDegree = g.natDegree := by
    apply Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective)
  have hfQ_prim : fQ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hf_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hd0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfd : fQ.natDegree = 0 := by
        rw [hq, Polynomial.natDegree_C_mul]
        · exact hd0
        · intro hr0; rw [hr0, map_zero, zero_mul] at hq; exact hf_irr.ne_zero hq
      omega
  let K := FractionRing (Polynomial ℚ)
  let φ : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℚ) K
  have hfK_irr : Irreducible (fQ.map φ) :=
    hfQ_prim.irreducible_iff_irreducible_map_fraction_map.mp hf_irr
  have hgK_ne : gQ.map φ ≠ 0 := by
    intro h0; exact hg_ne (bivToQ_injective (Polynomial.map_injective φ hφ_inj (by simpa using h0)))
  have hgK_lt : (gQ.map φ).natDegree < (fQ.map φ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj,
      Polynomial.natDegree_map_eq_of_injective hφ_inj, hgQ_deg, hfQ_deg]
    exact hg_lt
  have hcop : IsCoprime (fQ.map φ) (gQ.map φ) := by
    refine hfK_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have := Polynomial.natDegree_le_of_dvd hdvd hgK_ne
    omega
  have hresK_ne : Polynomial.resultant (fQ.map φ) (gQ.map φ) ≠ 0 :=
    Polynomial.resultant_ne_zero (fQ.map φ) (gQ.map φ) hcop
  intro hres0
  apply hresK_ne
  have hfQ_d : (fQ.map φ).natDegree = fQ.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hgQ_d : (gQ.map φ).natDegree = gQ.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj _
  have hmapZ : (Polynomial.resultant f g f.natDegree g.natDegree).map (Int.castRingHom ℚ) =
      Polynomial.resultant fQ gQ fQ.natDegree gQ.natDegree := by
    have h := Polynomial.resultant_map_map f g f.natDegree g.natDegree
      (Polynomial.mapRingHom (Int.castRingHom ℚ))
    rw [hfQ_deg, hgQ_deg]
    exact h.symm
  have hzeroQ : Polynomial.resultant fQ gQ fQ.natDegree gQ.natDegree = 0 := by
    rw [← hmapZ, hres0, Polynomial.map_zero]
  change Polynomial.resultant (fQ.map φ) (gQ.map φ) (fQ.map φ).natDegree (gQ.map φ).natDegree = 0
  have h2 := Polynomial.resultant_map_map fQ gQ fQ.natDegree gQ.natDegree φ
  rw [hfQ_d, hgQ_d, h2, hzeroQ, map_zero]

/-- If `f : ℤ[x][y]` has `bivToQ f` irreducible in `ℚ[x][y]` with `1 ≤ f.natDegree`, then
`Polynomial.resultant f (derivY f) ≠ 0`. -/
theorem resultant_deriv_ne_zero_of_irred {f : Polynomial (Polynomial ℤ)}
    (hf_irr : Irreducible (bivToQ f)) (hf_deg : 1 ≤ f.natDegree) :
    Polynomial.resultant f (derivY f) ≠ 0 := by
  have hdy_ne : derivY f ≠ 0 := by
    intro h0
    have := (Polynomial.derivative_eq_zero).mp h0
    omega
  have hdy_lt : (derivY f).natDegree < f.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  exact resultant_ne_zero_of_irred_lt hf_irr hf_deg hdy_ne hdy_lt

/-- Degree bound for `Polynomial.resultant f g` over `ℤ[x]`. -/
theorem natDegree_resultant_le (f g : Polynomial (Polynomial ℤ)) (m n : ℕ) :
    (Polynomial.resultant f g m n).natDegree ≤ m * totalDeg g + n * totalDeg f := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin (m + n), Polynomial.sylvester f g m n (σ i) i).natDegree ≤
      (∏ i : Fin (m + n), Polynomial.sylvester f g m n (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsign.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ j : Fin (m + n), (Polynomial.sylvester f g m n (σ j) j).natDegree
      ≤ ∑ j : Fin (m + n), j.addCases (motive := fun _ => ℕ) (fun _ => totalDeg g) (fun _ => totalDeg f) := by
        refine Finset.sum_le_sum fun j _ => ?_
        induction j using Fin.addCases with
        | left j₁ =>
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact coeff_natDegree_le_totalDeg g _
          · simp
        | right j₁ =>
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact coeff_natDegree_le_totalDeg f _
          · simp
    _ = m * totalDeg g + n * totalDeg f := by
        rw [Fin.sum_univ_add]; simp

/-- Pointwise evaluation bound for `|(Polynomial.resultant f g).eval x|` when `|x| ≤ X` (`1 ≤ X`). -/
theorem abs_eval_resultant_le (f g : Polynomial (Polynomial ℤ)) (m n H_f H_g X : ℕ)
    (hX : 1 ≤ X)
    (hfH : ∀ b a, |(f.coeff b).coeff a| ≤ H_f)
    (hgH : ∀ b a, |(g.coeff b).coeff a| ≤ H_g)
    {x : ℤ} (hx : |x| ≤ X) :
    |(Polynomial.resultant f g m n).eval x| ≤
      ((m + n).factorial : ℤ) *
        ((((totalDeg g + 1) * H_g : ℕ) : ℤ) * (X : ℤ) ^ totalDeg g) ^ m *
        ((((totalDeg f + 1) * H_f : ℕ) : ℤ) * (X : ℤ) ^ totalDeg f) ^ n := by
  have heval_poly : ∀ (p : Polynomial (Polynomial ℤ)) (b H_p : ℕ),
      (∀ a, |(p.coeff b).coeff a| ≤ H_p) →
      |(p.coeff b).eval x| ≤ ((totalDeg p + 1) * H_p : ℕ) * (X : ℤ) ^ totalDeg p := by
    intro p b H_p hHp
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ a ∈ Finset.range ((p.coeff b).natDegree + 1), (p.coeff b).coeff a * x ^ a|
        ≤ ∑ a ∈ Finset.range ((p.coeff b).natDegree + 1), |(p.coeff b).coeff a * x ^ a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.range ((p.coeff b).natDegree + 1), (H_p : ℤ) * (X : ℤ) ^ totalDeg p := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [abs_mul, abs_pow]
          have hdeg : a ≤ totalDeg p := by
            have := Finset.mem_range.mp ha
            have := coeff_natDegree_le_totalDeg p b
            omega
          have hpow : |x| ^ a ≤ (X : ℤ) ^ totalDeg p :=
            (pow_le_pow_left₀ (abs_nonneg x) hx a).trans
              (pow_le_pow_right₀ (by exact_mod_cast hX) hdeg)
          exact mul_le_mul (hHp a) hpow (by positivity) (by positivity)
      _ = (((p.coeff b).natDegree + 1 : ℕ) : ℤ) * ((H_p : ℤ) * (X : ℤ) ^ totalDeg p) := by simp
      _ ≤ (((totalDeg p + 1) * H_p : ℕ) : ℤ) * (X : ℤ) ^ totalDeg p := by
          have hd : (p.coeff b).natDegree ≤ totalDeg p := coeff_natDegree_le_totalDeg p b
          push_cast
          have : (0 : ℤ) ≤ (H_p : ℤ) * (X : ℤ) ^ totalDeg p := by positivity
          nlinarith
  have hmap : (Polynomial.resultant f g m n).eval x =
      (Polynomial.sylvester f g m n |>.map (Polynomial.evalRingHom x)).det := by
    rw [Polynomial.resultant, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  rw [hmap]
  let colBd : Fin (m + n) → ℕ := fun j =>
    j.addCases (fun _ => (totalDeg g + 1) * H_g * X ^ totalDeg g)
               (fun _ => (totalDeg f + 1) * H_f * X ^ totalDeg f)
  have hbd := abs_det_le_factorial_mul_prod_col
    ((Polynomial.sylvester f g m n).map (Polynomial.evalRingHom x)) colBd fun i j => by
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
          colBd, Polynomial.coe_evalRingHom]
        split_ifs
        · exact by simpa [mul_assoc] using heval_poly g _ H_g (hgH _)
        · simp; positivity
      | right j₁ =>
        simp only [Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
          colBd, Polynomial.coe_evalRingHom]
        split_ifs
        · exact by simpa [mul_assoc] using heval_poly f _ H_f (hfH _)
        · simp; positivity
  have hprod : ∏ j : Fin (m + n), (colBd j : ℤ) =
      ((((totalDeg g + 1) * H_g : ℕ) : ℤ) * (X : ℤ) ^ totalDeg g) ^ m *
      ((((totalDeg f + 1) * H_f : ℕ) : ℤ) * (X : ℤ) ^ totalDeg f) ^ n := by
    rw [Fin.prod_univ_add]
    simp [colBd, mul_assoc]
  rw [Fintype.card_fin, hprod] at hbd
  simpa [mul_assoc] using hbd

/-- Common integer zeros `(x, y)` of `f, g : ℤ[x][y]` when `Polynomial.resultant f g ≠ 0` and
`bivToQ f` is irreducible with `1 ≤ f.natDegree`: at most `(Res(f, g)).natDegree * f.natDegree`. -/
theorem card_common_zeros_le_res (S : Finset (ℤ × ℤ)) (f g : Polynomial (Polynomial ℤ))
    (hf_irr : Irreducible (bivToQ f)) (hf_deg : 1 ≤ f.natDegree)
    (hres_ne : Polynomial.resultant f g ≠ 0)
    (hS : ∀ p ∈ S, evalBiv f p.1 p.2 = 0 ∧ evalBiv g p.1 p.2 = 0) :
    S.card ≤ (Polynomial.resultant f g).natDegree * f.natDegree := by
  classical
  obtain ⟨A, B, _, _, hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g
    (m := f.natDegree) (n := g.natDegree) le_rfl le_rfl (Or.inl (by omega))
  let R := Polynomial.resultant f g
  have hR_zero : ∀ p ∈ S, R.eval p.1 = 0 := by
    intro p hp
    have h1 := congr_arg (fun h : Polynomial (Polynomial ℤ) => evalBiv h p.1 p.2) hAB
    have hLHS : evalBiv (f * A + g * B) p.1 p.2 = 0 := by
      unfold evalBiv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
      change evalBiv f p.1 p.2 * _ + evalBiv g p.1 p.2 * _ = 0
      rw [(hS p hp).1, (hS p hp).2, zero_mul, zero_mul, add_zero]
    have hRHS : evalBiv (Polynomial.C R) p.1 p.2 = R.eval p.1 := by
      unfold evalBiv; simp
    rw [hLHS, hRHS] at h1
    exact h1.symm
  -- Distinct `x`-coordinates lie in `R.roots`, card `≤ R.natDegree`.
  let xs : Finset ℤ := S.image Prod.fst
  have hxs_le : xs.card ≤ R.natDegree := by
    let xsQ : Finset ℚ := xs.image (Int.cast (R := ℚ))
    have hcard : xs.card = xsQ.card :=
      (Finset.card_image_of_injective xs (Int.cast_injective (α := ℚ))).symm
    rw [hcard]
    let RQ : Polynomial ℚ := R.map (Int.castRingHom ℚ)
    have hRQ_ne : RQ ≠ 0 := by
      intro h0; exact hres_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [RQ] using h0))
    have hsub : xsQ ⊆ RQ.roots.toFinset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRQ_ne]
      simp [RQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast, hR_zero p hp]
    calc xsQ.card ≤ RQ.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ RQ.roots.card := Multiset.toFinset_card_le _
      _ ≤ RQ.natDegree := Polynomial.card_roots' RQ
      _ = R.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
  -- For each `x ∈ xs`, `f(x, y) ≠ 0` (else `X - x ∣ bivToQ f`, contradicting irreducibility).
  have hfib_le : ∀ x ∈ xs, (S.filter (fun p => p.1 = x)).card ≤ f.natDegree := by
    intro x _
    let fx : Polynomial ℤ := f.map (Polynomial.evalRingHom x)
    have hfx_ne : fx ≠ 0 := by
      intro h0
      have hdvdQ : Polynomial.C (Polynomial.X - Polynomial.C (x : ℚ)) ∣ bivToQ f := by
        refine ⟨∑ b ∈ (bivToQ f).support, Polynomial.monomial b
          ((bivToQ f).coeff b /ₘ (Polynomial.X - Polynomial.C (x : ℚ))), ?_⟩
        conv_lhs => rw [← (bivToQ f).sum_monomial_eq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hroot_b : ((bivToQ f).coeff b).eval (x : ℚ) = 0 := by
          have hb0 : fx.coeff b = 0 := by rw [h0]; rfl
          have hb_eval : (f.coeff b).eval x = 0 := by simpa [fx, Polynomial.coeff_map] using hb0
          have hcast : Int.castRingHom ℚ ((f.coeff b).eval x) = ((bivToQ f).coeff b).eval (x : ℚ) := by
            have hb_eq : (bivToQ f).coeff b = (f.coeff b).map (Int.castRingHom ℚ) := by
              simp [bivToQ]
            rw [hb_eq, Polynomial.eval_map]
            change Int.castRingHom ℚ ((f.coeff b).eval₂ (RingHom.id ℤ) x) = _
            rw [Polynomial.hom_eval₂]
            simp only [RingHom.comp_id, Int.coe_castRingHom]
          rw [← hcast, hb_eval, map_zero]
        have hd_b : (Polynomial.X - Polynomial.C (x : ℚ)) ∣ (bivToQ f).coeff b :=
          Polynomial.dvd_iff_isRoot.mpr hroot_b
        have hmod : (bivToQ f).coeff b %ₘ (Polynomial.X - Polynomial.C (x : ℚ)) = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C _)).mpr hd_b
        have hdiv := Polynomial.modByMonic_add_div ((bivToQ f).coeff b) (Polynomial.X - Polynomial.C (x : ℚ))
        rw [hmod, zero_add] at hdiv
        rw [Polynomial.C_mul_monomial, hdiv]
      obtain ⟨q, hq⟩ := hdvdQ
      rcases hf_irr.isUnit_or_isUnit hq with hu | hu
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
        rw [Polynomial.natDegree_X_sub_C] at hdeg
        omega
      · have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hfdQ : (bivToQ f).natDegree = 0 := by
          rw [hq, Polynomial.natDegree_C_mul]
          · exact hdegq
          · intro hc0; exact (Polynomial.X_sub_C_ne_zero (x : ℚ)) hc0
        have : (bivToQ f).natDegree = f.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _
        omega
    let ys : Finset ℤ := (S.filter (fun p => p.1 = x)).image Prod.snd
    have hcard_eq : (S.filter (fun p => p.1 = x)).card = ys.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro p₁ hp₁ p₂ hp₂ he
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) he
    rw [hcard_eq]
    let ysQ : Finset ℚ := ys.image (Int.cast (R := ℚ))
    rw [(Finset.card_image_of_injective ys (Int.cast_injective (α := ℚ))).symm]
    let fxQ : Polynomial ℚ := fx.map (Int.castRingHom ℚ)
    have hfxQ_ne : fxQ ≠ 0 := by
      intro h0; exact hfx_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [fxQ] using h0))
    have hsub : ysQ ⊆ fxQ.roots.toFinset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
      have hfp : evalBiv f p.1 p.2 = 0 := (hS p (Finset.mem_filter.mp hp).1).1
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfxQ_ne]
      have : fx.eval p.2 = 0 := by
        rw [hpx] at hfp
        rw [← hfp]
        unfold fx evalBiv
        rw [Polynomial.eval_map]
        rfl
      simp [fxQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast, this]
    calc ysQ.card ≤ fxQ.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ fxQ.roots.card := Multiset.toFinset_card_le _
      _ ≤ fxQ.natDegree := Polynomial.card_roots' fxQ
      _ = fx.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective fx
      _ ≤ f.natDegree := Polynomial.natDegree_map_le
  have hpart : S.card = ∑ x ∈ xs, (S.filter (fun p => p.1 = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; constructor
      · intro hp; exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image_of_mem _ hp,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      · intro hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
    · intro x₁ _ x₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ x ∈ xs, (S.filter (fun p => p.1 = x)).card
      ≤ ∑ _x ∈ xs, f.natDegree := Finset.sum_le_sum hfib_le
    _ = xs.card * f.natDegree := by simp
    _ ≤ R.natDegree * f.natDegree := Nat.mul_le_mul_right _ hxs_le

/-! ### 3. Content, total degree in `ℚ[x][y]`, and uniform hyperbola bound -/

theorem coeff_eq_zero_of_natDegree_swapBiv_lt (f : Polynomial (Polynomial ℤ)) {a : ℕ}
    (ha : (swapBiv f).natDegree < a) (b : ℕ) : (f.coeff b).coeff a = 0 := by
  rw [← swapBiv_coeff_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt ha, Polynomial.coeff_zero]

/-- Total degree in `ℚ[x][y]`. -/
noncomputable def totalDegQ (f : Polynomial (Polynomial ℚ)) : ℕ :=
  f.support.sup fun b => (f.coeff b).natDegree + b

theorem totalDegQ_bivToQ (f : Polynomial (Polynomial ℤ)) : totalDegQ (bivToQ f) = totalDeg f := by
  unfold totalDegQ totalDeg
  have hsupp : (bivToQ f).support = f.support := by
    ext b; simp only [Polynomial.mem_support_iff, bivToQ, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map]
    exact not_congr ⟨fun h => Polynomial.map_injective _ Int.cast_injective (by simpa using h),
      fun h => by simp [h]⟩
  rw [hsupp]
  refine Finset.sup_congr rfl fun b _ => ?_
  have : ((bivToQ f).coeff b).natDegree = (f.coeff b).natDegree := by
    simp only [bivToQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  rw [this]

theorem totalDegQ_mul_eq {f g : Polynomial (Polynomial ℚ)} (hf : f ≠ 0) (hg : g ≠ 0) :
    totalDegQ (f * g) = totalDegQ f + totalDegQ g := by
  -- Use graded top-homogeneous part: evaluate `totalDegQ` via `le` and strict `ge`.
  have hle : totalDegQ (f * g) ≤ totalDegQ f + totalDegQ g := by
    unfold totalDegQ
    refine Finset.sup_le fun b hb => ?_
    rw [Polynomial.coeff_mul]
    have hcoeff_ne : (∑ ij ∈ Finset.antidiagonal b, f.coeff ij.1 * g.coeff ij.2) ≠ 0 := by
      rw [← Polynomial.coeff_mul]; exact Polynomial.mem_support_iff.mp hb
    have hdeg_sum : (∑ ij ∈ Finset.antidiagonal b, f.coeff ij.1 * g.coeff ij.2).natDegree ≤
        (Finset.antidiagonal b).sup fun ij => (f.coeff ij.1 * g.coeff ij.2).natDegree :=
      Polynomial.natDegree_sum_le _ _
    by_cases hd0 : (∑ ij ∈ Finset.antidiagonal b, f.coeff ij.1 * g.coeff ij.2).natDegree = 0
    · rw [hd0, zero_add]
      obtain ⟨ij, hij_mem, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
      have hf1 : ij.1 ∈ f.support :=
        Polynomial.mem_support_iff.mpr fun h0 => hij_ne (by simp [h0])
      have hg2 : ij.2 ∈ g.support :=
        Polynomial.mem_support_iff.mpr fun h0 => hij_ne (by simp [h0])
      have h1 := Finset.le_sup (f := fun b => (f.coeff b).natDegree + b) hf1
      have h2 := Finset.le_sup (f := fun b => (g.coeff b).natDegree + b) hg2
      have hsum_b : ij.1 + ij.2 = b := Finset.mem_antidiagonal.mp hij_mem
      omega
    · have hmem_sup : ∃ ij ∈ Finset.antidiagonal b,
          (f.coeff ij.1 * g.coeff ij.2).natDegree =
            (Finset.antidiagonal b).sup fun ij => (f.coeff ij.1 * g.coeff ij.2).natDegree := by
        obtain ⟨ij, hij, hge⟩ := Finset.exists_max_image (Finset.antidiagonal b)
          (fun ij => (f.coeff ij.1 * g.coeff ij.2).natDegree)
          (by
            obtain ⟨ij, hij, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
            exact ⟨ij, hij⟩)
        refine ⟨ij, hij, le_antisymm
          (Finset.le_sup (f := fun ij => (f.coeff ij.1 * g.coeff ij.2).natDegree) hij)
          (Finset.sup_le fun kl hkl => hge kl hkl)⟩
      obtain ⟨ij, hij_mem, hij_eq⟩ := hmem_sup
      have hij_pos : 0 < (f.coeff ij.1 * g.coeff ij.2).natDegree := by omega
      have hij_ne : f.coeff ij.1 * g.coeff ij.2 ≠ 0 := by
        intro h0; simp [h0] at hij_pos
      have hf1 : ij.1 ∈ f.support :=
        Polynomial.mem_support_iff.mpr fun h0 => hij_ne (by simp [h0])
      have hg2 : ij.2 ∈ g.support :=
        Polynomial.mem_support_iff.mpr fun h0 => hij_ne (by simp [h0])
      have hmul_d : (f.coeff ij.1 * g.coeff ij.2).natDegree =
          (f.coeff ij.1).natDegree + (g.coeff ij.2).natDegree :=
        Polynomial.natDegree_mul (Polynomial.mem_support_iff.mp hf1)
          (Polynomial.mem_support_iff.mp hg2)
      have h1 := Finset.le_sup (f := fun b => (f.coeff b).natDegree + b) hf1
      have h2 := Finset.le_sup (f := fun b => (g.coeff b).natDegree + b) hg2
      have hsum_b : ij.1 + ij.2 = b := Finset.mem_antidiagonal.mp hij_mem
      omega
  refine le_antisymm hle ?_
  -- Reverse inequality: take maximal `b₁` achieving `totalDegQ f` and maximal `b₂` achieving `totalDegQ g`.
  let sf := f.support.filter fun b => (f.coeff b).natDegree + b = totalDegQ f
  let sg := g.support.filter fun b => (g.coeff b).natDegree + b = totalDegQ g
  have hsf_ne : sf.Nonempty := by
    obtain ⟨b, hb, hge⟩ := Finset.exists_max_image f.support
      (fun b => (f.coeff b).natDegree + b) (Polynomial.support_nonempty.mpr hf)
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, le_antisymm
      (Finset.le_sup (f := fun b => (f.coeff b).natDegree + b) hb) (Finset.sup_le hge)⟩⟩
  have hsg_ne : sg.Nonempty := by
    obtain ⟨b, hb, hge⟩ := Finset.exists_max_image g.support
      (fun b => (g.coeff b).natDegree + b) (Polynomial.support_nonempty.mpr hg)
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, le_antisymm
      (Finset.le_sup (f := fun b => (g.coeff b).natDegree + b) hb) (Finset.sup_le hge)⟩⟩
  let b₁ := sf.max' hsf_ne
  let b₂ := sg.max' hsg_ne
  have hb₁_mem : b₁ ∈ f.support := (Finset.mem_filter.mp (Finset.max'_mem sf hsf_ne)).1
  have hb₁_eq : (f.coeff b₁).natDegree + b₁ = totalDegQ f :=
    (Finset.mem_filter.mp (Finset.max'_mem sf hsf_ne)).2
  have hb₂_mem : b₂ ∈ g.support := (Finset.mem_filter.mp (Finset.max'_mem sg hsg_ne)).1
  have hb₂_eq : (g.coeff b₂).natDegree + b₂ = totalDegQ g :=
    (Finset.mem_filter.mp (Finset.max'_mem sg hsg_ne)).2
  let a₁ := (f.coeff b₁).natDegree
  let a₂ := (g.coeff b₂).natDegree
  -- Look at coefficient of `x^(a₁+a₂)` in `(f*g).coeff (b₁+b₂)`: only `(b₁, b₂)` hits `a₁+a₂`!
  have hunique_top : ((f * g).coeff (b₁ + b₂)).coeff (a₁ + a₂) =
      (f.coeff b₁).leadingCoeff * (g.coeff b₂).leadingCoeff := by
    rw [Polynomial.coeff_mul,
      show (∑ ij ∈ Finset.antidiagonal (b₁ + b₂), f.coeff ij.1 * g.coeff ij.2).coeff (a₁ + a₂) =
        ∑ ij ∈ Finset.antidiagonal (b₁ + b₂), (f.coeff ij.1 * g.coeff ij.2).coeff (a₁ + a₂) from
        map_sum (Polynomial.lcoeff ℚ (a₁ + a₂)) _ _]
    rw [Finset.sum_eq_single (b₁, b₂)]
    · rw [← Polynomial.coeff_natDegree, ← Polynomial.coeff_natDegree]
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (a₁, a₂)]
      · intro pq hpq hne
        have hsum : pq.1 + pq.2 = a₁ + a₂ := Finset.mem_antidiagonal.mp hpq
        by_cases h1 : a₁ < pq.1
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
        · have h2 : a₂ < pq.2 := by
            by_contra h2
            have hp1 : pq.1 = a₁ := by omega
            have hp2 : pq.2 = a₂ := by omega
            exact hne (Prod.ext hp1 hp2)
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt h2]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = b₁ + b₂ := Finset.mem_antidiagonal.mp hij
      by_cases h0 : f.coeff ij.1 = 0 ∨ g.coeff ij.2 = 0
      · rcases h0 with h | h <;> simp [h]
      · push Not at h0
        have hi1 : ij.1 ∈ f.support := Polynomial.mem_support_iff.mpr h0.1
        have hi2 : ij.2 ∈ g.support := Polynomial.mem_support_iff.mpr h0.2
        have hd1 : (f.coeff ij.1).natDegree + ij.1 ≤ totalDegQ f :=
          Finset.le_sup (f := fun b => (f.coeff b).natDegree + b) hi1
        have hd2 : (g.coeff ij.2).natDegree + ij.2 ≤ totalDegQ g :=
          Finset.le_sup (f := fun b => (g.coeff b).natDegree + b) hi2
        have hdeg_lt : (f.coeff ij.1 * g.coeff ij.2).natDegree < a₁ + a₂ := by
          rw [Polynomial.natDegree_mul h0.1 h0.2]
          by_contra hge
          have heq1 : (f.coeff ij.1).natDegree + ij.1 = totalDegQ f := by omega
          have heq2 : (g.coeff ij.2).natDegree + ij.2 = totalDegQ g := by omega
          have hle1 : ij.1 ≤ b₁ := Finset.le_max' sf ij.1 (Finset.mem_filter.mpr ⟨hi1, heq1⟩)
          have hle2 : ij.2 ≤ b₂ := Finset.le_max' sg ij.2 (Finset.mem_filter.mpr ⟨hi2, heq2⟩)
          exact hne (Prod.ext (by omega) (by omega))
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have hlc_ne : ((f * g).coeff (b₁ + b₂)).coeff (a₁ + a₂) ≠ 0 := by
    rw [hunique_top]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hb₁_mem))
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hb₂_mem))
  have hb_mem : b₁ + b₂ ∈ (f * g).support :=
    Polynomial.mem_support_iff.mpr fun h0 => hlc_ne (by simp [h0])
  have ha_le : a₁ + a₂ ≤ ((f * g).coeff (b₁ + b₂)).natDegree :=
    Polynomial.le_natDegree_of_mem_supp _ (Polynomial.mem_support_iff.mpr hlc_ne)
  have hsup := Finset.le_sup (f := fun b => ((f * g).coeff b).natDegree + b) hb_mem
  have hbound : a₁ + a₂ + (b₁ + b₂) ≤ totalDegQ (f * g) := by
    calc a₁ + a₂ + (b₁ + b₂)
        ≤ ((f * g).coeff (b₁ + b₂)).natDegree + (b₁ + b₂) := Nat.add_le_add_right ha_le _
      _ ≤ totalDegQ (f * g) := hsup
  dsimp [a₁, a₂] at hbound
  omega

/-- Extract primitive part of nonzero `f : ℤ[x][y]` by dividing out the gcd of all coefficients. -/
theorem exists_primitive_int_biv (f : Polynomial (Polynomial ℤ)) (hf : f ≠ 0) :
    ∃ (f₀ : Polynomial (Polynomial ℤ)) (c : ℕ), 1 ≤ c ∧
      f = Polynomial.C (Polynomial.C (c : ℤ)) * f₀ ∧
      (∀ d : ℕ, 1 < d → ¬ ∀ (b a : ℕ), (d : ℤ) ∣ (f₀.coeff b).coeff a) ∧
      totalDeg f₀ = totalDeg f ∧
      f₀.natDegree = f.natDegree ∧
      (Irreducible (bivToQ f) → Irreducible (bivToQ f₀)) := by
  let coeffList : Finset (ℕ × ℕ) :=
    f.support.biUnion fun b => (f.coeff b).support.image fun a => (b, a)
  let c : ℕ := coeffList.gcd fun ba => ((f.coeff ba.1).coeff ba.2).natAbs
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hall0 : ∀ ba ∈ coeffList, ((f.coeff ba.1).coeff ba.2).natAbs = 0 := fun ba hba =>
      Nat.eq_zero_of_zero_dvd (hc0 ▸ Finset.gcd_dvd hba)
    apply hf; ext b a
    by_cases hb : b ∈ f.support
    · by_cases ha : a ∈ (f.coeff b).support
      · have hba : (b, a) ∈ coeffList :=
          Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
        exact Int.natAbs_eq_zero.mp (hall0 (b, a) hba)
      · exact Polynomial.notMem_support_iff.mp ha
    · simp [Polynomial.notMem_support_iff.mp hb]
  have hdvd_all : ∀ b a : ℕ, (c : ℤ) ∣ (f.coeff b).coeff a := by
    intro b a
    by_cases hb : b ∈ f.support
    · by_cases ha : a ∈ (f.coeff b).support
      · have hba : (b, a) ∈ coeffList :=
          Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hba))
      · simp [Polynomial.notMem_support_iff.mp ha]
    · simp [Polynomial.notMem_support_iff.mp hb]
  let f₀ : Polynomial (Polynomial ℤ) :=
    ∑ b ∈ f.support, ∑ a ∈ (f.coeff b).support,
      Polynomial.C (Polynomial.C ((f.coeff b).coeff a / (c : ℤ)) * Polynomial.X ^ a) * Polynomial.X ^ b
  have hmul : f = Polynomial.C (Polynomial.C (c : ℤ)) * f₀ := by
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    conv_lhs => rw [(f.coeff b).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc (Polynomial.C (Polynomial.C (c : ℤ))), ← map_mul, ← mul_assoc, ← map_mul,
      Int.mul_ediv_cancel' (hdvd_all b a)]
  have hcoeff : ∀ b a : ℕ, (f₀.coeff b).coeff a = (f.coeff b).coeff a / (c : ℤ) := by
    intro b a
    have h1 := congr_arg (fun p : Polynomial (Polynomial ℤ) => (p.coeff b).coeff a) hmul
    simp only [Polynomial.coeff_C_mul] at h1
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    rw [h1, Int.mul_ediv_cancel_left _ hc_ne]
  have hprim : ∀ d : ℕ, 1 < d → ¬ ∀ (b a : ℕ), (d : ℤ) ∣ (f₀.coeff b).coeff a := by
    intro d hd hall
    have hdc_dvd : ∀ ba ∈ coeffList, d * c ∣ ((f.coeff ba.1).coeff ba.2).natAbs := by
      intro ba _
      have hd1 : (d : ℤ) ∣ (f.coeff ba.1).coeff ba.2 / (c : ℤ) := by
        rw [← hcoeff]; exact hall ba.1 ba.2
      have hmul_dvd : (d * c : ℤ) ∣ (f.coeff ba.1).coeff ba.2 := by
        obtain ⟨k, hk⟩ := hd1
        refine ⟨k, ?_⟩
        have := Int.mul_ediv_cancel' (hdvd_all ba.1 ba.2)
        rw [hk] at this; linarith
      exact Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hmul_dvd)
    have hle : d * c ∣ c := Finset.dvd_gcd hdc_dvd
    have : d * c ≤ c := Nat.le_of_dvd hc_pos hle
    nlinarith
  have hsupp_eq : ∀ b a : ℕ, (f₀.coeff b).coeff a ≠ 0 ↔ (f.coeff b).coeff a ≠ 0 := by
    intro b a; rw [hcoeff]
    have hc_ne : (c : ℤ) ≠ 0 := by omega
    constructor
    · intro h h0; apply h; rw [h0, Int.zero_ediv]
    · intro h h0; apply h
      have := Int.mul_ediv_cancel' (hdvd_all b a)
      rw [h0, mul_zero] at this; exact this.symm
  have hf₀_supp : f₀.support = f.support := by
    ext b; simp only [Polynomial.mem_support_iff]
    constructor
    · intro h h0; apply h; ext a
      by_contra ha; exact (hsupp_eq b a).mp ha (by simp [h0])
    · intro h h0; apply h; ext a
      by_contra ha; exact (hsupp_eq b a).mpr ha (by simp [h0])
  have hdeg_coeff : ∀ b, (f₀.coeff b).natDegree = (f.coeff b).natDegree := by
    intro b
    have hs : (f₀.coeff b).support = (f.coeff b).support := by
      ext a; simp only [Polynomial.mem_support_iff, hsupp_eq]
    by_cases h0 : f.coeff b = 0
    · have h0' : f₀.coeff b = 0 := by
        ext a; by_contra h; exact (hsupp_eq b a).mp (by simpa using h) (by simp [h0])
      simp [h0, h0']
    · have h0' : f₀.coeff b ≠ 0 := fun h => by
        have := congr_arg Polynomial.support h; rw [hs, Polynomial.support_zero] at this
        exact h0 (Polynomial.support_eq_empty.mp this)
      rw [Polynomial.natDegree_eq_support_max' h0', Polynomial.natDegree_eq_support_max' h0]
      simp_rw [hs]
  have htd : totalDeg f₀ = totalDeg f := by
    unfold totalDeg; rw [hf₀_supp]
    exact Finset.sup_congr rfl fun b _ => by rw [hdeg_coeff b]
  have hnd : f₀.natDegree = f.natDegree := by
    have hf₀_ne : f₀ ≠ 0 := fun h => by
      rw [h, mul_zero] at hmul; exact hf hmul
    rw [Polynomial.natDegree_eq_support_max' hf₀_ne, Polynomial.natDegree_eq_support_max' hf]
    simp_rw [hf₀_supp]
  have hirr : Irreducible (bivToQ f) → Irreducible (bivToQ f₀) := by
    intro h
    have hmap : bivToQ f = Polynomial.C (Polynomial.C (c : ℚ)) * bivToQ f₀ := by
      have := congr_arg bivToQ hmul
      simpa [bivToQ, map_mul] using this
    have hc_unit : IsUnit (Polynomial.C (Polynomial.C (c : ℚ)) : Polynomial (Polynomial ℚ)) := by
      refine IsUnit.map Polynomial.C (IsUnit.map Polynomial.C ?_)
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show c ≠ 0 by omega))
    have hassoc : Associated (bivToQ f₀) (bivToQ f) := ⟨hc_unit.unit, by rw [hmap, mul_comm]; rfl⟩
    exact hassoc.irreducible_iff.mpr h
  exact ⟨f₀, c, hc_pos, hmul, hprim, htd, hnd, hirr⟩

/-- Uniform `O(X ^ (51/100))` bound on integer points of an irreducible hyperbola
`a xy + b x + c y + e = 0` (`a ≠ 0`) inside `[-X, X] ^ 2`. -/
theorem card_int_points_hyperbola_le :
    ∃ C_hyp : ℝ, 1 ≤ C_hyp ∧
      ∀ (S : Finset (ℤ × ℤ)) (f : Polynomial (Polynomial ℤ)) (X : ℕ),
        1 ≤ X →
        Irreducible (bivToQ f) →
        f.natDegree = 1 →
        (swapBiv f).natDegree = 1 →
        (f.coeff 1).coeff 1 ≠ 0 →
        (∀ p ∈ S, evalBiv f p.1 p.2 = 0 ∧ |p.1| ≤ X ∧ |p.2| ≤ X) →
        (S.card : ℝ) ≤ C_hyp * (X : ℝ) ^ (51 / 100 : ℝ) := by
  obtain ⟨C_div, hC_div1, hdiv⟩ := card_divisors_le_rpow
  refine ⟨2 * C_div * 1152 + 2, by linarith, fun S f X hX hf_irr hf_y hf_x ha_ne hS => ?_⟩
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at ha_ne
  obtain ⟨f₀, c₀, hc₀_pos, hmul_f, hf₀_prim, _, hf₀_y, hf₀_irr_imp⟩ := exists_primitive_int_biv f hf_ne
  have hf₀_irr : Irreducible (bivToQ f₀) := hf₀_irr_imp hf_irr
  have hc₀_ne : (c₀ : ℤ) ≠ 0 := by omega
  have hf₀_x : (swapBiv f₀).natDegree = 1 := by
    have hswap_C : swapBiv (Polynomial.C (Polynomial.C (c₀ : ℤ))) = Polynomial.C (Polynomial.C (c₀ : ℤ)) := by
      simp [swapBiv]
    apply le_antisymm
    · by_contra hgt
      have hpos : 2 ≤ (swapBiv f₀).natDegree := by omega
      have hlc_ne : (swapBiv f₀).coeff (swapBiv f₀).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hpos)
      have hmul_ne : ((swapBiv f).coeff (swapBiv f₀).natDegree) ≠ 0 := by
        rw [hmul_f, map_mul, hswap_C, Polynomial.coeff_C_mul]
        exact mul_ne_zero (by simpa [Polynomial.C_eq_zero] using hc₀_ne) hlc_ne
      have hge := Polynomial.le_natDegree_of_mem_supp (swapBiv f₀).natDegree
        (Polynomial.mem_support_iff.mpr hmul_ne)
      omega
    · have : ((swapBiv f₀).coeff 1).coeff 1 ≠ 0 := by
        rw [swapBiv_coeff_coeff]
        intro h0
        have := congr_arg (fun p : Polynomial (Polynomial ℤ) => (p.coeff 1).coeff 1) hmul_f
        simp [h0] at this; exact ha_ne this
      exact Polynomial.le_natDegree_of_mem_supp 1
        (Polynomial.mem_support_iff.mpr fun h0 => this (by simp [h0]))
  let a : ℤ := (f₀.coeff 1).coeff 1
  let b : ℤ := (f₀.coeff 0).coeff 1
  let c : ℤ := (f₀.coeff 1).coeff 0
  let e : ℤ := (f₀.coeff 0).coeff 0
  have ha0 : a ≠ 0 := fun h0 => by
    have := congr_arg (fun p : Polynomial (Polynomial ℤ) => (p.coeff 1).coeff 1) hmul_f
    simp [a, h0] at this; exact ha_ne this
  have hf₀_eq : f₀ = Polynomial.C (Polynomial.C b * Polynomial.X + Polynomial.C e) +
      Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C c) * Polynomial.X := by
    ext j i
    have hhi_y : ∀ k, 1 < k → f₀.coeff k = 0 := fun k hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hhi_x : ∀ j' k, 1 < k → (f₀.coeff j').coeff k = 0 := fun j' k hk =>
      coeff_eq_zero_of_natDegree_swapBiv_lt f₀ (by omega) j'
    have h0 : (Polynomial.C (Polynomial.C b * Polynomial.X + Polynomial.C e) +
        Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C c) * Polynomial.X).coeff 0 =
        Polynomial.C b * Polynomial.X + Polynomial.C e := by
      simp
    have h1 : (Polynomial.C (Polynomial.C b * Polynomial.X + Polynomial.C e) +
        Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C c) * Polynomial.X).coeff 1 =
        Polynomial.C a * Polynomial.X + Polynomial.C c := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
        zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
    match j with
    | 0 =>
      rw [h0]
      match i with
      | 0 => simp [e]
      | 1 =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
          add_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
      | i + 2 =>
        rw [hhi_x 0 (i + 2) (by omega), Polynomial.coeff_add,
          Polynomial.coeff_C_of_ne_zero (by omega : i + 2 ≠ 0), add_zero,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega : i + 1 ≠ 0)]
    | 1 =>
      rw [h1]
      match i with
      | 0 => simp [c]
      | 1 =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
          add_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
      | i + 2 =>
        rw [hhi_x 1 (i + 2) (by omega), Polynomial.coeff_add,
          Polynomial.coeff_C_of_ne_zero (by omega : i + 2 ≠ 0), add_zero,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega : i + 1 ≠ 0)]
    | j + 2 =>
      rw [hhi_y (j + 2) (by omega), Polynomial.coeff_zero, Polynomial.coeff_add,
        Polynomial.coeff_C_of_ne_zero (by omega : j + 2 ≠ 0), zero_add,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega : j + 1 ≠ 0),
        Polynomial.coeff_zero]
  have hpoly_eval : ∀ x y : ℤ, evalBiv f₀ x y = a * x * y + b * x + c * y + e := by
    intro x y; rw [hf₀_eq]; unfold evalBiv
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Int.coe_castRingHom, Int.cast_id]
    ring
  have hΔ_ne : b * c - a * e ≠ 0 := by
    intro hΔ0
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
    have hΔQ : (b : ℚ) * (c : ℚ) = (a : ℚ) * (e : ℚ) := by
      have : (b * c - a * e : ℚ) = 0 := by exact_mod_cast hΔ0
      linarith
    have hfac : bivToQ f₀ =
        Polynomial.C (Polynomial.C ((a : ℚ)⁻¹) * (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (c : ℚ))) *
        (Polynomial.C (Polynomial.C (a : ℚ)) * Polynomial.X + Polynomial.C (Polynomial.C (b : ℚ))) := by
      have hmul_eq : Polynomial.C (Polynomial.C (a : ℚ)) * bivToQ f₀ =
          Polynomial.C (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (c : ℚ)) *
          (Polynomial.C (Polynomial.C (a : ℚ)) * Polynomial.X + Polynomial.C (Polynomial.C (b : ℚ))) := by
        rw [hf₀_eq]
        simp only [bivToQ, map_add, map_mul, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom]
        have hce : Polynomial.C (Polynomial.C (a : ℚ)) * Polynomial.C (Polynomial.C (e : ℚ)) =
            Polynomial.C (Polynomial.C (c : ℚ)) * Polynomial.C (Polynomial.C (b : ℚ)) := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm (c : ℚ), hΔQ]
        linear_combination hce
      have hinv : Polynomial.C (Polynomial.C ((a : ℚ)⁻¹)) * Polynomial.C (Polynomial.C (a : ℚ)) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ haQ, map_one, map_one]
      have h1 := congr_arg (fun p => Polynomial.C (Polynomial.C ((a : ℚ)⁻¹)) * p) hmul_eq
      rw [← mul_assoc, hinv, one_mul, ← mul_assoc, ← map_mul] at h1
      exact h1
    rcases hf₀_irr.isUnit_or_isUnit hfac with hu | hu
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
      have h1 : (Polynomial.C ((a : ℚ)⁻¹) * (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (c : ℚ))).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero haQ), Polynomial.natDegree_linear haQ]
      omega
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (Polynomial.C (Polynomial.C (a : ℚ)) * Polynomial.X + Polynomial.C (Polynomial.C (b : ℚ))).natDegree = 1 :=
        Polynomial.natDegree_linear (by simpa using haQ)
      omega
  have hS₀ : ∀ p ∈ S, a * p.1 * p.2 + b * p.1 + c * p.2 + e = 0 := by
    intro p hp
    have h0 := (hS p hp).1
    rw [hmul_f] at h0; unfold evalBiv at h0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h0
    have h0' : evalBiv f₀ p.1 p.2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by simpa using hc₀_ne)
    rwa [hpoly_eval] at h0'
  -- Apply height bound on `v = ![e, b, c, a]`.
  let v : Fin 4 → ℤ := ![e, b, c, a]
  have hv_ne : v ≠ 0 := fun h0 => ha0 (by simpa [v] using congr_fun h0 3)
  have hv_prim : ∀ d : ℕ, 1 < d → ¬ ∀ j : Fin 4, (d : ℤ) ∣ v j := by
    intro d hd hall
    apply hf₀_prim d hd; intro j i
    match j, i with
    | 0, 0 => exact hall 0
    | 0, 1 => exact hall 1
    | 1, 0 => exact hall 2
    | 1, 1 => exact hall 3
    | 0, i + 2 => simp [coeff_eq_zero_of_natDegree_swapBiv_lt f₀ (by omega : (swapBiv f₀).natDegree < i + 2)]
    | 1, i + 2 => simp [coeff_eq_zero_of_natDegree_swapBiv_lt f₀ (by omega : (swapBiv f₀).natDegree < i + 2)]
    | j + 2, i => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f₀.natDegree < j + 2)]
  let E : Matrix S (Fin 4) ℤ := fun p j =>
    match j with
    | 0 => 1
    | 1 => p.1.1
    | 2 => p.1.2
    | 3 => p.1.1 * p.1.2
  have hH_bd : ∀ (p : S) (j : Fin 4), |E p j| ≤ ((X ^ 2 : ℕ) : ℤ) := by
    intro p j
    have hx := (hS p.1 p.2).2.1
    have hy := (hS p.1 p.2).2.2
    have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX
    fin_cases j <;> simp only [E, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp; nlinarith
    · push_cast; nlinarith
    · push_cast; nlinarith
    · rw [abs_mul]; push_cast; nlinarith [abs_nonneg p.1.1, abs_nonneg p.1.2]
  have hv_ker : ∀ p : S, ∑ j : Fin 4, E p j * v j = 0 := by
    intro p; simp [Fin.sum_univ_four, E, v]; linarith [hS₀ p.1 p.2]
  rcases exists_indep_kernel_or_height_bound E (X ^ 2) (by nlinarith) hH_bd v hv_ne hv_prim hv_ker with
    ⟨w, hw_indep, hw_ker⟩ | hht
  · -- Left branch: `S.card ≤ 2`.
    let dx := a * w 1 - b * w 3
    let dy := a * w 2 - c * w 3
    let d0 := a * w 0 - e * w 3
    have hline : ∀ p ∈ S, dx * p.1 + dy * p.2 + d0 = 0 := by
      intro p hp
      have h1 := hS₀ p hp
      have h2 := hw_ker ⟨p, hp⟩
      simp [Fin.sum_univ_four, E] at h2
      dsimp [dx, dy, d0]
      linear_combination a * h2 - w 3 * h1
    have hnot0 : dx ≠ 0 ∨ dy ≠ 0 ∨ d0 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hw_indep ((w 3 : ℚ) / (a : ℚ))
      funext j
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
      fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, v, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · have : (a : ℚ) * (w 0 : ℚ) = (e : ℚ) * (w 3 : ℚ) := by exact_mod_cast (sub_eq_zero.mp hall.2.2)
        field_simp [haQ]; linarith
      · have : (a : ℚ) * (w 1 : ℚ) = (b : ℚ) * (w 3 : ℚ) := by exact_mod_cast (sub_eq_zero.mp hall.1)
        field_simp [haQ]; linarith
      · have : (a : ℚ) * (w 2 : ℚ) = (c : ℚ) * (w 3 : ℚ) := by exact_mod_cast (sub_eq_zero.mp hall.2.1)
        field_simp [haQ]; linarith
      · field_simp [haQ]
    have hcard_le2 : S.card ≤ 2 := by
      by_cases hdy : dy = 0
      · by_cases hdx : dx = 0
        · have hd0 : d0 ≠ 0 := by
            rcases hnot0 with h | h | h
            · exact (h hdx).elim
            · exact (h hdy).elim
            · exact h
          have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
            hd0 (by simpa [hdx, hdy] using hline p hp)
          simp [hS0]
        · refine (Finset.card_le_one.mpr ?_).trans (by norm_num)
          intro p₁ hp₁ p₂ hp₂
          have hx1 : dx * p₁.1 + d0 = 0 := by simpa [hdy] using hline p₁ hp₁
          have hx2 : dx * p₂.1 + d0 = 0 := by simpa [hdy] using hline p₂ hp₂
          have hx_eq : p₁.1 = p₂.1 := mul_left_cancel₀ hdx (by linarith)
          have hax_ne : a * p₁.1 + c ≠ 0 := by
            intro h0
            have h1 := hS₀ p₁ hp₁
            have h2 : b * p₁.1 + e = 0 := by linear_combination h1 - p₁.2 * h0
            have h3 : b * c - a * e = 0 := by linear_combination b * h0 - a * h2
            exact hΔ_ne h3
          have hy1 : (a * p₁.1 + c) * p₁.2 + (b * p₁.1 + e) = 0 := by linarith [hS₀ p₁ hp₁]
          have hy2 : (a * p₁.1 + c) * p₂.2 + (b * p₁.1 + e) = 0 := by
            rw [hx_eq]; linarith [hS₀ p₂ hp₂]
          exact Prod.ext hx_eq (mul_left_cancel₀ hax_ne (by linarith))
      · let Q : Polynomial ℤ := Polynomial.C (-a * dx) * Polynomial.X ^ 2 +
          Polynomial.C (b * dy - a * d0 - c * dx) * Polynomial.X + Polynomial.C (e * dy - c * d0)
        have hQ_ne : Q ≠ 0 := by
          intro hQ0
          have hc2 : -a * dx = 0 := by
            have := congr_arg (fun p : Polynomial ℤ => p.coeff 2) hQ0
            simpa only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X_of_ne_one (by norm_num : (2 : ℕ) ≠ 1),
              Polynomial.coeff_C_of_ne_zero (by norm_num : (2 : ℕ) ≠ 0),
              Polynomial.coeff_zero, mul_one, mul_zero, add_zero, ↓reduceIte] using this
          have hdx0 : dx = 0 := (mul_eq_zero.mp hc2).resolve_left (neg_ne_zero.mpr ha0)
          have hc1 : b * dy - a * d0 = 0 := by
            have := congr_arg (fun p : Polynomial ℤ => p.coeff 1) hQ0
            simpa only [Q, hdx0, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
              Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
              Polynomial.coeff_zero, mul_one, mul_zero, add_zero, zero_add, sub_zero,
              show (1 : ℕ) ≠ 2 by norm_num, ↓reduceIte] using this
          have hc0 : e * dy - c * d0 = 0 := by
            have := congr_arg (fun p : Polynomial ℤ => p.coeff 0) hQ0
            simpa only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
              Polynomial.coeff_zero, mul_zero, zero_add,
              show (0 : ℕ) ≠ 2 by norm_num, ↓reduceIte] using this
          have hΔ0 : dy * (b * c - a * e) = 0 := by linear_combination c * hc1 - a * hc0
          exact hΔ_ne ((mul_eq_zero.mp hΔ0).resolve_left hdy)
        let xs : Finset ℤ := S.image Prod.fst
        have hcard_eq : S.card = xs.card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro p₁ hp₁ p₂ hp₂ hx
          have h1 := hline p₁ hp₁; have h2 := hline p₂ hp₂; rw [hx] at h1
          exact Prod.ext hx (mul_left_cancel₀ hdy (by linarith))
        rw [hcard_eq]
        let xsQ : Finset ℚ := xs.image (Int.cast (R := ℚ))
        rw [(Finset.card_image_of_injective xs (Int.cast_injective (α := ℚ))).symm]
        let QQ : Polynomial ℚ := Q.map (Int.castRingHom ℚ)
        have hQQ_ne : QQ ≠ 0 := fun h0 => hQ_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [QQ] using h0))
        have hsub : xsQ ⊆ QQ.roots.toFinset := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQQ_ne]
          have hQ0 : Q.eval p.1 = 0 := by
            have h1 := hS₀ p hp; have h2 := hline p hp
            have : dy * (a * p.1 * p.2 + b * p.1 + c * p.2 + e) -
                (a * p.1 + c) * (dx * p.1 + dy * p.2 + d0) = Q.eval p.1 := by
              simp [Q]; ring
            rw [h1, h2] at this; linarith
          simp [QQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast, hQ0]
        calc xsQ.card ≤ QQ.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ QQ.roots.card := Multiset.toFinset_card_le _
          _ ≤ QQ.natDegree := Polynomial.card_roots' QQ
          _ = Q.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
          _ ≤ 2 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; norm_num))
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    have : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
    nlinarith
  · -- Right branch: `|e|, |b|, |c|, |a| ≤ 24 * X ^ 8`, so `1 ≤ |bc - ae| ≤ 1152 * X ^ 16`.
    have hbd : ∀ j : Fin 4, |v j| ≤ 24 * (X : ℤ) ^ 8 := fun j => by
      have := hht j
      simp only [Fintype.card_fin] at this
      norm_num at this
      convert this using 1; ring
    let Δ : ℤ := b * c - a * e
    have hΔ_pos : 1 ≤ Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hΔ_le : Δ.natAbs ≤ 1152 * X ^ 16 := by
      have h1 : |Δ| ≤ 1152 * (X : ℤ) ^ 16 := by
        have hb := hbd 1; have hc := hbd 2; have ha := hbd 3; have he := hbd 0
        calc |b * c - a * e| ≤ |b * c| + |a * e| := abs_sub _ _
          _ = |b| * |c| + |a| * |e| := by rw [abs_mul, abs_mul]
          _ ≤ (24 * (X : ℤ) ^ 8) * (24 * (X : ℤ) ^ 8) +
              (24 * (X : ℤ) ^ 8) * (24 * (X : ℤ) ^ 8) :=
            add_le_add (mul_le_mul hb hc (abs_nonneg c) (by positivity))
              (mul_le_mul ha he (abs_nonneg e) (by positivity))
          _ = 1152 * (X : ℤ) ^ 16 := by ring
      have : (Δ.natAbs : ℤ) = |Δ| := Int.natCast_natAbs Δ
      exact_mod_cast (this.symm ▸ h1)
    let T : Finset ℤ := Δ.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
      Δ.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))
    have hS_card : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p => a * p.1 + c) ?_ ?_
      · intro p hp
        have hmul_eq : (a * p.1 + c) * (a * p.2 + b) = Δ := by
          dsimp [Δ]; linear_combination a * hS₀ p hp
        have hdvd : (a * p.1 + c).natAbs ∣ Δ.natAbs :=
          Int.natAbs_dvd_natAbs.mpr ⟨a * p.2 + b, hmul_eq.symm⟩
        have hmem : (a * p.1 + c).natAbs ∈ Δ.natAbs.divisors :=
          Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
        rcases Int.natAbs_eq (a * p.1 + c) with hpos | hneg
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, hpos.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, hneg.symm⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        have hx_eq : p₁.1 = p₂.1 := mul_left_cancel₀ ha0 (by linarith)
        have hax_ne : a * p₁.1 + c ≠ 0 := by
          intro h0
          have : (a * p₁.1 + c) * (a * p₁.2 + b) = Δ := by
            dsimp [Δ]; linear_combination a * hS₀ p₁ hp₁
          rw [h0, zero_mul] at this; exact hΔ_ne this.symm
        have hy1 : (a * p₁.1 + c) * p₁.2 + (b * p₁.1 + e) = 0 := by linarith [hS₀ p₁ hp₁]
        have hy2 : (a * p₁.1 + c) * p₂.2 + (b * p₁.1 + e) = 0 := by
          rw [hx_eq]; linarith [hS₀ p₂ hp₂]
        exact Prod.ext hx_eq (mul_left_cancel₀ hax_ne (by linarith))
    have hT_le : T.card ≤ 2 * Δ.natAbs.divisors.card := by
      calc T.card ≤ (Δ.natAbs.divisors.image (fun d : ℕ => (d : ℤ))).card +
            (Δ.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
        _ ≤ Δ.natAbs.divisors.card + Δ.natAbs.divisors.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * Δ.natAbs.divisors.card := by ring
    have hdiv_bd : (Δ.natAbs.divisors.card : ℝ) ≤ C_div * (Δ.natAbs : ℝ) ^ (1 / 40 : ℝ) :=
      hdiv Δ.natAbs hΔ_pos
    have hΔ_rpow : (Δ.natAbs : ℝ) ^ (1 / 40 : ℝ) ≤ 1152 * (X : ℝ) ^ (51 / 100 : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      calc (Δ.natAbs : ℝ) ^ (1 / 40 : ℝ)
          ≤ ((1152 * X ^ 16 : ℕ) : ℝ) ^ (1 / 40 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hΔ_le) (by norm_num)
        _ = (1152 : ℝ) ^ (1 / 40 : ℝ) * ((X : ℝ) ^ (16 : ℕ)) ^ (1 / 40 : ℝ) := by
            push_cast; rw [Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ 1152 * (X : ℝ) ^ (51 / 100 : ℝ) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
            · calc (1152 : ℝ) ^ (1 / 40 : ℝ) ≤ (1152 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 1152 := Real.rpow_one _
            · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc (S.card : ℝ) ≤ (2 * Δ.natAbs.divisors.card : ℕ) := by exact_mod_cast hS_card.trans hT_le
      _ = 2 * (Δ.natAbs.divisors.card : ℝ) := by push_cast; ring
      _ ≤ 2 * (C_div * (1152 * (X : ℝ) ^ (51 / 100 : ℝ))) := by
          gcongr; exact hdiv_bd.trans (mul_le_mul_of_nonneg_left hΔ_rpow (by linarith))
      _ ≤ (2 * C_div * 1152 + 2) * (X : ℝ) ^ (51 / 100 : ℝ) := by
          have : (0 : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) := by positivity
          nlinarith

/-! ### 4. Uniform `O_d(X ^ (51/100))` bound for irreducible plane curves -/

/-- For irreducible `bivToQ f` with `1 ≤ f.natDegree`, each vertical fiber `x = x₀` contains
at most `f.natDegree` integer points on `f(x, y) = 0`. -/
theorem card_fiber_le_natDegree (S : Finset (ℤ × ℤ)) (f : Polynomial (Polynomial ℤ))
    (hf_irr : Irreducible (bivToQ f)) (hf_deg : 1 ≤ f.natDegree) (x : ℤ)
    (hS : ∀ p ∈ S, evalBiv f p.1 p.2 = 0) :
    (S.filter (fun p => p.1 = x)).card ≤ f.natDegree := by
  classical
  let fx : Polynomial ℤ := f.map (Polynomial.evalRingHom x)
  have hfx_ne : fx ≠ 0 := by
    intro h0
    have hdvdQ : Polynomial.C (Polynomial.X - Polynomial.C (x : ℚ)) ∣ bivToQ f := by
      refine ⟨∑ b ∈ (bivToQ f).support, Polynomial.monomial b
        ((bivToQ f).coeff b /ₘ (Polynomial.X - Polynomial.C (x : ℚ))), ?_⟩
      conv_lhs => rw [← (bivToQ f).sum_monomial_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hroot_b : ((bivToQ f).coeff b).eval (x : ℚ) = 0 := by
        have hb0 : fx.coeff b = 0 := by rw [h0]; rfl
        have hb_eval : (f.coeff b).eval x = 0 := by simpa [fx, Polynomial.coeff_map] using hb0
        have hcast : Int.castRingHom ℚ ((f.coeff b).eval x) = ((bivToQ f).coeff b).eval (x : ℚ) := by
          have hb_eq : (bivToQ f).coeff b = (f.coeff b).map (Int.castRingHom ℚ) := by simp [bivToQ]
          rw [hb_eq, Polynomial.eval_map]
          change Int.castRingHom ℚ ((f.coeff b).eval₂ (RingHom.id ℤ) x) = _
          rw [Polynomial.hom_eval₂]
          simp only [RingHom.comp_id, Int.coe_castRingHom]
        rw [← hcast, hb_eval, map_zero]
      have hd_b : (Polynomial.X - Polynomial.C (x : ℚ)) ∣ (bivToQ f).coeff b :=
        Polynomial.dvd_iff_isRoot.mpr hroot_b
      have hmod : (bivToQ f).coeff b %ₘ (Polynomial.X - Polynomial.C (x : ℚ)) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C _)).mpr hd_b
      have hdiv := Polynomial.modByMonic_add_div ((bivToQ f).coeff b) (Polynomial.X - Polynomial.C (x : ℚ))
      rw [hmod, zero_add] at hdiv
      rw [Polynomial.C_mul_monomial, hdiv]
    obtain ⟨q, hq⟩ := hdvdQ
    rcases hf_irr.isUnit_or_isUnit hq with hu | hu
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
      rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
    · have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfdQ : (bivToQ f).natDegree = 0 := by
        rw [hq, Polynomial.natDegree_C_mul]
        · exact hdegq
        · exact Polynomial.X_sub_C_ne_zero (x : ℚ)
      have : (bivToQ f).natDegree = f.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _
      omega
  let ys : Finset ℤ := (S.filter (fun p => p.1 = x)).image Prod.snd
  have hcard_eq : (S.filter (fun p => p.1 = x)).card = ys.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₂ hp₂ he
    exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) he
  rw [hcard_eq]
  let ysQ : Finset ℚ := ys.image (Int.cast (R := ℚ))
  rw [(Finset.card_image_of_injective ys (Int.cast_injective (α := ℚ))).symm]
  let fxQ : Polynomial ℚ := fx.map (Int.castRingHom ℚ)
  have hfxQ_ne : fxQ ≠ 0 := fun h0 =>
    hfx_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [fxQ] using h0))
  have hsub : ysQ ⊆ fxQ.roots.toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
    have hfp : evalBiv f p.1 p.2 = 0 := hS p (Finset.mem_filter.mp hp).1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfxQ_ne]
    have : fx.eval p.2 = 0 := by
      rw [hpx] at hfp; rw [← hfp]; unfold fx evalBiv; rw [Polynomial.eval_map]; rfl
    simp [fxQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast, this]
  calc ysQ.card ≤ fxQ.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ fxQ.roots.card := Multiset.toFinset_card_le _
    _ ≤ fxQ.natDegree := Polynomial.card_roots' fxQ
    _ = fx.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective fx
    _ ≤ f.natDegree := Polynomial.natDegree_map_le

/-- If `bivToQ f` is irreducible with `1 ≤ f.natDegree`, `g ≠ 0`, `totalDeg g ≤ totalDeg f`,
and `bivToQ g` is not a `ℚ`-scalar multiple of `bivToQ f`, then `Polynomial.resultant f g ≠ 0`. -/
theorem resultant_ne_zero_of_not_prop {f g : Polynomial (Polynomial ℤ)}
    (hf_irr : Irreducible (bivToQ f)) (hf_deg : 1 ≤ f.natDegree)
    (hg_ne : g ≠ 0) (hg_td : totalDeg g ≤ totalDeg f)
    (hnot_prop : ∀ q : ℚ, bivToQ g ≠ Polynomial.C (Polynomial.C q) * bivToQ f) :
    Polynomial.resultant f g ≠ 0 := by
  let fQ := bivToQ f
  let gQ := bivToQ g
  have hfQ_deg : fQ.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _
  have hgQ_deg : gQ.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective) _
  have hfQ_prim : fQ.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr; obtain ⟨q, hq⟩ := hr
    rcases hf_irr.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hd0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfd : fQ.natDegree = 0 := by
        rw [hq, Polynomial.natDegree_C_mul]
        · exact hd0
        · intro hr0; rw [hr0, map_zero, zero_mul] at hq; exact hf_irr.ne_zero hq
      omega
  let K := FractionRing (Polynomial ℚ)
  let φ : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℚ) K
  have hfK_irr : Irreducible (fQ.map φ) :=
    hfQ_prim.irreducible_iff_irreducible_map_fraction_map.mp hf_irr
  intro hres0
  have hresK0 : Polynomial.resultant (fQ.map φ) (gQ.map φ)
      (fQ.map φ).natDegree (gQ.map φ).natDegree = 0 := by
    have hfQ_d : (fQ.map φ).natDegree = fQ.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hφ_inj _
    have hgQ_d : (gQ.map φ).natDegree = gQ.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hφ_inj _
    have hmapZ : (Polynomial.resultant f g f.natDegree g.natDegree).map (Int.castRingHom ℚ) =
        Polynomial.resultant fQ gQ fQ.natDegree gQ.natDegree := by
      have h := Polynomial.resultant_map_map f g f.natDegree g.natDegree
        (Polynomial.mapRingHom (Int.castRingHom ℚ))
      rw [hfQ_deg, hgQ_deg]; exact h.symm
    have hzeroQ : Polynomial.resultant fQ gQ fQ.natDegree gQ.natDegree = 0 := by
      rw [← hmapZ, hres0, Polynomial.map_zero]
    rw [hfQ_d, hgQ_d, Polynomial.resultant_map_map fQ gQ fQ.natDegree gQ.natDegree φ,
      hzeroQ, map_zero]
  have hdvdK : fQ.map φ ∣ gQ.map φ := by
    by_contra hndvd
    have hcop : IsCoprime (fQ.map φ) (gQ.map φ) := hfK_irr.coprime_iff_not_dvd.mpr hndvd
    exact Polynomial.resultant_ne_zero (fQ.map φ) (gQ.map φ) hcop hresK0
  -- Clear denominators in `fQ.map φ ∣ gQ.map φ` to get `r * gQ = fQ * q₀` with `r : ℚ[x]`, `r ≠ 0`.
  obtain ⟨qK, hqK⟩ := hdvdK
  have hclear : ∃ (r : Polynomial ℚ) (q₀ : Polynomial (Polynomial ℚ)),
      r ≠ 0 ∧ Polynomial.C r * gQ = fQ * q₀ := by
    have hex_den : ∀ i : ℕ, ∃ (a b : Polynomial ℚ), b ≠ 0 ∧ qK.coeff i = φ a / φ b := by
      intro i
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) (qK.coeff i)
      refine ⟨a, b.1, nonZeroDivisors.ne_zero b.2, ?_⟩
      have hb_ne : φ b.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b.2 (hφ_inj (by simpa using h0))
      field_simp [hb_ne]
      exact by simpa [φ, mul_comm] using hab
    choose num den hden_ne hcoeff_eq using hex_den
    let r : Polynomial ℚ := ∏ i ∈ qK.support, den i
    have hr_ne : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
    let q₀ : Polynomial (Polynomial ℚ) :=
      ∑ i ∈ qK.support, Polynomial.monomial i (num i * ∏ j ∈ qK.support.erase i, den j)
    refine ⟨r, q₀, hr_ne, ?_⟩
    apply Polynomial.map_injective φ hφ_inj
    have hq₀_map : q₀.map φ = Polynomial.C (φ r) * qK := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      rw [show q₀.coeff i = ∑ j ∈ qK.support,
          (Polynomial.monomial j (num j * ∏ k ∈ qK.support.erase j, den k)).coeff i from
        map_sum (Polynomial.lcoeff (Polynomial ℚ) i) _ _]
      by_cases hi : i ∈ qK.support
      · rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial_same, map_mul, map_prod]
          have hr_eq : φ r = φ (den i) * ∏ k ∈ qK.support.erase i, φ (den k) := by
            rw [← map_prod φ, ← map_mul φ]
            congr 1; exact (Finset.mul_prod_erase qK.support den hi).symm
          rw [hr_eq, hcoeff_eq i]
          have hdi : φ (den i) ≠ 0 := fun h0 => hden_ne i (hφ_inj (by simpa using h0))
          field_simp [hdi]
        · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
        · intro h; exact (h hi).elim
      · rw [Finset.sum_eq_zero fun j hj => by
            simp [Polynomial.coeff_monomial, show j ≠ i from fun h => hi (h ▸ hj)]]
        rw [Polynomial.notMem_support_iff.mp hi, map_zero, mul_zero]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hq₀_map, hqK]
    ring
  -- Better: prove `hclear` cleanly via `IsFractionRing.div_surjective` on `qK.support`.
  have hdvdQ : fQ ∣ gQ := by
    obtain ⟨r, q₀, hr_ne, heq⟩ := hclear
    suffices h : ∀ (d : ℕ) (r : Polynomial ℚ) (q₀ : Polynomial (Polynomial ℚ)),
        r.natDegree ≤ d → r ≠ 0 → Polynomial.C r * gQ = fQ * q₀ → fQ ∣ gQ from
      h r.natDegree r q₀ le_rfl hr_ne heq
    intro d
    induction d with
    | zero =>
      intro r q₀ hrd hr_ne heq
      let cr : ℚ := r.coeff 0
      have hr0 : r = Polynomial.C cr := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : cr ≠ 0 := fun h0 => hr_ne (by rw [hr0, h0, map_zero])
      refine ⟨Polynomial.C (Polynomial.C cr⁻¹) * q₀, ?_⟩
      have h1 := congr_arg (fun p => Polynomial.C (Polynomial.C cr⁻¹) * p) heq
      rw [hr0, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one, one_mul,
        mul_left_comm] at h1
      exact h1
    | succ d ih =>
      intro r q₀ hrd hr_ne heq
      by_cases h0 : r.natDegree ≤ d
      · exact ih r q₀ h0 hr_ne heq
      · have hr_pos : 1 ≤ r.natDegree := by omega
        have hr_nu : ¬ IsUnit r := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr_ne
        have hu_prime : Prime u := hu_irr.prime
        obtain ⟨r', hr'⟩ := hu_dvd
        have hr'_ne : r' ≠ 0 := fun h => hr_ne (by rw [hr', h, mul_zero])
        have hu_deg : 1 ≤ u.natDegree := by
          by_contra hlt; push Not at hlt
          have := Polynomial.eq_C_of_natDegree_eq_zero (by omega : u.natDegree = 0)
          have huc : u.coeff 0 ≠ 0 := fun hc => hu_irr.ne_zero (by rw [this, hc, map_zero])
          exact hu_irr.not_isUnit (by rw [this]; exact IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr huc))
        have hr'_deg : r'.natDegree ≤ d := by
          have := Polynomial.natDegree_mul hu_irr.ne_zero hr'_ne
          rw [← hr'] at this; omega
        -- Show `u` divides every coefficient of `q₀` (since `u ∤ fQ` and `u` is prime).
        have hu_dvd_q₀ : ∀ n, u ∣ q₀.coeff n := by
          classical
          by_contra hnot
          push Not at hnot
          let j₀ := Nat.find hnot
          have hj₀ : ¬ u ∣ q₀.coeff j₀ := Nat.find_spec hnot
          have hq₀_lt : ∀ j < j₀, u ∣ q₀.coeff j := fun j hj => by
            by_contra h; exact Nat.find_min hnot hj h
          have hf_not : ∃ i, ¬ u ∣ fQ.coeff i := by
            by_contra hall; push Not at hall
            have hC_dvd : Polynomial.C u ∣ fQ := by
              refine ⟨∑ i ∈ fQ.support, Polynomial.monomial i (fQ.coeff i / u), ?_⟩
              conv_lhs => rw [← fQ.sum_monomial_eq]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              have hdiv : u * (fQ.coeff i / u) = fQ.coeff i := by
                obtain ⟨k, hk⟩ := hall i; rw [hk, mul_div_cancel_left₀ _ hu_irr.ne_zero]
              rw [Polynomial.C_mul_monomial, hdiv]
            have hu_unit := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hfQ_prim) u hC_dvd
            exact hu_irr.not_isUnit hu_unit
          let i₀ := Nat.find hf_not
          have hi₀ : ¬ u ∣ fQ.coeff i₀ := Nat.find_spec hf_not
          have hf_lt : ∀ i < i₀, u ∣ fQ.coeff i := fun i hi => by
            by_contra h; exact Nat.find_min hf_not hi h
          have hprod_dvd : u ∣ (fQ * q₀).coeff (i₀ + j₀) := by
            rw [← heq, hr', map_mul, mul_assoc, Polynomial.coeff_C_mul]
            exact dvd_mul_right _ _
          rw [Polynomial.coeff_mul] at hprod_dvd
          have hsum_dvd : u ∣ ∑ ij ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
              fQ.coeff ij.1 * q₀.coeff ij.2 := by
            refine Finset.dvd_sum fun ij hij => ?_
            have hne : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
            have hsum : ij.1 + ij.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
            by_cases h1 : ij.1 < i₀
            · exact dvd_mul_of_dvd_left (hf_lt ij.1 h1) _
            · have h2 : ij.2 < j₀ := by
                by_contra h2; exact hne (Prod.ext (by omega) (by omega))
              exact dvd_mul_of_dvd_right (hq₀_lt ij.2 h2) _
          have hsingle : u ∣ fQ.coeff i₀ * q₀.coeff j₀ := by
            have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
            have hadd := Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀))
              (fun ij => fQ.coeff ij.1 * q₀.coeff ij.2) hmem
            rw [← hadd] at hprod_dvd
            exact (dvd_add_left hsum_dvd).mp hprod_dvd
          rcases hu_prime.dvd_or_dvd hsingle with h | h
          · exact hi₀ h
          · exact hj₀ h
        choose qcoeff hqcoeff using hu_dvd_q₀
        let q₁ : Polynomial (Polynomial ℚ) := ∑ i ∈ q₀.support, Polynomial.monomial i (qcoeff i)
        have hq₀_eq : q₀ = Polynomial.C u * q₁ := by
          ext i
          rw [Polynomial.coeff_C_mul]
          by_cases hi : i ∈ q₀.support
          · have : q₁.coeff i = qcoeff i := by
              rw [show q₁.coeff i = ∑ j ∈ q₀.support, (Polynomial.monomial j (qcoeff j)).coeff i from
                map_sum (Polynomial.lcoeff (Polynomial ℚ) i) _ _]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
              · intro h; exact (h hi).elim
            rw [this, ← hqcoeff i]
          · have h0 : q₀.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
            have : q₁.coeff i = 0 := by
              rw [show q₁.coeff i = ∑ j ∈ q₀.support, (Polynomial.monomial j (qcoeff j)).coeff i from
                map_sum (Polynomial.lcoeff (Polynomial ℚ) i) _ _]
              refine Finset.sum_eq_zero fun j hj => ?_
              simp [Polynomial.coeff_monomial, show j ≠ i from fun h => hi (h ▸ hj)]
            rw [h0, this, mul_zero]
        have heq' : Polynomial.C r' * gQ = fQ * q₁ := by
          rw [hr', hq₀_eq, map_mul, mul_assoc, mul_left_comm fQ] at heq
          exact mul_left_cancel₀ (by simpa [Polynomial.C_eq_zero] using hu_irr.ne_zero) heq
        exact ih r' q₁ hr'_deg hr'_ne heq'
  obtain ⟨q₁, hq₁⟩ := hdvdQ
  have hgQ_ne : gQ ≠ 0 := fun h0 => hg_ne (bivToQ_injective (by simpa [gQ] using h0))
  have hq₁_ne : q₁ ≠ 0 := fun h0 => hgQ_ne (by rw [hq₁, h0, mul_zero])
  have htd_eq : totalDegQ gQ = totalDegQ fQ + totalDegQ q₁ := by
    rw [hq₁]; exact totalDegQ_mul_eq hf_irr.ne_zero hq₁_ne
  rw [totalDegQ_bivToQ, totalDegQ_bivToQ] at htd_eq
  have hq₁_td : totalDegQ q₁ = 0 := by omega
  have hq₁_const : q₁ = Polynomial.C (Polynomial.C ((q₁.coeff 0).coeff 0)) := by
    ext b a
    have hhi_b : ∀ k, 0 < k → q₁.coeff k = 0 := fun k hk => by
      by_contra hne
      have hsup := Finset.le_sup (f := fun b => (q₁.coeff b).natDegree + b)
        (Polynomial.mem_support_iff.mpr hne)
      change (q₁.coeff k).natDegree + k ≤ totalDegQ q₁ at hsup; omega
    have hhi_a : ∀ k, 0 < k → (q₁.coeff 0).coeff k = 0 := fun k hk => by
      by_cases h0 : q₁.coeff 0 = 0
      · simp [h0]
      · have hsup := Finset.le_sup (f := fun b => (q₁.coeff b).natDegree + b)
          (Polynomial.mem_support_iff.mpr h0)
        change (q₁.coeff 0).natDegree + 0 ≤ totalDegQ q₁ at hsup
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    match b, a with
    | 0, 0 => simp
    | 0, a + 1 => simp [hhi_a (a + 1) (by omega), Polynomial.coeff_C_of_ne_zero (by omega : a + 1 ≠ 0)]
    | b + 1, a => simp [hhi_b (b + 1) (by omega), Polynomial.coeff_C_of_ne_zero (by omega : b + 1 ≠ 0)]
  have hres_eq : gQ = Polynomial.C (Polynomial.C ((q₁.coeff 0).coeff 0)) * fQ := by
    rw [hq₁]; conv_lhs => rw [hq₁_const]
    exact mul_comm _ _
  exact hnot_prop ((q₁.coeff 0).coeff 0) hres_eq

/-- Helper: reconstruct `g : ℤ[x][y]` from coefficients on a finite set `J : Finset (ℕ × ℕ)`. -/
noncomputable def polyOfSupport (J : Finset (ℕ × ℕ)) (w : J → ℤ) : Polynomial (Polynomial ℤ) :=
  ∑ j : J, Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) * Polynomial.X ^ j.1.2

theorem evalBiv_polyOfSupport {R : Type*} [CommRing R] (J : Finset (ℕ × ℕ)) (w : J → ℤ) (x y : R) :
    evalBiv (polyOfSupport J w) x y = ∑ j : J, (w j : R) * x ^ j.1.1 * y ^ j.1.2 := by
  unfold evalBiv polyOfSupport
  change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) x) y) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Int.coe_castRingHom]

theorem coeff_polyOfSupport (J : Finset (ℕ × ℕ)) (w : J → ℤ) (a b : ℕ) :
    ((polyOfSupport J w).coeff b).coeff a =
      if h : (a, b) ∈ J then w ⟨(a, b), h⟩ else 0 := by
  unfold polyOfSupport
  have houter : (∑ j : J, Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
      Polynomial.X ^ j.1.2).coeff b =
      ∑ j : J, (Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
      Polynomial.X ^ j.1.2).coeff b := by
    rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  rw [houter, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j : J,
      ((Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) * Polynomial.X ^ j.1.2).coeff b).coeff a =
        if j.1 = (a, b) then w j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hb : b = j.1.2
    · rw [ite_eq_left hb, Polynomial.coeff_C_mul_X_pow]
      by_cases ha : a = j.1.1
      · rw [ite_eq_left ha, ite_eq_left (Prod.ext ha.symm hb.symm)]
      · rw [ite_eq_right ha, ite_eq_right (fun h => ha (congr_arg Prod.fst h).symm)]
    · rw [ite_eq_right hb, Polynomial.coeff_zero,
        ite_eq_right (fun h => hb (congr_arg Prod.snd h).symm)]
  simp_rw [hterm]
  by_cases h : (a, b) ∈ J
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨(a, b), h⟩]
    · simp
    · intro j _ hne; exact ite_eq_right fun he => hne (Subtype.ext he)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun he => h (by rw [← he]; exact j.2)

theorem polyOfSupport_ne_zero {J : Finset (ℕ × ℕ)} {w : J → ℤ} (hw : w ≠ 0) :
    polyOfSupport J w ≠ 0 := by
  intro h0; apply hw; funext j
  have := congr_arg (fun p : Polynomial (Polynomial ℤ) => (p.coeff j.1.2).coeff j.1.1) h0
  rw [coeff_polyOfSupport, dite_eq_left j.2] at this
  exact this

theorem totalDeg_polyOfSupport_le {J : Finset (ℕ × ℕ)} {D : ℕ}
    (hJ : ∀ j ∈ J, j.1 + j.2 ≤ D) (w : J → ℤ) :
    totalDeg (polyOfSupport J w) ≤ D := by
  unfold totalDeg
  refine Finset.sup_le fun b hb => ?_
  have hcb_ne : (polyOfSupport J w).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
  set a := ((polyOfSupport J w).coeff b).natDegree
  have hne : ((polyOfSupport J w).coeff b).coeff a ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hcb_ne
  rw [coeff_polyOfSupport] at hne
  by_cases h : (a, b) ∈ J
  · exact hJ (a, b) h
  · rw [dite_eq_right h] at hne; exact (hne rfl).elim

theorem natDegree_polyOfSupport_lt {J : Finset (ℕ × ℕ)} {m : ℕ} (hm : 1 ≤ m)
    (hJ : ∀ j ∈ J, j.2 < m) (w : J → ℤ) :
    (polyOfSupport J w).natDegree < m := by
  by_cases h0 : polyOfSupport J w = 0
  · simp [h0]; omega
  · have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
    set b := (polyOfSupport J w).natDegree
    have hcb : (polyOfSupport J w).coeff b ≠ 0 := hne
    set a := ((polyOfSupport J w).coeff b).natDegree
    have hab : ((polyOfSupport J w).coeff b).coeff a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcb
    rw [coeff_polyOfSupport] at hab
    by_cases h : (a, b) ∈ J
    · exact hJ (a, b) h
    · rw [dite_eq_right h] at hab; exact (hab rfl).elim

private theorem curve_exponent_gap (d D m sd sm : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsd : 2 * sd ≤ m * (D + d))
    (hD : D = 1000 * d) (hsm : 2 * sm = m * (m - 1)) (hm1 : 1998 * d ≤ m - 1) :
    100 * sd + 100 ≤ 51 * sm := by
  subst hD
  have h1 : 200 * sd ≤ 100100 * d * m := by
    have := Nat.mul_le_mul_left 100 hsd
    calc 200 * sd = 100 * (2 * sd) := by ring
      _ ≤ 100 * (m * (1000 * d + d)) := this
      _ = 100100 * d * m := by ring
  have h2 : 101898 * d * m ≤ 102 * sm := by
    have := Nat.mul_le_mul_left 51 (Nat.mul_le_mul_left m hm1)
    calc 101898 * d * m = 51 * (m * (1998 * d)) := by ring
      _ ≤ 51 * (m * (m - 1)) := this
      _ = 102 * sm := by linarith
  have h3 : 200 ≤ 1798 * d * m := by
    calc 200 ≤ 1798 * (1 * 1) := by norm_num
      _ ≤ 1798 * (d * m) := Nat.mul_le_mul_left 1798 (Nat.mul_le_mul (by omega) hm)
      _ = 1798 * d * m := by ring
  have hsum : 100100 * d * m + 1798 * d * m = 101898 * d * m := by ring
  omega

set_option maxHeartbeats 800000 in
/-- Uniform `O_d(X ^ (51/100))` bound on integer points in `[-X, X] ^ 2` of ANY irreducible curve
`f ∈ ℤ[x][y]` with `totalDeg f ≤ d` and `2 ≤ f.natDegree` (constant `C` depends ONLY on `d`!). -/
theorem card_int_points_irred_curve_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (S : Finset (ℤ × ℤ)) (f : Polynomial (Polynomial ℤ)) (X : ℕ),
        1 ≤ X →
        Irreducible (bivToQ f) →
        totalDeg f ≤ d →
        2 ≤ f.natDegree →
        (∀ p ∈ S, evalBiv f p.1 p.2 = 0 ∧ |p.1| ≤ X ∧ |p.2| ≤ X) →
        (S.card : ℝ) ≤ C * (X : ℝ) ^ (51 / 100 : ℝ) := by
  classical
  let D_1d : ℕ := 1000 * d
  let M_max : ℕ := d * (D_1d + 1)
  let A_d : ℕ := (d + 1) * ((d + 1) ^ 2).factorial * (2 * d).factorial *
    ((d + 1) * d * ((d + 1) ^ 2).factorial) ^ d *
    ((d + 1) * ((d + 1) ^ 2).factorial) ^ d
  let K₁ : ℕ := (2 * d + 1) * (d * (d + 1) ^ 2 + d)
  let S_primes : ℕ := 2 * K₁ + 100
  let X_thresh : ℕ := max A_d M_max.factorial + 1
  let C_small : ℝ := ((2 * X_thresh + 1) ^ 2 : ℕ)
  let C_sing : ℝ := ((2 * d ^ 2 + d) * d + 2 * d ^ 3 : ℕ)
  let C_smooth : ℝ := ((S_primes * 2 ^ S_primes * 2 * d * (2000 * d ^ 3) : ℕ) : ℝ)
  refine ⟨C_small + C_sing + C_smooth + 1, by
    have : 0 ≤ C_small := by positivity
    have : 0 ≤ C_sing := by positivity
    have : 0 ≤ C_smooth := by positivity
    linarith, fun S f X hX hf_irr hf_td hf_deg hS => ?_⟩
  have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXr_pow : (1 : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) := Real.one_le_rpow hX1r (by norm_num)
  -- Trivial small-`X` bound.
  by_cases hsmall : X < X_thresh
  · have hcard : S.card ≤ (2 * X + 1) ^ 2 := by
      let box : Finset (ℤ × ℤ) := Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(X : ℤ)) (X : ℤ)
      have hsub : S ⊆ box := fun p hp => Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp (hS p hp).2.1), Finset.mem_Icc.mpr (abs_le.mp (hS p hp).2.2)⟩
      calc S.card ≤ box.card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(X : ℤ)) (X : ℤ)).card * (Finset.Icc (-(X : ℤ)) (X : ℤ)).card := Finset.card_product _ _
        _ = (2 * X + 1) ^ 2 := by rw [Int.card_Icc]; have : (X : ℤ) + 1 - -(X : ℤ) = (2 * X + 1 : ℕ) := by push_cast; ring
                                  rw [this, Int.toNat_natCast]; ring
    have hle : (S.card : ℝ) ≤ C_small := by
      dsimp [C_small]
      exact_mod_cast hcard.trans (Nat.pow_le_pow_left (show 2 * X + 1 ≤ 2 * X_thresh + 1 by omega) 2)
    have : 0 ≤ C_sing := by positivity
    have : 0 ≤ C_smooth := by positivity
    nlinarith
  push Not at hsmall
  have hX_gt_A : A_d < X := by omega
  have hX_gt_M : M_max.factorial < X := by omega
  -- Extract primitive part `f₀`.
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hf_deg
  obtain ⟨f₀, c₀, hc₀_pos, hmul_f, hf₀_prim, hf₀_td_eq, hf₀_deg_eq, hf₀_irr_imp⟩ :=
    exists_primitive_int_biv f hf_ne
  have hf₀_irr : Irreducible (bivToQ f₀) := hf₀_irr_imp hf_irr
  have hf₀_td : totalDeg f₀ ≤ d := by omega
  have hf₀_deg : 2 ≤ f₀.natDegree := by omega
  have hf₀_deg_le : f₀.natDegree ≤ d := (natDegree_le_totalDeg f₀).trans hf₀_td
  have hS₀ : ∀ p ∈ S, evalBiv f₀ p.1 p.2 = 0 := fun p hp => by
    have h0 := (hS p hp).1
    rw [hmul_f] at h0; unfold evalBiv at h0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by simpa using (show (c₀ : ℤ) ≠ 0 by omega))
  -- Step 1: Height bound on `f₀` via `exists_indep_kernel_or_height_bound`.
  let J0 : Finset (ℕ × ℕ) :=
    (Finset.range (totalDeg f₀ + 1) ×ˢ Finset.range (totalDeg f₀ + 1)).filter
      fun ab => ab.1 + ab.2 ≤ totalDeg f₀
  have hJ0_card : J0.card ≤ (d + 1) ^ 2 := by
    calc J0.card ≤ (Finset.range (totalDeg f₀ + 1) ×ˢ Finset.range (totalDeg f₀ + 1)).card :=
          Finset.card_filter_le _ _
      _ = (totalDeg f₀ + 1) * (totalDeg f₀ + 1) := by simp [Finset.card_product]
      _ ≤ (d + 1) ^ 2 := by nlinarith
  let v0 : J0 → ℤ := fun j => (f₀.coeff j.1.2).coeff j.1.1
  have hv0_eq : polyOfSupport J0 v0 = f₀ := by
    ext b a
    rw [coeff_polyOfSupport]
    by_cases h : (a, b) ∈ J0
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      by_contra hne
      apply h
      have hfb : b ∈ f₀.support := Polynomial.mem_support_iff.mpr fun h0 => hne (by simp [h0])
      have hfa : a ∈ (f₀.coeff b).support := Polynomial.mem_support_iff.mpr (Ne.symm hne)
      have h1 := Finset.le_sup (f := fun b => (f₀.coeff b).natDegree + b) hfb
      have h2 := Polynomial.le_natDegree_of_mem_supp a hfa
      change (f₀.coeff b).natDegree + b ≤ totalDeg f₀ at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have : f₀ = 0 := by rw [← hv0_eq, h0]; simp [polyOfSupport]
    exact (fun h => by simp [h] at hf₀_deg) this
  have hv0_prim : ∀ k : ℕ, 1 < k → ¬ ∀ j : J0, (k : ℤ) ∣ v0 j := by
    intro k hk hall; apply hf₀_prim k hk; intro b a
    have := congr_arg (fun p : Polynomial (Polynomial ℤ) => (p.coeff b).coeff a) hv0_eq
    rw [← this, coeff_polyOfSupport]
    split_ifs with h
    · exact hall ⟨(a, b), h⟩
    · exact dvd_zero _
  let E0 : Matrix S J0 ℤ := fun p j => p.1.1 ^ j.1.1 * p.1.2 ^ j.1.2
  have hE0_bd : ∀ (p : S) (j : J0), |E0 p j| ≤ ((X ^ d : ℕ) : ℤ) := by
    intro p j
    have hx := (hS p.1 p.2).2.1
    have hy := (hS p.1 p.2).2.2
    have hsum : j.1.1 + j.1.2 ≤ d := (Finset.mem_filter.mp j.2).2.trans hf₀_td
    dsimp [E0]; rw [abs_mul, abs_pow, abs_pow]
    calc |p.1.1| ^ j.1.1 * |p.1.2| ^ j.1.2
        ≤ (X : ℤ) ^ j.1.1 * (X : ℤ) ^ j.1.2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
            (by positivity) (by positivity)
      _ = (X : ℤ) ^ (j.1.1 + j.1.2) := (pow_add _ _ _).symm
      _ ≤ (X : ℤ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hX) hsum
  have hv0_ker : ∀ p : S, ∑ j : J0, E0 p j * v0 j = 0 := by
    intro p
    have h := evalBiv_polyOfSupport J0 v0 p.1.1 p.1.2
    rw [hv0_eq] at h
    rw [← hS₀ p.1 p.2, h]
    exact Finset.sum_congr rfl fun j _ => by dsimp [E0]; ring
  rcases exists_indep_kernel_or_height_bound E0 (X ^ d) (Nat.one_le_pow _ _ (by omega))
      hE0_bd v0 hv0_ne hv0_prim hv0_ker with ⟨w, hw_indep, hw_ker⟩ | hht
  · -- Left branch: second polynomial `g` of `totalDeg ≤ totalDeg f₀` gives `S.card ≤ 2 * d ^ 3`.
    let g := polyOfSupport J0 w
    have hw_ne : w ≠ 0 := fun h0 => hw_indep 0 (by funext j; simp [h0])
    have hg_ne : g ≠ 0 := polyOfSupport_ne_zero hw_ne
    have hg_td : totalDeg g ≤ totalDeg f₀ :=
      totalDeg_polyOfSupport_le (fun j hj => (Finset.mem_filter.mp hj).2) w
    have hnot_prop : ∀ q : ℚ, bivToQ g ≠ Polynomial.C (Polynomial.C q) * bivToQ f₀ := by
      intro q hq; apply hw_indep q; funext j
      have h1 := congr_arg (fun p : Polynomial (Polynomial ℚ) => (p.coeff j.1.2).coeff j.1.1) hq
      have hLHS : ((bivToQ g).coeff j.1.2).coeff j.1.1 = (w j : ℚ) := by
        simp only [bivToQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]
        rw [show g = polyOfSupport J0 w from rfl, coeff_polyOfSupport, dite_eq_left j.2]
      have hRHS : ((Polynomial.C (Polynomial.C q) * bivToQ f₀).coeff j.1.2).coeff j.1.1 =
          q * (v0 j : ℚ) := by
        simp only [Polynomial.coeff_C_mul, bivToQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          Int.coe_castRingHom, v0]
      rw [hLHS, hRHS] at h1; exact h1
    have hres_ne : Polynomial.resultant f₀ g ≠ 0 :=
      resultant_ne_zero_of_not_prop hf₀_irr (by omega) hg_ne hg_td hnot_prop
    have hg_zero : ∀ p ∈ S, evalBiv g p.1 p.2 = 0 := fun p hp => by
      rw [evalBiv_polyOfSupport]; simpa [E0, mul_comm, mul_left_comm, mul_assoc] using hw_ker ⟨p, hp⟩
    have hcard : S.card ≤ (Polynomial.resultant f₀ g).natDegree * f₀.natDegree :=
      card_common_zeros_le_res S f₀ g hf₀_irr (by omega) hres_ne (fun p hp => ⟨hS₀ p hp, hg_zero p hp⟩)
    have hres_deg : (Polynomial.resultant f₀ g).natDegree ≤ 2 * d ^ 2 := by
      have := natDegree_resultant_le f₀ g f₀.natDegree g.natDegree
      have hgd : g.natDegree ≤ d := (natDegree_le_totalDeg g).trans (hg_td.trans hf₀_td)
      nlinarith
    have hS_bd : S.card ≤ 2 * d ^ 3 :=
      hcard.trans (by nlinarith)
    have : (S.card : ℝ) ≤ C_sing := by
      dsimp [C_sing]
      exact_mod_cast hS_bd.trans (Nat.le_add_left _ _)
    have : 0 ≤ C_small := by positivity
    have : 0 ≤ C_smooth := by positivity
    nlinarith
  · -- Right branch: coefficient height bound `H_f` on `f₀`.
    let H_f : ℕ := ((d + 1) ^ 2).factorial * X ^ (d * (d + 1) ^ 2)
    have hf₀_H : ∀ b a : ℕ, |(f₀.coeff b).coeff a| ≤ H_f := by
      intro b a
      rw [← hv0_eq, coeff_polyOfSupport]
      split_ifs with h
      · have h1 := hht ⟨(a, b), h⟩
        rw [Fintype.card_coe] at h1
        have hfac : J0.card.factorial ≤ ((d + 1) ^ 2).factorial := Nat.factorial_le hJ0_card
        have hpow : (X ^ d) ^ J0.card ≤ X ^ (d * (d + 1) ^ 2) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right hX (Nat.mul_le_mul_left d hJ0_card)
        calc |v0 ⟨(a, b), h⟩| ≤ (J0.card.factorial : ℤ) * ((X ^ d : ℕ) : ℤ) ^ J0.card := h1
          _ = ((J0.card.factorial * (X ^ d) ^ J0.card : ℕ) : ℤ) := by push_cast; rfl
          _ ≤ (H_f : ℤ) := by exact_mod_cast Nat.mul_le_mul hfac hpow
      · simp
    have hdy_td : totalDeg (derivY f₀) ≤ d := by
      refine (Finset.sup_le fun b hb => ?_).trans hf₀_td
      have hc_eq : (derivY f₀).coeff b = (f₀.coeff (b + 1)) * (b + 1 : ℕ) := by
        simp [derivY, Polynomial.coeff_derivative]
      have hne : f₀.coeff (b + 1) ≠ 0 := fun h0 =>
        Polynomial.mem_support_iff.mp hb (by rw [hc_eq, h0, zero_mul])
      have hsup := Finset.le_sup (f := fun j => (f₀.coeff j).natDegree + j)
        (Polynomial.mem_support_iff.mpr hne)
      change (f₀.coeff (b + 1)).natDegree + (b + 1) ≤ totalDeg f₀ at hsup
      have hdeg_le : ((derivY f₀).coeff b).natDegree ≤ (f₀.coeff (b + 1)).natDegree := by
        rw [hc_eq]; exact (Polynomial.natDegree_mul_le).trans (by simp)
      omega
    have hdy_H : ∀ b a : ℕ, |((derivY f₀).coeff b).coeff a| ≤ d * H_f := by
      intro b a
      have hc_eq : ((derivY f₀).coeff b).coeff a = (f₀.coeff (b + 1)).coeff a * ((b + 1 : ℕ) : ℤ) := by
        have h1 : (derivY f₀).coeff b = f₀.coeff (b + 1) * Polynomial.C ((b + 1 : ℕ) : ℤ) := by
          unfold derivY; rw [Polynomial.coeff_derivative]
          congr 1; exact ((Polynomial.C_eq_natCast (b + 1)).trans (Nat.cast_add_one b)).symm
        rw [h1, Polynomial.coeff_mul_C]
      rw [hc_eq, abs_mul]
      by_cases hb : b + 1 ≤ f₀.natDegree
      · have h1 := hf₀_H (b + 1) a
        have h2 : |((b + 1 : ℕ) : ℤ)| ≤ (d : ℤ) := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show b + 1 ≤ d by omega)
        calc |(f₀.coeff (b + 1)).coeff a| * |((b + 1 : ℕ) : ℤ)|
            ≤ (H_f : ℤ) * (d : ℤ) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((d * H_f : ℕ) : ℤ) := by push_cast; ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f₀.natDegree < b + 1)]
        simp; positivity
    let Ψ : Polynomial ℤ := f₀.leadingCoeff * Polynomial.resultant f₀ (derivY f₀)
    have hlc_ne : f₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hf₀_deg)
    have hres_dy_ne : Polynomial.resultant f₀ (derivY f₀) ≠ 0 :=
      resultant_deriv_ne_zero_of_irred hf₀_irr (by omega)
    have hΨ_ne : Ψ ≠ 0 := mul_ne_zero hlc_ne hres_dy_ne
    have hΨ_deg : Ψ.natDegree ≤ 2 * d ^ 2 + d := by
      have h1 : f₀.leadingCoeff.natDegree ≤ d :=
        (coeff_natDegree_le_totalDeg f₀ f₀.natDegree).trans hf₀_td
      have h2 : (Polynomial.resultant f₀ (derivY f₀)).natDegree ≤ 2 * d ^ 2 := by
        have := natDegree_resultant_le f₀ (derivY f₀) f₀.natDegree (derivY f₀).natDegree
        have h3 : (derivY f₀).natDegree ≤ d := (natDegree_le_totalDeg _).trans hdy_td
        nlinarith
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hΨ_bd : ∀ x : ℤ, |x| ≤ X → |Ψ.eval x| ≤ ((A_d : ℤ) * (X : ℤ) ^ K₁) := by
      intro x hx
      rw [Polynomial.eval_mul, abs_mul]
      have hlc_bd : |f₀.leadingCoeff.eval x| ≤ ((d + 1) * H_f : ℕ) * (X : ℤ) ^ d := by
        rw [Polynomial.eval_eq_sum_range]
        calc |∑ a ∈ Finset.range (f₀.leadingCoeff.natDegree + 1), f₀.leadingCoeff.coeff a * x ^ a|
            ≤ ∑ a ∈ Finset.range (f₀.leadingCoeff.natDegree + 1), |f₀.leadingCoeff.coeff a * x ^ a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ Finset.range (f₀.leadingCoeff.natDegree + 1), (H_f : ℤ) * (X : ℤ) ^ d := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [abs_mul, abs_pow]
              have hdeg : a ≤ d := by
                have ha_lt := Finset.mem_range.mp ha
                have hlc_d : f₀.leadingCoeff.natDegree ≤ d :=
                  (coeff_natDegree_le_totalDeg f₀ f₀.natDegree).trans hf₀_td
                omega
              exact mul_le_mul (hf₀_H f₀.natDegree a)
                ((pow_le_pow_left₀ (abs_nonneg x) hx a).trans (pow_le_pow_right₀ (by exact_mod_cast hX) hdeg))
                (by positivity) (by positivity)
          _ = ((f₀.leadingCoeff.natDegree + 1 : ℕ) : ℤ) * ((H_f : ℤ) * (X : ℤ) ^ d) := by simp
          _ ≤ (((d + 1) * H_f : ℕ) : ℤ) * (X : ℤ) ^ d := by
              have h1 : f₀.leadingCoeff.natDegree ≤ d :=
                (coeff_natDegree_le_totalDeg f₀ f₀.natDegree).trans hf₀_td
              push_cast; have : (0 : ℤ) ≤ (H_f : ℤ) * (X : ℤ) ^ d := by positivity
              nlinarith
      have hres_bd := abs_eval_resultant_le f₀ (derivY f₀) f₀.natDegree (derivY f₀).natDegree
        H_f (d * H_f) X hX hf₀_H hdy_H hx
      have hdy_deg_le : (derivY f₀).natDegree ≤ d := (natDegree_le_totalDeg _).trans hdy_td
      have hres_bd' : |(Polynomial.resultant f₀ (derivY f₀)).eval x| ≤
          (((2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d : ℕ) : ℤ) *
          (X : ℤ) ^ (2 * d * d) := by
        have hfac_le : (f₀.natDegree + (derivY f₀).natDegree).factorial ≤ (2 * d).factorial :=
          Nat.factorial_le (by omega)
        have hb1 : ((totalDeg (derivY f₀) + 1) * (d * H_f) * X ^ totalDeg (derivY f₀)) ^ f₀.natDegree ≤
            ((d + 1) * d * H_f * X ^ d) ^ d := by
          have hbase : (totalDeg (derivY f₀) + 1) * (d * H_f) * X ^ totalDeg (derivY f₀) ≤
              (d + 1) * d * H_f * X ^ d := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hX hdy_td)
            rw [mul_assoc]
            exact Nat.mul_le_mul_right (d * H_f) (Nat.add_le_add_right hdy_td 1)
          have h1pos : 1 ≤ (d + 1) * d * H_f * X ^ d :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
              (Nat.mul_pos (Nat.factorial_pos _) (Nat.one_le_pow _ _ hX)))
              (Nat.one_le_pow _ _ hX)
          exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right h1pos hf₀_deg_le)
        have hb2 : ((totalDeg f₀ + 1) * H_f * X ^ totalDeg f₀) ^ (derivY f₀).natDegree ≤
            ((d + 1) * H_f * X ^ d) ^ d := by
          have hbase : (totalDeg f₀ + 1) * H_f * X ^ totalDeg f₀ ≤ (d + 1) * H_f * X ^ d := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hX hf₀_td)
            exact Nat.mul_le_mul_right _ (by omega)
          have h1pos : 1 ≤ (d + 1) * H_f * X ^ d :=
            Nat.mul_pos (Nat.mul_pos (by omega)
              (Nat.mul_pos (Nat.factorial_pos _) (Nat.one_le_pow _ _ hX)))
              (Nat.one_le_pow _ _ hX)
          exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right h1pos hdy_deg_le)
        have hnat : (f₀.natDegree + (derivY f₀).natDegree).factorial *
            ((totalDeg (derivY f₀) + 1) * (d * H_f) * X ^ totalDeg (derivY f₀)) ^ f₀.natDegree *
            ((totalDeg f₀ + 1) * H_f * X ^ totalDeg f₀) ^ (derivY f₀).natDegree ≤
            (2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d * X ^ (2 * d * d) := by
          calc _ ≤ (2 * d).factorial * ((d + 1) * d * H_f * X ^ d) ^ d *
                  ((d + 1) * H_f * X ^ d) ^ d :=
                Nat.mul_le_mul (Nat.mul_le_mul hfac_le hb1) hb2
            _ = (2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d * X ^ (2 * d * d) := by
                have hA : ((d + 1) * d * H_f * X ^ d) ^ d = ((d + 1) * d * H_f) ^ d * X ^ (d * d) := by
                  rw [mul_pow, ← pow_mul]
                have hB : ((d + 1) * H_f * X ^ d) ^ d = ((d + 1) * H_f) ^ d * X ^ (d * d) := by
                  rw [mul_pow, ← pow_mul]
                rw [hA, hB]
                calc (2 * d).factorial * (((d + 1) * d * H_f) ^ d * X ^ (d * d)) *
                      (((d + 1) * H_f) ^ d * X ^ (d * d))
                    = (2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d *
                      (X ^ (d * d) * X ^ (d * d)) := by ring
                  _ = _ := by rw [← pow_add]; congr 2; ring
        have hcast_bd : |(Polynomial.resultant f₀ (derivY f₀)).eval x| ≤
            (((f₀.natDegree + (derivY f₀).natDegree).factorial *
              ((totalDeg (derivY f₀) + 1) * (d * H_f) * X ^ totalDeg (derivY f₀)) ^ f₀.natDegree *
              ((totalDeg f₀ + 1) * H_f * X ^ totalDeg f₀) ^ (derivY f₀).natDegree : ℕ) : ℤ) := by
          push_cast; simpa [mul_assoc] using hres_bd
        exact hcast_bd.trans (by exact_mod_cast hnat)
      calc |f₀.leadingCoeff.eval x| * |(Polynomial.resultant f₀ (derivY f₀)).eval x|
          ≤ ((((d + 1) * H_f : ℕ) : ℤ) * (X : ℤ) ^ d) *
            ((((2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d : ℕ) : ℤ) *
              (X : ℤ) ^ (2 * d * d)) :=
            mul_le_mul hlc_bd hres_bd' (by positivity) (by positivity)
        _ = (A_d : ℤ) * (X : ℤ) ^ K₁ := by
            have hnat : ((d + 1) * H_f * ((2 * d).factorial * ((d + 1) * d * H_f) ^ d *
                ((d + 1) * H_f) ^ d)) * (X ^ d * X ^ (2 * d * d)) = A_d * X ^ K₁ := by
              set F0 := ((d + 1) ^ 2).factorial
              set E0 := d * (d + 1) ^ 2
              have hHf : H_f = F0 * X ^ E0 := rfl
              rw [hHf]
              have h1 : ((d + 1) * d * (F0 * X ^ E0)) ^ d = ((d + 1) * d * F0) ^ d * X ^ (E0 * d) := by
                rw [← mul_assoc, mul_pow, ← pow_mul]
              have h2 : ((d + 1) * (F0 * X ^ E0)) ^ d = ((d + 1) * F0) ^ d * X ^ (E0 * d) := by
                rw [← mul_assoc, mul_pow, ← pow_mul]
              rw [h1, h2]
              have hpow : X ^ E0 * X ^ (E0 * d) * X ^ (E0 * d) * (X ^ d * X ^ (2 * d * d)) = X ^ K₁ := by
                rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
                congr 1; dsimp [K₁, E0]; ring
              change (d + 1) * (F0 * X ^ E0) * ((2 * d).factorial * (((d + 1) * d * F0) ^ d * X ^ (E0 * d)) *
                (((d + 1) * F0) ^ d * X ^ (E0 * d))) * (X ^ d * X ^ (2 * d * d)) =
                (d + 1) * F0 * (2 * d).factorial * ((d + 1) * d * F0) ^ d * ((d + 1) * F0) ^ d * X ^ K₁
              calc _ = ((d + 1) * F0 * (2 * d).factorial * ((d + 1) * d * F0) ^ d * ((d + 1) * F0) ^ d) *
                    (X ^ E0 * X ^ (E0 * d) * X ^ (E0 * d) * (X ^ d * X ^ (2 * d * d))) := by ring
                _ = _ := by rw [hpow]
            calc ((((d + 1) * H_f : ℕ) : ℤ) * (X : ℤ) ^ d) *
                  ((((2 * d).factorial * ((d + 1) * d * H_f) ^ d * ((d + 1) * H_f) ^ d : ℕ) : ℤ) *
                    (X : ℤ) ^ (2 * d * d))
                = (((((d + 1) * H_f * ((2 * d).factorial * ((d + 1) * d * H_f) ^ d *
                    ((d + 1) * H_f) ^ d)) * (X ^ d * X ^ (2 * d * d))) : ℕ) : ℤ) := by
                    push_cast; ring
              _ = ((A_d * X ^ K₁ : ℕ) : ℤ) := by rw [hnat]
              _ = (A_d : ℤ) * (X : ℤ) ^ K₁ := by push_cast; rfl
    -- Step 2: Split `S` into `S_sing` (`Ψ(x) = 0`) and `S_smooth` (`Ψ(x) ≠ 0`).
    let S_sing := S.filter fun p => Ψ.eval p.1 = 0
    let S_smooth := S.filter fun p => Ψ.eval p.1 ≠ 0
    have hsplit : S.card = S_sing.card + S_smooth.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => Ψ.eval p.1 = 0)).symm
    have hsing_le : S_sing.card ≤ (2 * d ^ 2 + d) * d := by
      let xs := S_sing.image Prod.fst
      have hxs_le : xs.card ≤ Ψ.natDegree := by
        let xsQ : Finset ℚ := xs.image (Int.cast (R := ℚ))
        rw [(Finset.card_image_of_injective xs (Int.cast_injective (α := ℚ))).symm]
        let ΨQ : Polynomial ℚ := Ψ.map (Int.castRingHom ℚ)
        have hΨQ_ne : ΨQ ≠ 0 := fun h0 =>
          hΨ_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [ΨQ] using h0))
        have hsub : xsQ ⊆ ΨQ.roots.toFinset := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hΨQ_ne]
          simp [ΨQ, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast,
            (Finset.mem_filter.mp hp).2]
        calc xsQ.card ≤ ΨQ.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ ΨQ.roots.card := Multiset.toFinset_card_le _
          _ ≤ ΨQ.natDegree := Polynomial.card_roots' ΨQ
          _ = Ψ.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective Ψ
      have hpart : S_sing.card = ∑ x ∈ xs, (S_sing.filter (fun p => p.1 = x)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; constructor
          · intro hp; exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image_of_mem _ hp,
              Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
          · intro hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
        · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      calc ∑ x ∈ xs, (S_sing.filter (fun p => p.1 = x)).card
          ≤ ∑ _x ∈ xs, f₀.natDegree := Finset.sum_le_sum fun x _ =>
            card_fiber_le_natDegree S_sing f₀ hf₀_irr (by omega) x
              (fun p hp => hS₀ p (Finset.mem_filter.mp hp).1)
        _ = xs.card * f₀.natDegree := by simp
        _ ≤ (2 * d ^ 2 + d) * d := Nat.mul_le_mul (hxs_le.trans hΨ_deg) hf₀_deg_le
    -- Step 3: Smooth prime family in `(Q, 2 ^ S_primes * Q]`.
    let Q : ℕ := Nat.ceil ((X : ℝ) ^ (51 / 100 : ℝ))
    have hQ_ge_rpow : (X : ℝ) ^ (51 / 100 : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
    have hQ_pos : 1 ≤ Q := by
      have : (1 : ℝ) ≤ (Q : ℝ) := hXr_pow.trans hQ_ge_rpow
      exact_mod_cast this
    have hQ_le : (Q : ℝ) ≤ 2 * (X : ℝ) ^ (51 / 100 : ℝ) := by
      have h1 : (Q : ℝ) < (X : ℝ) ^ (51 / 100 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    obtain ⟨q, hqp, hqmono, hqbd⟩ := exists_primes_in_range Q S_primes hQ_pos
    have hAd_lt_QS : (A_d : ℤ) * (X : ℤ) ^ K₁ < (Q : ℤ) ^ S_primes := by
      have h1 : (A_d : ℝ) * (X : ℝ) ^ K₁ < (X : ℝ) ^ (K₁ + 1) := by
        rw [pow_succ']
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hX_gt_A) (by positivity)
      have h2 : (X : ℝ) ^ (K₁ + 1) ≤ (Q : ℝ) ^ S_primes := by
        calc (X : ℝ) ^ (K₁ + 1)
            = (X : ℝ) ^ ((K₁ + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (X : ℝ) ^ ((51 / 100 : ℝ) * (S_primes : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hX1r ?_
              have : (100 : ℝ) * ((K₁ : ℝ) + 1) ≤ 51 * (S_primes : ℝ) := by
                have hnat : 100 * (K₁ + 1) ≤ 51 * S_primes := by dsimp [S_primes]; omega
                exact_mod_cast hnat
              push_cast; linarith
          _ = ((X : ℝ) ^ (51 / 100 : ℝ)) ^ (S_primes : ℝ) := Real.rpow_mul (by positivity) _ _
          _ = ((X : ℝ) ^ (51 / 100 : ℝ)) ^ S_primes := Real.rpow_natCast _ _
          _ ≤ (Q : ℝ) ^ S_primes := pow_le_pow_left₀ (by positivity) hQ_ge_rpow S_primes
      have h3 : ((A_d : ℤ) * (X : ℤ) ^ K₁ : ℝ) < ((Q : ℤ) ^ S_primes : ℝ) := by
        push_cast; exact h1.trans_le h2
      exact_mod_cast h3
    -- Monomial index set `J = {(a, b) | b < f₀.natDegree ∧ a + b ≤ D_1d}`.
    let J : Finset (ℕ × ℕ) :=
      (Finset.range (D_1d + 1) ×ˢ Finset.range f₀.natDegree).filter fun ab => ab.1 + ab.2 ≤ D_1d
    let M : ℕ := J.card
    have hM_le : M ≤ M_max := by
      calc J.card ≤ (Finset.range (D_1d + 1) ×ˢ Finset.range f₀.natDegree).card :=
            Finset.card_filter_le _ _
        _ = (D_1d + 1) * f₀.natDegree := by simp [Finset.card_product]
        _ ≤ d * (D_1d + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hf₀_deg_le
    have hM_ge : 2 * (999 * d + 1) ≤ M := by
      let J_sub : Finset (ℕ × ℕ) := Finset.range (999 * d + 1) ×ˢ Finset.range 2
      have hsub : J_sub ⊆ J := fun ab hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        have ha := Finset.mem_range.mp h1
        have hb := Finset.mem_range.mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp [D_1d]; omega), Finset.mem_range.mpr (by omega)⟩,
          by dsimp [D_1d]; omega⟩
      calc 2 * (999 * d + 1) = J_sub.card := by simp [J_sub, Finset.card_product, mul_comm]
        _ ≤ J.card := Finset.card_le_card hsub
    have hM_pos : 1 ≤ M := by omega
    let sumDeg : ℕ := ∑ j ∈ J, (j.1 + j.2)
    have hsum_bound : 2 * sumDeg ≤ M * (D_1d + d) := by
      have hpart : J = (Finset.range f₀.natDegree).biUnion fun b =>
          (Finset.range (D_1d - b + 1)).image fun a => (a, b) := by
        ext ab; constructor
        · intro h
          obtain ⟨hp, hsum⟩ := Finset.mem_filter.mp h
          have hb := Finset.mem_range.mp (Finset.mem_product.mp hp).2
          exact Finset.mem_biUnion.mpr ⟨ab.2, Finset.mem_range.mpr hb,
            Finset.mem_image.mpr ⟨ab.1, Finset.mem_range.mpr (by omega), rfl⟩⟩
        · intro h
          rcases Finset.mem_biUnion.mp h with ⟨b, hb, ha⟩
          rcases Finset.mem_image.mp ha with ⟨a, ha', rfl⟩
          have hb' := Finset.mem_range.mp hb
          have ha'' := Finset.mem_range.mp ha'
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hb'⟩, by omega⟩
      have hdisj : (↑(Finset.range f₀.natDegree) : Set ℕ).PairwiseDisjoint
          fun b => (Finset.range (D_1d - b + 1)).image fun a => (a, b) := by
        intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun ab h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne (congr_arg Prod.snd (e1.trans e2.symm))
      have hsum_row : ∀ (D b : ℕ), b ≤ D →
          2 * ∑ a ∈ Finset.range (D - b + 1), (a + b) = (D - b + 1) * (D + b) := by
        intro D b hbD
        have h1 : 2 * ∑ a ∈ Finset.range (D - b + 1), a = (D - b + 1) * (D - b) := by
          have := Finset.sum_range_id_mul_two (D - b + 1)
          rw [Nat.add_sub_cancel] at this; rw [mul_comm]; exact this
        rw [Finset.sum_add_distrib, mul_add, h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hLHS : (D - b + 1) * (D - b) + 2 * ((D - b + 1) * b) =
            (D - b + 1) * ((D - b) + 2 * b) := by ring
        rw [hLHS]; congr 1; omega
      have hM_eq : M = ∑ b ∈ Finset.range f₀.natDegree, (D_1d - b + 1) := by
        dsimp [M]; conv_lhs => rw [hpart]
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.fst h), Finset.card_range]
      have hsum_eq : sumDeg = ∑ b ∈ Finset.range f₀.natDegree, ∑ a ∈ Finset.range (D_1d - b + 1), (a + b) := by
        dsimp [sumDeg]; conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => congr_arg Prod.fst h)]
      rw [hsum_eq, Finset.mul_sum, hM_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' := Finset.mem_range.mp hb
      rw [hsum_row D_1d b (by dsimp [D_1d]; omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    let s_M : ℕ := M * (M - 1) / 2
    have h2s_M : 2 * s_M = M * (M - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
    have hs_M_pos : 1 ≤ s_M := by
      have : 2 ≤ M * (M - 1) := Nat.mul_le_mul (by omega : 2 ≤ M) (by omega : 1 ≤ M - 1)
      omega
    have hdet_ineq : ∀ i : Fin S_primes,
        (M.factorial : ℤ) * (X : ℤ) ^ sumDeg < (q i : ℤ) ^ s_M := by
      intro i
      have hm1 : 1998 * d ≤ M - 1 := by
        have hstep : 1998 * d + 1 ≤ M :=
          (Nat.add_le_add_left (by norm_num : 1 ≤ 2) (1998 * d)).trans
            (by rw [show 1998 * d + 2 = 2 * (999 * d + 1) by ring]; exact hM_ge)
        exact Nat.le_sub_of_add_le hstep
      have hgap : 100 * sumDeg + 100 ≤ 51 * s_M :=
        curve_exponent_gap d D_1d M sumDeg s_M hd hM_pos hsum_bound rfl h2s_M hm1
      have hM_fac_lt : (M.factorial : ℝ) < (X : ℝ) := by
        exact_mod_cast (Nat.factorial_le hM_le).trans_lt hX_gt_M
      have h1 : (M.factorial : ℝ) * (X : ℝ) ^ sumDeg < (X : ℝ) ^ (sumDeg + 1) := by
        rw [pow_succ']
        exact mul_lt_mul_of_pos_right hM_fac_lt (by positivity)
      have h2 : (X : ℝ) ^ (sumDeg + 1) ≤ (q i : ℝ) ^ s_M := by
        calc (X : ℝ) ^ (sumDeg + 1)
            = (X : ℝ) ^ ((sumDeg + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (X : ℝ) ^ ((51 / 100 : ℝ) * (s_M : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hX1r ?_
              have : (100 : ℝ) * (sumDeg : ℝ) + 100 ≤ 51 * (s_M : ℝ) := by exact_mod_cast hgap
              push_cast; linarith
          _ = ((X : ℝ) ^ (51 / 100 : ℝ)) ^ s_M := by
              rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
          _ ≤ (Q : ℝ) ^ s_M := pow_le_pow_left₀ (by positivity) hQ_ge_rpow s_M
          _ ≤ (q i : ℝ) ^ s_M := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hqbd i).1.le) s_M
      have h3 : ((M.factorial : ℤ) * (X : ℤ) ^ sumDeg : ℝ) < ((q i : ℤ) ^ s_M : ℝ) := by
        push_cast; linarith
      exact_mod_cast h3
    -- Assign each smooth point to a prime `i : Fin S_primes` with `q i ∤ Ψ.eval p.1`.
    have hassign : ∀ p ∈ S_smooth, ∃ i : Fin S_primes, ¬ (q i : ℤ) ∣ Ψ.eval p.1 := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hΨ0 : Ψ.eval p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      exact exists_prime_not_dvd hqp hqmono (fun i => (hqbd i).1) hΨ0
        ((hΨ_bd p.1 (hS p hpS).2.1).trans_lt hAd_lt_QS)
    let bucket (i : Fin S_primes) : Finset (ℤ × ℤ) :=
      S_smooth.filter fun p => ¬ (q i : ℤ) ∣ Ψ.eval p.1
    have hcov : S_smooth.card ≤ ∑ i : Fin S_primes, (bucket i).card := by
      refine (Finset.card_le_card (t := Finset.univ.biUnion bucket) fun p hp => ?_).trans
        (Finset.card_biUnion_le)
      obtain ⟨i, hi⟩ := hassign p hp
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
    -- Bound each bucket by `q i * d * (2000 * d ^ 3)`.
    have hbucket_le : ∀ i : Fin S_primes, (bucket i).card ≤ q i * d * (2000 * d ^ 3) := by
      intro i
      have : Fact (q i).Prime := ⟨hqp i⟩
      let modMap (p : ℤ × ℤ) : ZMod (q i) × ZMod (q i) := ((p.1 : ZMod (q i)), (p.2 : ZMod (q i)))
      let classes : Finset (ZMod (q i) × ZMod (q i)) := (bucket i).image modMap
      have hpart : (bucket i).card = ∑ c ∈ classes, ((bucket i).filter (fun p => modMap p = c)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; constructor
          · intro hp; exact Finset.mem_biUnion.mpr ⟨modMap p, Finset.mem_image_of_mem _ hp,
              Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
          · intro hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
        · intro c₁ _ c₂ _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Number of classes is `≤ q i * f₀.natDegree ≤ q i * d`.
      have hclasses_le : classes.card ≤ q i * d := by
        let xcls : Finset (ZMod (q i)) := classes.image Prod.fst
        have hx_le : xcls.card ≤ q i :=
          (Finset.card_le_univ xcls).trans (by simp [ZMod.card])
        have hcp : classes.card = ∑ x₀ ∈ xcls, (classes.filter (fun c => c.1 = x₀)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext c; constructor
            · intro hc; exact Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_image_of_mem _ hc,
                Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
            · intro hc; rcases Finset.mem_biUnion.mp hc with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
          · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun c h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcfib : ∀ x₀ ∈ xcls, (classes.filter (fun c => c.1 = x₀)).card ≤ f₀.natDegree := by
          intro x₀ hx₀
          rcases Finset.mem_image.mp hx₀ with ⟨c₀, hc₀, rfl⟩
          rcases Finset.mem_image.mp hc₀ with ⟨p₀, hp₀, rfl⟩
          have hΨ_ndvd : ¬ (q i : ℤ) ∣ Ψ.eval p₀.1 := (Finset.mem_filter.mp hp₀).2
          have hlc_ndvd : ¬ (q i : ℤ) ∣ f₀.leadingCoeff.eval p₀.1 := fun hd =>
            hΨ_ndvd (by rw [show Ψ.eval p₀.1 = f₀.leadingCoeff.eval p₀.1 * _ from Polynomial.eval_mul]; exact dvd_mul_of_dvd_left hd _)
          let evp : Polynomial ℤ →+* ZMod (q i) :=
            Polynomial.eval₂RingHom (Int.castRingHom (ZMod (q i))) (p₀.1 : ZMod (q i))
          let fmod : Polynomial (ZMod (q i)) := f₀.map evp
          have hfmod_ne : fmod ≠ 0 := by
            intro h0
            have hc0 : fmod.coeff f₀.natDegree = 0 := by rw [h0]; simp
            have heval0 : ((f₀.leadingCoeff.eval p₀.1 : ℤ) : ZMod (q i)) = 0 := by
              have h1 : fmod.coeff f₀.natDegree = evp f₀.leadingCoeff := by
                change (f₀.map evp).coeff f₀.natDegree = evp (f₀.coeff f₀.natDegree)
                exact Polynomial.coeff_map evp f₀.natDegree
              rw [h1] at hc0
              have h2 : evp f₀.leadingCoeff = ((f₀.leadingCoeff.eval p₀.1 : ℤ) : ZMod (q i)) := by
                change _ = Int.castRingHom (ZMod (q i)) (f₀.leadingCoeff.eval₂ (RingHom.id ℤ) p₀.1)
                rw [Polynomial.hom_eval₂]; rfl
              rwa [h2] at hc0
            exact hlc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heval0)
          let ys : Finset (ZMod (q i)) := (classes.filter (fun c => c.1 = (modMap p₀).1)).image Prod.snd
          have hcard_eq : (classes.filter (fun c => c.1 = (modMap p₀).1)).card = ys.card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro c₁ hc₁ c₂ hc₂ he
            exact Prod.ext ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm) he
          rw [hcard_eq]
          have hsub : ys ⊆ fmod.roots.toFinset := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨p, hp, hpc⟩
            have hpx : (p.1 : ZMod (q i)) = (p₀.1 : ZMod (q i)) := by
              have h1 := (Finset.mem_filter.mp hc).2
              rw [← hpc] at h1; exact h1
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hfmod_ne]
            have hf0 : evalBiv f₀ p.1 p.2 = 0 :=
              hS₀ p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            have hfmod0 : evalBiv f₀ (p₀.1 : ZMod (q i)) (p.2 : ZMod (q i)) = 0 := by
              rw [← hpx, ← evalBiv_intCast, hf0, Int.cast_zero]
            have heq_ev : fmod.eval (p.2 : ZMod (q i)) = evalBiv f₀ (p₀.1 : ZMod (q i)) (p.2 : ZMod (q i)) := by
              unfold fmod evalBiv; rw [Polynomial.eval_map]
            have hpy : c.2 = (p.2 : ZMod (q i)) := by rw [← hpc]
            rw [hpy]; exact heq_ev.trans hfmod0
          calc ys.card ≤ fmod.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ fmod.roots.card := Multiset.toFinset_card_le _
            _ ≤ fmod.natDegree := Polynomial.card_roots' fmod
            _ ≤ f₀.natDegree := Polynomial.natDegree_map_le
        rw [hcp]
        calc ∑ x₀ ∈ xcls, (classes.filter (fun c => c.1 = x₀)).card
            ≤ ∑ _x₀ ∈ xcls, f₀.natDegree := Finset.sum_le_sum hcfib
          _ = xcls.card * f₀.natDegree := by simp
          _ ≤ q i * d := Nat.mul_le_mul hx_le hf₀_deg_le
      -- Each residue class contains `≤ 2000 * d ^ 3` points by 1D determinant method.
      have hcls_pt_le : ∀ c ∈ classes, ((bucket i).filter (fun p => modMap p = c)).card ≤ 2000 * d ^ 3 := by
        intro c hc
        set C := (bucket i).filter (fun p => modMap p = c)
        rcases Finset.mem_image.mp hc with ⟨p₀, hp₀, rfl⟩
        have hΨ_ndvd : ¬ (q i : ℤ) ∣ Ψ.eval p₀.1 := (Finset.mem_filter.mp hp₀).2
        have hres_ndvd : ¬ (q i : ℤ) ∣ (Polynomial.resultant f₀ (derivY f₀)).eval p₀.1 := fun hd =>
          hΨ_ndvd (by rw [show Ψ.eval p₀.1 = _ * _ from Polynomial.eval_mul]; exact dvd_mul_of_dvd_right hd _)
        have hdy_ndvd : ¬ (q i : ℤ) ∣ evalBiv (derivY f₀) p₀.1 p₀.2 := by
          intro hd
          obtain ⟨A, B, _, _, hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f₀ (derivY f₀)
            (m := f₀.natDegree) (n := (derivY f₀).natDegree) le_rfl le_rfl (Or.inl (by omega))
          have h1 := congr_arg (fun h : Polynomial (Polynomial ℤ) => evalBiv h p₀.1 p₀.2) hAB
          have hf0 : evalBiv f₀ p₀.1 p₀.2 = 0 :=
            hS₀ p₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1
          have hLHS : evalBiv (f₀ * A + derivY f₀ * B) p₀.1 p₀.2 =
              evalBiv (derivY f₀) p₀.1 p₀.2 * evalBiv B p₀.1 p₀.2 := by
            unfold evalBiv at hf0 ⊢
            rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hf0,
              zero_mul, zero_add]
          have hRHS : evalBiv (Polynomial.C (Polynomial.resultant f₀ (derivY f₀))) p₀.1 p₀.2 =
              (Polynomial.resultant f₀ (derivY f₀)).eval p₀.1 := by unfold evalBiv; simp
          rw [hLHS, hRHS] at h1
          exact hres_ndvd (h1 ▸ dvd_mul_of_dvd_left hd _)
        have hroot0 : (q i : ℤ) ∣ evalBiv f₀ p₀.1 p₀.2 := by
          rw [hS₀ p₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1]; exact dvd_zero _
        obtain ⟨P, hP⟩ := exists_lift_1d (hqp i) hs_M_pos f₀ p₀.1 p₀.2 hroot0 hdy_ndvd
        let Emat : Matrix C J ℤ := fun p j => p.1.1 ^ j.1.1 * p.1.2 ^ j.1.2
        have hdet0 : ∀ r : J → C, (Matrix.of fun a b => Emat (r a) b).det = 0 := by
          intro r
          let A : Matrix J J ℤ := Matrix.of fun a b => Emat (r a) b
          let R := ZMod (q i ^ s_M)
          let u : J → Fin s_M → R := fun a t =>
            ((((r a).1.1 - p₀.1) / (q i : ℤ) : ℤ) : R) ^ t.1
          let B : Fin s_M → J → R := fun t j =>
            (((Polynomial.C (p₀.1 : R) + Polynomial.X) ^ j.1.1 * P ^ j.1.2).coeff t.1)
          have hred : ∀ a j : J, (A a j : R) =
              ∑ t : Fin s_M, ((q i : R) ^ t.1 * u a t) * B t j := by
            intro a j
            have hmemC : (r a).1 ∈ C := (r a).2
            have hmod : modMap (r a).1 = modMap p₀ := (Finset.mem_filter.mp hmemC).2
            have hdx : (q i : ℤ) ∣ (r a).1.1 - p₀.1 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
              exact congr_arg Prod.fst hmod
            have hdy : (q i : ℤ) ∣ (r a).1.2 - p₀.2 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
              exact congr_arg Prod.snd hmod
            have hzero : evalBiv f₀ (r a).1.1 (r a).1.2 = 0 :=
              hS₀ (r a).1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmemC).1).1).1
            let t₀ : R := (((r a).1.1 - p₀.1) / (q i : ℤ) : ℤ)
            have hx_eq : ((r a).1.1 : R) = (p₀.1 : R) + (q i : R) * t₀ := by
              have hz : (r a).1.1 = p₀.1 + (q i : ℤ) * (((r a).1.1 - p₀.1) / (q i : ℤ)) := by
                linarith [Int.mul_ediv_cancel' hdx]
              calc ((r a).1.1 : R) = ((p₀.1 + (q i : ℤ) * (((r a).1.1 - p₀.1) / (q i : ℤ)) : ℤ) : R) := by rw [← hz]
                _ = (p₀.1 : R) + (q i : R) * t₀ := by push_cast; rfl
            have hy_eq : ((r a).1.2 : R) =
                (P.eval ((q i : R) * t₀)) := by
              have hlift := hP (r a).1.1 (r a).1.2 hdx hdy hzero
              rw [hlift]
              have heval_trunc : P.eval ((q i : R) * t₀) =
                  ∑ k ∈ Finset.range s_M, P.coeff k * ((q i : R) * t₀) ^ k := by
                rw [Polynomial.eval_eq_sum_range]
                by_cases hle : P.natDegree + 1 ≤ s_M
                · exact Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => by
                    have : P.natDegree < k := by
                      simp only [Finset.mem_range] at hk hnot; omega
                    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]
                · symm
                  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
                  have hk_ge : s_M ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
                  have hq0 : (q i : R) ^ k = 0 := by
                    calc (q i : R) ^ k = (q i : R) ^ s_M * (q i : R) ^ (k - s_M) := by
                          rw [← pow_add]; congr 1; omega
                      _ = 0 := by
                          have : (q i : R) ^ s_M = ((q i ^ s_M : ℕ) : R) := by push_cast; rfl
                          rw [this, ZMod.natCast_self, zero_mul]
                  rw [mul_pow, hq0, zero_mul, mul_zero]
              rw [heval_trunc]
              refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]
            let Qj : Polynomial R := (Polynomial.C (p₀.1 : R) + Polynomial.X) ^ j.1.1 * P ^ j.1.2
            have hQj_ev : (A a j : R) = Qj.eval ((q i : R) * t₀) := by
              change (((r a).1.1 ^ j.1.1 * (r a).1.2 ^ j.1.2 : ℤ) : R) = _
              push_cast; rw [hx_eq, hy_eq]; simp [Qj]
            rw [hQj_ev, Polynomial.eval_eq_sum_range]
            have htrunc : ∑ k ∈ Finset.range (Qj.natDegree + 1), Qj.coeff k * ((q i : R) * t₀) ^ k =
                ∑ k ∈ Finset.range s_M, Qj.coeff k * ((q i : R) * t₀) ^ k := by
              by_cases hle : Qj.natDegree + 1 ≤ s_M
              · exact Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => by
                  simp only [Finset.mem_range] at hk hnot
                  simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Qj.natDegree < k)]
              · symm
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
                have hk_ge : s_M ≤ k := by simp only [Finset.mem_range] at hk hnot; omega
                have hq0 : (q i : R) ^ k = 0 := by
                  calc (q i : R) ^ k = (q i : R) ^ s_M * (q i : R) ^ (k - s_M) := by
                        rw [← pow_add]; congr 1; omega
                    _ = 0 := by
                        have : (q i : R) ^ s_M = ((q i ^ s_M : ℕ) : R) := by push_cast; rfl
                        rw [this, ZMod.natCast_self, zero_mul]
                rw [mul_pow, hq0, zero_mul, mul_zero]
            rw [htrunc, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [u, B, Qj, t₀]; rw [mul_pow]; ring
          have hdvd : (q i : ℤ) ^ s_M ∣ A.det :=
            pow_dvd_det_of_expansion (q i) s_M A Fin.val u B hred fun φ hφ => by
              have hcard : Fintype.card J = M := Fintype.card_coe J
              have hsum_ge : ∑ k ∈ Finset.range M, k ≤ ∑ a : J, (φ a).1 := by
                let img : Finset ℕ := Finset.univ.image fun a => (φ a).1
                have himg_card : img.card = M := by
                  rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => hφ (Fin.ext h)),
                    Finset.card_univ, hcard]
                have himg_sum : ∑ a : J, (φ a).1 = ∑ k ∈ img, k :=
                  (Finset.sum_image (f := id) (fun a₁ _ a₂ _ h => hφ (Fin.ext h))).symm
                rw [himg_sum]
                -- Any `M` distinct naturals have sum `≥ 0 + 1 + ... + (M - 1)`.
                have hmin : ∀ (s : Finset ℕ), s.card = M → ∑ k ∈ Finset.range M, k ≤ ∑ k ∈ s, k := by
                  clear hred hcard img himg_card himg_sum φ hφ
                  intro s hs
                  have hsub_le : ∀ n (t : Finset ℕ), t.card = n → ∑ k ∈ Finset.range n, k ≤ ∑ k ∈ t, k := by
                    intro n; induction n with
                    | zero => intro t _; simp
                    | succ n ih =>
                      intro t ht
                      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
                      let m := t.max' hne
                      have hm_mem : m ∈ t := Finset.max'_mem t hne
                      have hrest_card : (t.erase m).card = n := by
                        rw [Finset.card_erase_of_mem hm_mem, ht]; omega
                      have hm_ge : n ≤ m := by
                        by_contra hlt
                        have hsub : t ⊆ Finset.range n := fun k hk =>
                          Finset.mem_range.mpr ((Finset.le_max' t k hk).trans_lt (by omega))
                        have := Finset.card_le_card hsub; rw [Finset.card_range, ht] at this; omega
                      rw [Finset.sum_range_succ, add_comm, ← Finset.add_sum_erase t (fun k => k) hm_mem]
                      exact Nat.add_le_add hm_ge (ih (t.erase m) hrest_card)
                  exact hsub_le M s hs
                exact hmin img himg_card
              have htri : ∑ k ∈ Finset.range M, k = s_M := by
                have := Finset.sum_range_id_mul_two M
                dsimp [s_M]; rw [← this, Nat.mul_div_cancel _ (by norm_num)]
              omega
          have hA_bd : |A.det| ≤ (M.factorial : ℤ) * (X : ℤ) ^ sumDeg := by
            let colBd : J → ℕ := fun j => X ^ (j.1.1 + j.1.2)
            have hbd := abs_det_le_factorial_mul_prod_col A colBd fun a j => by
              have hmemS : (r a).1 ∈ S :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (r a).2).1).1).1
              have hx := (hS (r a).1 hmemS).2.1
              have hy := (hS (r a).1 hmemS).2.2
              dsimp [A, Emat, colBd]; rw [abs_mul, abs_pow, abs_pow]
              calc |(r a).1.1| ^ j.1.1 * |(r a).1.2| ^ j.1.2
                  ≤ (X : ℤ) ^ j.1.1 * (X : ℤ) ^ j.1.2 :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
                      (by positivity) (by positivity)
                _ = (X : ℤ) ^ (j.1.1 + j.1.2) := (pow_add _ _ _).symm
            have hprod : ∏ j : J, (colBd j : ℤ) = (X : ℤ) ^ sumDeg := by
              dsimp [colBd, sumDeg]; rw [Finset.prod_pow_eq_pow_sum]
              congr 1; exact Finset.sum_coe_sort J (fun j => j.1 + j.2)
            rw [Fintype.card_coe, hprod] at hbd; exact hbd
          by_contra hne
          have hle_n : ((q i : ℤ) ^ s_M).natAbs ≤ A.det.natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
          have hle : (q i : ℤ) ^ s_M ≤ |A.det| := by
            have h1 : (((q i : ℤ) ^ s_M).natAbs : ℤ) = (q i : ℤ) ^ s_M := by
              rw [Int.natCast_natAbs, abs_of_nonneg (by positivity)]
            have h2 : (A.det.natAbs : ℤ) = |A.det| := Int.natCast_natAbs A.det
            exact_mod_cast (h1 ▸ h2 ▸ (by exact_mod_cast hle_n : (((q i : ℤ) ^ s_M).natAbs : ℤ) ≤ A.det.natAbs))
          linarith [hdet_ineq i]
        obtain ⟨w, hw_ne, hw_ker⟩ := exists_nonzero_int_kernel Emat hdet0
        let g := polyOfSupport J w
        have hg_ne : g ≠ 0 := polyOfSupport_ne_zero hw_ne
        have hg_lt : g.natDegree < f₀.natDegree :=
          natDegree_polyOfSupport_lt (by omega) (fun j hj => Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).2) w
        have hg_td : totalDeg g ≤ D_1d :=
          totalDeg_polyOfSupport_le (fun j hj => (Finset.mem_filter.mp hj).2) w
        have hres_ne : Polynomial.resultant f₀ g ≠ 0 :=
          resultant_ne_zero_of_irred_lt hf₀_irr (by omega) hg_ne hg_lt
        have hg_zero : ∀ p ∈ C, evalBiv g p.1 p.2 = 0 := fun p hp => by
          rw [evalBiv_polyOfSupport]
          simpa [Emat, mul_comm, mul_left_comm, mul_assoc] using hw_ker ⟨p, hp⟩
        have hcard := card_common_zeros_le_res C f₀ g hf₀_irr (by omega) hres_ne fun p hp =>
          ⟨hS₀ p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
            hg_zero p hp⟩
        have hres_deg : (Polynomial.resultant f₀ g).natDegree ≤ d * D_1d + d * d := by
          have := natDegree_resultant_le f₀ g f₀.natDegree g.natDegree
          have hgd : g.natDegree ≤ d := by omega
          nlinarith
        exact hcard.trans (by dsimp [D_1d] at hres_deg; nlinarith)
      rw [hpart]
      calc ∑ c ∈ classes, ((bucket i).filter (fun p => modMap p = c)).card
          ≤ ∑ _c ∈ classes, (2000 * d ^ 3) := Finset.sum_le_sum hcls_pt_le
        _ = classes.card * (2000 * d ^ 3) := by simp
        _ ≤ q i * d * (2000 * d ^ 3) := Nat.mul_le_mul_right _ hclasses_le
    have hsmooth_le : (S_smooth.card : ℝ) ≤ C_smooth * (X : ℝ) ^ (51 / 100 : ℝ) := by
      have h1 : S_smooth.card ≤ S_primes * (2 ^ S_primes * Q * d * (2000 * d ^ 3)) := by
        refine hcov.trans ?_
        calc ∑ i : Fin S_primes, (bucket i).card
            ≤ ∑ _i : Fin S_primes, (2 ^ S_primes * Q * d * (2000 * d ^ 3)) :=
              Finset.sum_le_sum fun i _ =>
                (hbucket_le i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hqbd i).2))
          _ = S_primes * (2 ^ S_primes * Q * d * (2000 * d ^ 3)) := by simp
      calc (S_smooth.card : ℝ)
          ≤ ((S_primes * 2 ^ S_primes * d * (2000 * d ^ 3) : ℕ) : ℝ) * (Q : ℝ) := by
            have : (S_smooth.card : ℝ) ≤ ((S_primes * (2 ^ S_primes * Q * d * (2000 * d ^ 3)) : ℕ) : ℝ) := by
              exact_mod_cast h1
            push_cast at this ⊢; linarith
        _ ≤ ((S_primes * 2 ^ S_primes * d * (2000 * d ^ 3) : ℕ) : ℝ) * (2 * (X : ℝ) ^ (51 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hQ_le (by positivity)
        _ = C_smooth * (X : ℝ) ^ (51 / 100 : ℝ) := by dsimp [C_smooth]; push_cast; ring
    have hsing_r : (S_sing.card : ℝ) ≤ C_sing := by
      dsimp [C_sing]
      exact_mod_cast hsing_le.trans (Nat.le_add_right _ _)
    have : (S.card : ℝ) = (S_sing.card : ℝ) + (S_smooth.card : ℝ) := by exact_mod_cast hsplit
    have : 0 ≤ C_small := by positivity
    nlinarith

end JSP000388
