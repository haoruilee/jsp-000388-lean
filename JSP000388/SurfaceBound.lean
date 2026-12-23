module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import JSP000388.CurveBound

/-!
# Diagonal Fermat Surface Point-Count Bound (`k = 101`)

Proves:
1. `irred_biv_X_pow_sub_C_of_simple_root`: if `P ∈ ℚ[x]` has a simple root in `ℂ`, then
   `y ^ p - P(x)` is irreducible in `ℚ[x][y]` (by Eisenstein's criterion at `x - r` over `ℂ`).
2. `card_int_points_line_fermat_le`: uniform `O(X ^ (51/100))` bound on points of
   `x ^ 101 + y ^ 101 + z ^ 101 + c = 0` (`c ∉ ℤ ^ 101`) lying on any line `a x + b y + e = 0`.
3. `fermat_surface_irred`: `z ^ 101 + (x ^ 101 + y ^ 101 + c)` is irreducible in `ℚ[x][y][z]`
   for every `c ∈ ℤ \ {0}`.
4. `card_int_points_fermat_surface_le`: `∃ C, ∀ T ≥ 1`, the number of `t ∈ [-T, T]` such that
   `t ^ 101 - c = u ^ 101 - v ^ 101` has a solution `(u, v) ∈ ℤ ^ 2` is at most
   `C * T ^ (8585 / 10000)`.
-/

@[expose] public section

namespace JSP000388

open scoped BigOperators
open Polynomial Matrix

/-! ### 1. Irreducibility of `y ^ p - P(x)` via Eisenstein at a simple root in `ℂ` -/

/-- If `P : Polynomial ℚ` has a simple root in `ℂ`, then `y ^ p - P(x)` is irreducible in `ℚ[x][y]`
for every `p ≥ 2`. -/
theorem irred_biv_X_pow_sub_C_of_simple_root (p : ℕ) (hp : 2 ≤ p) (P : Polynomial ℚ)
    (hsimple : ∃ r : ℂ,
      (P.map (algebraMap ℚ ℂ)).eval r = 0 ∧
      (Polynomial.derivative (P.map (algebraMap ℚ ℂ))).eval r ≠ 0) :
    Irreducible (Polynomial.X ^ p - Polynomial.C P : Polynomial (Polynomial ℚ)) := by
  obtain ⟨r, hroot, hderiv⟩ := hsimple
  let Pℂ : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  let F : Polynomial (Polynomial ℚ) := Polynomial.X ^ p - Polynomial.C P
  let ι : Polynomial ℚ →+* Polynomial ℂ := Polynomial.mapRingHom (algebraMap ℚ ℂ)
  let Fℂ : Polynomial (Polynomial ℂ) := F.map ι
  have hFℂ_eq : Fℂ = Polynomial.X ^ p - Polynomial.C Pℂ := by
    simp [Fℂ, F, ι, Pℂ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hF_mon : F.Monic := Polynomial.monic_X_pow_sub_C P (by omega)
  have hFℂ_mon : Fℂ.Monic := by
    rw [hFℂ_eq]; exact Polynomial.monic_X_pow_sub_C Pℂ (by omega)
  have hFℂ_deg : Fℂ.degree = (p : WithBot ℕ) := by
    rw [hFℂ_eq]; exact Polynomial.degree_X_pow_sub_C (by omega) Pℂ
  have hFℂ_irr : Irreducible Fℂ := by
    let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X - Polynomial.C r}
    have hprime_el : Prime (Polynomial.X - Polynomial.C r : Polynomial ℂ) :=
      (Polynomial.irreducible_X_sub_C r).prime
    have hI_prime : I.IsPrime :=
      (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero r)).mpr hprime_el
    have hfl : Fℂ.leadingCoeff ∉ I := by
      rw [hFℂ_mon.leadingCoeff]
      exact fun h1 => hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    have hfP : ∀ n : ℕ, (n : WithBot ℕ) < Fℂ.degree → Fℂ.coeff n ∈ I := by
      intro n hn
      rw [hFℂ_deg] at hn
      have hn_lt : n < p := by exact_mod_cast hn
      rw [hFℂ_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by omega : n ≠ p), zero_sub]
      by_cases hn0 : n = 0
      · subst hn0
        rw [Polynomial.coeff_C_zero, neg_mem_iff, Ideal.mem_span_singleton]
        exact Polynomial.dvd_iff_isRoot.mpr hroot
      · rw [Polynomial.coeff_C_of_ne_zero hn0, neg_zero]; exact I.zero_mem
    have hfd0 : 0 < Fℂ.degree := by rw [hFℂ_deg]; exact_mod_cast (by omega : 0 < p)
    have h0 : Fℂ.coeff 0 ∉ I ^ 2 := by
      rw [hFℂ_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by omega : 0 ≠ p), zero_sub, Polynomial.coeff_C_zero, neg_mem_iff,
        show I ^ 2 = Ideal.span {(Polynomial.X - Polynomial.C r) ^ 2} by
          exact Ideal.span_singleton_pow _ 2,
        Ideal.mem_span_singleton]
      intro hdvd
      obtain ⟨Q, hQ⟩ := hdvd
      apply hderiv
      have hd := congr_arg Polynomial.derivative hQ
      simp only [pow_two, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hd
      rw [hd]
      simp [Polynomial.eval_add, Polynomial.eval_mul]
    exact Polynomial.irreducible_of_eisenstein_criterion hI_prime hfl hfP hfd0 h0 hFℂ_mon.isPrimitive
  -- Pull back irreducibility from `ℂ[x][y]` to `ℚ[x][y]`.
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (algebraMap ℚ ℂ).injective
  have hF_nd : F.natDegree = p :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_sub_C (by omega) P)
  refine ⟨fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hF_nd] at h0; omega, ?_⟩
  intro g h hFgh
  have hmap : Fℂ = g.map ι * h.map ι := by
    have h1 : F.map ι = (g * h).map ι := congr_arg (Polynomial.map ι) hFgh
    exact h1.trans (Polynomial.map_mul ι)
  rcases hFℂ_irr.isUnit_or_isUnit hmap with hg | hh
  · left
    have hgd0 : g.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hg
      rwa [Polynomial.natDegree_map_eq_of_injective hι_inj] at this
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgd0
    have hcoeff_u : IsUnit (ι (g.coeff 0)) := by
      have h1 : g.map ι = Polynomial.C (ι (g.coeff 0)) := by
        conv_lhs => rw [hgC]
        exact Polynomial.map_C ι
      rw [h1] at hg; exact Polynomial.isUnit_C.mp hg
    have hg0_deg : (g.coeff 0).natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hcoeff_u
      change ((g.coeff 0).map (algebraMap ℚ ℂ)).natDegree = 0 at h1
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    have hg0_ne : g.coeff 0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hcoeff_u; exact not_isUnit_zero hcoeff_u
    have hg0_eq : g.coeff 0 = Polynomial.C ((g.coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hg0_deg
    have hq_ne : (g.coeff 0).coeff 0 ≠ 0 := fun h0 => hg0_ne (by rw [hg0_eq, h0, map_zero])
    rw [hgC, hg0_eq]
    exact IsUnit.map Polynomial.C (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr hq_ne))
  · right
    have hhd0 : h.natDegree = 0 := by
      have := Polynomial.natDegree_eq_zero_of_isUnit hh
      rwa [Polynomial.natDegree_map_eq_of_injective hι_inj] at this
    have hhC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhd0
    have hcoeff_u : IsUnit (ι (h.coeff 0)) := by
      have h1 : h.map ι = Polynomial.C (ι (h.coeff 0)) := by
        conv_lhs => rw [hhC]
        exact Polynomial.map_C ι
      rw [h1] at hh; exact Polynomial.isUnit_C.mp hh
    have hh0_deg : (h.coeff 0).natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hcoeff_u
      change ((h.coeff 0).map (algebraMap ℚ ℂ)).natDegree = 0 at h1
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at h1
    have hh0_ne : h.coeff 0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hcoeff_u; exact not_isUnit_zero hcoeff_u
    have hh0_eq : h.coeff 0 = Polynomial.C ((h.coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hh0_deg
    have hq_ne : (h.coeff 0).coeff 0 ≠ 0 := fun h0 => hh0_ne (by rw [hh0_eq, h0, map_zero])
    rw [hhC, hh0_eq]
    exact IsUnit.map Polynomial.C (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr hq_ne))

/-- Auxiliary algebraic fact: on a double root of the parametrized Fermat line, `P''(r) ≠ 0`. -/
private lemma fermat_line_double_root_aux (a b c x₀ y₀ r u v : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u = x₀ - b * r) (hv : v = y₀ + a * r)
    (heq1 : u ^ 101 + v ^ 101 + c = 0)
    (heq2 : b * u ^ 100 = a * v ^ 100) :
    b ^ 2 * u ^ 99 + a ^ 2 * v ^ 99 ≠ 0 := by
  set U : ℂ := u ^ 99
  set V : ℂ := v ^ 99
  set D : ℂ := a * x₀ + b * y₀
  have hU1 : u ^ 100 = U * u := by dsimp [U]; ring
  have hV1 : v ^ 100 = V * v := by dsimp [V]; ring
  have hU2 : u ^ 101 = U * u * u := by dsimp [U]; ring
  have hV2 : v ^ 101 = V * v * v := by dsimp [V]; ring
  rw [hU2, hV2] at heq1
  rw [hU1, hV1] at heq2
  have hD_rel : a * u + b * v = D := by rw [hu, hv]; dsimp [D]; ring
  have hu_pow : (U * u) * D = -a * c := by
    linear_combination a * heq1 + v * heq2 - (U * u) * hD_rel
  have hv_pow : (V * v) * D = -b * c := by
    linear_combination b * heq1 - u * heq2 - (V * v) * hD_rel
  have hD_ne : D ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hu_pow
    exact mul_ne_zero (neg_ne_zero.mpr ha) hc hu_pow.symm
  have hv_ne : v ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hv_pow
    exact mul_ne_zero (neg_ne_zero.mpr hb) hc hv_pow.symm
  intro h3
  have hv100_ne : V * v ≠ 0 := by rw [← hV1]; exact pow_ne_zero 100 hv_ne
  exact mul_ne_zero (mul_ne_zero ha hv100_ne) hD_ne
    (by linear_combination u * v * h3 - b * v * heq2 - a * (V * v) * hD_rel)

/-- Auxiliary algebraic fact for the `a = b` case: any double root satisfies
`u.re = s / 2` and `u.im ^ 2 = |c / s| ^ (1/50) - (s / 2) ^ 2`. -/
private lemma fermat_line_eq_ab_aux (a c : ℂ) (x₀ y₀ : ℤ) (r u v : ℂ)
    (ha : a ≠ 0) (hs0 : ((x₀ + y₀ : ℤ) : ℝ) ≠ 0)
    (hu : u = (x₀ : ℂ) - a * r) (hv : v = (y₀ : ℂ) + a * r)
    (heq1 : u ^ 101 + v ^ 101 + c = 0)
    (heq2 : a * (-(u ^ 100) + v ^ 100) = 0) :
    u.re = ((x₀ + y₀ : ℤ) : ℝ) / 2 ∧
    u.im ^ 2 = (‖c‖ / |((x₀ + y₀ : ℤ) : ℝ)|) ^ (1 / 50 : ℝ) -
      (((x₀ + y₀ : ℤ) : ℝ) / 2) ^ 2 := by
  have hsum : u + v = ((x₀ + y₀ : ℤ) : ℂ) := by rw [hu, hv]; push_cast; ring
  have hpow_eq : u ^ 100 = v ^ 100 := by
    have h0 := (mul_eq_zero.mp heq2).resolve_left ha
    exact (eq_of_sub_eq_zero (by linear_combination -h0 : u ^ 100 - v ^ 100 = 0))
  have hnorm_eq : ‖u‖ = ‖v‖ := by
    have h100 : ‖u‖ ^ 100 = ‖v‖ ^ 100 := by rw [← norm_pow, ← norm_pow, hpow_eq]
    exact (pow_left_inj₀ (norm_nonneg u) (norm_nonneg v) (by norm_num : 100 ≠ 0)).mp h100
  have hv_eq : v = ((x₀ + y₀ : ℤ) : ℂ) - u := eq_sub_of_add_eq' hsum
  have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [hnorm_eq]
  rw [hv_eq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im, zero_sub] at hsq
  have hre : u.re = ((x₀ + y₀ : ℤ) : ℝ) / 2 := by
    have : (2 * ((x₀ + y₀ : ℤ) : ℝ)) * (u.re - ((x₀ + y₀ : ℤ) : ℝ) / 2) = 0 := by linarith
    have h2s : (2 * ((x₀ + y₀ : ℤ) : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hs0
    linarith [(mul_eq_zero.mp this).resolve_left h2s]
  have hnorm_u : ‖u‖ ^ 2 = (‖c‖ / |((x₀ + y₀ : ℤ) : ℝ)|) ^ (1 / 50 : ℝ) := by
    set U : ℂ := u ^ 100
    set V : ℂ := v ^ 100
    have hUV : U = V := hpow_eq
    have heq1' : U * u + V * v + c = 0 := by
      have : u ^ 101 = U * u := by dsimp [U]; ring
      have : v ^ 101 = V * v := by dsimp [V]; ring
      rw [← ‹u ^ 101 = U * u›, ‹V * v = v ^ 101›]; exact heq1
    have h1 : U * ((x₀ + y₀ : ℤ) : ℂ) = -c := by
      rw [← hsum]; linear_combination heq1' + v * hUV
    have h2 : ‖u‖ ^ 100 * |((x₀ + y₀ : ℤ) : ℝ)| = ‖c‖ := by
      have := congr_arg (‖·‖) h1
      rw [norm_mul, norm_pow, Complex.norm_intCast, norm_neg] at this
      exact this
    have h3 : ‖u‖ ^ 100 = ‖c‖ / |((x₀ + y₀ : ℤ) : ℝ)| :=
      (eq_div_iff (abs_ne_zero.mpr hs0)).mpr h2
    calc ‖u‖ ^ 2 = ((‖u‖ ^ 2) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast (‖u‖ ^ 2) 50, ← Real.rpow_mul (by positivity)]; norm_num
      _ = (‖u‖ ^ 100) ^ (1 / 50 : ℝ) := by congr 1; ring
      _ = (‖c‖ / |((x₀ + y₀ : ℤ) : ℝ)|) ^ (1 / 50 : ℝ) := by rw [h3]
  have him : u.im ^ 2 = (‖c‖ / |((x₀ + y₀ : ℤ) : ℝ)|) ^ (1 / 50 : ℝ) -
      (((x₀ + y₀ : ℤ) : ℝ) / 2) ^ 2 := by
    have h1 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, hnorm_u] at h1; linarith
  exact ⟨hre, him⟩

private lemma coeff_pow_101_of_natDegree_le_one (L : Polynomial ℂ) (hL : L.natDegree ≤ 1) :
    (L ^ 101).coeff 101 = (L.coeff 1) ^ 101 := by
  by_cases h1 : L.coeff 1 = 0
  · have hlt : L.natDegree < 1 := by
      by_contra hge
      have hd1 : L.natDegree = 1 := le_antisymm hL (not_lt.mp hge)
      have hL_ne : L ≠ 0 := fun h0 => Nat.zero_ne_one (by rw [← hd1, h0, Polynomial.natDegree_zero])
      exact Polynomial.leadingCoeff_ne_zero.mpr hL_ne (by rw [Polynomial.leadingCoeff, hd1]; exact h1)
    have hlt' : (L ^ 101).natDegree < 101 := by
      have hle := Polynomial.natDegree_pow_le (p := L) (n := 101)
      have h0 : L.natDegree = 0 := Nat.lt_one_iff.mp hlt
      rw [h0, mul_zero] at hle
      exact Nat.lt_of_le_of_lt hle (by decide)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt', h1, zero_pow (by decide)]
  · have hd1 : L.natDegree = 1 :=
      le_antisymm hL (Polynomial.le_natDegree_of_mem_supp 1 (Polynomial.mem_support_iff.mpr h1))
    have hpow_deg : (L ^ 101).natDegree = 101 := by rw [Polynomial.natDegree_pow, hd1, mul_one]
    calc (L ^ 101).coeff 101 = (L ^ 101).leadingCoeff := by rw [Polynomial.leadingCoeff, hpow_deg]
      _ = L.leadingCoeff ^ 101 := Polynomial.leadingCoeff_pow L 101
      _ = (L.coeff 1) ^ 101 := by rw [Polynomial.leadingCoeff, hd1]

private lemma coeff_100_linear_pow_101 (u v : ℂ) :
    ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ 101).coeff 100 = 101 * u * v ^ 100 := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single 1]
  · have ht : Polynomial.C u ^ 1 * (Polynomial.C v * Polynomial.X) ^ (101 - 1) *
        (Nat.choose 101 1 : Polynomial ℂ) =
        Polynomial.C (u * v ^ 100 * (Nat.choose 101 1 : ℂ)) * Polynomial.X ^ 100 := by
      simp only [pow_one, mul_pow, map_mul, map_pow, map_natCast]; norm_num; ring
    rw [ht, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]; norm_num; ring
  · intro m hm hne
    have hm_le : m ≤ 101 := by have := Finset.mem_range.mp hm; omega
    have ht : Polynomial.C u ^ m * (Polynomial.C v * Polynomial.X) ^ (101 - m) *
        (Nat.choose 101 m : Polynomial ℂ) =
        Polynomial.C (u ^ m * v ^ (101 - m) * (Nat.choose 101 m : ℂ)) *
          Polynomial.X ^ (101 - m) := by
      simp only [mul_pow, map_mul, map_pow, map_natCast]; ring
    rw [ht, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : 100 ≠ 101 - m)]
  · intro h; exact (h (Finset.mem_range.mpr (by norm_num))).elim

private lemma rootMultiplicity_eq_two_of_deriv (P : Polynomial ℂ) (r : ℂ) (hP : P ≠ 0)
    (hr : P.eval r = 0) (hd1 : (Polynomial.derivative P).eval r = 0)
    (hd2 : (Polynomial.derivative (Polynomial.derivative P)).eval r ≠ 0) :
    P.rootMultiplicity r = 2 := by
  have hge2 : 2 ≤ P.rootMultiplicity r := by
    by_contra hlt
    have hm1 : P.rootMultiplicity r = 1 := by
      have hpos : 0 < P.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hP).mpr hr
      omega
    have := Polynomial.derivative_rootMultiplicity_of_root (p := P) (t := r) hr
    rw [hm1] at this
    have hderiv_zero : Polynomial.derivative P = 0 :=
      (Polynomial.rootMultiplicity_eq_zero_iff.mp
        (by omega : (Polynomial.derivative P).rootMultiplicity r = 0)) hd1
    exact hd2 (by simp [hderiv_zero])
  have hle2 : P.rootMultiplicity r ≤ 2 := by
    by_contra hgt
    have h1 := Polynomial.derivative_rootMultiplicity_of_root (p := P) (t := r) hr
    have h2 := Polynomial.derivative_rootMultiplicity_of_root (p := Polynomial.derivative P) (t := r) hd1
    have hpos : 0 < (Polynomial.derivative (Polynomial.derivative P)).rootMultiplicity r := by omega
    exact hd2 ((Polynomial.rootMultiplicity_pos (fun h0 => hd2 (by simp [h0]))).mp hpos)
  omega

private lemma natDegree_fermat_line_le (L₁ L₂ : Polynomial ℂ) (c : ℂ)
    (h1 : L₁.natDegree ≤ 1) (h2 : L₂.natDegree ≤ 1) :
    (-(L₁ ^ 101 + L₂ ^ 101 + Polynomial.C c)).natDegree ≤ 101 := by
  rw [Polynomial.natDegree_neg]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 101))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_pow_le (p := L₁) (n := 101)).trans (by omega)
  · exact (Polynomial.natDegree_pow_le (p := L₂) (n := 101)).trans (by omega)

set_option maxHeartbeats 800000 in
/-- `P(t) = -((x₀ - b t)^101 + (y₀ + a t)^101 + c)` has a simple root in `ℂ`
whenever `a, b, x₀, y₀, c ∈ ℤ`, `c ∉ ℤ ^ 101`, `¬ (a = b ∧ x₀ + y₀ = 0)`, and `(a ≠ 0 ∨ b ≠ 0)`. -/
theorem exists_simple_root_fermat_line (x₀ y₀ a b c : ℤ)
    (hc_not_pow : ∀ m : ℤ, m ^ 101 ≠ c) (hab : a ≠ 0 ∨ b ≠ 0) (hndeg : ¬ (a = b ∧ x₀ + y₀ = 0)) :
    let P : Polynomial ℚ :=
      -((Polynomial.C (x₀ : ℚ) - Polynomial.C (b : ℚ) * Polynomial.X) ^ 101 +
        (Polynomial.C (y₀ : ℚ) + Polynomial.C (a : ℚ) * Polynomial.X) ^ 101 +
        Polynomial.C (c : ℚ))
    ∃ r : ℂ,
      (P.map (algebraMap ℚ ℂ)).eval r = 0 ∧
      (Polynomial.derivative (P.map (algebraMap ℚ ℂ))).eval r ≠ 0 := by
  intro P
  have hc : c ≠ 0 := fun h0 => hc_not_pow 0 (by simp [h0])
  have hc_not_neg : ∀ m : ℤ, m ^ 101 ≠ -c := fun m hm =>
    hc_not_pow (-m) (by have : (-m) ^ 101 = -(m ^ 101) := Odd.neg_pow (by decide) m; omega)
  let L₁ : Polynomial ℂ := Polynomial.C (x₀ : ℂ) - Polynomial.C (b : ℂ) * Polynomial.X
  let L₂ : Polynomial ℂ := Polynomial.C (y₀ : ℂ) + Polynomial.C (a : ℂ) * Polynomial.X
  let Pℂ : Polynomial ℂ := -(L₁ ^ 101 + L₂ ^ 101 + Polynomial.C (c : ℂ))
  have hmap_eq : P.map (algebraMap ℚ ℂ) = Pℂ := by
    simp [P, Pℂ, L₁, L₂, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  change ∃ r : ℂ, (P.map (algebraMap ℚ ℂ)).eval r = 0 ∧
    (Polynomial.derivative (P.map (algebraMap ℚ ℂ))).eval r ≠ 0
  rw [hmap_eq]
  have hP_eval : ∀ r : ℂ, Pℂ.eval r = -((x₀ - b * r) ^ 101 + (y₀ + a * r) ^ 101 + c) := by
    intro r; simp [Pℂ, L₁, L₂]
  have hderiv_pow : ∀ (L : Polynomial ℂ) (k : ℕ),
      Polynomial.derivative (L ^ (k + 1)) = Polynomial.C ((k + 1 : ℕ) : ℂ) * L ^ k * Polynomial.derivative L := by
    intro L k
    rw [Polynomial.derivative_pow]
    simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
  have hdL1 : Polynomial.derivative L₁ = -Polynomial.C (b : ℂ) := by
    simp [L₁, Polynomial.derivative_sub, Polynomial.derivative_mul]
  have hdL2 : Polynomial.derivative L₂ = Polynomial.C (a : ℂ) := by
    simp [L₂, Polynomial.derivative_add, Polynomial.derivative_mul]
  have hP_d1_eval : ∀ r : ℂ, (Polynomial.derivative Pℂ).eval r =
      -(101 : ℂ) * (-((b : ℂ) * ((x₀ : ℂ) - b * r) ^ 100) + (a : ℂ) * ((y₀ : ℂ) + a * r) ^ 100) := by
    intro r
    have h1 : Polynomial.derivative Pℂ =
        -(Polynomial.C (101 : ℂ) * L₁ ^ 100 * (-Polynomial.C (b : ℂ)) +
          Polynomial.C (101 : ℂ) * L₂ ^ 100 * Polynomial.C (a : ℂ)) := by
      change Polynomial.derivative (-(L₁ ^ 101 + L₂ ^ 101 + Polynomial.C (c : ℂ))) = _
      rw [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_C, add_zero, hderiv_pow L₁ 100, hderiv_pow L₂ 100, hdL1, hdL2]
      norm_num
    rw [h1]
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, L₁, L₂, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  have hP_d2_eval : ∀ r : ℂ, (Polynomial.derivative (Polynomial.derivative Pℂ)).eval r =
      -(10100 : ℂ) * ((b : ℂ) ^ 2 * ((x₀ : ℂ) - b * r) ^ 99 + (a : ℂ) ^ 2 * ((y₀ : ℂ) + a * r) ^ 99) := by
    intro r
    have h1 : Polynomial.derivative Pℂ =
        -(Polynomial.C (101 : ℂ) * L₁ ^ 100 * (-Polynomial.C (b : ℂ)) +
          Polynomial.C (101 : ℂ) * L₂ ^ 100 * Polynomial.C (a : ℂ)) := by
      change Polynomial.derivative (-(L₁ ^ 101 + L₂ ^ 101 + Polynomial.C (c : ℂ))) = _
      rw [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_C, add_zero, hderiv_pow L₁ 100, hderiv_pow L₂ 100, hdL1, hdL2]
      norm_num
    have h2 : Polynomial.derivative (Polynomial.derivative Pℂ) =
        -(Polynomial.C (101 : ℂ) * (Polynomial.C (100 : ℂ) * L₁ ^ 99 * (-Polynomial.C (b : ℂ))) *
            (-Polynomial.C (b : ℂ)) +
          Polynomial.C (101 : ℂ) * (Polynomial.C (100 : ℂ) * L₂ ^ 99 * Polynomial.C (a : ℂ)) *
            Polynomial.C (a : ℂ)) := by
      simp only [h1, Polynomial.derivative_neg, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, mul_zero, add_zero, neg_zero,
        hderiv_pow L₁ 99, hderiv_pow L₂ 99, hdL1, hdL2]
      norm_num
    rw [h2]
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, L₁, L₂, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  -- Degree of `Pℂ`: `101` if `a ≠ b`, `100` if `a = b`.
  have hlead_101 : Pℂ.coeff 101 = -(((a : ℂ) ^ 101) - ((b : ℂ) ^ 101)) := by
    have hc1 : L₁.coeff 1 = -(b : ℂ) := by
      rw [show L₁ = Polynomial.C (x₀ : ℂ) - Polynomial.C (b : ℂ) * Polynomial.X from rfl,
        Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by norm_num),
        zero_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    have hc2 : L₂.coeff 1 = (a : ℂ) := by
      rw [show L₂ = Polynomial.C (y₀ : ℂ) + Polynomial.C (a : ℂ) * Polynomial.X from rfl,
        Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num),
        zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    have hL1_deg : L₁.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hL2_deg : L₂.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    simp only [Pℂ, Polynomial.coeff_neg, Polynomial.coeff_add,
      Polynomial.coeff_C_of_ne_zero (by norm_num : (101 : ℕ) ≠ 0), add_zero,
      coeff_pow_101_of_natDegree_le_one L₁ hL1_deg,
      coeff_pow_101_of_natDegree_le_one L₂ hL2_deg, hc1, hc2]
    ring
  have hcoeff100_eq : ∀ (ha_eq : a = b),
      Pℂ.coeff 100 = -(101 * (a : ℂ) ^ 100 * (x₀ + y₀ : ℂ)) := by
    intro hab_eq
    subst hab_eq
    have h1 : L₁ = Polynomial.C (x₀ : ℂ) + Polynomial.C (-(a : ℂ)) * Polynomial.X := by
      simp [L₁]; ring
    have h2 : L₂ = Polynomial.C (y₀ : ℂ) + Polynomial.C (a : ℂ) * Polynomial.X := rfl
    rw [show Pℂ = -(L₁ ^ 101 + L₂ ^ 101 + Polynomial.C (c : ℂ)) from rfl,
      Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_of_ne_zero (by norm_num : (100 : ℕ) ≠ 0), add_zero,
      h1, h2, coeff_100_linear_pow_101, coeff_100_linear_pow_101]
    norm_num; ring
  have hP_deg_pos : 1 ≤ Pℂ.natDegree := by
    by_cases hab_eq : a = b
    · subst hab_eq
      have ha0 : a ≠ 0 := by rcases hab with h | h <;> exact h
      have hs0 : x₀ + y₀ ≠ 0 := fun h => hndeg ⟨rfl, h⟩
      have hne : Pℂ.coeff 100 ≠ 0 := by
        rw [hcoeff100_eq rfl, neg_ne_zero]
        exact mul_ne_zero (mul_ne_zero (by norm_num : (101 : ℂ) ≠ 0)
          (pow_ne_zero 100 (Int.cast_ne_zero.mpr ha0))) (by
            rw [← Int.cast_add]; exact Int.cast_ne_zero.mpr hs0)
      exact (show (1 : ℕ) ≤ 100 by norm_num).trans
        (Polynomial.le_natDegree_of_mem_supp 100 (Polynomial.mem_support_iff.mpr hne))
    · have hne : Pℂ.coeff 101 ≠ 0 := by
        rw [hlead_101]
        intro h0
        have heq_r : (a : ℝ) ^ 101 = (b : ℝ) ^ 101 := by
          have : (a : ℂ) ^ 101 = (b : ℂ) ^ 101 := by linear_combination -h0
          exact_mod_cast this
        have heq_z : a = b := by
          have : (a : ℝ) = (b : ℝ) := (Odd.pow_injective (show Odd 101 from ⟨50, rfl⟩)) heq_r
          exact_mod_cast this
        exact hab_eq heq_z
      exact (show (1 : ℕ) ≤ 101 by norm_num).trans
        (Polynomial.le_natDegree_of_mem_supp 101 (Polynomial.mem_support_iff.mpr hne))
  have hP_ne : Pℂ ≠ 0 := fun h0 => by simp [h0] at hP_deg_pos
  -- Case 1: `a = 0` or `b = 0`.
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pℂ (by
      rw [Polynomial.degree_eq_natDegree hP_ne]; exact_mod_cast (by omega : Pℂ.natDegree ≠ 0))
    refine ⟨r, hr, ?_⟩
    rw [hP_d1_eval r]
    intro hd0
    have hL1_0 : (x₀ : ℂ) - (b : ℂ) * r = 0 := by
      have h1 : (b : ℂ) * ((x₀ : ℂ) - (b : ℂ) * r) ^ 100 = 0 := by
        simp only [Int.cast_zero, zero_mul, add_zero] at hd0
        exact neg_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left (by norm_num : -(101 : ℂ) ≠ 0))
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hbC)
    have hP0 := hP_eval r; rw [hr.eq_zero] at hP0
    simp only [Int.cast_zero, zero_mul, add_zero, hL1_0, zero_pow (by norm_num : 101 ≠ 0)] at hP0
    have hz : y₀ ^ 101 + c = 0 := by
      have hC : ((y₀ ^ 101 + c : ℤ) : ℂ) = 0 := by push_cast; linear_combination hP0
      exact_mod_cast hC
    exact hc_not_neg y₀ (by linarith)
  by_cases hb0 : b = 0
  · subst hb0
    have ha_ne : a ≠ 0 := ha0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pℂ (by
      rw [Polynomial.degree_eq_natDegree hP_ne]; exact_mod_cast (by omega : Pℂ.natDegree ≠ 0))
    refine ⟨r, hr, ?_⟩
    rw [hP_d1_eval r]
    intro hd0
    have hL2_0 : (y₀ : ℂ) + (a : ℂ) * r = 0 := by
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_add] at hd0
      have h1 : (a : ℂ) * ((y₀ : ℂ) + (a : ℂ) * r) ^ 100 = 0 :=
        (mul_eq_zero.mp hd0).resolve_left (by norm_num : -(101 : ℂ) ≠ 0)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (by exact_mod_cast ha_ne))
    have hP0 := hP_eval r; rw [hr.eq_zero] at hP0
    simp only [Int.cast_zero, zero_mul, sub_zero, hL2_0, zero_pow (by norm_num : 101 ≠ 0), add_zero] at hP0
    have hz : x₀ ^ 101 + c = 0 := by
      have hC : ((x₀ ^ 101 + c : ℤ) : ℂ) = 0 := by push_cast; linear_combination hP0
      exact_mod_cast hC
    exact hc_not_neg x₀ (by linarith)
  -- Case 2: `a ≠ 0` and `b ≠ 0`. Assume for contradiction every root has multiplicity `≥ 2`.
  by_contra hno
  push Not at hno
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  -- At any common root of `Pℂ` and `Pℂ'`, `Pℂ''(r) ≠ 0`.
  have hmult_le_2 : ∀ r ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity r = 2 := by
    intro r hr
    have hPr : Pℂ.eval r = 0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
    have hd1 : (Polynomial.derivative Pℂ).eval r = 0 := hno r hPr
    have heq1 : ((x₀ : ℂ) - b * r) ^ 101 + ((y₀ : ℂ) + a * r) ^ 101 + c = 0 := by
      have := hP_eval r; rw [hPr] at this; linear_combination this
    have heq2 : (b : ℂ) * ((x₀ : ℂ) - b * r) ^ 100 = (a : ℂ) * ((y₀ : ℂ) + a * r) ^ 100 := by
      rw [hP_d1_eval r] at hd1
      have h1 := (mul_eq_zero.mp hd1).resolve_left (by norm_num : -(101 : ℂ) ≠ 0)
      linear_combination -h1
    have hd2_ne : (Polynomial.derivative (Polynomial.derivative Pℂ)).eval r ≠ 0 := by
      rw [hP_d2_eval r]
      exact mul_ne_zero (by norm_num : -(10100 : ℂ) ≠ 0)
        (fermat_line_double_root_aux a b c x₀ y₀ r _ _ haC hbC hcC rfl rfl heq1 heq2)
    exact rootMultiplicity_eq_two_of_deriv Pℂ r hP_ne hPr hd1 hd2_ne
  -- `Pℂ.roots.card = Pℂ.natDegree` since `ℂ` is algebraically closed.
  have hsum_mult : Pℂ.natDegree = ∑ r ∈ Pℂ.roots.toFinset, Pℂ.rootMultiplicity r := by
    have hsplits := IsAlgClosed.splits Pℂ
    have hcard : Pℂ.roots.card = Pℂ.natDegree := hsplits.natDegree_eq_card_roots.symm
    rw [← hcard, ← Multiset.toFinset_sum_count_eq Pℂ.roots]
    refine Finset.sum_congr rfl fun r _ => Polynomial.count_roots Pℂ
  have hdeg_even : Pℂ.natDegree = 2 * Pℂ.roots.toFinset.card := by
    rw [hsum_mult, Finset.sum_congr rfl hmult_le_2]; simp [mul_comm]
  by_cases hab_eq : a = b
  · -- `a = b`, `deg = 100`, so `50` distinct roots — yet `|u| = |v|` & `u + v = s` allows `≤ 2` roots!
    subst hab_eq
    have hdeg100 : Pℂ.natDegree = 100 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        by_cases hk1 : k = 101
        · subst hk1; rw [hlead_101]; ring
        · have hL1_deg : L₁.natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hL2_deg : L₂.natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have h101 : Pℂ.natDegree ≤ 101 := natDegree_fermat_line_le L₁ L₂ (c : ℂ) hL1_deg hL2_deg
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · have hs0 : x₀ + y₀ ≠ 0 := fun h => hndeg ⟨rfl, h⟩
        have hne : Pℂ.coeff 100 ≠ 0 := by
          rw [hcoeff100_eq rfl]; simp only [neg_ne_zero, mul_ne_zero_iff]
          exact ⟨⟨by norm_num, pow_ne_zero 100 haC⟩, by exact_mod_cast hs0⟩
        exact Polynomial.le_natDegree_of_mem_supp 100 (Polynomial.mem_support_iff.mpr hne)
    have h50 : Pℂ.roots.toFinset.card = 50 := by omega
    have hs0 : (x₀ + y₀ : ℝ) ≠ 0 := by
      exact_mod_cast (show x₀ + y₀ ≠ 0 from fun h => hndeg ⟨rfl, h⟩)
    -- Every root `r` gives `u = x₀ - a * r` with `|u| = |x₀ + y₀ - u|` → `u.re = (x₀ + y₀) / 2`
    -- and `|u|^100 = |c / (x₀ + y₀)|` → at most 2 values of `u` → at most 2 values of `r`!
    let imSq : ℝ := (‖(c : ℂ)‖ / |((x₀ + y₀ : ℤ) : ℝ)|) ^ (1 / 50 : ℝ) -
      (((x₀ + y₀ : ℤ) : ℝ) / 2) ^ 2
    have hpair : ∀ r ∈ Pℂ.roots.toFinset,
        ((x₀ : ℂ) - a * r).re = ((x₀ + y₀ : ℤ) : ℝ) / 2 ∧
        ((x₀ : ℂ) - a * r).im ^ 2 = imSq := by
      intro r hr
      have hPr : Pℂ.eval r = 0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
      have hd1 : (Polynomial.derivative Pℂ).eval r = 0 := hno r hPr
      have heq1 : ((x₀ : ℂ) - a * r) ^ 101 + ((y₀ : ℂ) + a * r) ^ 101 + (c : ℂ) = 0 := by
        have hp := hP_eval r; rw [hPr] at hp
        exact neg_eq_zero.mp hp.symm
      have heq2 : (a : ℂ) * (-(((x₀ : ℂ) - a * r) ^ 100) + ((y₀ : ℂ) + a * r) ^ 100) = 0 := by
        rw [hP_d1_eval r] at hd1
        have h1 := (mul_eq_zero.mp hd1).resolve_left (by norm_num : -(101 : ℂ) ≠ 0)
        simpa [mul_add, mul_neg] using h1
      exact fermat_line_eq_ab_aux (a : ℂ) (c : ℂ) x₀ y₀ r _ _ haC
        (by exact_mod_cast (show x₀ + y₀ ≠ 0 from fun h => hndeg ⟨rfl, h⟩))
        rfl rfl heq1 heq2
    have hcard_le2 : Pℂ.roots.toFinset.card ≤ 2 := by
      let imS : Finset ℝ := {Real.sqrt imSq, -Real.sqrt imSq}
      refine (Finset.card_le_card_of_injOn (fun r => ((x₀ : ℂ) - a * r).im) (t := imS) ?_ ?_).trans
        (Finset.card_le_two)
      · intro r hr
        have him := (hpair r hr).2
        have hsq_eq : ((x₀ : ℂ) - a * r).im ^ 2 = (Real.sqrt imSq) ^ 2 := by
          rw [him, Real.sq_sqrt (by rw [← him]; positivity)]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
        · simp [imS, h1]
        · simp [imS, h2]
      · intro r₁ hr₁ r₂ hr₂ him_eq
        have hu_eq : (x₀ : ℂ) - a * r₁ = (x₀ : ℂ) - a * r₂ :=
          Complex.ext ((hpair r₁ hr₁).1.trans (hpair r₂ hr₂).1.symm) him_eq
        have : (a : ℂ) * r₁ = (a : ℂ) * r₂ := by linear_combination -hu_eq
        exact mul_left_cancel₀ haC this
    omega
  · -- `a ≠ b`, `deg = 101` is odd, contradicting `hdeg_even`!
    have hdeg101 : Pℂ.natDegree = 101 := by
      apply le_antisymm
      · have hL1_deg : L₁.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        have hL2_deg : L₂.natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        exact natDegree_fermat_line_le L₁ L₂ (c : ℂ) hL1_deg hL2_deg
      · have hne : Pℂ.coeff 101 ≠ 0 := by
          rw [hlead_101]; intro h0
          have heq_r : (a : ℝ) ^ 101 = (b : ℝ) ^ 101 := by
            have : (a : ℂ) ^ 101 = (b : ℂ) ^ 101 := by linear_combination -h0
            exact_mod_cast this
          have : (a : ℝ) = (b : ℝ) := (Odd.pow_injective (show Odd 101 from ⟨50, rfl⟩)) heq_r
          exact hab_eq (by exact_mod_cast this)
        exact Polynomial.le_natDegree_of_mem_supp 101 (Polynomial.mem_support_iff.mpr hne)
    omega

/-! ### 2. Line bound on `x ^ 101 + y ^ 101 + z ^ 101 + c = 0` -/

/-- Uniform `O(X ^ (51/100))` bound on points of `x ^ 101 + y ^ 101 + z ^ 101 + c = 0`
(`c ∉ ℤ ^ 101`) lying on any line `a x + b y + e = 0` inside `[-X, X] ^ 3`. -/
theorem card_int_points_line_fermat_le (c : ℤ) (hc_not_pow : ∀ m : ℤ, m ^ 101 ≠ c) :
    ∃ C_lin : ℝ, 1 ≤ C_lin ∧
      ∀ (S : Finset (ℤ × ℤ × ℤ)) (a b e : ℤ) (X : ℕ),
        1 ≤ X →
        (a ≠ 0 ∨ b ≠ 0) →
        (∀ p ∈ S,
          p.1 ^ 101 + p.2.1 ^ 101 + p.2.2 ^ 101 + c = 0 ∧
          a * p.1 + b * p.2.1 + e = 0 ∧
          |p.1| ≤ X ∧ |p.2.1| ≤ X ∧ |p.2.2| ≤ X) →
        (S.card : ℝ) ≤ C_lin * (X : ℝ) ^ (51 / 100 : ℝ) := by
  obtain ⟨C101, hC101, hcurve⟩ := card_int_points_irred_curve_le 101 (by norm_num)
  refine ⟨C101 * 2, by linarith, fun S a b e X hX hab hS => ?_⟩
  by_cases hEmpty : S = ∅
  · simp [hEmpty]; positivity
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hc_ne : c ≠ 0 := fun h0 => hc_not_pow 0 (by simp [h0])
  have hc_not_neg : ∀ m : ℤ, m ^ 101 ≠ -c := fun m hm =>
    hc_not_pow (-m) (by have : (-m) ^ 101 = -(m ^ 101) := Odd.neg_pow (by decide) m; omega)
  let x₀ := p₀.1; let y₀ := p₀.2.1
  let g : ℕ := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 1 ≤ g := by
    by_contra h0; have : g = 0 := by omega
    have ha0 : a.natAbs = 0 := Nat.eq_zero_of_zero_dvd (this ▸ Nat.gcd_dvd_left _ _)
    have hb0 : b.natAbs = 0 := Nat.eq_zero_of_zero_dvd (this ▸ Nat.gcd_dvd_right _ _)
    rcases hab with h | h <;> [exact h (Int.natAbs_eq_zero.mp ha0); exact h (Int.natAbs_eq_zero.mp hb0)]
  let a' : ℤ := a / (g : ℤ)
  let b' : ℤ := b / (g : ℤ)
  have ha_eq : a = (g : ℤ) * a' := (Int.mul_ediv_cancel' (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))).symm
  have hb_eq : b = (g : ℤ) * b' := (Int.mul_ediv_cancel' (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))).symm
  have hcop : IsCoprime a' b' := by
    rw [Int.isCoprime_iff_nat_coprime]
    have ha_n : a.natAbs = g * a'.natAbs := by
      have := congr_arg Int.natAbs ha_eq; simpa [Int.natAbs_mul] using this
    have hb_n : b.natAbs = g * b'.natAbs := by
      have := congr_arg Int.natAbs hb_eq; simpa [Int.natAbs_mul] using this
    exact Nat.coprime_of_dvd fun p hp hpa hpb => by
      have : p * g ∣ g := Nat.dvd_gcd
        (by rw [ha_n, mul_comm p g]; exact Nat.mul_dvd_mul_left g hpa)
        (by rw [hb_n, mul_comm p g]; exact Nat.mul_dvd_mul_left g hpb)
      have := Nat.le_of_dvd hg_pos this; have := hp.two_le; nlinarith
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := by
    rcases hab with h | h
    · left; intro h0; apply h; rw [ha_eq, h0, mul_zero]
    · right; intro h0; apply h; rw [hb_eq, h0, mul_zero]
  have hnot_deg0 : ¬ (a' = b' ∧ x₀ + y₀ = 0) := by
    rintro ⟨heq, hs⟩
    have hz0 := (hS p₀ hp₀).1
    change x₀ ^ 101 + y₀ ^ 101 + p₀.2.2 ^ 101 + c = 0 at hz0
    have hx_eq : x₀ = -y₀ := by linarith
    have : (-y₀) ^ 101 + y₀ ^ 101 = 0 := by rw [Odd.neg_pow (by decide)]; ring
    rw [hx_eq, this, zero_add] at hz0
    exact hc_not_neg p₀.2.2 (by linarith)
  -- Parametrize `S` by `(t, z) ∈ [-2X, 2X]^2` with `x = x₀ - b' * t`, `y = y₀ + a' * t`.
  have hparam : ∀ p ∈ S, ∃ t : ℤ, p.1 = x₀ - b' * t ∧ p.2.1 = y₀ + a' * t ∧ |t| ≤ 2 * X := by
    intro p hp
    have hline : a' * (p.1 - x₀) + b' * (p.2.1 - y₀) = 0 := by
      have h1 := (hS p hp).2.1
      have h0 := (hS p₀ hp₀).2.1
      have : (g : ℤ) * (a' * (p.1 - x₀) + b' * (p.2.1 - y₀)) = 0 := by
        linear_combination (h1 - h0) - (p.1 - x₀) * ha_eq - (p.2.1 - y₀) * hb_eq
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    have htxy : ∃ t : ℤ, p.1 = x₀ - b' * t ∧ p.2.1 = y₀ + a' * t := by
      by_cases ha0 : a' = 0
      · have hb1 : IsUnit b' := isCoprime_zero_left.mp (by simpa [ha0] using hcop)
        rcases Int.isUnit_iff.mp hb1 with h | h
        · have hy_eq : p.2.1 = y₀ := by simp [ha0, h] at hline; omega
          exact ⟨x₀ - p.1, by rw [h]; ring, by rw [ha0, hy_eq]; ring⟩
        · have hy_eq : p.2.1 = y₀ := by simp [ha0, h] at hline; omega
          exact ⟨p.1 - x₀, by rw [h]; ring, by rw [ha0, hy_eq]; ring⟩
      · have hdvd : a' ∣ b' * (p.2.1 - y₀) := ⟨-(p.1 - x₀), by linarith⟩
        obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hdvd
        refine ⟨t, ?_, by linarith⟩
        have : a' * (p.1 - x₀ + b' * t) = 0 := by linear_combination hline - b' * ht
        linarith [(mul_eq_zero.mp this).resolve_left ha0]
    obtain ⟨t, hx_t, hy_t⟩ := htxy
    have ht_bd : |t| ≤ 2 * X := by
      rcases hab' with h | h
      · have h1 : |a'| * |t| ≤ 2 * X := by
          rw [← abs_mul]; have : a' * t = p.2.1 - y₀ := by linarith
          rw [this]
          exact (abs_sub _ _).trans (by linarith [(hS p hp).2.2.2.1, (hS p₀ hp₀).2.2.2.1])
        have h2 : 1 ≤ |a'| := Int.one_le_abs h
        nlinarith [abs_nonneg t]
      · have h1 : |b'| * |t| ≤ 2 * X := by
          rw [← abs_mul]; have : b' * t = x₀ - p.1 := by linarith
          rw [this]
          exact (abs_sub _ _).trans (by linarith [(hS p₀ hp₀).2.2.1, (hS p hp).2.2.1])
        have h2 : 1 ≤ |b'| := Int.one_le_abs h
        nlinarith [abs_nonneg t]
    exact ⟨t, hx_t, hy_t, ht_bd⟩
  classical
  choose tOf htOf using hparam
  let S' : Finset (ℤ × ℤ) := S.attach.image fun p => (tOf p.1 p.2, p.1.2.2)
  have hcard_eq : S.card = S'.card := by
    rw [← Finset.card_attach (s := S)]
    refine (Finset.card_image_of_injOn ?_).symm
    intro p₁ _ p₂ _ heq
    have ht_eq : tOf p₁.1 p₁.2 = tOf p₂.1 p₂.2 := (Prod.mk.inj heq).1
    have hz_eq : p₁.1.2.2 = p₂.1.2.2 := (Prod.mk.inj heq).2
    have hx_eq : p₁.1.1 = p₂.1.1 := by
      rw [(htOf p₁.1 p₁.2).1, (htOf p₂.1 p₂.2).1, ht_eq]
    have hy_eq : p₁.1.2.1 = p₂.1.2.1 := by
      rw [(htOf p₁.1 p₁.2).2.1, (htOf p₂.1 p₂.2).2.1, ht_eq]
    exact Subtype.ext (Prod.ext hx_eq (Prod.ext hy_eq hz_eq))
  let P_int : Polynomial ℤ :=
    -((Polynomial.C x₀ - Polynomial.C b' * Polynomial.X) ^ 101 +
      (Polynomial.C y₀ + Polynomial.C a' * Polynomial.X) ^ 101 +
      Polynomial.C c)
  let F : Polynomial (Polynomial ℤ) := Polynomial.X ^ 101 - Polynomial.C P_int
  have hF_irr : Irreducible (bivToQ F) := by
    have hmap : bivToQ F = Polynomial.X ^ 101 - Polynomial.C (P_int.map (Int.castRingHom ℚ)) := by
      simp [F, bivToQ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hmap]
    have hP_eq : P_int.map (Int.castRingHom ℚ) =
        -((Polynomial.C (x₀ : ℚ) - Polynomial.C (b' : ℚ) * Polynomial.X) ^ 101 +
          (Polynomial.C (y₀ : ℚ) + Polynomial.C (a' : ℚ) * Polynomial.X) ^ 101 +
          Polynomial.C (c : ℚ)) := by
      simp [P_int, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [hP_eq]
    exact irred_biv_X_pow_sub_C_of_simple_root 101 (by norm_num) _
      (exists_simple_root_fermat_line x₀ y₀ a' b' c hc_not_pow hab' hnot_deg0)
  have hF_td : totalDeg F ≤ 101 := by
    unfold totalDeg
    refine Finset.sup_le fun j hj => ?_
    by_cases hj101 : j = 101
    · subst hj101; simp [F, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_of_ne_zero (by norm_num : (101 : ℕ) ≠ 0)]
    · by_cases hj0 : j = 0
      · subst hj0
        have hP_deg : P_int.natDegree ≤ 101 := by
          refine (Polynomial.natDegree_neg _).trans_le ?_
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          have hd1 : (Polynomial.C x₀ - Polynomial.C b' * Polynomial.X).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hd2 : (Polynomial.C y₀ + Polynomial.C a' * Polynomial.X).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_pow_le).trans (by omega)
          · exact (Polynomial.natDegree_pow_le).trans (by omega)
        simp only [F, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by norm_num : (0 : ℕ) ≠ 101),
          zero_sub, Polynomial.coeff_C_zero, Polynomial.natDegree_neg, add_zero]
        exact hP_deg
      · exfalso; exact (Polynomial.mem_support_iff.mp hj) (by
          simp [F, Polynomial.coeff_X_pow, hj101,
            Polynomial.coeff_C_of_ne_zero hj0])
  have hF_deg : 2 ≤ F.natDegree := by
    have : F.natDegree = 101 :=
      Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_sub_C (by norm_num) P_int)
    omega
  have hS'_ok : ∀ q ∈ S', evalBiv F q.1 q.2 = 0 ∧ |q.1| ≤ (2 * X : ℕ) ∧ |q.2| ≤ (2 * X : ℕ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
    have hsurf := (hS p hp).1
    obtain ⟨hx_t, hy_t, ht_bd⟩ := htOf p hp
    refine ⟨?_, by push_cast; exact ht_bd, by push_cast; linarith [(hS p hp).2.2.2.2]⟩
    unfold evalBiv
    simp only [F, P_int, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_neg, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, Int.coe_castRingHom, Int.cast_id]
    rw [hx_t, hy_t] at hsurf
    linear_combination hsurf
  have hbd := hcurve S' F (2 * X) (by omega) hF_irr hF_td hF_deg hS'_ok
  rw [hcard_eq]
  calc (S'.card : ℝ) ≤ C101 * ((2 * X : ℕ) : ℝ) ^ (51 / 100 : ℝ) := hbd
    _ = C101 * ((2 : ℝ) ^ (51 / 100 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)) := by
        push_cast; rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ C101 * 2 * (X : ℝ) ^ (51 / 100 : ℝ) := by
        have h2 : (2 : ℝ) ^ (51 / 100 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (51 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
        have h0 : (0 : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) := by positivity
        have hC0 : (0 : ℝ) ≤ C101 := by linarith
        calc C101 * ((2 : ℝ) ^ (51 / 100 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ))
            = (C101 * (2 : ℝ) ^ (51 / 100 : ℝ)) * (X : ℝ) ^ (51 / 100 : ℝ) := by ring
          _ ≤ (C101 * 2) * (X : ℝ) ^ (51 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) h0

/-! ### 3. Irreducibility of `z ^ 101 + (x ^ 101 + y ^ 101 + c)` in `ℚ[x][y][z]` -/

/-- `z ^ 101 + (x ^ 101 + y ^ 101 + c)` is irreducible in `ℚ[x][y][z]` for every `c ≠ 0`. -/
theorem fermat_surface_irred (c : ℤ) (hc : c ≠ 0) :
    let F : Polynomial (Polynomial (Polynomial ℚ)) :=
      Polynomial.X ^ 101 +
        Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C (c : ℚ)) +
          Polynomial.X ^ 101)
    Irreducible F := by
  intro F
  let ev0 : Polynomial (Polynomial ℚ) →+* Polynomial ℚ := Polynomial.evalRingHom 0
  let F₀ : Polynomial (Polynomial ℚ) := F.map ev0
  have hF₀_eq : F₀ = Polynomial.X ^ 101 - Polynomial.C (-(Polynomial.X ^ 101 + Polynomial.C (c : ℚ))) := by
    rw [map_neg, sub_neg_eq_add]
    simp only [F₀, F, ev0, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      zero_pow (by norm_num : 101 ≠ 0), add_zero]
  have hF₀_irr : Irreducible F₀ := by
    rw [hF₀_eq]
    refine irred_biv_X_pow_sub_C_of_simple_root 101 (by norm_num) _ ?_
    let Pℂ : Polynomial ℂ := -(Polynomial.X ^ 101 + Polynomial.C (c : ℂ))
    have hmap : (-(Polynomial.X ^ 101 + Polynomial.C (c : ℚ))).map (algebraMap ℚ ℂ) = Pℂ := by
      simp [Pℂ, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    rw [hmap]
    have hdeg : Pℂ.natDegree = 101 := by
      dsimp [Pℂ]; rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow_add_C]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pℂ (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hdeg)]
      exact_mod_cast (by omega : Pℂ.natDegree ≠ 0))
    refine ⟨r, hr, ?_⟩
    have hr0 : r ≠ 0 := by
      intro h0
      have := hr.eq_zero; rw [h0] at this
      simp [Pℂ] at this
      exact hc this
    simp only [Pℂ, Polynomial.derivative_neg, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
      Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, neg_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 100 hr0)
  have hF_mon : F.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hF_deg : F.natDegree = 101 :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_add_C (by norm_num) _)
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hFgh
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    have := congr_arg Polynomial.leadingCoeff hFgh
    rw [hF_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hg_lc_u : IsUnit g.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc⟩
  have hh_lc_u : IsUnit h.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨g.leadingCoeff, hlc⟩
  have hgm_deg : (g.map ev0).natDegree = g.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le ?_
    have hne : ev0 g.leadingCoeff ≠ 0 := fun h0 =>
      not_isUnit_zero (h0 ▸ hg_lc_u.map ev0)
    exact Polynomial.le_natDegree_of_mem_supp g.natDegree (by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map]; exact hne)
  have hhm_deg : (h.map ev0).natDegree = h.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le ?_
    have hne : ev0 h.leadingCoeff ≠ 0 := fun h0 =>
      not_isUnit_zero (h0 ▸ hh_lc_u.map ev0)
    exact Polynomial.le_natDegree_of_mem_supp h.natDegree (by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map]; exact hne)
  have hmap : F₀ = g.map ev0 * h.map ev0 := by simp [F₀, hFgh, Polynomial.map_mul]
  rcases hF₀_irr.isUnit_or_isUnit hmap with hg | hh
  · left
    have hgd0 : g.natDegree = 0 := by rw [← hgm_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0]
    exact IsUnit.map Polynomial.C (by simpa [Polynomial.leadingCoeff, hgd0] using hg_lc_u)
  · right
    have hhd0 : h.natDegree = 0 := by rw [← hhm_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hh
    rw [Polynomial.eq_C_of_natDegree_eq_zero hhd0]
    exact IsUnit.map Polynomial.C (by simpa [Polynomial.leadingCoeff, hhd0] using hh_lc_u)

/-! ### 4. Lower bound on sum of `r + s` over `M` distinct pairs in `ℕ × ℕ` -/

theorem sum_triangle_mul_three (K : ℕ) :
    3 * ∑ m ∈ Finset.range K, m * (m + 1) = (K - 1) * K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases K with
    | zero => simp
    | succ K => simp only [Nat.add_sub_cancel]; ring

theorem sum_pair_ge_of_card_ge (s : Finset (ℕ × ℕ)) (K : ℕ)
    (hcard : K * (K + 1) / 2 ≤ s.card) :
    (K - 1) * K * (K + 1) / 3 ≤ ∑ p ∈ s, (p.1 + p.2) := by
  let T : Finset (ℕ × ℕ) := (Finset.range K ×ˢ Finset.range K).filter fun p => p.1 + p.2 < K
  have hT_part : T = (Finset.range K).biUnion fun m => (Finset.range (m + 1)).image fun r => (r, m - r) := by
    ext p; constructor
    · intro hp
      have hlt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr hlt,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩⟩
    · intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hr⟩
      rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
      have hm' := Finset.mem_range.mp hm
      have hr'' := Finset.mem_range.mp hr'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
  have hT_disj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint
      fun m => (Finset.range (m + 1)).image fun r => (r, m - r) := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, e1⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, e2⟩
      have hr₁' := Finset.mem_range.mp hr₁
      have hr₂' := Finset.mem_range.mp hr₂
      have he := e1.trans e2.symm
      have hf := congr_arg Prod.fst he
      have hs := congr_arg Prod.snd he
      exact hne (by omega)
  have hT_card : T.card = K * (K + 1) / 2 := by
    rw [hT_part, Finset.card_biUnion hT_disj]
    have hsum : ∑ m ∈ Finset.range K, ((Finset.range (m + 1)).image fun r => (r, m - r)).card =
        ∑ m ∈ Finset.range K, (m + 1) :=
      Finset.sum_congr rfl fun m _ => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.fst h), Finset.card_range]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2 := Finset.sum_range_id_mul_two K
    have : 2 * (∑ x ∈ Finset.range K, x + K) = K * (K + 1) := by
      cases K with
      | zero => simp
      | succ K => simp only [Nat.add_sub_cancel] at h2; linarith
    omega
  have hT_sum : ∑ p ∈ T, (p.1 + p.2) = (K - 1) * K * (K + 1) / 3 := by
    rw [hT_part, Finset.sum_biUnion hT_disj]
    have hsum : ∑ m ∈ Finset.range K, ∑ p ∈ (Finset.range (m + 1)).image (fun r => (r, m - r)), (p.1 + p.2) =
        ∑ m ∈ Finset.range K, m * (m + 1) :=
      Finset.sum_congr rfl fun m _ => by
        rw [Finset.sum_image (fun _ _ _ _ h => congr_arg Prod.fst h)]
        have hconst : ∑ r ∈ Finset.range (m + 1), (r + (m - r)) = ∑ _r ∈ Finset.range (m + 1), m :=
          Finset.sum_congr rfl fun r hr => by have := Finset.mem_range.mp hr; omega
        rw [hconst]; simp [mul_comm]
    rw [hsum, ← sum_triangle_mul_three K, Nat.mul_div_cancel_left _ (by norm_num)]
  have hdiff : (T \ s).card ≤ (s \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T s
    have h2 := Finset.card_sdiff_add_card_inter s T
    rw [Finset.inter_comm s T] at h2
    omega
  have hs_split : ∑ p ∈ s, (p.1 + p.2) = ∑ p ∈ s ∩ T, (p.1 + p.2) + ∑ p ∈ s \ T, (p.1 + p.2) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s T).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have hT_split : ∑ p ∈ T, (p.1 + p.2) = ∑ p ∈ s ∩ T, (p.1 + p.2) + ∑ p ∈ T \ s, (p.1 + p.2) := by
    rw [Finset.inter_comm s T, ← Finset.sum_union (Finset.disjoint_sdiff_inter T s).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  have h1 : ∑ p ∈ T \ s, (p.1 + p.2) ≤ K * (T \ s).card := by
    calc ∑ p ∈ T \ s, (p.1 + p.2)
        ≤ ∑ _p ∈ T \ s, K := Finset.sum_le_sum fun p hp =>
          ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).le
      _ = K * (T \ s).card := by simp [mul_comm]
  have h2 : K * (s \ T).card ≤ ∑ p ∈ s \ T, (p.1 + p.2) := by
    calc K * (s \ T).card = ∑ _p ∈ s \ T, K := by simp [mul_comm]
      _ ≤ ∑ p ∈ s \ T, (p.1 + p.2) := Finset.sum_le_sum fun p hp => by
          by_contra hlt; push Not at hlt
          exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hlt⟩)
  rw [← hT_sum, hs_split, hT_split]
  have := Nat.mul_le_mul_left K hdiff
  omega

/-! ### 5. Main sublinear avoidance bound for `t ^ 101 - c = u ^ 101 - v ^ 101` -/

/-- For any `u ≠ v ∈ ℤ`, `max |u| |v| ^ 100 ≤ |u ^ 101 - v ^ 101|`. -/
theorem max_pow_100_le_abs_diff_101 {u v : ℤ} (hne : u ≠ v) :
    (max |u| |v|) ^ 100 ≤ |u ^ 101 - v ^ 101| := by
  have hpos : ∀ a b : ℤ, 0 ≤ b → b < a → a ^ 100 ≤ a ^ 101 - b ^ 101 := by
    intro a b hb hba
    have hb_le : b ≤ a - 1 := by omega
    have hb_pow : b ^ 101 ≤ (a - 1) ^ 101 := pow_le_pow_left₀ hb hb_le 101
    have hdiff : a ^ 101 - (a - 1) ^ 101 = ∑ i ∈ Finset.range 101, a ^ i * (a - 1) ^ (100 - i) := by
      have := geom_sum₂_mul a (a - 1) 101
      simp only [show a - (a - 1) = 1 by ring, mul_one] at this
      exact this.symm
    have hge : a ^ 100 ≤ ∑ i ∈ Finset.range 101, a ^ i * (a - 1) ^ (100 - i) := by
      have hnonneg : ∀ i ∈ Finset.range 101, 0 ≤ a ^ i * (a - 1) ^ (100 - i) := fun i _ =>
        mul_nonneg (pow_nonneg (by omega) _) (pow_nonneg (by omega) _)
      have hmem : 100 ∈ Finset.range 101 := Finset.mem_range.mpr (by norm_num)
      have := Finset.single_le_sum hnonneg hmem
      simpa using this
    linarith
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_nonneg hu, abs_of_nonneg hv, max_eq_right hlt.le,
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu hlt.le 101)), neg_sub]
      exact hpos v u hu hlt
    · rw [abs_of_nonneg hu, abs_of_nonneg hv, max_eq_left hgt.le,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hgt.le 101))]
      exact hpos u v hv hgt
  · push Not at hv
    rw [abs_of_nonneg hu, abs_of_neg hv]
    have h1 : |u ^ 101 - v ^ 101| = u ^ 101 + (-v) ^ 101 := by
      have hv_odd : v ^ 101 = -((-v) ^ 101) := by
        rw [Odd.neg_pow (by decide : Odd 101) v, neg_neg]
      rw [hv_odd, sub_neg_eq_add, abs_of_nonneg (add_nonneg (pow_nonneg hu 101) (pow_nonneg (by omega) 101))]
    rw [h1]
    rcases le_total u (-v) with h | h
    · rw [max_eq_right h]
      have hnv : 1 ≤ -v := by omega
      have : (-v) ^ 100 ≤ (-v) ^ 101 := by rw [pow_succ]; nlinarith [pow_nonneg (by omega : 0 ≤ -v) 100]
      linarith [pow_nonneg hu 101]
    · rw [max_eq_left h]
      by_cases hu0 : u = 0
      · subst hu0; norm_num at h; omega
      · have hu1 : 1 ≤ u := by omega
        have : u ^ 100 ≤ u ^ 101 := by rw [pow_succ]; nlinarith [pow_nonneg hu 100]
        linarith [pow_nonneg (by omega : 0 ≤ -v) 101]
  · push Not at hu
    rw [abs_of_neg hu, abs_of_nonneg hv]
    have h1 : |u ^ 101 - v ^ 101| = (-u) ^ 101 + v ^ 101 := by
      have hu_odd : u ^ 101 = -((-u) ^ 101) := by
        rw [Odd.neg_pow (by decide : Odd 101) u, neg_neg]
      rw [hu_odd, show -((-u) ^ 101) - v ^ 101 = -((-u) ^ 101 + v ^ 101) by ring,
        abs_neg, abs_of_nonneg (add_nonneg (pow_nonneg (by omega) 101) (pow_nonneg hv 101))]
    rw [h1]
    rcases le_total (-u) v with h | h
    · rw [max_eq_right h]
      have hv1 : 1 ≤ v := by omega
      have : v ^ 100 ≤ v ^ 101 := by rw [pow_succ]; nlinarith [pow_nonneg hv 100]
      linarith [pow_nonneg (by omega : 0 ≤ -u) 101]
    · rw [max_eq_left h]
      have hu1 : 1 ≤ -u := by omega
      have : (-u) ^ 100 ≤ (-u) ^ 101 := by rw [pow_succ]; nlinarith [pow_nonneg (by omega : 0 ≤ -u) 100]
      linarith [pow_nonneg hv 101]
  · push Not at hu hv
    have hu' : 0 ≤ -u := by omega
    have hv' : 0 ≤ -v := by omega
    have hne' : -u ≠ -v := by omega
    have heq_abs : |u ^ 101 - v ^ 101| = |(-u) ^ 101 - (-v) ^ 101| := by
      have h1 : (-u) ^ 101 = -(u ^ 101) := Odd.neg_pow (by decide) u
      have h2 : (-v) ^ 101 = -(v ^ 101) := Odd.neg_pow (by decide) v
      rw [h1, h2, show -(u ^ 101) - -(v ^ 101) = -(u ^ 101 - v ^ 101) by ring, abs_neg]
    rw [heq_abs, show |u| = |-u| from (abs_neg u).symm, show |v| = |-v| from (abs_neg v).symm]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [abs_of_nonneg hu', abs_of_nonneg hv', max_eq_right hlt.le,
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu' hlt.le 101)), neg_sub]
      exact hpos (-v) (-u) hu' hlt
    · rw [abs_of_nonneg hu', abs_of_nonneg hv', max_eq_left hgt.le,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv' hgt.le 101))]
      exact hpos (-u) (-v) hv' hgt

/-! ### 6. Trivariate evaluation, factoring `H(x, y)`, and 2D surface determinant method -/

/-- Evaluate a trivariate polynomial `G : ℤ[x][y][z]` at `(x, y, z) : R`. -/
noncomputable def evalTriv {R : Type*} [CommRing R]
    (G : Polynomial (Polynomial (Polynomial ℤ))) (x y z : R) : R :=
  G.eval₂ (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) x) y) z

/-- Total degree of `G : ℤ[x][y][z]`. -/
noncomputable def totalDeg3 (G : Polynomial (Polynomial (Polynomial ℤ))) : ℕ :=
  G.support.sup fun e => totalDeg (G.coeff e) + e

/-- Reconstruct `G : ℤ[x][y][z]` from coefficients on a finite set `J : Finset (ℕ × ℕ × ℕ)`. -/
noncomputable def poly3OfSupport (J : Finset (ℕ × ℕ × ℕ)) (w : J → ℤ) :
    Polynomial (Polynomial (Polynomial ℤ)) :=
  ∑ j : J,
    Polynomial.C (Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
      Polynomial.X ^ j.1.2.1) * Polynomial.X ^ j.1.2.2

theorem evalTriv_poly3OfSupport {R : Type*} [CommRing R] (J : Finset (ℕ × ℕ × ℕ))
    (w : J → ℤ) (x y z : R) :
    evalTriv (poly3OfSupport J w) x y z =
      ∑ j : J, (w j : R) * x ^ j.1.1 * y ^ j.1.2.1 * z ^ j.1.2.2 := by
  unfold evalTriv poly3OfSupport
  change (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) x) y) z) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Int.coe_castRingHom]

theorem coeff_poly3OfSupport (J : Finset (ℕ × ℕ × ℕ)) (w : J → ℤ) (a b e : ℕ) :
    (((poly3OfSupport J w).coeff e).coeff b).coeff a =
      if h : (a, b, e) ∈ J then w ⟨(a, b, e), h⟩ else 0 := by
  have h1 : (poly3OfSupport J w).coeff e =
      ∑ j : J, (Polynomial.C (Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
      Polynomial.X ^ j.1.2.1) * Polynomial.X ^ j.1.2.2).coeff e := by
    unfold poly3OfSupport; rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  have h2 : ((poly3OfSupport J w).coeff e).coeff b =
      ∑ j : J, ((Polynomial.C (Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
      Polynomial.X ^ j.1.2.1) * Polynomial.X ^ j.1.2.2).coeff e).coeff b := by
    rw [h1, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  rw [h2, ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j : J,
      (((Polynomial.C (Polynomial.C (Polynomial.C (w j) * Polynomial.X ^ j.1.1) *
        Polynomial.X ^ j.1.2.1) * Polynomial.X ^ j.1.2.2).coeff e).coeff b).coeff a =
        if j.1 = (a, b, e) then w j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases he : j.1.2.2 = e
    · rw [ite_eq_left he.symm, Polynomial.coeff_C_mul_X_pow]
      by_cases hb : j.1.2.1 = b
      · rw [ite_eq_left hb.symm, Polynomial.coeff_C_mul_X_pow]
        by_cases ha : j.1.1 = a
        · rw [ite_eq_left ha.symm, ite_eq_left (Prod.ext ha (Prod.ext hb he))]
        · rw [ite_eq_right (Ne.symm ha),
            ite_eq_right (fun h => ha (congr_arg Prod.fst h))]
      · rw [ite_eq_right (Ne.symm hb), Polynomial.coeff_zero,
          ite_eq_right (fun h => hb (congr_arg (fun t => t.2.1) h))]
    · rw [ite_eq_right (Ne.symm he), Polynomial.coeff_zero, Polynomial.coeff_zero,
        ite_eq_right (fun h => he (congr_arg (fun t => t.2.2) h))]
  simp_rw [hterm]
  by_cases h : (a, b, e) ∈ J
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨(a, b, e), h⟩]
    · simp
    · intro j _ hne; exact ite_eq_right fun he => hne (Subtype.ext he)
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun he => h (by rw [← he]; exact j.2)

theorem poly3OfSupport_ne_zero {J : Finset (ℕ × ℕ × ℕ)} {w : J → ℤ} (hw : w ≠ 0) :
    poly3OfSupport J w ≠ 0 := by
  intro h0; apply hw; funext j
  have := congr_arg (fun G : Polynomial (Polynomial (Polynomial ℤ)) =>
    ((G.coeff j.1.2.2).coeff j.1.2.1).coeff j.1.1) h0
  rw [coeff_poly3OfSupport, dite_eq_left j.2] at this
  exact this

theorem totalDeg3_poly3OfSupport_le {J : Finset (ℕ × ℕ × ℕ)} {D : ℕ}
    (hJ : ∀ j ∈ J, j.1 + j.2.1 + j.2.2 ≤ D) (w : J → ℤ) :
    totalDeg3 (poly3OfSupport J w) ≤ D := by
  unfold totalDeg3
  refine Finset.sup_le fun e he => ?_
  have hce : (poly3OfSupport J w).coeff e ≠ 0 := Polynomial.mem_support_iff.mp he
  have htd : totalDeg ((poly3OfSupport J w).coeff e) + e ≤ D := by
    unfold totalDeg
    by_cases hsupp : ((poly3OfSupport J w).coeff e).support = ∅
    · exact (hce (Polynomial.support_eq_empty.mp hsupp)).elim
    · obtain ⟨b, hb, hge⟩ := Finset.exists_max_image ((poly3OfSupport J w).coeff e).support
        (fun b => (((poly3OfSupport J w).coeff e).coeff b).natDegree + b)
        (Finset.nonempty_iff_ne_empty.mpr hsupp)
      have hsup_eq : ((poly3OfSupport J w).coeff e).support.sup
          (fun b => (((poly3OfSupport J w).coeff e).coeff b).natDegree + b) =
          (((poly3OfSupport J w).coeff e).coeff b).natDegree + b :=
        le_antisymm (Finset.sup_le hge)
          (Finset.le_sup (f := fun b => (((poly3OfSupport J w).coeff e).coeff b).natDegree + b) hb)
      rw [hsup_eq]
      set a := (((poly3OfSupport J w).coeff e).coeff b).natDegree
      have hne : (((poly3OfSupport J w).coeff e).coeff b).coeff a ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hb)
      rw [coeff_poly3OfSupport] at hne
      by_cases h : (a, b, e) ∈ J
      · have := hJ (a, b, e) h; omega
      · rw [dite_eq_right h] at hne; exact (hne rfl).elim
  exact htd

theorem natDegree_poly3OfSupport_lt {J : Finset (ℕ × ℕ × ℕ)} {m : ℕ} (hm : 1 ≤ m)
    (hJ : ∀ j ∈ J, j.2.2 < m) (w : J → ℤ) :
    (poly3OfSupport J w).natDegree < m := by
  by_cases h0 : poly3OfSupport J w = 0
  · simp [h0]; omega
  · set e := (poly3OfSupport J w).natDegree
    have hce : (poly3OfSupport J w).coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
    set b := ((poly3OfSupport J w).coeff e).natDegree
    have hcb : ((poly3OfSupport J w).coeff e).coeff b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hce
    set a := (((poly3OfSupport J w).coeff e).coeff b).natDegree
    have hab : (((poly3OfSupport J w).coeff e).coeff b).coeff a ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hcb
    rw [coeff_poly3OfSupport] at hab
    by_cases h : (a, b, e) ∈ J
    · exact hJ (a, b, e) h
    · rw [dite_eq_right h] at hab; exact (hab rfl).elim

theorem totalDeg_add_le (p q : Polynomial (Polynomial ℤ)) :
    totalDeg (p + q) ≤ max (totalDeg p) (totalDeg q) := by
  unfold totalDeg
  refine Finset.sup_le fun b hb => ?_
  rw [Polynomial.coeff_add]
  have hdeg := Polynomial.natDegree_add_le (p.coeff b) (q.coeff b)
  by_cases hpb : b ∈ p.support <;> by_cases hqb : b ∈ q.support
  · have h1 := Finset.le_sup (f := fun b => (p.coeff b).natDegree + b) hpb
    have h2 := Finset.le_sup (f := fun b => (q.coeff b).natDegree + b) hqb
    omega
  · have h1 := Finset.le_sup (f := fun b => (p.coeff b).natDegree + b) hpb
    rw [Polynomial.notMem_support_iff.mp hqb, add_zero]; omega
  · have h2 := Finset.le_sup (f := fun b => (q.coeff b).natDegree + b) hqb
    rw [Polynomial.notMem_support_iff.mp hpb, zero_add]; omega
  · exfalso; exact (Polynomial.mem_support_iff.mp hb) (by
      rw [Polynomial.coeff_add, Polynomial.notMem_support_iff.mp hpb,
        Polynomial.notMem_support_iff.mp hqb, add_zero])

theorem totalDeg_mul_le (p q : Polynomial (Polynomial ℤ)) :
    totalDeg (p * q) ≤ totalDeg p + totalDeg q := by
  by_cases hp : p = 0
  · simp [hp, totalDeg]
  by_cases hq : q = 0
  · simp [hq, totalDeg]
  rw [← totalDegQ_bivToQ, map_mul,
    totalDegQ_mul_eq (fun h => hp (bivToQ_injective (by simpa using h)))
      (fun h => hq (bivToQ_injective (by simpa using h))),
    totalDegQ_bivToQ, totalDegQ_bivToQ]

private theorem totalDeg_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial (Polynomial ℤ)) (B : ℕ)
    (hB : ∀ i ∈ s, totalDeg (g i) ≤ B) : totalDeg (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => unfold totalDeg; simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (totalDeg_add_le _ _).trans (max_le (hB i (Finset.mem_insert_self i s))
      (ih fun j hj => hB j (Finset.mem_insert_of_mem hj)))

private theorem totalDeg_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial (Polynomial ℤ)) (B : ι → ℕ)
    (hB : ∀ i ∈ s, totalDeg (g i) ≤ B i) : totalDeg (∏ i ∈ s, g i) ≤ ∑ i ∈ s, B i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold totalDeg
    refine Finset.sup_le fun b hb => ?_
    have hb0 : b = 0 := by
      by_contra hne
      exact Polynomial.mem_support_iff.mp hb (by
        rw [show (1 : Polynomial (Polynomial ℤ)) = Polynomial.C 1 from (map_one _).symm,
          Polynomial.coeff_C_of_ne_zero hne])
    subst hb0
    rw [show (1 : Polynomial (Polynomial ℤ)).coeff 0 = 1 from by
      rw [show (1 : Polynomial (Polynomial ℤ)) = Polynomial.C 1 from (map_one _).symm,
        Polynomial.coeff_C_zero], Polynomial.natDegree_one, add_zero]
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact (totalDeg_mul_le _ _).trans (Nat.add_le_add (hB i (Finset.mem_insert_self i s))
      (ih fun j hj => hB j (Finset.mem_insert_of_mem hj)))

private theorem totalDeg_coeff_le (P : Polynomial (Polynomial (Polynomial ℤ))) (k : ℕ) :
    totalDeg (P.coeff k) ≤ totalDeg3 P := by
  by_cases hk : k ∈ P.support
  · have hsup := Finset.le_sup (f := fun e => totalDeg (P.coeff e) + e) hk
    change totalDeg (P.coeff k) + k ≤ totalDeg3 P at hsup; omega
  · rw [Polynomial.notMem_support_iff.mp hk]; unfold totalDeg; simp

/-- Total-degree bound for the `z`-resultant of `F, G : ℤ[x][y][z]`. -/
theorem totalDeg_resultant3_le (F G : Polynomial (Polynomial (Polynomial ℤ))) (m n : ℕ) :
    totalDeg (Polynomial.resultant F G m n) ≤ m * totalDeg3 G + n * totalDeg3 F := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine totalDeg_sum_le _ _ _ fun σ _ => ?_
  have hsign : totalDeg (Equiv.Perm.sign σ • ∏ j : Fin (m + n), Polynomial.sylvester F G m n (σ j) j) ≤
      totalDeg (∏ j : Fin (m + n), Polynomial.sylvester F G m n (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, totalDeg, Polynomial.support_neg]
  refine hsign.trans ?_
  calc totalDeg (∏ j : Fin (m + n), Polynomial.sylvester F G m n (σ j) j)
      ≤ ∑ j : Fin (m + n), j.addCases (motive := fun _ => ℕ)
          (fun _ => totalDeg3 G) (fun _ => totalDeg3 F) := by
        refine totalDeg_prod_le _ _ _ fun j _ => ?_
        induction j using Fin.addCases with
        | left j₁ =>
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact totalDeg_coeff_le G _
          · unfold totalDeg; simp
        | right j₁ =>
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact totalDeg_coeff_le F _
          · unfold totalDeg; simp
    _ = m * totalDeg3 G + n * totalDeg3 F := by rw [Fin.sum_univ_add]; simp

/-- `Polynomial.resultant F G ≠ 0` when `F` is `z^101 + (x^101 + y^101 + c)` (`c ≠ 0`) and
`G ≠ 0` has `G.natDegree < 101`. -/
theorem resultant_fermat_ne_zero (c : ℤ) (hc : c ≠ 0)
    (G : Polynomial (Polynomial (Polynomial ℤ))) (hG_ne : G ≠ 0) (hG_lt : G.natDegree < 101) :
    let F : Polynomial (Polynomial (Polynomial ℤ)) :=
      Polynomial.X ^ 101 +
        Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C c) + Polynomial.X ^ 101)
    Polynomial.resultant F G ≠ 0 := by
  intro F
  let φQ : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℚ) := bivToQ
  let FQ : Polynomial (Polynomial (Polynomial ℚ)) := F.map φQ
  let GQ : Polynomial (Polynomial (Polynomial ℚ)) := G.map φQ
  have hFQ_eq : FQ = Polynomial.X ^ 101 +
      Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C (c : ℚ)) + Polynomial.X ^ 101) := by
    simp [FQ, F, φQ, bivToQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hFQ_irr : Irreducible FQ := by rw [hFQ_eq]; exact fermat_surface_irred c hc
  have hFQ_mon : FQ.Monic := by rw [hFQ_eq]; exact Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hFQ_deg : FQ.natDegree = 101 := by
    rw [hFQ_eq]; exact Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_add_C (by norm_num) _)
  have hF_deg : F.natDegree = 101 :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_add_C (by norm_num) _)
  have hGQ_deg : GQ.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective bivToQ_injective G
  have hGQ_ne : GQ ≠ 0 := fun h0 =>
    hG_ne (Polynomial.map_injective φQ bivToQ_injective (by simpa [GQ] using h0))
  let K := FractionRing (Polynomial (Polynomial ℚ))
  let ψ : Polynomial (Polynomial ℚ) →+* K := algebraMap _ K
  have hψ_inj : Function.Injective ψ := IsFractionRing.injective _ K
  have hFK_irr : Irreducible (FQ.map ψ) :=
    hFQ_mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp hFQ_irr
  have hGK_ne : GQ.map ψ ≠ 0 := fun h0 =>
    hGQ_ne (Polynomial.map_injective ψ hψ_inj (by simpa using h0))
  have hGK_lt : (GQ.map ψ).natDegree < (FQ.map ψ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hψ_inj,
      Polynomial.natDegree_map_eq_of_injective hψ_inj, hGQ_deg, hFQ_deg]
    exact hG_lt
  have hcop : IsCoprime (FQ.map ψ) (GQ.map ψ) :=
    hFK_irr.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Polynomial.natDegree_le_of_dvd hdvd hGK_ne; omega
  have hresK_ne : Polynomial.resultant (FQ.map ψ) (GQ.map ψ) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  intro hres0
  apply hresK_ne
  have hmapQ : φQ (Polynomial.resultant F G F.natDegree G.natDegree) =
      Polynomial.resultant FQ GQ FQ.natDegree GQ.natDegree := by
    have h := Polynomial.resultant_map_map F G F.natDegree G.natDegree φQ
    rw [hFQ_deg, hGQ_deg, ← hF_deg]
    exact h.symm
  have hzeroQ : Polynomial.resultant FQ GQ FQ.natDegree GQ.natDegree = 0 := by
    rw [← hmapQ, hres0, map_zero]
  change Polynomial.resultant (FQ.map ψ) (GQ.map ψ) (FQ.map ψ).natDegree (GQ.map ψ).natDegree = 0
  rw [Polynomial.natDegree_map_eq_of_injective hψ_inj,
    Polynomial.natDegree_map_eq_of_injective hψ_inj,
    Polynomial.resultant_map_map FQ GQ FQ.natDegree GQ.natDegree ψ, hzeroQ, map_zero]

/-- Clear rational denominators of `p : ℚ[x][y]` to obtain nonzero `H : ℤ[x][y]` with
`bivToQ H = C (C m) * p` (`1 ≤ m`). -/
theorem clear_denoms_bivQ (p : Polynomial (Polynomial ℚ)) (_hp : p ≠ 0) :
    ∃ (H : Polynomial (Polynomial ℤ)) (m : ℕ), 1 ≤ m ∧
      bivToQ H = Polynomial.C (Polynomial.C (m : ℚ)) * p := by
  let idx : Finset (ℕ × ℕ) := p.support.biUnion fun b => (p.coeff b).support.image fun a => (b, a)
  let m : ℕ := ∏ ba ∈ idx, ((p.coeff ba.1).coeff ba.2).den
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun ba _ => Nat.pos_iff_ne_zero.mp ((p.coeff ba.1).coeff ba.2).pos
  have hint : ∀ b a : ℕ, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * (p.coeff b).coeff a := by
    intro b a
    by_cases hb : b ∈ p.support
    · by_cases ha : a ∈ (p.coeff b).support
      · have hba : (b, a) ∈ idx := Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
        have hdvd : ((p.coeff b).coeff a).den ∣ m := Finset.dvd_prod_of_mem _ hba
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨((p.coeff b).coeff a).num * (k : ℤ), ?_⟩
        let q : ℚ := (p.coeff b).coeff a
        have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
          have hdn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
          calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
                rw [Rat.num_div_den q]
            _ = (q.num : ℚ) := div_mul_cancel₀ (q.num : ℚ) hdn
        calc ((q.num * (k : ℤ) : ℤ) : ℚ) = (q.num : ℚ) * (k : ℚ) := by push_cast; rfl
          _ = (q * (q.den : ℚ)) * (k : ℚ) := by rw [hq_mul]
          _ = (m : ℚ) * q := by
              rw [show (m : ℚ) = (q.den : ℚ) * (k : ℚ) by exact_mod_cast hk]; ring
      · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp ha]⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hb]⟩
  choose z hz using hint
  let H : Polynomial (Polynomial ℤ) :=
    ∑ b ∈ p.support, ∑ a ∈ (p.coeff b).support,
      Polynomial.C (Polynomial.C (z b a) * Polynomial.X ^ a) * Polynomial.X ^ b
  refine ⟨H, m, hm_pos, ?_⟩
  ext b a
  have hLHS : ((bivToQ H).coeff b).coeff a = (z b a : ℚ) := by
    simp only [bivToQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]
    have h1 : H.coeff b = ∑ b' ∈ p.support,
        (∑ a' ∈ (p.coeff b').support,
          Polynomial.C (Polynomial.C (z b' a') * Polynomial.X ^ a') * Polynomial.X ^ b').coeff b := by
      dsimp [H]; rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
    have h2 : ∀ b', (∑ a' ∈ (p.coeff b').support,
        Polynomial.C (Polynomial.C (z b' a') * Polynomial.X ^ a') * Polynomial.X ^ b').coeff b =
        ∑ a' ∈ (p.coeff b').support,
          (Polynomial.C (Polynomial.C (z b' a') * Polynomial.X ^ a') * Polynomial.X ^ b').coeff b := fun b' => by
      rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
    rw [h1]; simp_rw [h2]
    rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
    by_cases hb : b ∈ p.support
    · rw [Finset.sum_eq_single b]
      · rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
        by_cases ha : a ∈ (p.coeff b).support
        · rw [Finset.sum_eq_single a]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
              Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro a' _ hne
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
              Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
          · intro h; exact (h ha).elim
        · rw [Finset.sum_eq_zero fun a' ha' => by
              rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
                Polynomial.coeff_C_mul_X_pow, ite_eq_right (show a ≠ a' from fun he => ha (he ▸ ha'))]]
          have := hz b a; simp [Polynomial.notMem_support_iff.mp ha] at this
          rw [← this]
      · intro b' _ hne
        rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
        exact Finset.sum_eq_zero fun a' _ => by
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne), Polynomial.coeff_zero]
      · intro h; exact (h hb).elim
    · rw [Finset.sum_eq_zero fun b' hb' => by
          rw [← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
          exact Finset.sum_eq_zero fun a' _ => by
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (show b ≠ b' from fun he => hb (he ▸ hb')),
              Polynomial.coeff_zero]]
      have := hz b a; simp [Polynomial.notMem_support_iff.mp hb] at this
      rw [← this]
  rw [hLHS, hz b a]
  simp

/-- Bound the number of points `(x, y, z) ∈ S` (on `x^101 + y^101 + z^101 + c = 0`, inside
`[-X, X]^3`) satisfying `evalBiv H x y = 0` for any nonzero `H : ℤ[x][y]` with `totalDeg H ≤ D_H`,
by factoring `bivToQ H` and dispatching each irreducible factor. -/
theorem card_fermat_on_biv_le (c : ℤ) (hc_not_pow : ∀ m : ℤ, m ^ 101 ≠ c) (D_H : ℕ) :
    ∃ C_max : ℝ, 1 ≤ C_max ∧
      ∀ (S : Finset (ℤ × ℤ × ℤ)) (H : Polynomial (Polynomial ℤ)) (X : ℕ),
        1 ≤ X → H ≠ 0 → totalDeg H ≤ D_H →
        (∀ p ∈ S,
          p.1 ^ 101 + p.2.1 ^ 101 + p.2.2 ^ 101 + c = 0 ∧
          evalBiv H p.1 p.2.1 = 0 ∧
          |p.1| ≤ X ∧ |p.2.1| ≤ X ∧ |p.2.2| ≤ X) →
        (S.card : ℝ) ≤ (totalDeg H : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := card_int_points_line_fermat_le c hc_not_pow
  obtain ⟨C_hyp, hC_hyp, hhyp⟩ := card_int_points_hyperbola_le
  obtain ⟨C_crv, hC_crv, hcrv⟩ := card_int_points_irred_curve_le (max D_H 2) (le_max_right _ _)
  let C_max : ℝ := max C_lin (max C_hyp C_crv)
  have hC_max1 : 1 ≤ C_max := hC_lin.trans (le_max_left _ _)
  refine ⟨C_max, hC_max1, fun S H X hX hH_ne hH_td hS => ?_⟩
  -- Strong induction on `n = totalDeg H`.
  suffices hind : ∀ (n : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (H : Polynomial (Polynomial ℤ)),
      totalDeg H = n → H ≠ 0 → totalDeg H ≤ D_H →
      (∀ p ∈ S,
        p.1 ^ 101 + p.2.1 ^ 101 + p.2.2 ^ 101 + c = 0 ∧
        evalBiv H p.1 p.2.1 = 0 ∧
        |p.1| ≤ X ∧ |p.2.1| ≤ X ∧ |p.2.2| ≤ X) →
      (S.card : ℝ) ≤ (n : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) from
    hind (totalDeg H) S H rfl hH_ne hH_td hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S H htd_eq hH_ne hH_td hS
    have hXr_pos : (0 : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ) := by positivity
    -- Case `n = 0`: `H` is a nonzero constant, so `S = ∅`.
    by_cases hn0 : n = 0
    · subst hn0
      have hH_const : H = Polynomial.C (Polynomial.C ((H.coeff 0).coeff 0)) := by
        ext b a
        have hb0 : ∀ k, 0 < k → H.coeff k = 0 := fun k hk => by
          by_contra hne
          have hsup := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b)
            (Polynomial.mem_support_iff.mpr hne)
          change (H.coeff k).natDegree + k ≤ totalDeg H at hsup; omega
        have ha0 : ∀ k, 0 < k → (H.coeff 0).coeff k = 0 := fun k hk => by
          by_cases h0 : H.coeff 0 = 0
          · simp [h0]
          · have hsup := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b)
              (Polynomial.mem_support_iff.mpr h0)
            change (H.coeff 0).natDegree + 0 ≤ totalDeg H at hsup
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        match b, a with
        | 0, 0 => simp
        | 0, a + 1 =>
          rw [ha0 (a + 1) (by omega), Polynomial.coeff_C_zero,
            Polynomial.coeff_C_of_ne_zero (by omega : a + 1 ≠ 0)]
        | b + 1, a =>
          rw [hb0 (b + 1) (by omega), Polynomial.coeff_zero,
            Polynomial.coeff_C_of_ne_zero (by omega : b + 1 ≠ 0), Polynomial.coeff_zero]
      have hc0 : (H.coeff 0).coeff 0 ≠ 0 := fun h0 => hH_ne (by rw [hH_const, h0, map_zero, map_zero])
      have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        have := (hS p hp).2.1; rw [hH_const] at this; unfold evalBiv at this
        simp only [Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom] at this
        exact hc0 this
      simp [hEmpty]
    -- `1 ≤ n`: check irreducibility of `bivToQ H`.
    by_cases hirr : Irreducible (bivToQ H)
    · have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      suffices h1 : (S.card : ℝ) ≤ C_max * (X : ℝ) ^ (51 / 100 : ℝ) by
        calc (S.card : ℝ) ≤ 1 * C_max * (X : ℝ) ^ (51 / 100 : ℝ) := by linarith
          _ ≤ (n : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le_n (by linarith)) hXr_pos
      -- Projection `(x, y, z) ↦ (x, y)` is injective on `S` (since `z^101` is injective on `ℤ`).
      have hproj_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁.2.1 = p₂.2.1 → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hx hy
        have h1 := (hS p₁ hp₁).1; have h2 := (hS p₂ hp₂).1
        rw [hx, hy] at h1
        have hz_pow : p₁.2.2 ^ 101 = p₂.2.2 ^ 101 := by linarith
        have hz_eq : p₁.2.2 = p₂.2.2 := by
          have : (p₁.2.2 : ℝ) ^ 101 = (p₂.2.2 : ℝ) ^ 101 := by exact_mod_cast hz_pow
          exact_mod_cast (Odd.pow_injective (by decide : Odd 101)) this
        exact Prod.ext hx (Prod.ext hy hz_eq)
      -- Helper: if `totalDeg H = 1`, dispatch to line bound.
      by_cases htd1 : totalDeg H = 1
      · let a : ℤ := (H.coeff 0).coeff 1
        let b : ℤ := (H.coeff 1).coeff 0
        let e : ℤ := (H.coeff 0).coeff 0
        have heval_lin : ∀ x y : ℤ, evalBiv H x y = a * x + b * y + e := by
          intro x y
          have hH_eq : H = Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C e) +
              Polynomial.C (Polynomial.C b) * Polynomial.X := by
            ext j i
            have hhi_y : ∀ k, 1 < k → H.coeff k = 0 := fun k hk => by
              by_contra hne
              have hsup := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b)
                (Polynomial.mem_support_iff.mpr hne)
              change (H.coeff k).natDegree + k ≤ totalDeg H at hsup; omega
            have hhi_x0 : ∀ k, 1 < k → (H.coeff 0).coeff k = 0 := fun k hk => by
              by_cases h0 : H.coeff 0 = 0; · simp [h0]
              have hsup := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b)
                (Polynomial.mem_support_iff.mpr h0)
              change (H.coeff 0).natDegree + 0 ≤ totalDeg H at hsup
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hhi_x1 : ∀ k, 0 < k → (H.coeff 1).coeff k = 0 := fun k hk => by
              by_cases h0 : H.coeff 1 = 0; · simp [h0]
              have hsup := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b)
                (Polynomial.mem_support_iff.mpr h0)
              change (H.coeff 1).natDegree + 1 ≤ totalDeg H at hsup
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hc0 : (Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C e) +
                Polynomial.C (Polynomial.C b) * Polynomial.X).coeff 0 =
                Polynomial.C a * Polynomial.X + Polynomial.C e := by simp
            have hc1 : (Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C e) +
                Polynomial.C (Polynomial.C b) * Polynomial.X).coeff 1 = Polynomial.C b := by
              rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
                zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
            match j with
            | 0 =>
              rw [hc0]; match i with
              | 0 => simp [e]
              | 1 => rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0),
                      add_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
              | i + 2 => rw [hhi_x0 (i + 2) (by omega), Polynomial.coeff_add,
                          Polynomial.coeff_C_of_ne_zero (by omega : i + 2 ≠ 0), add_zero,
                          Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega : i + 1 ≠ 0)]
            | 1 =>
              rw [hc1]; match i with
              | 0 => simp [b]
              | i + 1 => rw [hhi_x1 (i + 1) (by omega),
                          Polynomial.coeff_C_of_ne_zero (by omega : i + 1 ≠ 0)]
            | j + 2 =>
              rw [hhi_y (j + 2) (by omega), Polynomial.coeff_zero, Polynomial.coeff_add,
                Polynomial.coeff_C_of_ne_zero (by omega : j + 2 ≠ 0), zero_add,
                Polynomial.coeff_mul_X, Polynomial.coeff_C_of_ne_zero (by omega : j + 1 ≠ 0),
                Polynomial.coeff_zero]
          rw [hH_eq]; unfold evalBiv
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, Int.coe_castRingHom, Int.cast_id]
          ring
        have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h0; push Not at h0
          have : totalDeg H = 0 := by
            unfold totalDeg
            refine le_antisymm (Finset.sup_le fun j hj => ?_) (Nat.zero_le _)
            by_cases hj0 : j = 0
            · subst hj0
              have : (H.coeff 0).natDegree = 0 := by
                by_contra hpos
                have hge1 : 1 ≤ (H.coeff 0).natDegree := by omega
                have hle1 : (H.coeff 0).natDegree ≤ 1 := by
                  have := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b) hj
                  change (H.coeff 0).natDegree + 0 ≤ totalDeg H at this; omega
                have heq1 : (H.coeff 0).natDegree = 1 := by omega
                exact Polynomial.leadingCoeff_ne_zero.mpr
                  (Polynomial.mem_support_iff.mp hj) (by rw [Polynomial.leadingCoeff, heq1]; exact h0.1)
              simp [this]
            · exfalso
              have hle1 : (H.coeff j).natDegree + j ≤ 1 := by
                have := Finset.le_sup (f := fun b => (H.coeff b).natDegree + b) hj
                change (H.coeff j).natDegree + j ≤ totalDeg H at this; omega
              have hj1 : j = 1 := by omega
              subst hj1
              have hd0 : (H.coeff 1).natDegree = 0 := by omega
              exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj)
                (by rw [Polynomial.leadingCoeff, hd0]; exact h0.2)
          omega
        exact (hlin S a b e X hX hab_ne fun p hp =>
          ⟨(hS p hp).1, (heval_lin p.1 p.2.1).symm.trans (hS p hp).2.1, (hS p hp).2.2⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hXr_pos)
      -- Now `2 ≤ totalDeg H`.
      have htd_ge2 : 2 ≤ totalDeg H := by omega
      -- Case `H.natDegree = 0`: `H = C p(x)` irreducible of degree `≥ 2` -> no integer roots -> `S = ∅`!
      by_cases hy0 : H.natDegree = 0
      · have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
          have hHC : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hy0
          have hev : (H.coeff 0).eval p.1 = 0 := by
            have := (hS p hp).2.1; rw [hHC] at this; unfold evalBiv at this; simpa using this
          have hQ0 : ((H.coeff 0).map (Int.castRingHom ℚ)).eval (p.1 : ℚ) = 0 := by
            change ((H.coeff 0).map (Int.castRingHom ℚ)).eval (Int.castRingHom ℚ p.1) = 0
            rw [Polynomial.eval_map]
            have := Polynomial.hom_eval₂ (H.coeff 0) (RingHom.id ℤ) (Int.castRingHom ℚ) p.1
            simp only [RingHom.comp_id] at this
            change (H.coeff 0).eval₂ (Int.castRingHom ℚ) (Int.castRingHom ℚ p.1) = 0
            rw [← this]; change Int.castRingHom ℚ ((H.coeff 0).eval p.1) = 0; rw [hev, map_zero]
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
          have hfac : bivToQ H =
              Polynomial.C (Polynomial.X - Polynomial.C (p.1 : ℚ)) * Polynomial.C q := by
            rw [hHC, bivToQ, Polynomial.coe_mapRingHom, Polynomial.map_C]
            rw [show (Polynomial.mapRingHom (Int.castRingHom ℚ)) (H.coeff 0) =
              (H.coeff 0).map (Int.castRingHom ℚ) from rfl, hq, map_mul]
          rcases hirr.isUnit_or_isUnit hfac with hu | hu
          · have := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
            rw [Polynomial.natDegree_X_sub_C] at this; omega
          · have hqd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
            have hd1 : ((H.coeff 0).map (Int.castRingHom ℚ)).natDegree = 1 := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (by
                intro h0; rw [h0, map_zero, mul_zero] at hfac; exact hirr.ne_zero hfac),
                Polynomial.natDegree_X_sub_C, hqd]
            rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hd1
            have : totalDeg H = (H.coeff 0).natDegree := by
              rw [hHC]; unfold totalDeg
              have hne : H.coeff 0 ≠ 0 := fun h0 => hH_ne (by rw [hHC, h0, map_zero])
              rw [Polynomial.support_C hne]; simp
            omega
        simp [hEmpty]; positivity
      -- Case `(swapBiv H).natDegree = 0`: symmetric, `S = ∅`!
      by_cases hx0 : (swapBiv H).natDegree = 0
      · have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
          have hsw_irr : Irreducible (bivToQ (swapBiv H)) := (irreducible_bivToQ_swapBiv H).mpr hirr
          have hsw_ne : swapBiv H ≠ 0 := fun h0 => hsw_irr.ne_zero (by simp [h0])
          have hsw_C : swapBiv H = Polynomial.C ((swapBiv H).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hx0
          have hev : ((swapBiv H).coeff 0).eval p.2.1 = 0 := by
            have := (hS p hp).2.1; rw [← evalBiv_swapBiv, hsw_C] at this
            unfold evalBiv at this; simpa using this
          have hQ0 : (((swapBiv H).coeff 0).map (Int.castRingHom ℚ)).eval (p.2.1 : ℚ) = 0 := by
            rw [Polynomial.eval_map]
            have := Polynomial.hom_eval₂ ((swapBiv H).coeff 0) (RingHom.id ℤ) (Int.castRingHom ℚ) p.2.1
            simp only [RingHom.comp_id] at this
            change ((swapBiv H).coeff 0).eval₂ (Int.castRingHom ℚ) (Int.castRingHom ℚ p.2.1) = 0
            rw [← this]; change Int.castRingHom ℚ (((swapBiv H).coeff 0).eval p.2.1) = 0
            rw [hev, map_zero]
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
          have hfac : bivToQ (swapBiv H) =
              Polynomial.C (Polynomial.X - Polynomial.C (p.2.1 : ℚ)) * Polynomial.C q := by
            rw [hsw_C, bivToQ, Polynomial.coe_mapRingHom, Polynomial.map_C]
            rw [show (Polynomial.mapRingHom (Int.castRingHom ℚ)) ((swapBiv H).coeff 0) =
              ((swapBiv H).coeff 0).map (Int.castRingHom ℚ) from rfl, hq, map_mul]
          rcases hsw_irr.isUnit_or_isUnit hfac with hu | hu
          · have := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
            rw [Polynomial.natDegree_X_sub_C] at this; omega
          · have hqd : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
            have hd1 : (((swapBiv H).coeff 0).map (Int.castRingHom ℚ)).natDegree = 1 := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (by
                intro h0; rw [h0, map_zero, mul_zero] at hfac; exact hsw_irr.ne_zero hfac),
                Polynomial.natDegree_X_sub_C, hqd]
            rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hd1
            have : totalDeg (swapBiv H) = ((swapBiv H).coeff 0).natDegree := by
              rw [hsw_C]; unfold totalDeg
              have hne : (swapBiv H).coeff 0 ≠ 0 := fun h0 => hsw_ne (by rw [hsw_C, h0, map_zero])
              rw [Polynomial.support_C hne]; simp
            rw [totalDeg_swapBiv] at this; omega
        simp [hEmpty]; positivity
      -- Case `2 ≤ H.natDegree`: project `(x, y, z) ↦ (x, y)` and apply `hcrv`.
      by_cases hy2 : 2 ≤ H.natDegree
      · let S2 : Finset (ℤ × ℤ) := S.image fun p => (p.1, p.2.1)
        have hc_eq : S.card = S2.card := (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ he =>
          hproj_inj p₁ hp₁ p₂ hp₂ (Prod.mk.inj he).1 (Prod.mk.inj he).2).symm
        rw [hc_eq]
        exact (hcrv S2 H X hX hirr (hH_td.trans (le_max_left _ _)) hy2 fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact ⟨(hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2.1⟩).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hXr_pos)
      -- Case `H.natDegree = 1` and `2 ≤ (swapBiv H).natDegree`: swap `(x, y)` and apply `hcrv`.
      by_cases hx2 : 2 ≤ (swapBiv H).natDegree
      · let S2 : Finset (ℤ × ℤ) := S.image fun p => (p.2.1, p.1)
        have hc_eq : S.card = S2.card := (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ he =>
          hproj_inj p₁ hp₁ p₂ hp₂ (Prod.mk.inj he).2 (Prod.mk.inj he).1).symm
        rw [hc_eq]
        exact (hcrv S2 (swapBiv H) X hX ((irreducible_bivToQ_swapBiv H).mpr hirr)
          ((totalDeg_swapBiv H).le.trans (hH_td.trans (le_max_left _ _))) hx2 fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact ⟨by rw [evalBiv_swapBiv]; exact (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.1⟩).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hXr_pos)
      -- Remaining case: `H.natDegree = 1`, `(swapBiv H).natDegree = 1`, `totalDeg H ≥ 2` → hyperbola!
      have hy1 : H.natDegree = 1 := by omega
      have hx1 : (swapBiv H).natDegree = 1 := by omega
      have ha11 : (H.coeff 1).coeff 1 ≠ 0 := by
        intro h0
        have hle1 : totalDeg H ≤ 1 := by
          unfold totalDeg; refine Finset.sup_le fun b hb => ?_
          have hb_le : b ≤ 1 := (Polynomial.le_natDegree_of_mem_supp b hb).trans hy1.le
          by_cases hb0 : b = 0
          · subst hb0
            have : (H.coeff 0).natDegree ≤ 1 := by
              by_contra hgt
              have hd := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hb)
              have hsw := coeff_eq_zero_of_natDegree_swapBiv_lt H (by omega : (swapBiv H).natDegree < (H.coeff 0).natDegree) 0
              exact hd hsw
            omega
          · have hb1 : b = 1 := by omega
            subst hb1
            have : (H.coeff 1).natDegree = 0 := by
              by_contra hpos
              have hd := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hb)
              by_cases h1 : (H.coeff 1).natDegree = 1
              · rw [Polynomial.leadingCoeff, h1] at hd; exact hd h0
              · exact hd (coeff_eq_zero_of_natDegree_swapBiv_lt H (by omega : (swapBiv H).natDegree < (H.coeff 1).natDegree) 1)
            omega
        omega
      let S2 : Finset (ℤ × ℤ) := S.image fun p => (p.1, p.2.1)
      have hc_eq : S.card = S2.card := (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ he =>
        hproj_inj p₁ hp₁ p₂ hp₂ (Prod.mk.inj he).1 (Prod.mk.inj he).2).symm
      rw [hc_eq]
      exact (hhyp S2 H X hX hirr hy1 hx1 ha11 fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact ⟨(hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2.1⟩).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hXr_pos)
    -- Reducible case: split `bivToQ H = p₁ * p₂` into two non-unit factors.
    · have hnu : ¬ IsUnit (bivToQ H) := by
        intro hu
        have h1 : (bivToQ H).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2 : ((bivToQ H).coeff 0).natDegree = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h1] at hu
          exact Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp hu)
        have : totalDegQ (bivToQ H) = 0 := by
          unfold totalDegQ; refine le_antisymm (Finset.sup_le fun b hb => ?_) (Nat.zero_le _)
          have hb0 : b = 0 := by have := Polynomial.le_natDegree_of_mem_supp b hb; omega
          subst hb0; simp [h2]
        rw [totalDegQ_bivToQ] at this; omega
      have hfac : ∃ p₁ p₂ : Polynomial (Polynomial ℚ),
          bivToQ H = p₁ * p₂ ∧ ¬ IsUnit p₁ ∧ ¬ IsUnit p₂ := by
        by_contra hall; push Not at hall
        exact hirr ⟨hnu, fun a b hab => by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (hall a b hab ha)⟩
      obtain ⟨p₁, p₂, hmul, hnu₁, hnu₂⟩ := hfac
      have hHQ_ne : bivToQ H ≠ 0 := fun h0 => hH_ne (bivToQ_injective (by simpa using h0))
      have hp₁_ne : p₁ ≠ 0 := fun h0 => hHQ_ne (by rw [hmul, h0, zero_mul])
      have hp₂_ne : p₂ ≠ 0 := fun h0 => hHQ_ne (by rw [hmul, h0, mul_zero])
      obtain ⟨H₁, m₁, hm₁, hH₁⟩ := clear_denoms_bivQ p₁ hp₁_ne
      obtain ⟨H₂, m₂, hm₂, hH₂⟩ := clear_denoms_bivQ p₂ hp₂_ne
      have hdeg_pos : ∀ p : Polynomial (Polynomial ℚ), p ≠ 0 → ¬ IsUnit p → 1 ≤ totalDegQ p := by
        intro p hp hnu_p
        by_contra h0
        have ht0 : totalDegQ p = 0 := by omega
        have hp_c : p = Polynomial.C (Polynomial.C ((p.coeff 0).coeff 0)) := by
          ext b a
          have hb0 : ∀ k, 0 < k → p.coeff k = 0 := fun k hk => by
            by_contra hne
            have hsup := Finset.le_sup (f := fun b => (p.coeff b).natDegree + b)
              (Polynomial.mem_support_iff.mpr hne)
            change (p.coeff k).natDegree + k ≤ totalDegQ p at hsup; omega
          have ha0 : ∀ k, 0 < k → (p.coeff 0).coeff k = 0 := fun k hk => by
            by_cases h0' : p.coeff 0 = 0; · simp [h0']
            have hsup := Finset.le_sup (f := fun b => (p.coeff b).natDegree + b)
              (Polynomial.mem_support_iff.mpr h0')
            change (p.coeff 0).natDegree + 0 ≤ totalDegQ p at hsup
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          match b, a with
          | 0, 0 => simp
          | 0, a + 1 => simp [ha0 (a + 1) (by omega), Polynomial.coeff_C_of_ne_zero (by omega : a + 1 ≠ 0)]
          | b + 1, a => simp [hb0 (b + 1) (by omega), Polynomial.coeff_C_of_ne_zero (by omega : b + 1 ≠ 0)]
        have hc_ne : (p.coeff 0).coeff 0 ≠ 0 := fun h => hp (by rw [hp_c, h, map_zero, map_zero])
        exact hnu_p (by rw [hp_c]; exact IsUnit.map Polynomial.C (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr hc_ne)))
      have htd_m₁ : totalDeg H₁ = totalDegQ p₁ := by
        rw [← totalDegQ_bivToQ, hH₁]
        have hu : Polynomial.C (Polynomial.C (m₁ : ℚ)) ≠ 0 := by
          simp; omega
        rw [totalDegQ_mul_eq hu hp₁_ne]
        have h0 : totalDegQ (Polynomial.C (Polynomial.C (m₁ : ℚ))) = 0 := by
          unfold totalDegQ; refine le_antisymm (Finset.sup_le fun b hb => ?_) (Nat.zero_le _)
          have : b = 0 := by
            by_contra hne; exact Polynomial.mem_support_iff.mp hb (Polynomial.coeff_C_of_ne_zero hne)
          subst this; simp
        omega
      have htd_m₂ : totalDeg H₂ = totalDegQ p₂ := by
        rw [← totalDegQ_bivToQ, hH₂]
        have hu : Polynomial.C (Polynomial.C (m₂ : ℚ)) ≠ 0 := by
          simp; omega
        rw [totalDegQ_mul_eq hu hp₂_ne]
        have h0 : totalDegQ (Polynomial.C (Polynomial.C (m₂ : ℚ))) = 0 := by
          unfold totalDegQ; refine le_antisymm (Finset.sup_le fun b hb => ?_) (Nat.zero_le _)
          have : b = 0 := by
            by_contra hne; exact Polynomial.mem_support_iff.mp hb (Polynomial.coeff_C_of_ne_zero hne)
          subst this; simp
        omega
      have hsum_td : totalDeg H₁ + totalDeg H₂ = n := by
        rw [htd_m₁, htd_m₂, ← totalDegQ_mul_eq hp₁_ne hp₂_ne, ← hmul, totalDegQ_bivToQ, htd_eq]
      have h1_pos : 1 ≤ totalDeg H₁ := htd_m₁ ▸ hdeg_pos p₁ hp₁_ne hnu₁
      have h2_pos : 1 ≤ totalDeg H₂ := htd_m₂ ▸ hdeg_pos p₂ hp₂_ne hnu₂
      have hH₁_ne : H₁ ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hH₁
        have hu : Polynomial.C (Polynomial.C (m₁ : ℚ)) ≠ 0 := by simp; omega
        exact (mul_ne_zero hu hp₁_ne) hH₁.symm
      have hH₂_ne : H₂ ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hH₂
        have hu : Polynomial.C (Polynomial.C (m₂ : ℚ)) ≠ 0 := by simp; omega
        exact (mul_ne_zero hu hp₂_ne) hH₂.symm
      have hprod_eq : Polynomial.C (Polynomial.C ((m₁ * m₂ : ℕ) : ℤ)) * H = H₁ * H₂ := by
        apply bivToQ_injective
        simp only [map_mul, bivToQ, Polynomial.coe_mapRingHom, Polynomial.map_C, Int.coe_castRingHom]
        change Polynomial.C (Polynomial.C ((m₁ * m₂ : ℕ) : ℚ)) * bivToQ H = bivToQ H₁ * bivToQ H₂
        rw [hmul, hH₁, hH₂]; push_cast; simp only [map_mul]; ring
      let S₁ := S.filter fun p => evalBiv H₁ p.1 p.2.1 = 0
      let S₂ := S.filter fun p => evalBiv H₂ p.1 p.2.1 = 0
      have hcov : S ⊆ S₁ ∪ S₂ := fun p hp => by
        have h0 := (hS p hp).2.1
        have h1 := congr_arg (fun g => evalBiv g p.1 p.2.1) hprod_eq
        have hLHS : evalBiv (Polynomial.C (Polynomial.C ((m₁ * m₂ : ℕ) : ℤ)) * H) p.1 p.2.1 = 0 := by
          unfold evalBiv at h0 ⊢; rw [Polynomial.eval₂_mul, h0, mul_zero]
        have hRHS : evalBiv (H₁ * H₂) p.1 p.2.1 = evalBiv H₁ p.1 p.2.1 * evalBiv H₂ p.1 p.2.1 := by
          unfold evalBiv; exact Polynomial.eval₂_mul _ _
        rw [hLHS, hRHS] at h1
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hb1 := ih (totalDeg H₁) (by omega) S₁ H₁ rfl hH₁_ne (by omega) fun p hp => by
        have hps := hS p (Finset.mem_filter.mp hp).1
        exact ⟨hps.1, (Finset.mem_filter.mp hp).2, hps.2.2⟩
      have hb2 := ih (totalDeg H₂) (by omega) S₂ H₂ rfl hH₂_ne (by omega) fun p hp => by
        have hps := hS p (Finset.mem_filter.mp hp).1
        exact ⟨hps.1, (Finset.mem_filter.mp hp).2, hps.2.2⟩
      calc (S.card : ℝ) ≤ ((S₁.card + S₂.card : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S₁ S₂)
        _ = (S₁.card : ℝ) + (S₂.card : ℝ) := by push_cast; rfl
        _ ≤ (totalDeg H₁ : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) +
            (totalDeg H₂ : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) := add_le_add hb1 hb2
        _ = (n : ℝ) * C_max * (X : ℝ) ^ (51 / 100 : ℝ) := by
            have : (totalDeg H₁ : ℝ) + (totalDeg H₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum_td
            linear_combination this * C_max * (X : ℝ) ^ (51 / 100 : ℝ)

/-- Cardinality of the discrete triangle `{(a, b) | a + b ≤ N}` is `(N + 1) * (N + 2) / 2`. -/
private theorem card_discrete_triangle (N : ℕ) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ab => ab.1 + ab.2 ≤ N).card =
      (N + 1) * (N + 2) / 2 := by
  let T0 := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ab => ab.1 + ab.2 < N + 1
  have heq_set : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ab => ab.1 + ab.2 ≤ N) = T0 := by
    ext p; simp [T0]
  rw [heq_set]
  have hpart : T0 = (Finset.range (N + 1)).biUnion fun m =>
      (Finset.range (m + 1)).image fun r => (r, m - r) := by
    ext p; constructor
    · intro hp
      exact Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩⟩
    · intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hr⟩
      rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
      have hm' := Finset.mem_range.mp hm; have hr'' := Finset.mem_range.mp hr'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
  have hdisj : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint
      fun m => (Finset.range (m + 1)).image fun r => (r, m - r) := by
    intro m₁ _ m₂ _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, e1⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, e2⟩
      have he := e1.trans e2.symm
      have hf := congr_arg Prod.fst he; have hs := congr_arg Prod.snd he
      have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂
      exact hne (by omega)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum : ∑ m ∈ Finset.range (N + 1), ((Finset.range (m + 1)).image fun r => (r, m - r)).card =
      ∑ m ∈ Finset.range (N + 1), (m + 1) :=
    Finset.sum_congr rfl fun m _ => by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.fst h), Finset.card_range]
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h2 := Finset.sum_range_id_mul_two (N + 1)
  rw [Nat.add_sub_cancel] at h2
  have h3 : 2 * (∑ x ∈ Finset.range (N + 1), x + (N + 1)) = (N + 1) * (N + 2) := by
    rw [mul_add, mul_comm 2 (∑ x ∈ Finset.range (N + 1), x), h2]; ring
  omega

/-- Index set `{(a, b, e) | a + b + e ≤ D ∧ e < 101}`. -/
private def surfMonomials (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (D + 1) ×ˢ Finset.range (D + 1)) ×ˢ Finset.range 101).filter
    (fun abe => abe.1.1 + abe.1.2 + abe.2 ≤ D) |>.image
    fun abe => (abe.1.1, abe.1.2, abe.2)

private theorem surfMonomials_sum_le {D : ℕ} {j : ℕ × ℕ × ℕ} (hj : j ∈ surfMonomials D) :
    j.1 + j.2.1 + j.2.2 ≤ D := by
  rcases Finset.mem_image.mp hj with ⟨⟨⟨a, b⟩, e⟩, hm, rfl⟩
  exact (Finset.mem_filter.mp hm).2

private theorem surfMonomials_e_lt {D : ℕ} {j : ℕ × ℕ × ℕ} (hj : j ∈ surfMonomials D) :
    j.2.2 < 101 := by
  rcases Finset.mem_image.mp hj with ⟨⟨⟨a, b⟩, e⟩, hm, rfl⟩
  exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2

private theorem card_surfMonomials_bounds_gen (D D' : ℕ) (hDD' : D' + 100 ≤ D) :
    (D' + 1) * (D' + 2) / 2 * 101 ≤ (surfMonomials D).card ∧
    (surfMonomials D).card ≤ 101 * ((D + 1) * (D + 2) / 2) := by
  have hinj : Function.Injective (fun abe : (ℕ × ℕ) × ℕ => (abe.1.1, abe.1.2, abe.2)) :=
    fun ⟨⟨a₁, b₁⟩, e₁⟩ ⟨⟨a₂, b₂⟩, e₂⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
  constructor
  · let Jsub : Finset (ℕ × ℕ × ℕ) :=
      (((Finset.range (D' + 1) ×ˢ Finset.range (D' + 1)).filter fun ab => ab.1 + ab.2 ≤ D') ×ˢ
        Finset.range 101).image fun abe => (abe.1.1, abe.1.2, abe.2)
    have hsub : Jsub ⊆ surfMonomials D := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨⟨⟨a, b⟩, e⟩, hmem, rfl⟩
      obtain ⟨hab, he⟩ := Finset.mem_product.mp hmem
      have hab_s := (Finset.mem_filter.mp hab).2
      have hab_p := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have ha := Finset.mem_range.mp hab_p.1
      have hb := Finset.mem_range.mp hab_p.2
      have he_lt := Finset.mem_range.mp he
      exact Finset.mem_image.mpr ⟨((a, b), e), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, he⟩,
         by omega⟩, rfl⟩
    have hcard : Jsub.card = (D' + 1) * (D' + 2) / 2 * 101 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
        card_discrete_triangle D', Finset.card_range]
    exact hcard ▸ Finset.card_le_card hsub
  · have hsub : surfMonomials D ⊆
        (((Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter fun ab => ab.1 + ab.2 ≤ D) ×ˢ
          Finset.range 101).image fun abe => (abe.1.1, abe.1.2, abe.2) := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨⟨⟨a, b⟩, e⟩, hmem, rfl⟩
      obtain ⟨hpr, hsum⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hab, he⟩ := Finset.mem_product.mp hpr
      have ha := Finset.mem_range.mp (Finset.mem_product.mp hab).1
      have hb := Finset.mem_range.mp (Finset.mem_product.mp hab).2
      exact Finset.mem_image.mpr ⟨((a, b), e), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, by omega⟩, he⟩, rfl⟩
    calc (surfMonomials D).card ≤ _ := Finset.card_le_card hsub
      _ = (D + 1) * (D + 2) / 2 * 101 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
            card_discrete_triangle D, Finset.card_range]
      _ = 101 * ((D + 1) * (D + 2) / 2) := mul_comm _ _

private theorem surf_exponent_gap (m : ℕ) (hm : m ≤ 101 * (4001 * 4002 / 2)) :
    100 * (m * 4000) + 100 ≤ 17 * 19772987000000 := by omega

private theorem totalDeg3_fermat_le (c : ℤ) :
    totalDeg3 (Polynomial.X ^ 101 +
      Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C c) + Polynomial.X ^ 101) :
        Polynomial (Polynomial (Polynomial ℤ))) ≤ 101 := by
  let F : Polynomial (Polynomial (Polynomial ℤ)) :=
    Polynomial.X ^ 101 +
      Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C c) + Polynomial.X ^ 101)
  change totalDeg3 F ≤ 101
  unfold totalDeg3
  refine Finset.sup_le fun e he => ?_
  by_cases he101 : e = 101
  · subst he101
    have hc101 : F.coeff 101 = 1 := by
      dsimp [F]
      rw [Polynomial.coeff_X_pow, ite_eq_left rfl,
        Polynomial.coeff_C_of_ne_zero (by norm_num : (101 : ℕ) ≠ 0), add_zero]
    rw [hc101]
    have htd1 : totalDeg (1 : Polynomial (Polynomial ℤ)) = 0 := by
      unfold totalDeg; refine le_antisymm (Finset.sup_le fun b hb => ?_) (Nat.zero_le _)
      have hb0 : b = 0 := by
        by_contra hne
        exact Polynomial.mem_support_iff.mp hb (by
          rw [show (1 : Polynomial (Polynomial ℤ)) = Polynomial.C 1 from (map_one _).symm,
            Polynomial.coeff_C_of_ne_zero hne])
      subst hb0
      rw [show (1 : Polynomial (Polynomial ℤ)).coeff 0 = 1 from by
        rw [show (1 : Polynomial (Polynomial ℤ)) = Polynomial.C 1 from (map_one _).symm,
          Polynomial.coeff_C_zero], Polynomial.natDegree_one, add_zero]
    omega
  · by_cases he0 : e = 0
    · subst he0
      dsimp [F]
      rw [Polynomial.coeff_X_pow,
        ite_eq_right (by norm_num : (0 : ℕ) ≠ 101), zero_add, Polynomial.coeff_C_zero]
      refine (totalDeg_add_le _ _).trans (max_le ?_ ?_)
      · unfold totalDeg
        have hne : (Polynomial.X ^ 101 + Polynomial.C c : Polynomial ℤ) ≠ 0 :=
          (Polynomial.monic_X_pow_add_C c (by norm_num)).ne_zero
        rw [Polynomial.support_C hne, Finset.sup_singleton, Polynomial.coeff_C_zero, add_zero,
          Polynomial.natDegree_X_pow_add_C]
      · unfold totalDeg
        rw [show (Polynomial.X : Polynomial (Polynomial ℤ)) ^ 101 = Polynomial.monomial 101 1 from
          Polynomial.X_pow_eq_monomial 101, Polynomial.support_monomial 101 one_ne_zero]
        simp
    · exfalso; exact (Polynomial.mem_support_iff.mp he) (by
        dsimp [F]
        rw [Polynomial.coeff_X_pow, ite_eq_right he101,
          zero_add, Polynomial.coeff_C_of_ne_zero he0])

set_option maxHeartbeats 800000 in
/-- Main sublinear bound for `k = 101` (generalized over symbolic surface parameters so Lean
never reduces concrete `Finset.range 4001` or `Fin 19772987000000`). -/
private theorem bad_count_sublinear_101_gen (c : ℤ)
    (hc_not_pow : c ∉ Set.range (fun m : ℤ => m ^ 101))
    (D_surf K_tri E_surf : ℕ) (hE_pos : 1 ≤ E_surf)
    (hM_ge_p : K_tri * (K_tri + 1) / 2 ≤ (surfMonomials D_surf).card)
    (hE_le_p : E_surf ≤ (K_tri - 1) * K_tri * (K_tri + 1) / 3)
    (hgap : 100 * ((surfMonomials D_surf).card * D_surf) + 100 ≤ 17 * E_surf) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℕ, 1 ≤ T →
      letI := Classical.propDecidable
      (((Finset.Icc (-(T : ℤ)) (T : ℤ)).filter fun t =>
          ∃ u v : ℤ, t ^ 101 - c = u ^ 101 - v ^ 101).card : ℝ) ≤
        K * (T : ℝ) ^ (8585 / 10000 : ℝ) := by
  have hc_np : ∀ m : ℤ, m ^ 101 ≠ c := fun m hm => hc_not_pow ⟨m, hm⟩
  have hc_ne : c ≠ 0 := fun h0 => hc_np 0 (by simp [h0])
  have hodd101 : Odd 101 := ⟨50, by norm_num⟩
  let D_H : ℕ := 101 * D_surf + 10100
  obtain ⟨C_fac, hC_fac1, hfac⟩ := card_fermat_on_biv_le c hc_np D_H
  let J : Finset (ℕ × ℕ × ℕ) := surfMonomials D_surf
  let M : ℕ := J.card
  have hM_ge : K_tri * (K_tri + 1) / 2 ≤ M := hM_ge_p
  have hsumDeg_le : ∑ j ∈ J, (j.1 + j.2.1 + j.2.2) ≤ M * D_surf := by
    calc ∑ j ∈ J, (j.1 + j.2.1 + j.2.2)
        ≤ ∑ _j ∈ J, D_surf := Finset.sum_le_sum fun j hj => by
          rcases Finset.mem_image.mp hj with ⟨⟨⟨a, b⟩, e⟩, hm, rfl⟩
          exact (Finset.mem_filter.mp hm).2
      _ = M * D_surf := by simp [M]
  -- Threshold `X_big`: ensures `p > 101 * |c|` and `M! < X`.
  let X_big : ℕ := max ((101 * c.natAbs + 1) ^ 6) (M.factorial + 1) + 1
  let C_surf : ℝ := 3 * 101 * 16 * (D_H : ℝ) * C_fac
  let K_small : ℝ := (2 * X_big + 1 : ℕ)
  let K_big : ℝ := C_surf * ((2 * (1 + c.natAbs) : ℕ) : ℝ)
  refine ⟨K_small + K_big, by positivity, fun T hT => ?_⟩
  let bad := @Finset.filter ℤ (fun t => ∃ u v : ℤ, t ^ 101 - c = u ^ 101 - v ^ 101)
    (Classical.decPred _) (Finset.Icc (-(T : ℤ)) (T : ℤ))
  change (bad.card : ℝ) ≤ (K_small + K_big) * (T : ℝ) ^ (8585 / 10000 : ℝ)
  let X : ℕ := Nat.ceil (((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ))
  have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hX_ge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ 1 + c.natAbs by omega))
        (Real.one_le_rpow hT1r (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hX_le_rpow : (X : ℝ) ≤ ((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (a := ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ)) (by positivity)
    have h2 : (1 : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ 1 + c.natAbs by omega))
        (Real.one_le_rpow hT1r (by norm_num))
    calc (X : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) + 1 := h1.le
      _ ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) +
          ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by linarith [h2]
      _ = ((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by push_cast; ring
  -- Small `X` branch.
  by_cases hsmall : X < X_big
  · have hT_le_X : T ≤ X := by
      have : (T : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
        calc (T : ℝ) = 1 * (T : ℝ) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
          _ ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) :=
              mul_le_mul (by exact_mod_cast (show 1 ≤ 1 + c.natAbs by omega))
                (Real.rpow_le_rpow_of_exponent_le hT1r (by norm_num)) (by positivity) (by positivity)
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hcard : bad.card ≤ 2 * T + 1 := by
      calc bad.card ≤ (Finset.Icc (-(T : ℤ)) (T : ℤ)).card :=
            Finset.card_le_card (@Finset.filter_subset _ _ (Classical.decPred _) _)
        _ = 2 * T + 1 := by simp [Int.card_Icc]; omega
    have hle : (bad.card : ℝ) ≤ K_small := by
      dsimp [K_small]; exact_mod_cast hcard.trans (by omega)
    have hT_pow : (1 : ℝ) ≤ (T : ℝ) ^ (8585 / 10000 : ℝ) := Real.one_le_rpow hT1r (by norm_num)
    have : 0 ≤ K_big := by positivity
    nlinarith
  push Not at hsmall
  -- Map `t ∈ bad` injectively into `Surf ⊆ [-X, X]^3` on `x^101 + y^101 + z^101 + c = 0`.
  have hex_uv : ∀ t ∈ bad, ∃ u v : ℤ,
      u ^ 101 + (-v) ^ 101 + (-t) ^ 101 + c = 0 ∧ |u| ≤ X ∧ |-v| ≤ X ∧ |-t| ≤ X := by
    intro t ht
    obtain ⟨htI, u, v, huv⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ht
    have hne : u ≠ v := fun he => by
      subst he; simp at huv; exact hc_np t (by linarith)
    have hsurf : u ^ 101 + (-v) ^ 101 + (-t) ^ 101 + c = 0 := by
      have hv : (-v) ^ 101 = -(v ^ 101) := hodd101.neg_pow v
      have ht' : (-t) ^ 101 = -(t ^ 101) := hodd101.neg_pow t
      rw [hv, ht']; linarith
    have ht_abs : |t| ≤ (T : ℤ) := abs_le.mpr (Finset.mem_Icc.mp htI)
    have hmax_bd : max |u| |v| ≤ (X : ℤ) := by
      have h100 : ((max |u| |v| : ℤ) : ℝ) ^ (100 : ℕ) ≤
          ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 : ℕ) := by
        have h1 : (max |u| |v|) ^ 100 ≤ |t ^ 101 - c| := huv ▸ max_pow_100_le_abs_diff_101 hne
        have h2 : |t ^ 101 - c| ≤ (T : ℤ) ^ 101 + |c| := by
          calc |t ^ 101 - c| ≤ |t ^ 101| + |c| := abs_sub _ _
            _ = |t| ^ 101 + |c| := by rw [abs_pow]
            _ ≤ (T : ℤ) ^ 101 + |c| := by
                have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 101; linarith
        have h3 : (T : ℤ) ^ 101 + |c| ≤ (1 + (c.natAbs : ℤ)) * (T : ℤ) ^ 101 := by
          have : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs c
          have hT101 : (1 : ℤ) ≤ (T : ℤ) ^ 101 := one_le_pow₀ (by exact_mod_cast hT)
          nlinarith [Nat.zero_le c.natAbs]
        have htot : (max |u| |v|) ^ 100 ≤ (1 + (c.natAbs : ℤ)) * (T : ℤ) ^ 101 := h1.trans (h2.trans h3)
        have htot_r := (Int.cast_le (R := ℝ)).mpr htot
        simpa only [Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast,
          Nat.cast_add, Nat.cast_one] using htot_r
      have hreal : ((max |u| |v| : ℤ) : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
        have hm0 : (0 : ℝ) ≤ ((max |u| |v| : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
          exact_mod_cast this
        calc ((max |u| |v| : ℤ) : ℝ)
            = (((max |u| |v| : ℤ) : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
          _ ≤ (((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 : ℕ)) ^ (1 / 100 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h100 (by norm_num)
          _ = ((1 + c.natAbs : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc ((1 + c.natAbs : ℕ) : ℝ) ^ (1 / 100 : ℝ)
                  ≤ ((1 + c.natAbs : ℕ) : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 1 + c.natAbs by omega)) (by norm_num)
                _ = _ := Real.rpow_one _
      have : ((max |u| |v| : ℤ) : ℝ) ≤ (X : ℝ) := hreal.trans (Nat.le_ceil _)
      exact_mod_cast this
    have ht_le_X : |-t| ≤ (X : ℤ) := by
      rw [abs_neg]
      have hT_le_X : T ≤ X := by
        have : (T : ℝ) ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) := by
          calc (T : ℝ) = 1 * (T : ℝ) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
            _ ≤ ((1 + c.natAbs : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ) :=
                mul_le_mul (by exact_mod_cast (show 1 ≤ 1 + c.natAbs by omega))
                  (Real.rpow_le_rpow_of_exponent_le hT1r (by norm_num)) (by positivity) (by positivity)
        exact_mod_cast this.trans (Nat.le_ceil _)
      exact ht_abs.trans (by exact_mod_cast hT_le_X)
    exact ⟨u, v, hsurf, (le_max_left _ _).trans hmax_bd,
      by rw [abs_neg]; exact (le_max_right _ _).trans hmax_bd, ht_le_X⟩
  choose uOf vOf hOf using hex_uv
  let Surf : Finset (ℤ × ℤ × ℤ) := bad.attach.image fun t => (uOf t.1 t.2, -vOf t.1 t.2, -t.1)
  have hbad_eq : bad.card = Surf.card := by
    rw [← Finset.card_attach (s := bad)]
    refine (Finset.card_image_of_injOn fun t₁ _ t₂ _ he => ?_).symm
    have h3 : -t₁.1 = -t₂.1 := congr_arg (fun p : ℤ × ℤ × ℤ => p.2.2) he
    exact Subtype.ext (by linarith)
  -- Pick prime `p ∈ (⌈X^(17/100)⌉, 2 * ⌈X^(17/100)⌉]`.
  let Q : ℕ := Nat.ceil ((X : ℝ) ^ (17 / 100 : ℝ))
  have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge1
  have hQ_ge : (X : ℝ) ^ (17 / 100 : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_pos : 1 ≤ Q := by
    have := (Real.one_le_rpow hX1r (by norm_num : (0 : ℝ) ≤ 17 / 100)).trans hQ_ge
    exact_mod_cast this
  have hQ_le : (Q : ℝ) ≤ 2 * (X : ℝ) ^ (17 / 100 : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (a := (X : ℝ) ^ (17 / 100 : ℝ)) (by positivity)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (17 / 100 : ℝ) := Real.one_le_rpow hX1r (by norm_num)
    linarith
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt_c : 101 * c.natAbs < p := by
    have h1 : (101 * c.natAbs + 1 : ℕ) ^ 6 ≤ X := by omega
    have h2 : ((101 * c.natAbs + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (17 / 100 : ℝ) := by
      calc ((101 * c.natAbs + 1 : ℕ) : ℝ)
          = (((101 * c.natAbs + 1 : ℕ) : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1) (by norm_num)
        _ ≤ (X : ℝ) ^ (17 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1r (by norm_num)
    have h3 : (101 * c.natAbs + 1 : ℕ) ≤ Q := by exact_mod_cast h2.trans hQ_ge
    omega
  have hp_ndvd_101 : ¬ (p : ℤ) ∣ 101 := fun hd => by
    have hp101 : p ≤ 101 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
    have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc_ne
    nlinarith
  have hp_ndvd_c : ¬ (p : ℤ) ∣ c := fun hd => by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne) (Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd))
    omega
  -- Key determinant inequality: `M! * X ^ (M * D_surf) < p ^ E_surf`.
  have hdet_ineq : (M.factorial : ℤ) * (X : ℤ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) < (p : ℤ) ^ E_surf := by
    have hMfac_lt : (M.factorial : ℝ) < (X : ℝ) := by exact_mod_cast (show M.factorial < X by omega)
    have h1 : (M.factorial : ℝ) * (X : ℝ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) <
        (X : ℝ) ^ (M * D_surf + 1) := by
      have hpow : (X : ℝ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) ≤ (X : ℝ) ^ (M * D_surf) :=
        pow_le_pow_right₀ hX1r hsumDeg_le
      rw [pow_succ']
      calc (M.factorial : ℝ) * (X : ℝ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2))
          ≤ (M.factorial : ℝ) * (X : ℝ) ^ (M * D_surf) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ < (X : ℝ) * (X : ℝ) ^ (M * D_surf) := mul_lt_mul_of_pos_right hMfac_lt (by positivity)
    have h2 : (X : ℝ) ^ (M * D_surf + 1) ≤ (p : ℝ) ^ E_surf := by
      calc (X : ℝ) ^ (M * D_surf + 1)
          = (X : ℝ) ^ ((M * D_surf + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (X : ℝ) ^ ((17 / 100 : ℝ) * (E_surf : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hX1r ?_
            have hgr : (100 : ℝ) * ((M * D_surf : ℕ) : ℝ) + 100 ≤ 17 * (E_surf : ℝ) := by
              exact_mod_cast hgap
            push_cast at hgr ⊢; linarith
        _ = ((X : ℝ) ^ (17 / 100 : ℝ)) ^ E_surf := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ (Q : ℝ) ^ E_surf := pow_le_pow_left₀ (by positivity) hQ_ge E_surf
        _ ≤ (p : ℝ) ^ E_surf := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_gt.le) E_surf
    have h3 : ((M.factorial : ℤ) * (X : ℤ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) : ℝ) <
        ((p : ℤ) ^ E_surf : ℝ) := by push_cast; exact h1.trans_le h2
    exact_mod_cast h3
  -- Bound any subset `S_rot ⊆ [-X, X]^3` on `x^101 + y^101 + z^101 + c = 0` with `p ∤ z`.
  have hgood_z : ∀ S_rot : Finset (ℤ × ℤ × ℤ),
      (∀ q ∈ S_rot,
        q.1 ^ 101 + q.2.1 ^ 101 + q.2.2 ^ 101 + c = 0 ∧
        ¬ (p : ℤ) ∣ q.2.2 ∧
        |q.1| ≤ X ∧ |q.2.1| ≤ X ∧ |q.2.2| ≤ X) →
      (S_rot.card : ℝ) ≤ (101 * p ^ 2 : ℕ) * (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ) := by
    intro S_rot hSr
    let modM (q : ℤ × ℤ × ℤ) : ZMod p × ZMod p × ZMod p := ((q.1 : ZMod p), (q.2.1 : ZMod p), (q.2.2 : ZMod p))
    let classes := S_rot.image modM
    have hcls_card : classes.card ≤ 101 * p ^ 2 := by
      let xy := classes.image fun t => (t.1, t.2.1)
      have hxy : xy.card ≤ p ^ 2 := by
        calc xy.card ≤ Fintype.card (ZMod p × ZMod p) := Finset.card_le_univ xy
          _ = p ^ 2 := by simp [Fintype.card_prod, ZMod.card, pow_two]
      have hpart : classes.card = ∑ t ∈ xy, (classes.filter (fun u => (u.1, u.2.1) = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; constructor
          · intro hu; exact Finset.mem_biUnion.mpr ⟨(u.1, u.2.1), Finset.mem_image_of_mem _ hu,
              Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
          · intro hu; rcases Finset.mem_biUnion.mp hu with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
        · intro t₁ _ t₂ _ hne; exact Finset.disjoint_left.mpr fun u h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfib : ∀ t ∈ xy, (classes.filter (fun u => (u.1, u.2.1) = t)).card ≤ 101 := by
        intro t _
        let poly : Polynomial (ZMod p) := Polynomial.X ^ 101 + Polynomial.C (t.1 ^ 101 + t.2 ^ 101 + (c : ZMod p))
        have hpoly_ne : poly ≠ 0 := (Polynomial.monic_X_pow_add_C _ (by norm_num)).ne_zero
        let zs := (classes.filter (fun u => (u.1, u.2.1) = t)).image (fun u => u.2.2)
        have hce : (classes.filter (fun u => (u.1, u.2.1) = t)).card = zs.card := by
          refine (Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ hz => ?_).symm
          have h12 := (Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm
          exact Prod.ext (Prod.mk.inj h12).1 (Prod.ext (Prod.mk.inj h12).2 hz)
        rw [hce]
        have hsub : zs ⊆ poly.roots.toFinset := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨q, hq, hqu⟩
          have ht1 := congr_arg Prod.fst (Finset.mem_filter.mp hu).2
          have ht2 := congr_arg Prod.snd (Finset.mem_filter.mp hu).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
          have h0 : ((q.1 ^ 101 + q.2.1 ^ 101 + q.2.2 ^ 101 + c : ℤ) : ZMod p) = 0 := by
            rw [(hSr q hq).1, Int.cast_zero]
          push_cast at h0
          rw [← hqu] at ht1 ht2 ⊢
          simp only [Polynomial.IsRoot, poly, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          dsimp [modM] at ht1 ht2 ⊢
          rw [← ht1, ← ht2]; linear_combination h0
        calc zs.card ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ poly.roots.card := Multiset.toFinset_card_le _
          _ ≤ poly.natDegree := Polynomial.card_roots' poly
          _ = 101 := Polynomial.natDegree_X_pow_add_C
      rw [hpart]
      calc ∑ t ∈ xy, (classes.filter (fun u => (u.1, u.2.1) = t)).card
          ≤ ∑ _t ∈ xy, 101 := Finset.sum_le_sum hfib
        _ = xy.card * 101 := by simp
        _ ≤ 101 * p ^ 2 := by rw [mul_comm]; exact Nat.mul_le_mul_left 101 hxy
    -- Each residue class `C` gives a nonzero `G` of `totalDeg3 G ≤ D_surf`, `G.natDegree < 101`,
    -- hence `H = Res_z(F, G) ≠ 0` of `totalDeg H ≤ D_H`, hence `C.card ≤ D_H * C_fac * X^(51/100)`.
    have hcls_pt : ∀ cl ∈ classes,
        ((S_rot.filter fun q => modM q = cl).card : ℝ) ≤ (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ) := by
      intro cl hcl
      set C := S_rot.filter fun q => modM q = cl
      rcases Finset.mem_image.mp hcl with ⟨q₀, hq₀, rfl⟩
      have hroot0 : (p : ℤ) ∣ q₀.1 ^ 101 + q₀.2.1 ^ 101 + q₀.2.2 ^ 101 + c := by
        rw [(hSr q₀ hq₀).1]; exact dvd_zero _
      have hderiv0 : ¬ (p : ℤ) ∣ (101 : ℤ) * q₀.2.2 ^ 100 := fun hd => by
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with h1 | h2
        · exact hp_ndvd_101 h1
        · exact (hSr q₀ hq₀).2.1 ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow h2)
      obtain ⟨coeff, hcoeff⟩ := exists_lift_2d_fermat hp hE_pos
        (by norm_num : 1 ≤ 101) q₀.1 q₀.2.1 q₀.2.2 c hroot0 hderiv0
      let Emat : Matrix C J ℤ := fun q j => q.1.1 ^ j.1.1 * q.1.2.1 ^ j.1.2.1 * q.1.2.2 ^ j.1.2.2
      have hdet0 : ∀ r : J → C, (Matrix.of fun a b => Emat (r a) b).det = 0 := by
        intro r
        let A : Matrix J J ℤ := Matrix.of fun a b => Emat (r a) b
        let R := ZMod (p ^ E_surf)
        let Zunscaled : MvPolynomial (Fin 2) R :=
          ∑ rs : Fin E_surf × Fin E_surf,
            MvPolynomial.C (coeff rs) * (MvPolynomial.X 0 ^ rs.1.1 * MvPolynomial.X 1 ^ rs.2.1)
        let Pj_u (j : J) : MvPolynomial (Fin 2) R :=
          (MvPolynomial.C (q₀.1 : R) + MvPolynomial.X 0) ^ j.1.1 *
          (MvPolynomial.C (q₀.2.1 : R) + MvPolynomial.X 1) ^ j.1.2.1 *
          Zunscaled ^ j.1.2.2
        let u : J → (Fin E_surf × Fin E_surf) → R := fun a rs =>
          ((((r a).1.1 - q₀.1) / (p : ℤ) : ℤ) : R) ^ rs.1.1 *
          ((((r a).1.2.1 - q₀.2.1) / (p : ℤ) : ℤ) : R) ^ rs.2.1
        let B : (Fin E_surf × Fin E_surf) → J → R := fun rs j =>
          (Pj_u j).coeff (Finsupp.single (0 : Fin 2) rs.1.1 + Finsupp.single (1 : Fin 2) rs.2.1)
        have hpE_zero : (p : R) ^ E_surf = 0 := by
          have : (p : R) ^ E_surf = ((p ^ E_surf : ℕ) : R) := by push_cast; rfl
          rw [this, ZMod.natCast_self]
        have hred : ∀ a j : J, (A a j : R) =
            ∑ rs : Fin E_surf × Fin E_surf, ((p : R) ^ (rs.1.1 + rs.2.1) * u a rs) * B rs j := by
          intro a j
          have hmemC := (r a).2
          have hmod := (Finset.mem_filter.mp hmemC).2
          have hdx : (p : ℤ) ∣ (r a).1.1 - q₀.1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
            exact congr_arg Prod.fst hmod
          have hdy : (p : ℤ) ∣ (r a).1.2.1 - q₀.2.1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
            exact congr_arg (fun t => t.2.1) hmod
          have hdz : (p : ℤ) ∣ (r a).1.2.2 - q₀.2.2 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
            exact congr_arg (fun t => t.2.2) hmod
          let s₀ : R := (((r a).1.1 - q₀.1) / (p : ℤ) : ℤ)
          let t₀ : R := (((r a).1.2.1 - q₀.2.1) / (p : ℤ) : ℤ)
          let pt : Fin 2 → R := Fin.cases ((p : R) * s₀) (fun _ => (p : R) * t₀)
          have hx_eq : ((r a).1.1 : R) = (q₀.1 : R) + (p : R) * s₀ := by
            have hz : (r a).1.1 = q₀.1 + (p : ℤ) * (((r a).1.1 - q₀.1) / (p : ℤ)) := by
              linarith [Int.mul_ediv_cancel' hdx]
            calc ((r a).1.1 : R) = ((q₀.1 + (p : ℤ) * (((r a).1.1 - q₀.1) / (p : ℤ)) : ℤ) : R) := by rw [← hz]
              _ = (q₀.1 : R) + (p : R) * s₀ := by push_cast; rfl
          have hy_eq : ((r a).1.2.1 : R) = (q₀.2.1 : R) + (p : R) * t₀ := by
            have hz : (r a).1.2.1 = q₀.2.1 + (p : ℤ) * (((r a).1.2.1 - q₀.2.1) / (p : ℤ)) := by
              linarith [Int.mul_ediv_cancel' hdy]
            calc ((r a).1.2.1 : R) = ((q₀.2.1 + (p : ℤ) * (((r a).1.2.1 - q₀.2.1) / (p : ℤ)) : ℤ) : R) := by rw [← hz]
              _ = (q₀.2.1 : R) + (p : R) * t₀ := by push_cast; rfl
          have hz_eq : ((r a).1.2.2 : R) = MvPolynomial.eval pt Zunscaled := by
            have hl := hcoeff (r a).1.1 (r a).1.2.1 (r a).1.2.2 hdx hdy hdz
              (hSr (r a).1 (Finset.mem_filter.mp hmemC).1).1
            rw [hl]; dsimp [Zunscaled]; rw [map_sum]
            refine Finset.sum_congr rfl fun rs _ => ?_
            simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, pt,
              Fin.cases_zero, mul_pow, pow_add, s₀, t₀]
            rw [show (Fin.cases ((p : R) * (((r a).1.1 - q₀.1) / (p : ℤ) : ℤ))
              (fun _ => (p : R) * (((r a).1.2.1 - q₀.2.1) / (p : ℤ) : ℤ)) (1 : Fin 2) : R) =
              (p : R) * (((r a).1.2.1 - q₀.2.1) / (p : ℤ) : ℤ) from rfl, mul_pow]
            ring
          have hA_ev : (A a j : R) = MvPolynomial.eval pt (Pj_u j) := by
            change (((r a).1.1 ^ j.1.1 * (r a).1.2.1 ^ j.1.2.1 * (r a).1.2.2 ^ j.1.2.2 : ℤ) : R) = _
            push_cast; rw [hx_eq, hy_eq, hz_eq]
            simp [Pj_u, pt, Fin.cases_zero]; rfl
          rw [hA_ev, MvPolynomial.eval_eq']
          have hterm : ∀ d ∈ (Pj_u j).support,
              (Pj_u j).coeff d * ∏ i : Fin 2, pt i ^ d i =
                if d 0 < E_surf ∧ d 1 < E_surf then
                  ((p : R) ^ (d 0 + d 1) * (s₀ ^ d 0 * t₀ ^ d 1)) * (Pj_u j).coeff d
                else 0 := by
            intro d _
            rw [Fin.prod_univ_two]
            change (Pj_u j).coeff d * (((p : R) * s₀) ^ d 0 * ((p : R) * t₀) ^ d 1) = _
            by_cases hlt : d 0 < E_surf ∧ d 1 < E_surf
            · rw [ite_eq_left hlt, mul_pow, mul_pow, pow_add]; ring
            · rw [ite_eq_right hlt]
              have hge : E_surf ≤ d 0 + d 1 := by omega
              have hq0 : (p : R) ^ (d 0 + d 1) = 0 := by
                calc (p : R) ^ (d 0 + d 1) = (p : R) ^ E_surf * (p : R) ^ (d 0 + d 1 - E_surf) := by
                      rw [← pow_add]; congr 1; omega
                  _ = 0 := by rw [hpE_zero, zero_mul]
              calc (Pj_u j).coeff d * (((p : R) * s₀) ^ d 0 * ((p : R) * t₀) ^ d 1)
                  = (Pj_u j).coeff d * ((p : R) ^ (d 0 + d 1) * (s₀ ^ d 0 * t₀ ^ d 1)) := by
                    rw [mul_pow, mul_pow, pow_add]; ring
                _ = 0 := by rw [hq0, zero_mul, mul_zero]
          rw [Finset.sum_congr rfl hterm]
          have hfin_eq : ∀ d : Fin 2 →₀ ℕ, d 0 < E_surf ∧ d 1 < E_surf →
              Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) = d := by
            intro d _; ext i; fin_cases i <;> simp
          let fMap : (Fin E_surf × Fin E_surf) → (Fin 2 →₀ ℕ) :=
            fun rs => Finsupp.single (0 : Fin 2) rs.1.1 + Finsupp.single (1 : Fin 2) rs.2.1
          have hf_inj : Function.Injective fMap := fun r₁ r₂ he => by
            have h0 := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) he
            have h1 := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) he
            simp [fMap] at h0 h1
            exact Prod.ext (Fin.ext h0) (Fin.ext h1)
          have hfilt_eq : ∑ d ∈ (Pj_u j).support,
              (if d 0 < E_surf ∧ d 1 < E_surf then
                ((p : R) ^ (d 0 + d 1) * (s₀ ^ d 0 * t₀ ^ d 1)) * (Pj_u j).coeff d
              else 0) =
              ∑ rs : Fin E_surf × Fin E_surf,
                ((p : R) ^ (rs.1.1 + rs.2.1) * u a rs) * B rs j := by
            rw [← Finset.sum_filter]
            have hsub_img : (Pj_u j).support.filter (fun d => d 0 < E_surf ∧ d 1 < E_surf) ⊆
                Finset.univ.image fMap := fun d hd => by
              have ⟨h0, h1⟩ := (Finset.mem_filter.mp hd).2
              exact Finset.mem_image.mpr ⟨(⟨d 0, h0⟩, ⟨d 1, h1⟩), Finset.mem_univ _, hfin_eq d ⟨h0, h1⟩⟩
            calc ∑ d ∈ (Pj_u j).support.filter (fun d => d 0 < E_surf ∧ d 1 < E_surf),
                    ((p : R) ^ (d 0 + d 1) * (s₀ ^ d 0 * t₀ ^ d 1)) * (Pj_u j).coeff d
                = ∑ d ∈ Finset.univ.image fMap,
                    ((p : R) ^ (d 0 + d 1) * (s₀ ^ d 0 * t₀ ^ d 1)) * (Pj_u j).coeff d :=
                  Finset.sum_subset hsub_img fun d hd_img hnot => by
                    rcases Finset.mem_image.mp hd_img with ⟨⟨r0, r1⟩, _, rfl⟩
                    have hlt : fMap (r0, r1) 0 < E_surf ∧ fMap (r0, r1) 1 < E_surf := by
                      simp [fMap, r0.isLt, r1.isLt]
                    have h0 : (Pj_u j).coeff (fMap (r0, r1)) = 0 := by
                      by_contra hc
                      exact hnot (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hc, hlt⟩)
                    simp [h0]
              _ = ∑ rs : Fin E_surf × Fin E_surf,
                    ((p : R) ^ (rs.1.1 + rs.2.1) * u a rs) * B rs j := by
                  rw [Finset.sum_image (fun r₁ _ r₂ _ h => hf_inj h)]
                  refine Finset.sum_congr rfl fun rs _ => by
                    simp [fMap, u, B, s₀, t₀]
          exact hfilt_eq
        have hdvd : (p : ℤ) ^ E_surf ∣ A.det :=
          pow_dvd_det_of_expansion p E_surf A (fun rs => rs.1.1 + rs.2.1) u B hred fun φ hφ => by
            let img : Finset (ℕ × ℕ) := Finset.univ.image fun a => ((φ a).1.1, (φ a).2.1)
            have himg_card : img.card = M := by
              rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
                simp only [Prod.mk.injEq] at h
                exact hφ (Prod.ext (Fin.ext h.1) (Fin.ext h.2))),
                Finset.card_univ, Fintype.card_coe]
            have himg_sum : ∑ xy ∈ img, (xy.1 + xy.2) = ∑ a : J, ((φ a).1.1 + (φ a).2.1) := by
              rw [show img = Finset.univ.image (fun a : J => ((φ a).1.1, (φ a).2.1)) from rfl]
              exact Finset.sum_image fun a₁ _ a₂ _ h =>
                hφ (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
            rw [← himg_sum]
            have hge := sum_pair_ge_of_card_ge img K_tri (himg_card ▸ hM_ge)
            exact hE_le_p.trans hge
        have hA_bd : |A.det| ≤ (M.factorial : ℤ) * (X : ℤ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) := by
          let colBd : J → ℕ := fun j => X ^ (j.1.1 + j.1.2.1 + j.1.2.2)
          have hbd := abs_det_le_factorial_mul_prod_col A colBd fun a j => by
            have hmem := (hSr (r a).1 (Finset.mem_filter.mp (r a).2).1).2.2
            dsimp [A, Emat, colBd]; rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
            calc |(r a).1.1| ^ j.1.1 * |(r a).1.2.1| ^ j.1.2.1 * |(r a).1.2.2| ^ j.1.2.2
                ≤ (X : ℤ) ^ j.1.1 * (X : ℤ) ^ j.1.2.1 * (X : ℤ) ^ j.1.2.2 :=
                  mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hmem.1 _)
                    (pow_le_pow_left₀ (abs_nonneg _) hmem.2.1 _) (by positivity) (by positivity))
                    (pow_le_pow_left₀ (abs_nonneg _) hmem.2.2 _) (by positivity) (by positivity)
              _ = (X : ℤ) ^ (j.1.1 + j.1.2.1 + j.1.2.2) := by rw [← pow_add, ← pow_add]
          have hprod : ∏ j : J, (colBd j : ℤ) = (X : ℤ) ^ (∑ j ∈ J, (j.1 + j.2.1 + j.2.2)) := by
            dsimp [colBd]; rw [Finset.prod_pow_eq_pow_sum]
            congr 1; exact Finset.sum_coe_sort J (fun j => j.1 + j.2.1 + j.2.2)
          rw [Fintype.card_coe, hprod] at hbd; exact hbd
        by_contra hne
        have hle_n : ((p : ℤ) ^ E_surf).natAbs ≤ A.det.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
        have hle : (p : ℤ) ^ E_surf ≤ |A.det| := by
          have h1 : (((p : ℤ) ^ E_surf).natAbs : ℤ) = (p : ℤ) ^ E_surf := by
            rw [Int.natAbs_of_nonneg (by positivity)]
          have h2 : (A.det.natAbs : ℤ) = |A.det| := Int.natCast_natAbs A.det
          rw [← h1, ← h2]; exact_mod_cast hle_n
        linarith [hdet_ineq]
      obtain ⟨w, hw_ne, hw_ker⟩ := exists_nonzero_int_kernel Emat hdet0
      let G := poly3OfSupport J w
      have hG_ne : G ≠ 0 := poly3OfSupport_ne_zero hw_ne
      have hG_lt : G.natDegree < 101 :=
        natDegree_poly3OfSupport_lt (by norm_num) (fun _ hj => surfMonomials_e_lt hj) w
      have hG_td : totalDeg3 G ≤ D_surf :=
        totalDeg3_poly3OfSupport_le (fun _ hj => surfMonomials_sum_le hj) w
      let F : Polynomial (Polynomial (Polynomial ℤ)) :=
        Polynomial.X ^ 101 +
          Polynomial.C (Polynomial.C (Polynomial.X ^ 101 + Polynomial.C c) + Polynomial.X ^ 101)
      let H := Polynomial.resultant F G 101 G.natDegree
      have hF_deg : F.natDegree = 101 := Polynomial.natDegree_X_pow_add_C
      have hH_ne : H ≠ 0 := by
        have h := resultant_fermat_ne_zero c hc_ne G hG_ne hG_lt
        change Polynomial.resultant F G F.natDegree G.natDegree ≠ 0 at h
        rw [hF_deg] at h; exact h
      have hF_td : totalDeg3 F ≤ 101 := totalDeg3_fermat_le c
      have hH_td : totalDeg H ≤ D_H := by
        have hres := totalDeg_resultant3_le F G 101 G.natDegree
        have hG_le : G.natDegree ≤ 100 := Nat.le_of_lt_succ hG_lt
        exact hres.trans (Nat.add_le_add (Nat.mul_le_mul_left 101 hG_td)
          (Nat.mul_le_mul hG_le hF_td))
      have hH_zero : ∀ q ∈ C, evalBiv H q.1 q.2.1 = 0 := by
        intro q hq
        obtain ⟨A, B, _, _, hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G
          (m := 101) (n := G.natDegree) hF_deg.le le_rfl (Or.inl (by norm_num))
        have h1 := congr_arg (fun T => evalTriv T q.1 q.2.1 q.2.2) hAB
        have hF0 : evalTriv F q.1 q.2.1 q.2.2 = 0 := by
          unfold evalTriv
          simp only [F, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
            Polynomial.coe_eval₂RingHom, Int.coe_castRingHom, Int.cast_id]
          linarith [(hSr q (Finset.mem_filter.mp hq).1).1]
        have hG0 : evalTriv G q.1 q.2.1 q.2.2 = 0 := by
          rw [evalTriv_poly3OfSupport]
          simpa [Emat, mul_comm, mul_left_comm, mul_assoc] using hw_ker ⟨q, hq⟩
        have hLHS : evalTriv (F * A + G * B) q.1 q.2.1 q.2.2 = 0 := by
          unfold evalTriv; rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
          change evalTriv F q.1 q.2.1 q.2.2 * _ + evalTriv G q.1 q.2.1 q.2.2 * _ = 0
          rw [hF0, hG0, zero_mul, zero_mul, add_zero]
        have hRHS : evalTriv (Polynomial.C H) q.1 q.2.1 q.2.2 = evalBiv H q.1 q.2.1 := by
          unfold evalTriv evalBiv; simp
        rw [hLHS, hRHS] at h1; exact h1.symm
      have hbd := hfac C H X hX_ge1 hH_ne hH_td fun q hq =>
        ⟨(hSr q (Finset.mem_filter.mp hq).1).1, hH_zero q hq, (hSr q (Finset.mem_filter.mp hq).1).2.2⟩
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hH_td) (by linarith)) (by positivity))
    have hpart : S_rot.card = ∑ cl ∈ classes, (S_rot.filter fun q => modM q = cl).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; constructor
        · intro hq; exact Finset.mem_biUnion.mpr ⟨modM q, Finset.mem_image_of_mem _ hq,
            Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
        · intro hq; rcases Finset.mem_biUnion.mp hq with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1
      · intro c₁ _ c₂ _ hne; exact Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc (S_rot.card : ℝ)
        = ∑ cl ∈ classes, ((S_rot.filter fun q => modM q = cl).card : ℝ) := by
          rw [hpart]; push_cast; rfl
      _ ≤ ∑ _cl ∈ classes, ((D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ)) :=
          Finset.sum_le_sum hcls_pt
      _ = (classes.card : ℝ) * ((D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ)) := by simp
      _ ≤ ((101 * p ^ 2 : ℕ) : ℝ) * (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ) := by
          have : (classes.card : ℝ) ≤ ((101 * p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcls_card
          have : 0 ≤ (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ) := by positivity
          nlinarith
  -- Split `Surf` by which coordinate is NOT divisible by `p` (at least one, since `p ∤ c`).
  let S_z := Surf.filter fun q => ¬ (p : ℤ) ∣ q.2.2
  let S_y := (Surf.filter fun q => ¬ (p : ℤ) ∣ q.2.1).image fun q => (q.1, q.2.2, q.2.1)
  let S_x := (Surf.filter fun q => ¬ (p : ℤ) ∣ q.1).image fun q => (q.2.1, q.2.2, q.1)
  have hSurf_le : Surf.card ≤ S_z.card + S_y.card + S_x.card := by
    have hcov : Surf ⊆ Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.2) ∪
        Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.1) ∪
        Surf.filter (fun q => ¬ (p : ℤ) ∣ q.1) := by
      intro q hq
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hnot
      rcases Finset.mem_image.mp hq with ⟨⟨t, ht⟩, _, rfl⟩
      have hs := (hOf t ht).1
      have hd1 := hnot.2 hq
      have hd2 := hnot.1.2 hq
      have hd3 := hnot.1.1 hq
      apply hp_ndvd_c
      have h1 : (p : ℤ) ∣ (uOf t ht) ^ 101 := dvd_pow hd1 (by norm_num)
      have h2 : (p : ℤ) ∣ (-vOf t ht) ^ 101 := dvd_pow hd2 (by norm_num)
      have h3 : (p : ℤ) ∣ (-t) ^ 101 := dvd_pow hd3 (by norm_num)
      have h4 : c = -((uOf t ht) ^ 101 + (-vOf t ht) ^ 101 + (-t) ^ 101) := by linarith
      rw [h4]; exact (dvd_add (dvd_add h1 h2) h3).neg_right
    have hy_card : (Surf.filter fun q => ¬ (p : ℤ) ∣ q.2.1).card = S_y.card :=
      (Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)).symm
    have hx_card : (Surf.filter fun q => ¬ (p : ℤ) ∣ q.1).card = S_x.card :=
      (Finset.card_image_of_injective _ fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)).symm
    calc Surf.card ≤ ((Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.2) ∪
            Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.1)) ∪
            Surf.filter (fun q => ¬ (p : ℤ) ∣ q.1)).card := Finset.card_le_card hcov
      _ ≤ (Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.2) ∪
            Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.1)).card +
            (Surf.filter (fun q => ¬ (p : ℤ) ∣ q.1)).card := Finset.card_union_le _ _
      _ ≤ S_z.card + (Surf.filter (fun q => ¬ (p : ℤ) ∣ q.2.1)).card +
            (Surf.filter (fun q => ¬ (p : ℤ) ∣ q.1)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = S_z.card + S_y.card + S_x.card := by rw [hy_card, hx_card]
  have hmem_bd : ∀ q ∈ Surf, q.1 ^ 101 + q.2.1 ^ 101 + q.2.2 ^ 101 + c = 0 ∧
      |q.1| ≤ X ∧ |q.2.1| ≤ X ∧ |q.2.2| ≤ X := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨⟨t, ht⟩, _, rfl⟩
    exact hOf t ht
  have hSz_bd := hgood_z S_z fun q hq => by
    have hm := hmem_bd q (Finset.mem_filter.mp hq).1
    exact ⟨hm.1, (Finset.mem_filter.mp hq).2, hm.2⟩
  have hSy_bd := hgood_z S_y fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    have hm := hmem_bd r (Finset.mem_filter.mp hr).1
    exact ⟨by linarith [hm.1], (Finset.mem_filter.mp hr).2, hm.2.1, hm.2.2.2, hm.2.2.1⟩
  have hSx_bd := hgood_z S_x fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    have hm := hmem_bd r (Finset.mem_filter.mp hr).1
    exact ⟨by linarith [hm.1], (Finset.mem_filter.mp hr).2, hm.2.2.1, hm.2.2.2, hm.2.1⟩
  have hp_bd_r : (p : ℝ) ≤ 4 * (X : ℝ) ^ (17 / 100 : ℝ) := by
    have : (p : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hp_le
    linarith
  have hp2_bd : ((101 * p ^ 2 : ℕ) : ℝ) ≤ 101 * 16 * (X : ℝ) ^ (34 / 100 : ℝ) := by
    push_cast
    have hsq : (p : ℝ) ^ 2 ≤ (4 * (X : ℝ) ^ (17 / 100 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_bd_r 2
    have hpow : ((X : ℝ) ^ (17 / 100 : ℝ)) ^ 2 = (X : ℝ) ^ (34 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [mul_pow, hpow] at hsq; norm_num at hsq ⊢; linarith
  have hX_surf : (bad.card : ℝ) ≤ C_surf * (X : ℝ) ^ (85 / 100 : ℝ) := by
    calc (bad.card : ℝ) = (Surf.card : ℝ) := by exact_mod_cast hbad_eq
      _ ≤ (S_z.card : ℝ) + (S_y.card : ℝ) + (S_x.card : ℝ) := by exact_mod_cast hSurf_le
      _ ≤ 3 * (((101 * p ^ 2 : ℕ) : ℝ) * (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ)) := by linarith
      _ ≤ 3 * ((101 * 16 * (X : ℝ) ^ (34 / 100 : ℝ)) * (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ)) := by
          have : 0 ≤ (D_H : ℝ) * C_fac * (X : ℝ) ^ (51 / 100 : ℝ) := by positivity
          nlinarith
      _ = C_surf * ((X : ℝ) ^ (34 / 100 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)) := by dsimp [C_surf]; ring
      _ = C_surf * (X : ℝ) ^ (85 / 100 : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (X : ℝ))]; norm_num
  have hX85 : (X : ℝ) ^ (85 / 100 : ℝ) ≤ ((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (8585 / 10000 : ℝ) := by
    calc (X : ℝ) ^ (85 / 100 : ℝ)
        ≤ (((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (101 / 100 : ℝ)) ^ (85 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hX_le_rpow (by norm_num)
      _ = ((2 * (1 + c.natAbs) : ℕ) : ℝ) ^ (85 / 100 : ℝ) *
          ((T : ℝ) ^ (101 / 100 : ℝ)) ^ (85 / 100 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (8585 / 10000 : ℝ) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · calc ((2 * (1 + c.natAbs) : ℕ) : ℝ) ^ (85 / 100 : ℝ)
                ≤ ((2 * (1 + c.natAbs) : ℕ) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 * (1 + c.natAbs) by omega)) (by norm_num)
              _ = _ := Real.rpow_one _
          · rw [← Real.rpow_mul (by positivity)]; norm_num
  have hT_pow : (1 : ℝ) ≤ (T : ℝ) ^ (8585 / 10000 : ℝ) := Real.one_le_rpow hT1r (by norm_num)
  calc (bad.card : ℝ) ≤ C_surf * (X : ℝ) ^ (85 / 100 : ℝ) := hX_surf
    _ ≤ C_surf * (((2 * (1 + c.natAbs) : ℕ) : ℝ) * (T : ℝ) ^ (8585 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hX85 (by positivity)
    _ = K_big * (T : ℝ) ^ (8585 / 10000 : ℝ) := by dsimp [K_big]; ring
    _ ≤ (K_small + K_big) * (T : ℝ) ^ (8585 / 10000 : ℝ) := by
        have : 0 ≤ K_small := by positivity
        nlinarith

/-- Main sublinear bound for `k = 101`: for every `c ∉ ℤ ^ 101`, there exists `K ≥ 0` such that
for every `T ≥ 1`, at most `K * T ^ (8585 / 10000)` integers `t ∈ [-T, T]` satisfy
`∃ u v : ℤ, t ^ 101 - c = u ^ 101 - v ^ 101`. -/
theorem bad_count_sublinear_101 (c : ℤ) (hc_not_pow : c ∉ Set.range (fun m : ℤ => m ^ 101)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℕ, 1 ≤ T →
      letI := Classical.propDecidable
      (((Finset.Icc (-(T : ℤ)) (T : ℤ)).filter fun t =>
          ∃ u v : ℤ, t ^ 101 - c = u ^ 101 - v ^ 101).card : ℝ) ≤
        K * (T : ℝ) ^ (8585 / 10000 : ℝ) := by
  have hb := card_surfMonomials_bounds_gen 4000 3900 (by norm_num)
  have hM_ge : 39000 * 39001 / 2 ≤ (surfMonomials 4000).card :=
    (by norm_num : 39000 * 39001 / 2 ≤ 3901 * 3902 / 2 * 101).trans hb.1
  have hE_le : 19772987000000 ≤ (39000 - 1) * 39000 * (39000 + 1) / 3 := by norm_num
  have hgap : 100 * ((surfMonomials 4000).card * 4000) + 100 ≤ 17 * 19772987000000 :=
    surf_exponent_gap (surfMonomials 4000).card hb.2
  exact bad_count_sublinear_101_gen c hc_not_pow 4000 39000 19772987000000
    (by norm_num) hM_ge hE_le hgap

end JSP000388
