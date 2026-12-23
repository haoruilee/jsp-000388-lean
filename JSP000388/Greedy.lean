module
/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Greedy Criterion for Additive Tiling Complements in `ℤ`

If `B : Set ℤ` satisfies the finite-avoidance condition: for every finite set `C ⊆ ℤ \ B`
there exists `b ∈ B` such that `(C - b) ∩ (B - B) = ∅`, then `B` admits a tiling complement
`A : Set ℤ` (every `z : ℤ` is uniquely written as `a + b` with `a ∈ A`, `b ∈ B`).

Furthermore, for `B = {m ^ k | m ∈ ℤ}` with odd `k`, a sublinear bound `O_c(T ^ α)` (`α < 1`)
on `{t ∈ [-T, T] | ∃ u v : ℤ, t ^ k - c = u ^ k - v ^ k}` for each `c ∉ B` implies the
finite-avoidance condition.
-/

@[expose] public section

namespace JSP000388

/-- Explicit enumeration of `ℤ` by `ℕ`: `0, 1, -1, 2, -2, ...`. -/
def natToInt : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if n % 2 = 0 then (n / 2 + 1 : ℕ)
    else -((n / 2 + 1 : ℕ) : ℤ)

theorem natToInt_surjective : Function.Surjective natToInt := by
  intro z
  rcases le_or_gt 0 z with hz | hz
  · rcases eq_or_lt_of_le hz with rfl | hpos
    · exact ⟨0, rfl⟩
    · refine ⟨2 * (z.toNat - 1) + 1, ?_⟩
      have h1 : 1 ≤ z.toNat := by omega
      simp [natToInt]
      omega
  · refine ⟨2 * ((-z).toNat - 1) + 2, ?_⟩
    have h1 : 1 ≤ (-z).toNat := by omega
    simp [natToInt]
    omega

/-- Greedy tiling criterion: finite avoidance implies existence of a tiling complement in `ℤ`. -/
theorem exists_tiling_complement (B : Set ℤ)
    (havoid : ∀ C : Finset ℤ, (∀ c ∈ C, c ∉ B) →
      ∃ b ∈ B, ∀ c ∈ C, ∀ u ∈ B, ∀ v ∈ B, c - b ≠ u - v) :
    ∃ A : Set ℤ, ∀ z : ℤ, ∃! ab : ℤ × ℤ, ab ∈ A ×ˢ B ∧ z = ab.1 + ab.2 := by
  classical
  -- Build a sequence of finite sets `A : ℕ → Finset ℤ` with pairwise disjoint `B`-translates
  -- covering `natToInt 0, ..., natToInt (n - 1)`.
  let P (A : Finset ℤ) : Prop :=
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂
  have step : ∀ (n : ℕ) (A : Finset ℤ), P A →
      ∃ A' : Finset ℤ, A ⊆ A' ∧ P A' ∧ ∃ a ∈ A', ∃ b ∈ B, natToInt n = a + b := by
    intro n A hA
    by_cases hcov : ∃ a ∈ A, ∃ b ∈ B, natToInt n = a + b
    · exact ⟨A, Finset.Subset.rfl, hA, hcov⟩
    · let C : Finset ℤ := A.image (fun a => natToInt n - a)
      have hC : ∀ c ∈ C, c ∉ B := by
        intro c hc hb
        rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
        exact hcov ⟨a, ha, natToInt n - a, hb, by ring⟩
      obtain ⟨b₀, hb₀, hdisj⟩ := havoid C hC
      let a₀ : ℤ := natToInt n - b₀
      refine ⟨insert a₀ A, Finset.subset_insert a₀ A, ?_, a₀, Finset.mem_insert_self a₀ A, b₀, hb₀, by
        dsimp [a₀]; ring⟩
      intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
      rcases Finset.mem_insert.mp ha₁ with rfl | ha₁ <;>
        rcases Finset.mem_insert.mp ha₂ with rfl | ha₂
      · exact ⟨rfl, by omega⟩
      · exfalso
        have hc : natToInt n - a₂ ∈ C := Finset.mem_image.mpr ⟨a₂, ha₂, rfl⟩
        exact hdisj (natToInt n - a₂) hc b₂ hb₂ b₁ hb₁ (by
          have : natToInt n - b₀ + b₁ = a₂ + b₂ := heq
          omega)
      · exfalso
        have hc : natToInt n - a₁ ∈ C := Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩
        exact hdisj (natToInt n - a₁) hc b₁ hb₁ b₂ hb₂ (by
          have : a₁ + b₁ = natToInt n - b₀ + b₂ := heq
          omega)
      · exact hA a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  let seq : ℕ → {A : Finset ℤ // P A} :=
    Nat.rec ⟨∅, by intro a ha; simp at ha⟩ fun n prev =>
      let h := step n prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩
  have hmono_succ : ∀ n, (seq n).1 ⊆ (seq (n + 1)).1 := fun n =>
    (Classical.choose_spec (step n (seq n).1 (seq n).2)).1
  have hmono : ∀ {m n}, m ≤ n → (seq m).1 ⊆ (seq n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hmono_succ _)
  have hcov : ∀ n, ∃ a ∈ (seq (n + 1)).1, ∃ b ∈ B, natToInt n = a + b := fun n =>
    (Classical.choose_spec (step n (seq n).1 (seq n).2)).2.2
  let A : Set ℤ := ⋃ n, ((seq n).1 : Set ℤ)
  refine ⟨A, fun z => ?_⟩
  obtain ⟨n, hn⟩ := natToInt_surjective z
  obtain ⟨a, ha, b, hb, hEq⟩ := hcov n
  refine ⟨(a, b), ⟨⟨Set.mem_iUnion.mpr ⟨n + 1, ha⟩, hb⟩, hn ▸ hEq⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, hEq'⟩
  rcases Set.mem_iUnion.mp ha' with ⟨m, hm⟩
  let N := max (n + 1) m
  have haN : a ∈ (seq N).1 := hmono (le_max_left _ _) ha
  have ha'N : a' ∈ (seq N).1 := hmono (le_max_right _ _) hm
  have heq_ab : a' + b' = a + b := by rw [← hEq', ← hn, hEq]
  obtain ⟨h1, h2⟩ := (seq N).2 a' ha'N a haN b' hb' b hb heq_ab
  exact Prod.ext h1 h2

/-- If for every `c ∉ B` (where `B = {m^k | m ∈ ℤ}`) the count of bad `t ∈ [-T, T]` is
bounded by `C * T ^ α` with `α < 1`, then the finite-avoidance criterion holds. -/
theorem finite_avoidance_of_sublinear (k : ℕ)
    (hbound : ∀ c : ℤ, c ∉ Set.range (fun m : ℤ => m ^ k) →
      ∃ (K : ℝ) (α : ℝ), 0 ≤ K ∧ α < 1 ∧
        ∀ T : ℕ, 1 ≤ T →
          letI := Classical.propDecidable
          (((Finset.Icc (-(T : ℤ)) (T : ℤ)).filter fun t =>
              ∃ u v : ℤ, t ^ k - c = u ^ k - v ^ k).card : ℝ) ≤ K * (T : ℝ) ^ α) :
    ∀ C : Finset ℤ, (∀ c ∈ C, c ∉ Set.range (fun m : ℤ => m ^ k)) →
      ∃ b ∈ Set.range (fun m : ℤ => m ^ k),
        ∀ c ∈ C, ∀ u ∈ Set.range (fun m : ℤ => m ^ k),
          ∀ v ∈ Set.range (fun m : ℤ => m ^ k), c - b ≠ u - v := by
  classical
  intro C hC
  let bad (c : ℤ) (T : ℕ) : Finset ℤ :=
    (Finset.Icc (-(T : ℤ)) (T : ℤ)).filter fun t =>
      ∃ u v : ℤ, t ^ k - c = u ^ k - v ^ k
  have hsum : ∀ c ∈ C, ∃ (K : ℝ) (α : ℝ), 0 ≤ K ∧ α < 1 ∧
      ∀ T : ℕ, 1 ≤ T → ((bad c T).card : ℝ) ≤ K * (T : ℝ) ^ α := fun c hc =>
    hbound c (hC c hc)
  choose K α hK hα hle using hsum
  -- Choose a uniform `α_max < 1` and `K_tot ≥ 0`
  let K_tot : ℝ := ∑ c : C, K c.1 c.2
  have hKtot : 0 ≤ K_tot := Finset.sum_nonneg fun c _ => hK c.1 c.2
  -- Find `T ≥ 1` such that `∑_{c ∈ C} (bad c T).card < 2 * T + 1`
  have hexT : ∃ T : ℕ, 1 ≤ T ∧ ∑ c : C, (bad c.1 T).card < 2 * T + 1 := by
    by_cases hCempty : C = ∅
    · refine ⟨1, le_rfl, ?_⟩
      subst hCempty
      simp
    · have hne : Nonempty C := by
        obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
        exact ⟨⟨c, hc⟩⟩
      let α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun c : C => α c.1 c.2)
      have hα_max_lt : α_max < 1 := by
        rw [Finset.sup'_lt_iff]
        intro c _
        exact hα c.1 c.2
      have hδ_pos : 0 < 1 - α_max := by linarith
      -- Pick `T : ℕ` with `T ≥ 1` and `K_tot < T ^ (1 - α_max)`
      have htend : Filter.Tendsto (fun T : ℕ => (T : ℝ) ^ (1 - α_max))
          Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
      have hev := htend.eventually_gt_atTop K_tot
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
      let T : ℕ := max 1 T₀
      refine ⟨T, le_max_left _ _, ?_⟩
      have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_left 1 T₀
      have hKlt : K_tot < (T : ℝ) ^ (1 - α_max) := hT₀ T (le_max_right _ _)
      have hsum_le : (∑ c : C, (bad c.1 T).card : ℝ) ≤ K_tot * (T : ℝ) ^ α_max := by
        calc (∑ c : C, (bad c.1 T).card : ℝ)
            = ∑ c : C, ((bad c.1 T).card : ℝ) := rfl
          _ ≤ ∑ c : C, K c.1 c.2 * (T : ℝ) ^ α c.1 c.2 :=
              Finset.sum_le_sum fun c _ => hle c.1 c.2 T (le_max_left _ _)
          _ ≤ ∑ c : C, K c.1 c.2 * (T : ℝ) ^ α_max := by
              refine Finset.sum_le_sum fun c _ => ?_
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hT1
                  (Finset.le_sup' (f := fun x : C => α x.1 x.2) (Finset.mem_univ c)))
                (hK c.1 c.2)
          _ = K_tot * (T : ℝ) ^ α_max := by rw [← Finset.sum_mul]
      have hlt_T : (∑ c : C, (bad c.1 T).card : ℝ) < (T : ℝ) := by
        calc (∑ c : C, (bad c.1 T).card : ℝ)
            ≤ K_tot * (T : ℝ) ^ α_max := hsum_le
          _ < (T : ℝ) ^ (1 - α_max) * (T : ℝ) ^ α_max :=
              mul_lt_mul_of_pos_right hKlt (Real.rpow_pos_of_pos hTpos α_max)
          _ = (T : ℝ) ^ ((1 - α_max) + α_max) := (Real.rpow_add hTpos _ _).symm
          _ = (T : ℝ) := by ring_nf; exact Real.rpow_one _
      have : ((∑ c : C, (bad c.1 T).card : ℕ) : ℝ) < ((2 * T + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  obtain ⟨T, _, hcard_lt⟩ := hexT
  let allBad : Finset ℤ := Finset.univ.biUnion fun c : C => bad c.1 T
  have hall_lt : allBad.card < (Finset.Icc (-(T : ℤ)) (T : ℤ)).card := by
    have h1 : allBad.card ≤ ∑ c : C, (bad c.1 T).card := Finset.card_biUnion_le
    have h2 : (Finset.Icc (-(T : ℤ)) (T : ℤ)).card = 2 * T + 1 := by
      simp [Int.card_Icc]; omega
    omega
  obtain ⟨t, ht_mem, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
  refine ⟨t ^ k, ⟨t, rfl⟩, ?_⟩
  intro c hc u ⟨mu, hmu⟩ v ⟨mv, hmv⟩ heq
  apply ht_not
  refine Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, ?_⟩
  refine Finset.mem_filter.mpr ⟨ht_mem, mv, mu, ?_⟩
  rw [← hmu, ← hmv] at heq
  linarith

end JSP000388
