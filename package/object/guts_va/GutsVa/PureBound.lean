import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
open MeasureTheory Set Finset

namespace GutsVa

/-- Weierstrass product inequality: for `u i ∈ [0, 1]`,
`1 - ∑ i ∈ s, (1 - u i) ≤ ∏ i ∈ s, u i`. -/
lemma weierstrass_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, (1 - u i) ≤ ∏ i ∈ s, u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hua := hu a (mem_insert_self a s)
    have hus : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi => hu i (mem_insert_of_mem hi)
    have hih := ih hus
    have hS : 0 ≤ ∑ i ∈ s, (1 - u i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hus i hi).2
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- Elementary power-difference lower bound: for `0 ≤ a ≤ b`,
`(k + 1) * (b - a) * a ^ k ≤ b ^ (k + 1) - a ^ (k + 1)`. -/
lemma pow_succ_sub_pow_succ_ge (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((k : ℝ) + 1) * (b - a) * a ^ k ≤ b ^ (k + 1) - a ^ (k + 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hpow : 0 ≤ a ^ k := pow_nonneg ha k
    have hdiff : 0 ≤ b ^ (k + 1) - a ^ (k + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ ha hab (k + 1))
    have h1 : b ^ (k + 2) - a ^ (k + 2) =
        b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) := by ring
    rw [h1]
    have h2 : a * (b ^ (k + 1) - a ^ (k + 1)) ≤ b * (b ^ (k + 1) - a ^ (k + 1)) :=
      mul_le_mul_of_nonneg_right hab hdiff
    have h3 : a * (((k : ℝ) + 1) * (b - a) * a ^ k) ≤ a * (b ^ (k + 1) - a ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    push_cast
    nlinarith [show a * (((k : ℝ) + 1) * (b - a) * a ^ k) =
        ((k : ℝ) + 1) * (b - a) * a ^ (k + 1) by ring]

/-- Summation by parts identity used in the pure-strategy lower bound. -/
private lemma sum_weighted_diff (c : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) =
      ∑ i ∈ Finset.range m, (c (i + 1) - c 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ i ∈ Finset.range m, ((m + 1 - i : ℕ) : ℝ) * (c (i + 1) - c i) =
        ∑ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) +
        ∑ i ∈ Finset.range m, (c (i + 1) - c i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hcast : ((m + 1 - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + 1 := by
        have : m + 1 - i = (m - i) + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hcast]
      ring
    rw [Finset.sum_range_succ, hsplit, ih]
    have htel : ∑ i ∈ Finset.range m, (c (i + 1) - c i) = c m - c 0 :=
      Finset.sum_range_sub c m
    rw [Finset.sum_range_succ, htel]
    have hlast : ((m + 1 - m : ℕ) : ℝ) = 1 := by simp
    rw [hlast]
    ring

/-- Core pure-strategy mean-threshold inequality for `n = m + 1 ≥ 2`:
if `p : Fin m → [0, 1]` and `pbar = (∑ j, p j) / m`, then
`-1 + pbar * ∏ j, p j + (m + 1) * ∫ x in pbar..1, ∏ j, max x (p j) ≥ 0`. -/
theorem pure_mean_core {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ -1 + ((∑ j : Fin m, p j) / (m : ℝ)) * (∏ j : Fin m, p j) +
      ((m + 1 : ℕ) : ℝ) * ∫ x in ((∑ j : Fin m, p j) / (m : ℝ))..1,
        ∏ j : Fin m, max x (p j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set pbar : ℝ := (∑ j : Fin m, p j) / (m : ℝ) with hpbar_def
  have hpbar_nonneg : 0 ≤ pbar :=
    div_nonneg (Finset.sum_nonneg fun j _ => (hp j).1) hm_pos.le
  have hpbar_le_one : pbar ≤ 1 := by
    rw [div_le_one hm_pos]
    calc ∑ j : Fin m, p j ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hp j).2
      _ = (m : ℝ) := by simp
  by_cases hpbar_zero : pbar = 0
  · -- Case pbar = 0: every p j = 0
    have hsum_zero : ∑ j : Fin m, p j = 0 := by
      have := (div_eq_zero_iff.mp hpbar_zero).resolve_right hm_pos.ne'
      exact this
    have hp_zero : ∀ j : Fin m, p j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hp i).1)).mp hsum_zero j (Finset.mem_univ j)
    rw [hpbar_zero]
    have hint : ∫ x in (0 : ℝ)..1, ∏ j : Fin m, max x (p j) =
        ∫ x in (0 : ℝ)..1, x ^ m := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hmax : ∀ j : Fin m, max x (p j) = x := fun j => by
        rw [hp_zero j, max_eq_left hx.1]
      simp [hmax]
    rw [hint, integral_pow]
    have hcalc : ((m + 1 : ℕ) : ℝ) * ((1 ^ (m + 1) - (0 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1)) = 1 := by
      rw [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      push_cast
      field_simp
    linarith
  · -- Case pbar > 0
    have hpbar_pos : 0 < pbar := lt_of_le_of_ne hpbar_nonneg (Ne.symm hpbar_zero)
    -- Sort p into monotone q
    let σ : Equiv.Perm (Fin m) := Tuple.sort p
    let q : Fin m → ℝ := p ∘ σ
    have hq_mono : Monotone q := Tuple.monotone_sort p
    have hq_mem : ∀ j : Fin m, q j ∈ Set.Icc (0 : ℝ) 1 := fun j => hp (σ j)
    have hq_sum : ∑ j : Fin m, q j = ∑ j : Fin m, p j := Equiv.sum_comp σ p
    have hq_prod : ∏ j : Fin m, q j = ∏ j : Fin m, p j := Equiv.prod_comp σ p
    have hq_max_prod : ∀ x : ℝ, ∏ j : Fin m, max x (q j) = ∏ j : Fin m, max x (p j) :=
      fun x => Equiv.prod_comp σ (fun j => max x (p j))
    rw [← hq_prod]
    simp_rw [← hq_max_prod]
    -- Define f x = ∏ j, max x (q j) and g x = x * f x
    let f : ℝ → ℝ := fun x => ∏ j : Fin m, max x (q j)
    let g : ℝ → ℝ := fun x => x * f x
    have hf_cont : Continuous f := by fun_prop
    have hf_nonneg : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx =>
      Finset.prod_nonneg fun j _ => le_trans hx (le_max_left x (q j))
    have hf_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f x ≤ f y := fun {x y} hx hxy => by
      dsimp only [f]
      gcongr with j _
    -- Define breakpoints c : ℕ → ℝ for 0 ≤ k ≤ m + 1
    let c : ℕ → ℝ := fun k =>
      if k = 0 then pbar
      else if h : k ≤ m then max pbar (q ⟨k - 1, by omega⟩)
      else 1
    have hc_zero : c 0 = pbar := by simp [c]
    have hc_last : c (m + 1) = 1 := by simp [c]
    have hc_mid : ∀ k (hk1 : 1 ≤ k) (hkm : k ≤ m), c k = max pbar (q ⟨k - 1, by omega⟩) := by
      intro k hk1 hkm
      have hk0 : k ≠ 0 := by omega
      simp [c, hk0, hkm]
    have hc_ge_pbar : ∀ k ≤ m + 1, pbar ≤ c k := by
      intro k hk
      by_cases hk0 : k = 0
      · simp [c, hk0]
      · by_cases hkm : k ≤ m
        · rw [hc_mid k (by omega) hkm]; exact le_max_left _ _
        · have : k = m + 1 := by omega
          rw [this, hc_last]; exact hpbar_le_one
    have hc_le_one : ∀ k ≤ m + 1, c k ≤ 1 := by
      intro k hk
      by_cases hk0 : k = 0
      · simp [c, hk0, hpbar_le_one]
      · by_cases hkm : k ≤ m
        · rw [hc_mid k (by omega) hkm]
          exact max_le hpbar_le_one (hq_mem ⟨k - 1, by omega⟩).2
        · have : k = m + 1 := by omega
          rw [this, hc_last]
    have hc_mono : ∀ k ≤ m, c k ≤ c (k + 1) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hc_zero, hc_mid 1 (by omega) hm]
        exact le_max_left _ _
      · by_cases hkm : k < m
        · rw [hc_mid k (by omega) (by omega), hc_mid (k + 1) (by omega) (by omega)]
          exact max_le_max_left pbar (hq_mono (Fin.mk_le_mk.mpr (by omega)))
        · have hkeq : k = m := by omega
          rw [hkeq, hc_last]
          exact hc_le_one m (by omega)
    -- Split integral across adjacent intervals
    have hsplit_int : ∑ i ∈ Finset.range (m + 1), ∫ x in c i..c (i + 1), f x =
        ∫ x in pbar..1, f x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := c) (n := m + 1) (f := f)
        (fun k _ => hf_cont.intervalIntegrable _ _)
      rw [hc_zero, hc_last] at h
      exact h
    -- Key per-interval lower bound
    have hstep : ∀ i ∈ Finset.range (m + 1),
        ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) * f pbar ≤
          ((m + 1 : ℕ) : ℝ) * (∫ x in c i..c (i + 1), f x) - (g (c (i + 1)) - g (c i)) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hci_le : c i ≤ c (i + 1) := hc_mono i him
      rcases eq_or_lt_of_le hci_le with heq | hlt
      · simp [heq]
      · -- Strict interval c i < c (i + 1)
        let R : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin m => i ≤ j.val), q j
        have hR_nonneg : 0 ≤ R := Finset.prod_nonneg fun j _ => (hq_mem j).1
        have hfx_eq : ∀ x ∈ Set.Icc (c i) (c (i + 1)), f x = x ^ i * R := by
          intro x hx
          have hpart : f x =
              (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), max x (q j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin m => i ≤ j.val), max x (q j)) := by
            dsimp only [f]
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j.val < i)]
            congr 1
            refine Finset.prod_congr ?_ (fun _ _ => rfl)
            ext j; simp [not_lt]
          rw [hpart]
          have hleft : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), max x (q j) =
              x ^ i := by
            have hcard : (Finset.univ.filter (fun j : Fin m => j.val < i)).card = i := by
              have hbij : (Finset.univ.filter (fun j : Fin m => j.val < i)).card =
                  (Finset.range i).card := by
                refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                · intro j₁ _ j₂ _ h; exact Fin.ext h
                · intro k hk
                  have hki : k < i := Finset.mem_range.mp hk
                  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, rfl⟩
              rw [hbij, Finset.card_range]
            calc ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), max x (q j)
                = ∏ _j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), x := by
                  refine Finset.prod_congr rfl fun j hj => ?_
                  have hji : j.val < i := (Finset.mem_filter.mp hj).2
                  have hi1 : 1 ≤ i := by omega
                  have hci : c i = max pbar (q ⟨i - 1, by omega⟩) := hc_mid i hi1 him
                  have hqj_le : q j ≤ x := by
                    calc q j ≤ q ⟨i - 1, by omega⟩ := hq_mono (Fin.mk_le_mk.mpr (by omega))
                      _ ≤ max pbar (q ⟨i - 1, by omega⟩) := le_max_right _ _
                      _ = c i := hci.symm
                      _ ≤ x := hx.1
                  exact max_eq_left hqj_le
              _ = x ^ (Finset.univ.filter (fun j : Fin m => j.val < i)).card :=
                  Finset.prod_const x
              _ = x ^ i := by rw [hcard]
          have hright : ∏ j ∈ Finset.univ.filter (fun j : Fin m => i ≤ j.val), max x (q j) = R := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hij : i ≤ j.val := (Finset.mem_filter.mp hj).2
            have him_lt : i < m := by omega
            have hci1 : c (i + 1) = max pbar (q ⟨i, him_lt⟩) := hc_mid (i + 1) (by omega) (by omega)
            have hpbar_lt : pbar < c (i + 1) := lt_of_le_of_lt (hc_ge_pbar i (by omega)) hlt
            have hci1_eq : c (i + 1) = q ⟨i, him_lt⟩ := by
              rw [hci1] at hpbar_lt ⊢
              exact max_eq_right_of_lt (lt_max_iff.mp hpbar_lt |>.resolve_left (lt_irrefl _))
            have hx_le : x ≤ q j := by
              calc x ≤ c (i + 1) := hx.2
                _ = q ⟨i, him_lt⟩ := hci1_eq
                _ ≤ q j := hq_mono (Fin.mk_le_mk.mpr (by omega))
            exact max_eq_right hx_le
          rw [hleft, hright]
        have hf_ci : f (c i) = (c i) ^ i * R := hfx_eq (c i) ⟨le_rfl, hci_le⟩
        have hf_ci1 : f (c (i + 1)) = (c (i + 1)) ^ i * R := hfx_eq (c (i + 1)) ⟨hci_le, le_rfl⟩
        have hint_eq : ∫ x in c i..c (i + 1), f x =
            R * (((c (i + 1)) ^ (i + 1) - (c i) ^ (i + 1)) / ((i : ℝ) + 1)) := by
          have hcongr : ∫ x in c i..c (i + 1), f x =
              ∫ x in c i..c (i + 1), x ^ i * R := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le hci_le] at hx
            exact hfx_eq x hx
          rw [hcongr, intervalIntegral.integral_mul_const, integral_pow]
          ring
        have hg_diff : g (c (i + 1)) - g (c i) =
            R * ((c (i + 1)) ^ (i + 1) - (c i) ^ (i + 1)) := by
          dsimp only [g]
          rw [hf_ci, hf_ci1]
          ring
        have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hci_nonneg : 0 ≤ c i := le_trans hpbar_nonneg (hc_ge_pbar i (by omega))
        have hpow_ineq := pow_succ_sub_pow_succ_ge i hci_nonneg hci_le
        have hf_pbar_le : f pbar ≤ f (c i) := hf_mono hpbar_nonneg (hc_ge_pbar i (by omega))
        have hmi_cast : ((m + 1 : ℕ) : ℝ) - ((i : ℝ) + 1) = ((m - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub him]
          push_cast
          ring
        have hident : ((m + 1 : ℕ) : ℝ) * (∫ x in c i..c (i + 1), f x) - (g (c (i + 1)) - g (c i)) =
            ((m - i : ℕ) : ℝ) * R * (((c (i + 1)) ^ (i + 1) - (c i) ^ (i + 1)) / ((i : ℝ) + 1)) := by
          rw [hint_eq, hg_diff, ← hmi_cast]
          field_simp [hi1_pos.ne']
        rw [hident]
        have hdiv_ge : (c (i + 1) - c i) * (c i) ^ i ≤
            ((c (i + 1)) ^ (i + 1) - (c i) ^ (i + 1)) / ((i : ℝ) + 1) := by
          rw [le_div_iff₀ hi1_pos]
          linarith
        have hmi_nonneg : (0 : ℝ) ≤ ((m - i : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : ((m - i : ℕ) : ℝ) * R * ((c (i + 1) - c i) * (c i) ^ i) ≤
            ((m - i : ℕ) : ℝ) * R *
              (((c (i + 1)) ^ (i + 1) - (c i) ^ (i + 1)) / ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (mul_nonneg hmi_nonneg hR_nonneg)
        have h2 : ((m - i : ℕ) : ℝ) * R * ((c (i + 1) - c i) * (c i) ^ i) =
            ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) * f (c i) := by
          rw [hf_ci]; ring
        have h3 : ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) * f pbar ≤
            ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) * f (c i) :=
          mul_le_mul_of_nonneg_left hf_pbar_le
            (mul_nonneg hmi_nonneg (sub_nonneg.mpr hci_le))
        linarith
    -- Sum hstep over i ∈ range (m + 1)
    have hsum_step := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsplit_int] at hsum_step
    have htel_g : ∑ i ∈ Finset.range (m + 1), (g (c (i + 1)) - g (c i)) =
        g (c (m + 1)) - g (c 0) :=
      Finset.sum_range_sub (fun k => g (c k)) (m + 1)
    have hg1 : g (c (m + 1)) = 1 := by
      rw [hc_last]
      dsimp only [g, f]
      have : ∀ j : Fin m, max (1 : ℝ) (q j) = 1 := fun j => max_eq_left (hq_mem j).2
      simp [this]
    have hg0 : g (c 0) = pbar * f pbar := by rw [hc_zero]
    rw [htel_g, hg1, hg0] at hsum_step
    -- Simplify LHS of hsum_step
    have hlhs_eq : ∑ i ∈ Finset.range (m + 1), ((m - i : ℕ) : ℝ) * (c (i + 1) - c i) * f pbar =
        f pbar * ∑ j : Fin m, max 0 (q j - pbar) := by
      rw [← Finset.sum_mul, Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [sum_weighted_diff c m, mul_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => c (i + 1) - c 0) m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_zero, hc_mid (j.val + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta]
      rw [← max_sub_sub_right, sub_self]
    rw [hlhs_eq] at hsum_step
    -- Rewrite ∑ max 0 (q j - pbar) = ∑_{j ∈ L} (pbar - q j)
    let L : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => q j < pbar)
    have hsum_pos_eq_neg : ∑ j : Fin m, max 0 (q j - pbar) = ∑ j ∈ L, (pbar - q j) := by
      have hzero : ∑ j : Fin m, (q j - pbar) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hq_sum, hpbar_def]
        field_simp [hm_pos.ne']
        ring
      have hdiff : ∑ j : Fin m, (max 0 (q j - pbar) - max 0 (pbar - q j)) = 0 := by
        calc ∑ j : Fin m, (max 0 (q j - pbar) - max 0 (pbar - q j))
            = ∑ j : Fin m, (q j - pbar) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rcases le_or_gt (q j) pbar with h | h
              · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
              · rw [max_eq_right (sub_nonneg.mpr h.le), max_eq_left (sub_nonpos.mpr h.le)]; ring
          _ = 0 := hzero
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
      rw [hdiff, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => q j < pbar)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), max 0 (pbar - q j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hge : pbar ≤ q j := not_lt.mp (Finset.mem_filter.mp hj).2
        exact max_eq_left (sub_nonpos.mpr hge)
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : q j < pbar := (Finset.mem_filter.mp hj).2
      exact max_eq_right (sub_nonneg.mpr hlt.le)
    rw [hsum_pos_eq_neg] at hsum_step
    -- Apply Weierstrass product inequality on L
    have hq_prod_eq : ∏ j : Fin m, q j = f pbar * ∏ j ∈ L, (q j / pbar) := by
      have hL1 : ∏ j : Fin m, q j =
          (∏ j ∈ L, q j) * (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), q j) := by
        rw [Finset.prod_filter_mul_prod_filter_not]
      have hL2 : f pbar =
          (∏ j ∈ L, pbar) * (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), q j) := by
        dsimp only [f]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => q j < pbar)]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => max_eq_left (Finset.mem_filter.mp hj).2.le
        · refine Finset.prod_congr rfl fun j hj => max_eq_right (not_lt.mp (Finset.mem_filter.mp hj).2)
      rw [hL1, hL2]
      calc (∏ j ∈ L, q j) * (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), q j)
          = ((∏ j ∈ L, pbar) * (∏ j ∈ L, (q j / pbar))) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), q j) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            field_simp [hpbar_pos.ne']
        _ = (∏ j ∈ L, pbar) * (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ q j < pbar), q j) *
              ∏ j ∈ L, (q j / pbar) := by ring
    have hsum_L : ∑ j ∈ L, (pbar - q j) = pbar * ∑ j ∈ L, (1 - q j / pbar) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hpbar_pos.ne']
    have hweier : 1 - ∑ j ∈ L, (1 - q j / pbar) ≤ ∏ j ∈ L, (q j / pbar) := by
      refine weierstrass_prod L (fun j => q j / pbar) fun j hj => ?_
      have hlt : q j < pbar := (Finset.mem_filter.mp hj).2
      exact ⟨div_nonneg (hq_mem j).1 hpbar_pos.le, (div_le_one hpbar_pos).mpr hlt.le⟩
    have hfinal : 0 ≤ f pbar * ∑ j ∈ L, (pbar - q j) - pbar * f pbar + pbar * ∏ j : Fin m, q j := by
      rw [hsum_L, hq_prod_eq]
      have hfac : f pbar * (pbar * ∑ j ∈ L, (1 - q j / pbar)) - pbar * f pbar +
            pbar * (f pbar * ∏ j ∈ L, (q j / pbar)) =
          pbar * f pbar * (∑ j ∈ L, (1 - q j / pbar) - 1 + ∏ j ∈ L, (q j / pbar)) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg hpbar_pos.le (hf_nonneg pbar hpbar_nonneg)) (by linarith)
    linarith

/-- Full linear-plus-integral pure-strategy lower bound at the mean opponent threshold. -/
theorem pure_mean_bound {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∑ j : Fin m, (1 - p j)) - 2 - (m : ℝ) * (1 - (∑ j : Fin m, p j) / (m : ℝ)) +
      2 * ((∑ j : Fin m, p j) / (m : ℝ)) * (∏ j : Fin m, p j) +
      2 * ((m + 1 : ℕ) : ℝ) * ∫ x in ((∑ j : Fin m, p j) / (m : ℝ))..1,
        ∏ j : Fin m, max x (p j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin : (∑ j : Fin m, (1 - p j)) - (m : ℝ) * (1 - (∑ j : Fin m, p j) / (m : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
    ring
  have hcore := pure_mean_core hm p hp
  linarith

end GutsVa
