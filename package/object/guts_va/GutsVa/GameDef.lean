import GutsVa.PureBound
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open MeasureTheory Set Finset

namespace GutsVa

/-- The 1D uniform probability measure on `[0, 1]`. -/
noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

lemma unitUniform_univ : unitUniform Set.univ = 1 := by
  simp [unitUniform, Real.volume_Icc]

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform :=
  ⟨unitUniform_univ⟩

/-- The `n`-player i.i.d. uniform probability measure on `[0, 1]^n`. -/
noncomputable def uniformMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun (_ : Fin n) => unitUniform)

instance instIsProbabilityMeasureUniformMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformMeasure n) := by
  unfold uniformMeasure
  infer_instance

/-- The finset of players holding (not folding) under threshold vector `t` and hands `x`. -/
noncomputable def holders {n : ℕ} (t x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => t i ≤ x i)

/-- Literal single-hand payoff to player 0 in `n`-player Guts (Section 3 of
Buck-Lee-Platnick-Wheeler-Zumbrun 2022 and Buck-Babyak-Dichter-Jiang-Zumbrun 2024). -/
noncomputable def payoff : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | m + 1, t, x =>
    let H := holders t x
    let h := H.card
    if h = 0 then 0
    else ((h : ℝ) - 2) +
      if (0 : Fin (m + 1)) ∈ H then
        if ∀ j ∈ H, j ≠ 0 → x j < x 0 then ((m + 1 : ℕ) : ℝ) else -((m + 1 : ℕ) : ℝ)
      else 0

/-- Pure-strategy expected payoff `α(t)` to player 0 under i.i.d. `Uniform([0, 1]^n)` hands. -/
noncomputable def alphaPure (n : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∫ x, payoff n t x ∂(uniformMeasure n)

/-! ### Product-measure integration helpers -/

/-- Integrating a product of coordinate functions over a product of probability measures. -/
lemma integral_pi_prod {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : Fin k → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x, (∏ i : Fin k, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin k, ∫ y, f i y ∂(μ i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmp := measurePreserving_piFinSuccAbove μ 0
    let e := MeasurableEquiv.piFinSuccAbove (fun (_ : Fin (k + 1)) => ℝ) 0
    let g : ℝ × (Fin k → ℝ) → ℝ := fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)
    have hrewrite :
        (fun x : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (x i)) = fun x => g (e x) := by
      ext x
      simp [g, e, Fin.prod_univ_succ, Fin.tail]
    rw [hrewrite, hmp.integral_comp' g]
    dsimp only [g]
    simp only [Fin.succAbove_zero]
    rw [MeasureTheory.integral_prod_mul (μ := μ 0)
      (ν := Measure.pi (fun j : Fin k => μ j.succ))
      (f := f 0) (g := fun y : Fin k → ℝ => ∏ j : Fin k, f j.succ (y j))]
    rw [ih (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ)]
    rw [Fin.prod_univ_succ]

/-- Integrating a single coordinate function over a product of probability measures. -/
lemma integral_pi_eval {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin k) (g : ℝ → ℝ)
    (hg : Integrable g (μ i)) :
    ∫ x, g (x i) ∂(Measure.pi μ) = ∫ y, g y ∂(μ i) := by
  let f : Fin k → ℝ → ℝ := fun j y => if j = i then g y else 1
  have hfeq : (fun x : Fin k → ℝ => g (x i)) = (fun x : Fin k → ℝ => ∏ j : Fin k, f j (x j)) := by
    ext x
    simp [f]
  have hf_int : ∀ j, Integrable (f j) (μ j) := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [f] using hg
    · simp [f, hj, integrable_const]
  rw [hfeq, integral_pi_prod μ f hf_int]
  have hprod : ∏ j : Fin k, ∫ y, f j y ∂(μ j) = ∫ y, f i y ∂(μ i) := by
    refine Finset.prod_eq_single i ?_ ?_
    · intro j _ hj
      simp [f, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod]
  simp [f]

/-! ### 1D uniform indicator integrals -/

private lemma integral_unitUniform_indicator_Ici {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, Set.indicator (Set.Ici a) (fun _ => (1 : ℝ)) x ∂unitUniform = 1 - a := by
  unfold unitUniform
  rw [MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hset : Set.Ici a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a 1 := by
    ext x; constructor
    · rintro ⟨hax, _, hx1⟩; exact ⟨hax, hx1⟩
    · rintro ⟨hax, hx1⟩; exact ⟨hax, le_trans ha.1 hax, hx1⟩
  rw [hset, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

private lemma integral_unitUniform_indicator_Iio {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, Set.indicator (Set.Iio a) (fun _ => (1 : ℝ)) x ∂unitUniform = a := by
  unfold unitUniform
  rw [MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Set.Iio a ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 a := by
    ext x; constructor
    · rintro ⟨hxa, hx0, _⟩; exact ⟨hx0, hxa⟩
    · rintro ⟨hx0, hxa⟩; exact ⟨hxa, hx0, le_trans hxa.le ha.2⟩
  rw [hset, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
    sub_zero, ENNReal.toReal_ofReal ha.1]

/-! ### Pointwise decomposition of `payoff` and exact closed form for `alphaPure` -/

private lemma payoff_eq_decomp (m : ℕ) (t x : Fin (m + 1) → ℝ) :
    payoff (m + 1) t x =
      (∑ i : Fin (m + 1), Set.indicator (Set.Ici (t i)) (fun _ => (1 : ℝ)) (x i)) - 2 +
      2 * (∏ i : Fin (m + 1), Set.indicator (Set.Iio (t i)) (fun _ => (1 : ℝ)) (x i)) -
      ((m + 1 : ℕ) : ℝ) * Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) +
      2 * ((m + 1 : ℕ) : ℝ) *
        (Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) *
          ∏ j : Fin m, Set.indicator (Set.Iio (max (x 0) (t j.succ))) (fun _ => (1 : ℝ)) (x j.succ)) := by
  unfold payoff
  dsimp only
  have hsum : (∑ i : Fin (m + 1), Set.indicator (Set.Ici (t i)) (fun _ => (1 : ℝ)) (x i)) =
      ((holders t x).card : ℝ) := by
    rw [holders, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i ≤ x i <;> simp [Set.indicator, h]
  rw [hsum]
  by_cases hcard : (holders t x).card = 0
  · -- Nobody holds
    have hempty : holders t x = ∅ := Finset.card_eq_zero.mp hcard
    have hlt : ∀ i : Fin (m + 1), x i < t i := by
      intro i
      by_contra h
      push_neg at h
      have hi : i ∈ holders t x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at hi
      exact Finset.notMem_empty i hi
    have hprodF : ∏ i : Fin (m + 1), Set.indicator (Set.Iio (t i)) (fun _ => (1 : ℝ)) (x i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [Set.indicator, hlt i]
    have h0 : Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) = 0 := by
      simp [Set.indicator, not_le.mpr (hlt 0)]
    rw [if_pos hcard, hcard, hprodF, h0]
    norm_num
  · -- At least one player holds
    rw [if_neg hcard]
    have hne : (holders t x).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_le : t i₀ ≤ x i₀ := (Finset.mem_filter.mp hi₀).2
    have hprodF : ∏ i : Fin (m + 1), Set.indicator (Set.Iio (t i)) (fun _ => (1 : ℝ)) (x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Set.indicator, not_lt.mpr hi₀_le])
    rw [hprodF]
    by_cases h0 : (0 : Fin (m + 1)) ∈ holders t x
    · have ht0 : t 0 ≤ x 0 := (Finset.mem_filter.mp h0).2
      have hind0 : Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) = 1 := by
        simp [Set.indicator, ht0]
      rw [if_pos h0, hind0]
      by_cases hwin : ∀ j ∈ holders t x, j ≠ 0 → x j < x 0
      · rw [if_pos hwin]
        have hprodW :
            ∏ j : Fin m, Set.indicator (Set.Iio (max (x 0) (t j.succ))) (fun _ => (1 : ℝ)) (x j.succ) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          have hlt_max : x j.succ < max (x 0) (t j.succ) := by
            by_cases hj : t j.succ ≤ x j.succ
            · have hmem : j.succ ∈ holders t x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
              exact lt_of_lt_of_le (hwin j.succ hmem (Fin.succ_ne_zero j)) (le_max_left _ _)
            · exact lt_of_lt_of_le (not_le.mp hj) (le_max_right _ _)
          simp [Set.indicator, hlt_max]
        rw [hprodW]
        ring
      · rw [if_neg hwin]
        push_neg at hwin
        obtain ⟨k, hk_mem, hk_ne, hk_ge⟩ := hwin
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk_ne
        have htj : t j.succ ≤ x j.succ := (Finset.mem_filter.mp hk_mem).2
        have hprodW :
            ∏ j' : Fin m, Set.indicator (Set.Iio (max (x 0) (t j'.succ))) (fun _ => (1 : ℝ)) (x j'.succ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by
            simp [Set.indicator, not_lt.mpr (max_le hk_ge htj)])
        rw [hprodW]
        ring
    · have ht0 : ¬ t 0 ≤ x 0 := fun h => h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h⟩)
      have hind0 : Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) = 0 := by
        simp [Set.indicator, ht0]
      rw [if_neg h0, hind0]
      ring

private lemma measurable_indicator_Ici_eval {k : ℕ} (i : Fin k) (a : ℝ) :
    Measurable (fun x : Fin k → ℝ => Set.indicator (Set.Ici a) (fun _ => (1 : ℝ)) (x i)) :=
  (measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply i)

private lemma measurable_indicator_Iio_eval {k : ℕ} (i : Fin k) (a : ℝ) :
    Measurable (fun x : Fin k → ℝ => Set.indicator (Set.Iio a) (fun _ => (1 : ℝ)) (x i)) :=
  (measurable_const.indicator measurableSet_Iio).comp (measurable_pi_apply i)

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)


private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, hih]

private lemma norm_indicator_one_le {α : Type*} (s : Set α) (x : α) :
    ‖Set.indicator s (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
  by_cases h : x ∈ s <;> simp [Set.indicator, h]

/-- Exact closed-form formula for the pure-strategy payoff `alphaPure (m + 1) t`
for any `t : Fin (m + 1) → [0, 1]`. -/
theorem alphaPure_eq_closed (m : ℕ) (t : Fin (m + 1) → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    alphaPure (m + 1) t =
      (∑ j : Fin m, (1 - t j.succ)) - 2 - (m : ℝ) * (1 - t 0) +
      2 * t 0 * (∏ j : Fin m, t j.succ) +
      2 * ((m + 1 : ℕ) : ℝ) * ∫ x in t 0..1, ∏ j : Fin m, max x (t j.succ) := by
  unfold alphaPure
  simp_rw [payoff_eq_decomp]
  -- Define the 5 terms and prove integrability of each
  let fH : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x => Set.indicator (Set.Ici (t i)) (fun _ => (1 : ℝ)) (x i)
  let fF : (Fin (m + 1) → ℝ) → ℝ :=
    fun x => ∏ i : Fin (m + 1), Set.indicator (Set.Iio (t i)) (fun _ => (1 : ℝ)) (x i)
  let fW : (Fin (m + 1) → ℝ) → ℝ :=
    fun x => Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0) *
      ∏ j : Fin m, Set.indicator (Set.Iio (max (x 0) (t j.succ))) (fun _ => (1 : ℝ)) (x j.succ)
  have hfH_int : ∀ i, Integrable (fH i) (uniformMeasure (m + 1)) := fun i =>
    integrable_of_measurable_bounded (measurable_indicator_Ici_eval i (t i))
      (fun x => norm_indicator_one_le _ _)
  have hfF_int : Integrable fF (uniformMeasure (m + 1)) := by
    refine integrable_of_measurable_bounded (C := 1) ?_ ?_
    · exact Finset.measurable_prod _ fun i _ => measurable_indicator_Iio_eval i (t i)
    · intro x
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ i : Fin (m + 1), |(Set.Iio (t i)).indicator (fun _ => (1 : ℝ)) (x i)|
          ≤ ∏ _i : Fin (m + 1), (1 : ℝ) := by
            gcongr with i _
            simpa [Real.norm_eq_abs] using norm_indicator_one_le (Set.Iio (t i)) (x i)
        _ = 1 := by simp
  have hfW_meas : Measurable fW := by
    refine (measurable_indicator_Ici_eval 0 (t 0)).mul ?_
    refine Finset.measurable_prod _ fun j _ => ?_
    have hset : MeasurableSet {x : Fin (m + 1) → ℝ | x j.succ < max (x 0) (t j.succ)} :=
      measurableSet_lt (measurable_pi_apply j.succ)
        ((measurable_pi_apply 0).max measurable_const)
    have heq : (fun x : Fin (m + 1) → ℝ =>
        Set.indicator (Set.Iio (max (x 0) (t j.succ))) (fun _ => (1 : ℝ)) (x j.succ)) =
        Set.indicator {x : Fin (m + 1) → ℝ | x j.succ < max (x 0) (t j.succ)} (fun _ => (1 : ℝ)) := by
      ext x
      by_cases h : x j.succ < max (x 0) (t j.succ)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [heq]
    exact measurable_const.indicator hset
  have hfW_int : Integrable fW (uniformMeasure (m + 1)) := by
    refine integrable_of_measurable_bounded (C := 1) hfW_meas fun x => ?_
    rw [norm_mul]
    calc ‖Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) (x 0)‖ *
          ‖∏ j : Fin m, Set.indicator (Set.Iio (max (x 0) (t j.succ))) (fun _ => (1 : ℝ)) (x j.succ)‖
        ≤ 1 * 1 := by
          refine mul_le_mul (norm_indicator_one_le _ _) ?_ (norm_nonneg _) zero_le_one
          rw [Real.norm_eq_abs, Finset.abs_prod]
          calc ∏ j : Fin m, |(Set.Iio (max (x 0) (t j.succ))).indicator (fun _ => (1 : ℝ)) (x j.succ)|
              ≤ ∏ _j : Fin m, (1 : ℝ) := by
                gcongr with j _
                simpa [Real.norm_eq_abs] using norm_indicator_one_le (Set.Iio (max (x 0) (t j.succ))) (x j.succ)
            _ = 1 := by simp
      _ = 1 := one_mul 1
  -- Split the integral linearly
  have hsum_int : Integrable (fun x => ∑ i : Fin (m + 1), fH i x) (uniformMeasure (m + 1)) :=
    integrable_sum _ _ fun i _ => hfH_int i
  change ∫ x, ((∑ i : Fin (m + 1), fH i x) - 2 + 2 * fF x -
      ((m + 1 : ℕ) : ℝ) * fH 0 x + 2 * ((m + 1 : ℕ) : ℝ) * fW x) ∂(uniformMeasure (m + 1)) = _
  have h1 : Integrable (fun x => (∑ i : Fin (m + 1), fH i x) - 2) (uniformMeasure (m + 1)) :=
    hsum_int.sub (integrable_const 2)
  have h2 : Integrable (fun x => (∑ i : Fin (m + 1), fH i x) - 2 + 2 * fF x) (uniformMeasure (m + 1)) :=
    h1.add (hfF_int.const_mul 2)
  have h3 : Integrable (fun x => (∑ i : Fin (m + 1), fH i x) - 2 + 2 * fF x -
      ((m + 1 : ℕ) : ℝ) * fH 0 x) (uniformMeasure (m + 1)) :=
    h2.sub ((hfH_int 0).const_mul _)
  rw [integral_add h3 (hfW_int.const_mul _),
      integral_sub h2 ((hfH_int 0).const_mul _),
      integral_add h1 (hfF_int.const_mul 2),
      integral_sub hsum_int (integrable_const 2),
      integral_sum _ _ (fun i _ => hfH_int i),
      integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  -- Evaluate each of the 4 integrals
  have hI_H : ∀ i : Fin (m + 1), ∫ x, fH i x ∂(uniformMeasure (m + 1)) = 1 - t i := fun i => by
    unfold uniformMeasure fH
    rw [integral_pi_eval (fun _ => unitUniform) i
      (Set.indicator (Set.Ici (t i)) (fun _ => (1 : ℝ)))
      (integrable_of_measurable_bounded (measurable_const.indicator measurableSet_Ici)
        (fun y => norm_indicator_one_le _ _))]
    exact integral_unitUniform_indicator_Ici (ht i)
  have hI_F : ∫ x, fF x ∂(uniformMeasure (m + 1)) = t 0 * ∏ j : Fin m, t j.succ := by
    unfold uniformMeasure fF
    rw [integral_pi_prod (fun _ => unitUniform)
      (fun i y => Set.indicator (Set.Iio (t i)) (fun _ => (1 : ℝ)) y)
      (fun i => integrable_of_measurable_bounded (measurable_const.indicator measurableSet_Iio)
        (fun y => norm_indicator_one_le _ _))]
    simp_rw [fun i => integral_unitUniform_indicator_Iio (ht i)]
    rw [Fin.prod_univ_succ]
  have hI_W : ∫ x, fW x ∂(uniformMeasure (m + 1)) =
      ∫ x in t 0..1, ∏ j : Fin m, max x (t j.succ) := by
    have hmp := measurePreserving_piFinSuccAbove (fun (_ : Fin (m + 1)) => unitUniform) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun (_ : Fin (m + 1)) => ℝ) 0
    let g : ℝ × (Fin m → ℝ) → ℝ := fun p =>
      Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) p.1 *
        ∏ j : Fin m, Set.indicator (Set.Iio (max p.1 (t j.succ))) (fun _ => (1 : ℝ)) (p.2 j)
    have hcomp : fW = g ∘ e := by
      ext x; simp [fW, g, e, Fin.tail]
    have hg_int : Integrable g (unitUniform.prod (uniformMeasure m)) := by
      have h1 : Integrable (g ∘ e) (uniformMeasure (m + 1)) := by rwa [← hcomp]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mp h1
    calc ∫ x, fW x ∂(uniformMeasure (m + 1))
        = ∫ x, g (e x) ∂(uniformMeasure (m + 1)) := by rw [hcomp]; rfl
      _ = ∫ p, g p ∂(unitUniform.prod (uniformMeasure m)) := hmp.integral_comp' g
      _ = ∫ x0, (∫ y, g (x0, y) ∂(uniformMeasure m)) ∂unitUniform :=
          MeasureTheory.integral_prod g hg_int
      _ = ∫ x0, Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) x0 *
            (∫ y, (∏ j : Fin m, Set.indicator (Set.Iio (max x0 (t j.succ))) (fun _ => (1 : ℝ)) (y j))
              ∂(uniformMeasure m)) ∂unitUniform := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x0 => ?_)
          dsimp only [g]
          rw [integral_const_mul]
      _ = ∫ x0 in Set.Icc (0 : ℝ) 1,
            Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) x0 *
              (∏ j : Fin m, max x0 (t j.succ)) := by
          unfold unitUniform
          refine setIntegral_congr_fun measurableSet_Icc fun x0 hx0 => ?_
          congr 1
          unfold uniformMeasure
          rw [integral_pi_prod (fun _ => unitUniform)
            (fun j z => Set.indicator (Set.Iio (max x0 (t j.succ))) (fun _ => (1 : ℝ)) z)
            (fun j => integrable_of_measurable_bounded (measurable_const.indicator measurableSet_Iio)
              (fun z => norm_indicator_one_le _ _))]
          refine Finset.prod_congr rfl fun j _ => ?_
          exact integral_unitUniform_indicator_Iio
            ⟨le_trans hx0.1 (le_max_left _ _), max_le hx0.2 (ht j.succ).2⟩
      _ = ∫ x0 in Set.Icc (t 0) 1, ∏ j : Fin m, max x0 (t j.succ) := by
          have hind_mul : ∀ x0,
              Set.indicator (Set.Ici (t 0)) (fun _ => (1 : ℝ)) x0 *
                (∏ j : Fin m, max x0 (t j.succ)) =
              Set.indicator (Set.Ici (t 0)) (fun x => ∏ j : Fin m, max x (t j.succ)) x0 := by
            intro x0; by_cases h : t 0 ≤ x0 <;> simp [Set.indicator, h]
          simp_rw [hind_mul]
          rw [MeasureTheory.integral_indicator measurableSet_Ici,
            Measure.restrict_restrict measurableSet_Ici]
          have hset : Set.Ici (t 0) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (t 0) 1 := by
            ext x; constructor
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans (ht 0).1 h1, h2⟩
          rw [hset]
      _ = ∫ x0 in Set.Ioc (t 0) 1, ∏ j : Fin m, max x0 (t j.succ) :=
          MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ x0 in t 0..1, ∏ j : Fin m, max x0 (t j.succ) :=
          (intervalIntegral.integral_of_le (ht 0).2).symm
  simp_rw [hI_H]
  rw [hI_F, hI_W, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    Fin.sum_univ_succ]
  push_cast
  ring

/-! ### Calibration theorems -/

/-- Calibration 1 (Prop 5.1(i) of arXiv:2412.19855 / Prop 3.2 of arXiv:2208.02788):
3-player payoff for `0 ≤ t1 ≤ t2 ≤ t3 ≤ 1`. -/
theorem calibration_n3_case1 {t1 t2 t3 : ℝ}
    (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h3 : t3 ≤ 1) :
    alphaPure 3 ![t1, t2, t3] =
      2 * t1 - t2 - t3 + t3 ^ 3 + 3 * t2 ^ 2 * t3 - 4 * t1 * t2 * t3 := by
  have ht : ∀ i : Fin 3, (![t1, t2, t3] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp <;> constructor <;> linarith
  rw [alphaPure_eq_closed 2 ![t1, t2, t3] ht]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_two,
    Nat.cast_ofNat]
  let f : ℝ → ℝ := fun x => max x t2 * max x t3
  have hf_cont : Continuous f := by fun_prop
  have hsplit1 : ∫ x in t1..1, f x = (∫ x in t1..t2, f x) + ∫ x in t2..1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable t1 t2) (hf_cont.intervalIntegrable t2 1)).symm
  have hsplit2 : ∫ x in t2..1, f x = (∫ x in t2..t3, f x) + ∫ x in t3..1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable t2 t3) (hf_cont.intervalIntegrable t3 1)).symm
  have hI1 : ∫ x in t1..t2, f x = (t2 - t1) * (t2 * t3) := by
    have hcongr : ∫ x in t1..t2, f x = ∫ _x in t1..t2, (t2 * t3) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h12] at hx
      dsimp only [f]
      rw [max_eq_right hx.2, max_eq_right (le_trans hx.2 h23)]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hI2 : ∫ x in t2..t3, f x = t3 * ((t3 ^ 2 - t2 ^ 2) / 2) := by
    have hcongr : ∫ x in t2..t3, f x = ∫ x in t2..t3, x ^ 1 * t3 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h23] at hx
      dsimp only [f]
      rw [max_eq_left hx.1, max_eq_right hx.2, pow_one]
    rw [hcongr, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
    ring
  have hI3 : ∫ x in t3..1, f x = (1 - t3 ^ 3) / 3 := by
    have hcongr : ∫ x in t3..1, f x = ∫ x in t3..1, x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h3] at hx
      dsimp only [f]
      rw [max_eq_left (le_trans h23 hx.1), max_eq_left hx.1, sq]
    rw [hcongr, integral_pow]
    norm_num
  change ((1 - t2) + (1 - t3)) - 2 - 2 * (1 - t1) + 2 * t1 * (t2 * t3) +
      2 * (3 : ℝ) * ∫ x in t1..1, f x = _
  rw [hsplit1, hsplit2, hI1, hI2, hI3]
  ring

/-- Calibration 2 (Prop 5.1(iii) of arXiv:2412.19855):
3-player payoff for `0 ≤ t2 ≤ t1 ≤ t3 ≤ 1`. -/
theorem calibration_n3_case2 {t1 t2 t3 : ℝ}
    (h0 : 0 ≤ t2) (h21 : t2 ≤ t1) (h13 : t1 ≤ t3) (h3 : t3 ≤ 1) :
    alphaPure 3 ![t1, t2, t3] =
      2 * t1 - t2 - t3 + t3 ^ 3 - 3 * t1 ^ 2 * t3 + 2 * t1 * t2 * t3 := by
  have ht : ∀ i : Fin 3, (![t1, t2, t3] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp <;> constructor <;> linarith
  rw [alphaPure_eq_closed 2 ![t1, t2, t3] ht]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_two,
    Nat.cast_ofNat]
  let f : ℝ → ℝ := fun x => max x t2 * max x t3
  have hf_cont : Continuous f := by fun_prop
  have hsplit : ∫ x in t1..1, f x = (∫ x in t1..t3, f x) + ∫ x in t3..1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable t1 t3) (hf_cont.intervalIntegrable t3 1)).symm
  have hI1 : ∫ x in t1..t3, f x = t3 * ((t3 ^ 2 - t1 ^ 2) / 2) := by
    have hcongr : ∫ x in t1..t3, f x = ∫ x in t1..t3, x ^ 1 * t3 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h13] at hx
      dsimp only [f]
      rw [max_eq_left (le_trans h21 hx.1), max_eq_right hx.2, pow_one]
    rw [hcongr, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
    ring
  have hI2 : ∫ x in t3..1, f x = (1 - t3 ^ 3) / 3 := by
    have hcongr : ∫ x in t3..1, f x = ∫ x in t3..1, x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h3] at hx
      dsimp only [f]
      rw [max_eq_left (le_trans (le_trans h21 h13) hx.1), max_eq_left hx.1, sq]
    rw [hcongr, integral_pow]
    norm_num
  change ((1 - t2) + (1 - t3)) - 2 - 2 * (1 - t1) + 2 * t1 * (t2 * t3) +
      2 * (3 : ℝ) * ∫ x in t1..1, f x = _
  rw [hsplit, hI1, hI2]
  ring

/-- Calibration 3 (Prop 5.1(v) of arXiv:2412.19855):
3-player payoff for `0 ≤ t2 ≤ t3 ≤ t1 ≤ 1`. -/
theorem calibration_n3_case3 {t1 t2 t3 : ℝ}
    (h0 : 0 ≤ t2) (h23 : t2 ≤ t3) (h31 : t3 ≤ t1) (h1 : t1 ≤ 1) :
    alphaPure 3 ![t1, t2, t3] =
      2 * t1 - t2 - t3 - 2 * t1 ^ 3 + 2 * t1 * t2 * t3 := by
  have ht : ∀ i : Fin 3, (![t1, t2, t3] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp <;> constructor <;> linarith
  rw [alphaPure_eq_closed 2 ![t1, t2, t3] ht]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_two,
    Nat.cast_ofNat]
  let f : ℝ → ℝ := fun x => max x t2 * max x t3
  have hI : ∫ x in t1..1, f x = (1 - t1 ^ 3) / 3 := by
    have hcongr : ∫ x in t1..1, f x = ∫ x in t1..1, x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1] at hx
      dsimp only [f]
      rw [max_eq_left (le_trans (le_trans h23 h31) hx.1),
          max_eq_left (le_trans h31 hx.1), sq]
    rw [hcongr, integral_pow]
    norm_num
  change ((1 - t2) + (1 - t3)) - 2 - 2 * (1 - t1) + 2 * t1 * (t2 * t3) +
      2 * (3 : ℝ) * ∫ x in t1..1, f x = _
  rw [hI]
  ring

/-- The symmetric Nash threshold `a_m = 2 ^ (-1 / m)` for `n = m + 1` players. -/
noncomputable def symNashThreshold (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / (m : ℝ))

lemma symNashThreshold_pow {m : ℕ} (hm : 1 ≤ m) :
    (symNashThreshold m) ^ m = (1 : ℝ) / 2 := by
  unfold symNashThreshold
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (-(1 : ℝ) / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hm_ne]
  rw [hexp, Real.rpow_neg_one]
  norm_num

lemma symNashThreshold_mem_Icc {m : ℕ} (hm : 1 ≤ m) :
    symNashThreshold m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold symNashThreshold
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(Real.rpow_pos_of_pos (by norm_num) _).le, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm_pos.le)

/-- Calibration 4 (Prop 3.3 of arXiv:2208.02788):
The symmetric threshold `a = 2^(-1/m)` is a symmetric Nash equilibrium with value 0:
`∀ t1 ∈ [0, 1], alphaPure (m + 1) (Fin.cons t1 (fun _ => a)) ≤ 0` and
`alphaPure (m + 1) (fun _ => a) = 0`. -/
theorem calibration_prop33_sym_nash {m : ℕ} (hm : 1 ≤ m) :
    (∀ t1 ∈ Set.Icc (0 : ℝ) 1,
      alphaPure (m + 1) (Fin.cons t1 (fun _ => symNashThreshold m)) ≤ 0) ∧
    alphaPure (m + 1) (fun _ => symNashThreshold m) = 0 := by
  set a : ℝ := symNashThreshold m
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := symNashThreshold_mem_Icc hm
  have ha_pow : a ^ m = (1 : ℝ) / 2 := symNashThreshold_pow hm
  have hle : ∀ t1 ∈ Set.Icc (0 : ℝ) 1,
      alphaPure (m + 1) (Fin.cons t1 (fun _ => a)) ≤ 0 := by
    intro t1 ht1
    have ht : ∀ i : Fin (m + 1), (Fin.cons t1 (fun _ => a) : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; refine Fin.cases ?_ ?_ i
      · exact ht1
      · intro _; exact ha_mem
    rw [alphaPure_eq_closed m (Fin.cons t1 (fun _ => a)) ht]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.prod_const, ha_pow]
    rcases le_or_gt t1 a with hta | hat
    · -- Case t1 ≤ a: payoff is identically 0
      have hf_cont : Continuous (fun x : ℝ => (max x a) ^ m) := by fun_prop
      have hsplit : ∫ x in t1..1, (max x a) ^ m =
          (∫ x in t1..a, (max x a) ^ m) + ∫ x in a..1, (max x a) ^ m :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable t1 a) (hf_cont.intervalIntegrable a 1)).symm
      have hI1 : ∫ x in t1..a, (max x a) ^ m = (a - t1) * ((1 : ℝ) / 2) := by
        have hcongr : ∫ x in t1..a, (max x a) ^ m = ∫ _x in t1..a, ((1 : ℝ) / 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hta] at hx
          rw [max_eq_right hx.2, ha_pow]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hI2 : ∫ x in a..1, (max x a) ^ m = (1 - a ^ (m + 1)) / ((m : ℝ) + 1) := by
        have hcongr : ∫ x in a..1, (max x a) ^ m = ∫ x in a..1, x ^ m := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le ha_mem.2] at hx
          rw [max_eq_left hx.1]
        rw [hcongr, integral_pow, one_pow]
      rw [hsplit, hI1, hI2]
      have ha_succ : a ^ (m + 1) = a * ((1 : ℝ) / 2) := by rw [pow_succ', ha_pow]
      rw [ha_succ]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      have hzero : (m : ℝ) * (1 - a) - 2 - (m : ℝ) * (1 - t1) + 2 * t1 * (1 / 2) +
          2 * ((m : ℝ) + 1) * ((a - t1) * (1 / 2) + (1 - a * (1 / 2)) / ((m : ℝ) + 1)) = 0 := by
        field_simp [hm1]
        ring
      linarith
    · -- Case a < t1: use pow_succ_sub_pow_succ_ge
      have hI : ∫ x in t1..1, (max x a) ^ m = (1 - t1 ^ (m + 1)) / ((m : ℝ) + 1) := by
        have hcongr : ∫ x in t1..1, (max x a) ^ m = ∫ x in t1..1, x ^ m := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le ht1.2] at hx
          rw [max_eq_left (le_trans hat.le hx.1)]
        rw [hcongr, integral_pow, one_pow]
      rw [hI]
      have hpow := pow_succ_sub_pow_succ_ge m ha_mem.1 hat.le
      rw [ha_pow] at hpow
      have ha_succ : a ^ (m + 1) = a / 2 := by rw [pow_succ', ha_pow]; ring
      rw [ha_succ] at hpow
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      have hsimp : (m : ℝ) * (1 - a) - 2 - (m : ℝ) * (1 - t1) + 2 * t1 * (1 / 2) +
          2 * ((m : ℝ) + 1) * ((1 - t1 ^ (m + 1)) / ((m : ℝ) + 1)) =
          ((m : ℝ) + 1) * t1 - (m : ℝ) * a - 2 * t1 ^ (m + 1) := by
        field_simp [hm1]
        ring
      linarith
  refine ⟨hle, ?_⟩
  have hcons : (fun _ : Fin (m + 1) => a) = Fin.cons a (fun _ => a) := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [hcons]
  have ht : ∀ i : Fin (m + 1), (Fin.cons a (fun _ => a) : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; refine Fin.cases ha_mem (fun _ => ha_mem) i
  rw [alphaPure_eq_closed m (Fin.cons a (fun _ => a)) ht]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.prod_const, ha_pow]
  have hI : ∫ x in a..1, (max x a) ^ m = (1 - a ^ (m + 1)) / ((m : ℝ) + 1) := by
    have hcongr : ∫ x in a..1, (max x a) ^ m = ∫ x in a..1, x ^ m := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ha_mem.2] at hx
      rw [max_eq_left hx.1]
    rw [hcongr, integral_pow, one_pow]
  rw [hI]
  have ha_succ : a ^ (m + 1) = a / 2 := by rw [pow_succ', ha_pow]; ring
  rw [ha_succ]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hm1]
  ring

end GutsVa
