import GutsVa.GameDef

open scoped BigOperators
open MeasureTheory Set Finset

namespace GutsVa

/-- Expected payoff to player 0 using threshold `t1` against independent opponent
threshold distributions `μ : Fin (n - 1) → Measure ℝ`. -/
noncomputable def expectedAlpha : (n : ℕ) → ℝ → (Fin (n - 1) → Measure ℝ) → ℝ
  | 0, _, _ => 0
  | m + 1, t1, μ => ∫ T, alphaPure (m + 1) (Fin.cons t1 T) ∂(Measure.pi μ)

/-- Asynchronous coalition value `V_A(n)` over all independent opponent probability
measures supported on `[0, 1]`. -/
noncomputable def VA (n : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ μ : Fin (n - 1) → Measure ℝ,
    (∀ j, IsProbabilityMeasure (μ j)) ∧
    (∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
    v = sSup { expectedAlpha n t1 μ | t1 ∈ Set.Icc (0 : ℝ) 1 } }

/-! ### Helper lemmas for independent opponent measures supported on `[0, 1]` -/

private lemma ae_mem_Icc_of_compl_zero {μ : Measure ℝ}
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact hsupp

private lemma ae_pi_mem_Icc {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ T ∂(Measure.pi μ), ∀ j : Fin m, T j ∈ Set.Icc (0 : ℝ) 1 := by
  have hpi : (Measure.pi μ) (Set.univ.pi (fun (_ : Fin m) => Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ => ?_
    have h := prob_compl_eq_zero_iff (μ := μ j) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    exact h.mp (hsupp j)
  have hcompl : (Measure.pi μ) (Set.univ.pi (fun (_ : Fin m) => Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
    have h := prob_compl_eq_zero_iff (μ := Measure.pi μ)
      (s := Set.univ.pi (fun (_ : Fin m) => Set.Icc (0 : ℝ) 1))
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    exact h.mpr hpi
  rw [ae_iff]
  have hset : {T : Fin m → ℝ | ¬ ∀ j : Fin m, T j ∈ Set.Icc (0 : ℝ) 1} =
      (Set.univ.pi (fun (_ : Fin m) => Set.Icc (0 : ℝ) 1))ᶜ := by
    ext T; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_univ_pi]
  rw [hset]
  exact hcompl

private lemma integrable_id_of_supp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable (fun t : ℝ => t) μ := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

private lemma integrable_max_of_supp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun t : ℝ => max x t) μ := by
  refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hx.1 (le_max_left x t))]
  exact max_le hx.2 ht.2

private lemma mean_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    (∫ t, t ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := integrable_id_of_supp hsupp
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with t ht; exact ht.1)
  · calc ∫ t, t ∂μ ≤ ∫ _t, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hint (integrable_const 1) ?_
          filter_upwards [ae_mem_Icc_of_compl_zero hsupp] with t ht
          exact ht.2
      _ = 1 := by simp


private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      hprod_nn (le_trans hfa hfga)

private lemma integrable_sum' {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private lemma integral_sum' {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, hih]

/-! ### Exact closed form for `expectedAlpha` and Jensen reduction -/

/-- Exact closed-form representation of `expectedAlpha (m + 1) t1 μ` via Fubini. -/
theorem expectedAlpha_eq_closed {m : ℕ} {t1 : ℝ} (ht1 : t1 ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    expectedAlpha (m + 1) t1 μ =
      (∑ j : Fin m, (1 - ∫ t, t ∂(μ j))) - 2 - (m : ℝ) * (1 - t1) +
      2 * t1 * (∏ j : Fin m, ∫ t, t ∂(μ j)) +
      2 * ((m + 1 : ℕ) : ℝ) *
        ∫ x in t1..1, ∏ j : Fin m, ∫ t, max x t ∂(μ j) := by
  unfold expectedAlpha
  dsimp only
  let ν : Measure (Fin m → ℝ) := Measure.pi μ
  have hae : ∀ᵐ T ∂ν, ∀ j : Fin m, T j ∈ Set.Icc (0 : ℝ) 1 := ae_pi_mem_Icc μ hsupp
  -- Rewrite integrand a.e. using alphaPure_eq_closed
  have hcongr : ∫ T, alphaPure (m + 1) (Fin.cons t1 T) ∂ν =
      ∫ T, ((∑ j : Fin m, (1 - T j)) - 2 - (m : ℝ) * (1 - t1) +
        2 * t1 * (∏ j : Fin m, T j) +
        2 * ((m + 1 : ℕ) : ℝ) * ∫ x in t1..1, ∏ j : Fin m, max x (T j)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with T hT
    have ht : ∀ i : Fin (m + 1), (Fin.cons t1 T : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; refine Fin.cases ht1 (fun j => hT j) i
    rw [alphaPure_eq_closed m (Fin.cons t1 T) ht]
    simp only [Fin.cons_zero, Fin.cons_succ]
  change ∫ T : Fin m → ℝ, alphaPure (m + 1) (Fin.cons t1 T) ∂ν = _
  rw [hcongr]
  -- Integrability of each term w.r.t. ν
  have hint_coord : ∀ j : Fin m, Integrable (fun T : Fin m → ℝ => 1 - T j) ν := by
    intro j
    refine Integrable.of_bound (measurable_const.sub (measurable_pi_apply j)).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hT j).2)]
    linarith [(hT j).1]
  have hint_sum : Integrable (fun T : Fin m → ℝ => ∑ j : Fin m, (1 - T j)) ν :=
    integrable_sum' _ _ fun j _ => hint_coord j
  have hint_prod : Integrable (fun T : Fin m → ℝ => ∏ j : Fin m, T j) ν := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun j _ => measurable_pi_apply j).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with T hT
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ j : Fin m, |T j|
        ≤ ∏ _j : Fin m, (1 : ℝ) := by
          gcongr with j _
          rw [abs_of_nonneg (hT j).1]
          exact (hT j).2
      _ = 1 := by simp
  -- Product-measure Fubini for the interval integral term
  let lam : Measure ℝ := volume.restrict (Set.Ioc t1 1)
  have : IsFiniteMeasure lam := ⟨by
    simp only [lam, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let H : (Fin m → ℝ) × ℝ → ℝ := fun p => ∏ j : Fin m, max p.2 (p.1 j)
  have hH_meas : Measurable H :=
    Finset.measurable_prod _ fun j _ =>
      measurable_snd.max ((measurable_pi_apply j).comp measurable_fst)
  have hH_int : Integrable H (ν.prod lam) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 ?_
    have hae_lam : ∀ᵐ x ∂lam, x ∈ Set.Icc (0 : ℝ) 1 := by
      have hsub : Set.Ioc t1 1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
        ⟨le_trans ht1.1 hx.1.le, hx.2⟩
      exact ae_restrict_of_forall_mem measurableSet_Ioc hsub
    have hmeas_p : MeasurableSet {p : (Fin m → ℝ) × ℝ |
        (∀ j : Fin m, p.1 j ∈ Set.Icc (0 : ℝ) 1) ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} := by
      have heq_set : {p : (Fin m → ℝ) × ℝ |
          (∀ j : Fin m, p.1 j ∈ Set.Icc (0 : ℝ) 1) ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} =
          (Prod.fst ⁻¹' Set.univ.pi (fun (_ : Fin m) => Set.Icc (0 : ℝ) 1)) ∩
            (Prod.snd ⁻¹' Set.Icc (0 : ℝ) 1) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi]
      rw [heq_set]
      exact ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd)
    have hae_prod : ∀ᵐ p ∂(ν.prod lam), (∀ j : Fin m, p.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
        p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae hmeas_p).mpr (by
        filter_upwards [hae] with T hT
        filter_upwards [hae_lam] with x hx
        exact ⟨hT, hx⟩)
    filter_upwards [hae_prod] with p ⟨hT, hx⟩
    dsimp only [H]
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ j : Fin m, |max p.2 (p.1 j)|
        ≤ ∏ _j : Fin m, (1 : ℝ) := by
          gcongr with j _
          rw [abs_of_nonneg (le_trans hx.1 (le_max_left _ _))]
          exact max_le hx.2 (hT j).2
      _ = 1 := by simp
  have hint_int : Integrable (fun T : Fin m → ℝ => ∫ x in t1..1, ∏ j : Fin m, max x (T j)) ν := by
    have heq : (fun T : Fin m → ℝ => ∫ x in t1..1, ∏ j : Fin m, max x (T j)) =
        fun T => ∫ x, H (T, x) ∂lam := by
      ext T
      rw [intervalIntegral.integral_of_le ht1.2]
    rw [heq]
    exact hH_int.integral_prod_left
  -- Linearly split the ν-integral
  have h1 : Integrable (fun T : Fin m → ℝ => (∑ j : Fin m, (1 - T j)) - 2) ν :=
    hint_sum.sub (integrable_const 2)
  have h2 : Integrable (fun T : Fin m → ℝ => (∑ j : Fin m, (1 - T j)) - 2 - (m : ℝ) * (1 - t1)) ν :=
    h1.sub (integrable_const _)
  have h3 : Integrable (fun T : Fin m → ℝ =>
      (∑ j : Fin m, (1 - T j)) - 2 - (m : ℝ) * (1 - t1) + 2 * t1 * (∏ j : Fin m, T j)) ν :=
    h2.add (hint_prod.const_mul _)
  rw [integral_add h3 (hint_int.const_mul _),
      integral_add h2 (hint_prod.const_mul _),
      integral_sub h1 (integrable_const _),
      integral_sub hint_sum (integrable_const 2),
      integral_sum' _ _ (fun j _ => hint_coord j),
      integral_const, integral_const, integral_const_mul, integral_const_mul]
  -- Evaluate each term
  have hI_coord : ∀ j : Fin m, ∫ T, (1 - T j) ∂ν = 1 - ∫ t, t ∂(μ j) := by
    intro j
    rw [integral_pi_eval μ j (fun t => 1 - t) ((integrable_const 1).sub (integrable_id_of_supp (hsupp j))),
        integral_sub (integrable_const 1) (integrable_id_of_supp (hsupp j)),
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hI_prod : ∫ T, (∏ j : Fin m, T j) ∂ν = ∏ j : Fin m, ∫ t, t ∂(μ j) :=
    integral_pi_prod μ (fun _ t => t) (fun j => integrable_id_of_supp (hsupp j))
  have hI_fubini : ∫ T, (∫ x in t1..1, ∏ j : Fin m, max x (T j)) ∂ν =
      ∫ x in t1..1, ∏ j : Fin m, ∫ t, max x t ∂(μ j) := by
    have hstep1 : ∫ T, (∫ x in t1..1, ∏ j : Fin m, max x (T j)) ∂ν =
        ∫ T, (∫ x, H (T, x) ∂lam) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le ht1.2]
    rw [hstep1, MeasureTheory.integral_integral_swap hH_int, intervalIntegral.integral_of_le ht1.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht1.1 hx.1.le, hx.2⟩
    exact integral_pi_prod μ (fun _ t => max x t)
      (fun j => integrable_max_of_supp (hsupp j) hx_mem)
  simp_rw [hI_coord]
  rw [hI_prod, hI_fubini, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul]

/-- Jensen reduction: replacing independent opponent measures `μ j` by their means `p j`
can only decrease player 0's expected payoff. -/
theorem expectedAlpha_ge_pure_mean {m : ℕ} {t1 : ℝ} (ht1 : t1 ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    alphaPure (m + 1) (Fin.cons t1 (fun j => ∫ t, t ∂(μ j))) ≤
      expectedAlpha (m + 1) t1 μ := by
  let p : Fin m → ℝ := fun j => ∫ t, t ∂(μ j)
  have hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j => mean_mem_Icc (hsupp j)
  have ht : ∀ i : Fin (m + 1), (Fin.cons t1 p : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; refine Fin.cases ht1 (fun j => hp j) i
  rw [alphaPure_eq_closed m (Fin.cons t1 p) ht, expectedAlpha_eq_closed ht1 μ hsupp]
  simp only [Fin.cons_zero, Fin.cons_succ]
  -- It suffices to compare the two interval integrals
  have hint_le : ∫ x in t1..1, ∏ j : Fin m, max x (p j) ≤
      ∫ x in t1..1, ∏ j : Fin m, ∫ t, max x t ∂(μ j) := by
    rw [intervalIntegral.integral_of_le ht1.2, intervalIntegral.integral_of_le ht1.2]
    have hcont_l : Continuous (fun x : ℝ => ∏ j : Fin m, max x (p j)) := by fun_prop
    have hint_l : IntegrableOn (fun x : ℝ => ∏ j : Fin m, max x (p j)) (Set.Ioc t1 1) volume :=
      hcont_l.integrableOn_Ioc
    -- Integrability of the RHS via boundedness & continuity (each G j is 1-Lipschitz hence continuous)
    have hG_cont : ∀ j : Fin m, Continuous (fun x : ℝ => ∫ t, max x t ∂(μ j)) := by
      intro j
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε, hε, fun y hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      have hint_x : Integrable (fun t => max x t) (μ j) := by
        refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable
          (max |x| 1) ?_
        filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t ht
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le x, le_max_left x t, le_max_left |x| (1 : ℝ)],
          max_le (le_trans (le_abs_self x) (le_max_left |x| 1)) (le_trans ht.2 (le_max_right |x| 1))⟩
      have hint_y : Integrable (fun t => max y t) (μ j) := by
        refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable
          (max |y| 1) ?_
        filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t ht
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le y, le_max_left y t, le_max_left |y| (1 : ℝ)],
          max_le (le_trans (le_abs_self y) (le_max_left |y| 1)) (le_trans ht.2 (le_max_right |y| 1))⟩
      rw [← integral_sub hint_y hint_x]
      calc |∫ t, (max y t - max x t) ∂(μ j)|
          ≤ ∫ t, |max y t - max x t| ∂(μ j) := abs_integral_le_integral_abs
        _ ≤ ∫ _t, |y - x| ∂(μ j) := by
            refine integral_mono (hint_y.sub hint_x).abs (integrable_const _) fun t => ?_
            exact abs_max_sub_max_le_abs y x t
        _ = |y - x| := by simp
        _ < ε := hxy
    have hcont_r : Continuous (fun x : ℝ => ∏ j : Fin m, ∫ t, max x t ∂(μ j)) := by
      fun_prop
    have hint_r : IntegrableOn (fun x : ℝ => ∏ j : Fin m, ∫ t, max x t ∂(μ j)) (Set.Ioc t1 1) volume :=
      hcont_r.integrableOn_Ioc
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun x hx => ?_
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht1.1 hx.1.le, hx.2⟩
    have hG_ge : ∀ j : Fin m, max x (p j) ≤ ∫ t, max x t ∂(μ j) := by
      intro j
      have hint_max := integrable_max_of_supp (hsupp j) hx_mem
      have h1 : x ≤ ∫ t, max x t ∂(μ j) := by
        calc x = ∫ _t, x ∂(μ j) := by simp
          _ ≤ ∫ t, max x t ∂(μ j) :=
              integral_mono (integrable_const x) hint_max fun t => le_max_left x t
      have h2 : p j ≤ ∫ t, max x t ∂(μ j) :=
        integral_mono (integrable_id_of_supp (hsupp j)) hint_max fun t => le_max_right x t
      exact max_le h1 h2
    exact prod_le_prod_nonneg Finset.univ _ _
      (fun j _ => le_trans hx_mem.1 (le_max_left x (p j)))
      (fun j _ => hG_ge j)
  have hcoeff : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Uniform upper bound on `expectedAlpha (m + 1) t1 μ` over `t1 ∈ [0, 1]`. -/
private lemma expectedAlpha_bddAbove {m : ℕ}
    (μ : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    BddAbove { expectedAlpha (m + 1) t1 μ | t1 ∈ Set.Icc (0 : ℝ) 1 } := by
  refine ⟨(m : ℝ) + 2 + 2 * ((m + 1 : ℕ) : ℝ), ?_⟩
  rintro _ ⟨t1, ht1, rfl⟩
  rw [expectedAlpha_eq_closed ht1 μ hsupp]
  have hp : ∀ j, (∫ t, t ∂(μ j)) ∈ Set.Icc (0 : ℝ) 1 := fun j => mean_mem_Icc (hsupp j)
  have hsum : ∑ j : Fin m, (1 - ∫ t, t ∂(μ j)) ≤ (m : ℝ) := by
    calc ∑ j : Fin m, (1 - ∫ t, t ∂(μ j)) ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by linarith [(hp j).1]
      _ = (m : ℝ) := by simp
  have hprod : ∏ j : Fin m, ∫ t, t ∂(μ j) ≤ 1 := by
    calc ∏ j : Fin m, ∫ t, t ∂(μ j) ≤ ∏ _j : Fin m, (1 : ℝ) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun j _ => (hp j).1) (fun j _ => (hp j).2)
      _ = 1 := by simp
  have hint : ∫ x in t1..1, (∏ j : Fin m, ∫ t, max x t ∂(μ j)) ≤ 1 := by
    rw [intervalIntegral.integral_of_le ht1.2]
    have hle1 : ∀ x ∈ Set.Ioc t1 1, (∏ j : Fin m, ∫ t, max x t ∂(μ j)) ≤ 1 := by
      intro x hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht1.1 hx.1.le, hx.2⟩
      calc ∏ j : Fin m, ∫ t, max x t ∂(μ j) ≤ ∏ _j : Fin m, (1 : ℝ) :=
            prod_le_prod_nonneg Finset.univ _ _
              (fun j _ => integral_nonneg_of_ae (by
                filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t _
                exact le_trans hx_mem.1 (le_max_left x t)))
              (fun j _ => by
                calc ∫ t, max x t ∂(μ j) ≤ ∫ _t, (1 : ℝ) ∂(μ j) := by
                      refine integral_mono_ae (integrable_max_of_supp (hsupp j) hx_mem)
                        (integrable_const 1) ?_
                      filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t ht
                      exact max_le hx_mem.2 ht.2
                  _ = 1 := by simp)
        _ = 1 := by simp
    have hcont : Continuous (fun x : ℝ => ∏ j : Fin m, ∫ t, max x t ∂(μ j)) := by
      have hG_cont : ∀ j : Fin m, Continuous (fun x : ℝ => ∫ t, max x t ∂(μ j)) := by
        intro j
        rw [Metric.continuous_iff]
        intro x ε hε
        refine ⟨ε, hε, fun y hxy => ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        have hint_x : Integrable (fun t => max x t) (μ j) := by
          refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable
            (max |x| 1) ?_
          filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t ht
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [neg_abs_le x, le_max_left x t, le_max_left |x| (1 : ℝ)],
            max_le (le_trans (le_abs_self x) (le_max_left |x| 1)) (le_trans ht.2 (le_max_right |x| 1))⟩
        have hint_y : Integrable (fun t => max y t) (μ j) := by
          refine Integrable.of_bound (measurable_const.max measurable_id).aestronglyMeasurable
            (max |y| 1) ?_
          filter_upwards [ae_mem_Icc_of_compl_zero (hsupp j)] with t ht
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [neg_abs_le y, le_max_left y t, le_max_left |y| (1 : ℝ)],
            max_le (le_trans (le_abs_self y) (le_max_left |y| 1)) (le_trans ht.2 (le_max_right |y| 1))⟩
        rw [← integral_sub hint_y hint_x]
        calc |∫ t, (max y t - max x t) ∂(μ j)|
            ≤ ∫ t, |max y t - max x t| ∂(μ j) := abs_integral_le_integral_abs
          _ ≤ ∫ _t, |y - x| ∂(μ j) :=
              integral_mono (hint_y.sub hint_x).abs (integrable_const _)
                (fun t => abs_max_sub_max_le_abs y x t)
          _ = |y - x| := by simp
          _ < ε := hxy
      fun_prop
    calc ∫ x in Set.Ioc t1 1, (∏ j : Fin m, ∫ t, max x t ∂(μ j))
        ≤ ∫ _x in Set.Ioc t1 1, (1 : ℝ) :=
          setIntegral_mono_on hcont.integrableOn_Ioc integrableOn_const measurableSet_Ioc hle1
      _ = 1 - t1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.2)]
      _ ≤ 1 := by linarith [ht1.1]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
  have ht1_prod : 2 * t1 * (∏ j : Fin m, ∫ t, t ∂(μ j)) ≤ 2 := by nlinarith [ht1.1, ht1.2]
  nlinarith [ht1.1, ht1.2]

/-! ### Main theorems: `VA n = 0` for every `n ≥ 2` (and in particular `n ≥ 4`) -/

/-- For every `m ≥ 1`, the asynchronous coalition value of `(m + 1)`-player Guts is `0`. -/
theorem VA_succ_eq_zero {m : ℕ} (hm : 1 ≤ m) : VA (m + 1) = 0 := by
  unfold VA
  set S : Set ℝ := { v : ℝ | ∃ μ : Fin m → Measure ℝ,
    (∀ j, IsProbabilityMeasure (μ j)) ∧
    (∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
    v = sSup { expectedAlpha (m + 1) t1 μ | t1 ∈ Set.Icc (0 : ℝ) 1 } }
  -- Step 1: 0 ∈ S via the symmetric Nash point-mass strategy μ_j = δ_{2^(-1/m)}
  have hzero_mem : (0 : ℝ) ∈ S := by
    let a : ℝ := symNashThreshold m
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := symNashThreshold_mem_Icc hm
    let μ_sym : Fin m → Measure ℝ := fun _ => Measure.dirac a
    have hprob : ∀ j, IsProbabilityMeasure (μ_sym j) := fun _ => inferInstance
    have hsupp : ∀ j, μ_sym j (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun _ => by
      simp [μ_sym, Measure.dirac_apply' _ measurableSet_Icc.compl, ha_mem]
    refine ⟨μ_sym, hprob, hsupp, ?_⟩
    have hexp_eq : ∀ t1 ∈ Set.Icc (0 : ℝ) 1,
        expectedAlpha (m + 1) t1 μ_sym = alphaPure (m + 1) (Fin.cons t1 (fun _ => a)) := by
      intro t1 ht1
      have ht : ∀ i : Fin (m + 1), (Fin.cons t1 (fun _ => a) : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i; refine Fin.cases ht1 (fun _ => ha_mem) i
      rw [expectedAlpha_eq_closed ht1 μ_sym hsupp, alphaPure_eq_closed m (Fin.cons t1 (fun _ => a)) ht]
      simp only [μ_sym, Fin.cons_zero, Fin.cons_succ, integral_dirac]
    have hcal := calibration_prop33_sym_nash hm
    symm
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨expectedAlpha (m + 1) a μ_sym, ⟨a, ha_mem, rfl⟩⟩ ?_
      rintro _ ⟨t1, ht1, rfl⟩
      rw [hexp_eq t1 ht1]
      exact hcal.1 t1 ht1
    · have h0 : expectedAlpha (m + 1) a μ_sym = 0 := by
        rw [hexp_eq a ha_mem]
        have hcons : (Fin.cons a (fun _ : Fin m => a) : Fin (m + 1) → ℝ) = fun _ => a := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons]
        exact hcal.2
      calc (0 : ℝ) = expectedAlpha (m + 1) a μ_sym := h0.symm
        _ ≤ sSup { expectedAlpha (m + 1) t1 μ_sym | t1 ∈ Set.Icc (0 : ℝ) 1 } :=
            le_csSup (expectedAlpha_bddAbove μ_sym hsupp) ⟨a, ha_mem, rfl⟩
  -- Step 2: Every v ∈ S satisfies 0 ≤ v (Jensen reduction + pure_mean_bound)
  have hlower : ∀ v ∈ S, (0 : ℝ) ≤ v := by
    rintro v ⟨μ, hprob, hsupp, rfl⟩
    let : ∀ j, IsProbabilityMeasure (μ j) := hprob
    let p : Fin m → ℝ := fun j => ∫ t, t ∂(μ j)
    have hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j => mean_mem_Icc (hsupp j)
    let pbar : ℝ := (∑ j : Fin m, p j) / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpbar_mem : pbar ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hp j).1) hm_pos.le, ?_⟩
      rw [div_le_one hm_pos]
      calc ∑ j : Fin m, p j ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hp j).2
        _ = (m : ℝ) := by simp
    have hpure : 0 ≤ alphaPure (m + 1) (Fin.cons pbar p) := by
      have ht : ∀ i : Fin (m + 1), (Fin.cons pbar p : Fin (m + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i; refine Fin.cases hpbar_mem (fun j => hp j) i
      rw [alphaPure_eq_closed m (Fin.cons pbar p) ht]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact pure_mean_bound hm p hp
    have hjensen : alphaPure (m + 1) (Fin.cons pbar p) ≤ expectedAlpha (m + 1) pbar μ :=
      expectedAlpha_ge_pure_mean hpbar_mem μ hsupp
    have hsup : expectedAlpha (m + 1) pbar μ ≤
        sSup { expectedAlpha (m + 1) t1 μ | t1 ∈ Set.Icc (0 : ℝ) 1 } :=
      le_csSup (expectedAlpha_bddAbove μ hsupp) ⟨pbar, hpbar_mem, rfl⟩
    linarith
  -- Conclude sInf S = 0
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, hlower⟩ hzero_mem
  · exact le_csInf ⟨0, hzero_mem⟩ hlower

/-- Main theorem (all `n ≥ 2`): the asynchronous coalition value of `n`-player Guts is `0`. -/
theorem VA_eq_zero {n : ℕ} (hn : 2 ≤ n) : VA n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact VA_succ_eq_zero (by omega)

/-- Target theorem (`guts-n-player-asynchronous-coalition`):
for every `n ≥ 4`, the asynchronous coalition value `V_A(n) = 0`. -/
theorem VA_eq_zero_ge_four {n : ℕ} (hn : 4 ≤ n) : VA n = 0 :=
  VA_eq_zero (by omega)

end GutsVa

#print axioms GutsVa.VA_eq_zero_ge_four
#print axioms GutsVa.VA_eq_zero
#print axioms GutsVa.calibration_n3_case1
#print axioms GutsVa.calibration_prop33_sym_nash
