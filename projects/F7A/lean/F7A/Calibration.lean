import F7A.PointwiseSupport
import F7A.ReferencePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polar Angle Lift, Calibration Field, Lemma 2, and Extra-Winding Lower Bound

Formalizes Section 2 of F7A:
1. Polar angle lift `polarAngle` along any `AdmissibleMotion`, polar representation
   `μ.r t = ‖μ.r t‖ • frameN r₀ η (polarAngle μ η t)`, winding classes `InWindingClass`,
   and existence of a reference path class for obstructed endpoints.
2. Calibration field `(calibQ, calibC)`, exact reference integral formula,
   Lemma 2 (`calibration_lower_bound`) for all `‖p‖ ≤ 1`, and equality rigidity
   (`calibration_eq_rigidity`) for `‖p‖ < 1`.
3. Extra-winding lower bound (`extra_winding_period_ge_four`, `refPath_extra_winding_ge`).
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## 1. Polar Angle Lift & Winding Classes -/

/-- Polar angle lift `θ(t) = ∫₀ᵗ η * det2(r(u), v_r(u)) / ‖r(u)‖² du`. -/
noncomputable def polarAngle {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2

lemma polarAngle_integrable {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) :
    IntervalIntegrable (fun u => η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) volume 0 T := by
  constructor
  · have hsub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
    have hr_meas : AEStronglyMeasurable μ.r (volume.restrict (Ioc 0 T)) :=
      (μ.r_continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hvr_meas : AEStronglyMeasurable μ.vr (volume.restrict (Ioc 0 T)) :=
      μ.int_vr.1.aestronglyMeasurable
    have hJ_meas : AEStronglyMeasurable (fun u => J (μ.r u)) (volume.restrict (Ioc 0 T)) :=
      JCLM.continuous.comp_aestronglyMeasurable hr_meas
    have hdet_meas : AEStronglyMeasurable (fun u => det2 (μ.r u) (μ.vr u))
        (volume.restrict (Ioc 0 T)) := by
      have heq : (fun u => det2 (μ.r u) (μ.vr u)) =
          fun u => @inner ℝ Vec2 _ (J (μ.r u)) (μ.vr u) :=
        funext fun u => det2_eq_inner_J _ _
      rw [heq]
      exact continuous_inner.comp_aestronglyMeasurable (hJ_meas.prodMk hvr_meas)
    have hinv_cont : ContinuousOn (fun u => (‖μ.r u‖ ^ 2)⁻¹) (Icc 0 T) := by
      apply ContinuousOn.inv₀ (μ.r_continuousOn.norm.pow 2)
      intro u hu
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le one_pos (μ.r_sep hu)))
    have hinv_meas : AEStronglyMeasurable (fun u => (‖μ.r u‖ ^ 2)⁻¹)
        (volume.restrict (Ioc 0 T)) :=
      (hinv_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hm : AEStronglyMeasurable (fun u => η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2)
        (volume.restrict (Ioc 0 T)) := by
      have heq : (fun u => η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) =
          fun u => (η * det2 (μ.r u) (μ.vr u)) * (‖μ.r u‖ ^ 2)⁻¹ :=
        funext fun u => div_eq_mul_inv _ _
      rw [heq]
      exact (hdet_meas.const_mul η).mul hinv_meas
    have hbound_int : IntegrableOn (fun u => |η| * ‖μ.vr u‖) (Ioc 0 T) volume :=
      μ.int_vr.1.norm.const_mul |η|
    refine Integrable.mono' hbound_int hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hr1 : 1 ≤ ‖μ.r u‖ := μ.r_sep (hsub hu)
    have hr_pos : 0 < ‖μ.r u‖ := lt_of_lt_of_le one_pos hr1
    have hdet_le : |det2 (μ.r u) (μ.vr u)| ≤ ‖μ.r u‖ * ‖μ.vr u‖ := by
      rw [det2_eq_inner_J]
      calc |@inner ℝ Vec2 _ (J (μ.r u)) (μ.vr u)|
          ≤ ‖J (μ.r u)‖ * ‖μ.vr u‖ := abs_real_inner_le_norm _ _
        _ = ‖μ.r u‖ * ‖μ.vr u‖ := by rw [norm_J]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
    have hnum : |η| * |det2 (μ.r u) (μ.vr u)| ≤ |η| * (‖μ.r u‖ * ‖μ.vr u‖) :=
      mul_le_mul_of_nonneg_left hdet_le (abs_nonneg η)
    have h1 : |η| * |det2 (μ.r u) (μ.vr u)| / ‖μ.r u‖ ^ 2 ≤
        |η| * (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have h2 : |η| * (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 = |η| * ‖μ.vr u‖ / ‖μ.r u‖ := by
      field_simp [ne_of_gt hr_pos]
    have h3 : |η| * ‖μ.vr u‖ / ‖μ.r u‖ ≤ |η| * ‖μ.vr u‖ :=
      div_le_self (mul_nonneg (abs_nonneg η) (norm_nonneg _)) hr1
    linarith
  · have hemp : Ioc T 0 = ∅ := Ioc_eq_empty (not_lt.mpr μ.hT)
    rw [IntegrableOn, hemp, Measure.restrict_empty]
    exact integrable_zero_measure

lemma polarAngle_zero {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) :
    polarAngle μ η 0 = 0 := by
  simp [polarAngle]

lemma polarAngle_neg {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η t : ℝ) :
    polarAngle μ (-η) t = -polarAngle μ η t := by
  unfold polarAngle
  have h : (fun u => -η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) =
      fun u => -(η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) := by
    ext u; ring
  rw [h, intervalIntegral.integral_neg]

lemma polarAngle_deriv_norm_le {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      ‖η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2‖ ≤ |η| := by
  filter_upwards [μ.norm_vr_le_one, ae_restrict_mem measurableSet_Icc] with u hvr hu
  have hr1 : 1 ≤ ‖μ.r u‖ := μ.r_sep hu
  have hr_pos : 0 < ‖μ.r u‖ := lt_of_lt_of_le one_pos hr1
  have hdet_le : |det2 (μ.r u) (μ.vr u)| ≤ ‖μ.r u‖ * ‖μ.vr u‖ := by
    rw [det2_eq_inner_J]
    calc |@inner ℝ Vec2 _ (J (μ.r u)) (μ.vr u)|
        ≤ ‖J (μ.r u)‖ * ‖μ.vr u‖ := abs_real_inner_le_norm _ _
      _ = ‖μ.r u‖ * ‖μ.vr u‖ := by rw [norm_J]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
  have h1 : |η| * |det2 (μ.r u) (μ.vr u)| / ‖μ.r u‖ ^ 2 ≤
      |η| * (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdet_le (abs_nonneg η)) (sq_nonneg _)
  have h2 : |η| * (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 = |η| * ‖μ.vr u‖ / ‖μ.r u‖ := by
    field_simp [ne_of_gt hr_pos]
  have h3 : |η| * ‖μ.vr u‖ / ‖μ.r u‖ ≤ |η| * ‖μ.vr u‖ :=
    div_le_self (mul_nonneg (abs_nonneg η) (norm_nonneg _)) hr1
  have h4 : |η| * ‖μ.vr u‖ ≤ |η| := by
    calc |η| * ‖μ.vr u‖ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hvr (abs_nonneg η)
      _ = |η| := mul_one _
  linarith

lemma polarAngle_lipschitz {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |polarAngle μ η t₂ - polarAngle μ η t₁| ≤ |η| * |t₂ - t₁| := by
  set g : ℝ → ℝ := fun u => η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2
  have hint := polarAngle_integrable μ η
  have hsub : polarAngle μ η t₂ - polarAngle μ η t₁ = ∫ u in t₁..t₂, g u := by
    unfold polarAngle
    have h1 : IntervalIntegrable g volume 0 t₁ :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁))
    have h2 : IntervalIntegrable g volume t₁ t₂ :=
      hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁)
        (by rw [uIcc_of_le μ.hT]; exact ht₂))
    exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
  rw [hsub]
  have hsub_icc : uIoc t₁ t₂ ⊆ Icc 0 T := by
    intro u hu
    rcases le_total t₁ t₂ with hle | hle
    · rw [uIoc_of_le hle] at hu
      exact ⟨le_trans ht₁.1 (le_of_lt hu.1), le_trans hu.2 ht₂.2⟩
    · rw [uIoc_of_ge hle] at hu
      exact ⟨le_trans ht₂.1 (le_of_lt hu.1), le_trans hu.2 ht₁.2⟩
  have hae : ∀ᵐ u ∂volume, u ∈ uIoc t₁ t₂ → ‖g u‖ ≤ |η| := by
    have h' := (ae_restrict_iff' measurableSet_Icc).mp (polarAngle_deriv_norm_le μ η)
    filter_upwards [h'] with u hu hmem
    exact hu (hsub_icc hmem)
  rcases le_total t₁ t₂ with hle | hle
  · have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₁ t₂ → ‖g u‖ ≤ |η| := by
      filter_upwards [hae] with u hu hmem
      exact hu (by rw [uIoc_of_le hle]; exact hmem)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₂ t₁ → ‖g u‖ ≤ |η| := by
      filter_upwards [hae] with u hu hmem
      exact hu (by rw [uIoc_of_ge hle]; exact hmem)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hbound
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

lemma polarAngle_continuousOn {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) :
    ContinuousOn (polarAngle μ η) (Icc 0 T) := by
  let K : NNReal := ⟨|η|, abs_nonneg η⟩
  have hL : LipschitzOnWith K (polarAngle μ η) (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      change |polarAngle μ η t₁ - polarAngle μ η t₂| ≤ |η| * |t₁ - t₂|
      rw [abs_sub_comm t₁ t₂, abs_sub_comm]
      exact polarAngle_lipschitz μ η ht₁ ht₂)
  exact hL.continuousOn

/-! ### Helper: Chain Rule for `C¹` functions of Lipschitz integral curves -/

/-- If `x : ℝ → E` (with `ProperSpace E`) satisfies `x t = x 0 + ∫₀ᵗ v u du` with `‖v u‖ ≤ M`
a.e. on `[0, T]`, and `G : E → F` is `C¹` on `E`, then
`G (x t) - G (x 0) = ∫₀ᵗ DG (x u) (v u) du` for all `t ∈ [0, T]`. -/
private lemma integral_chain_rule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {x v : ℝ → E} (hint : IntervalIntegrable v volume 0 T)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ u in (0 : ℝ)..t, v u)
    (hv_le : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), ‖v u‖ ≤ M)
    {G : E → F} {DG : E → E →L[ℝ] F}
    (hG_deriv : ∀ y : E, HasFDerivAt G (DG y) y)
    (hDG_cont : Continuous DG)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (x t) - G (x 0) = ∫ u in (0 : ℝ)..t, DG (x u) (v u) := by
  have hx_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ‖x t₂ - x t₁‖ ≤ M * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hsub : x t₂ - x t₁ = ∫ u in t₁..t₂, v u := by
      rw [hx_eq t₂ ht₂, hx_eq t₁ ht₁, add_sub_add_left_eq_sub]
      have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht₁))
      have h2 := hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
        (by rw [uIcc_of_le hT]; exact ht₂))
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
    rw [hsub]
    have hsub_icc : uIoc t₁ t₂ ⊆ Icc 0 T := by
      intro u hu
      rcases le_total t₁ t₂ with hle | hle
      · rw [uIoc_of_le hle] at hu
        exact ⟨le_trans ht₁.1 (le_of_lt hu.1), le_trans hu.2 ht₂.2⟩
      · rw [uIoc_of_ge hle] at hu
        exact ⟨le_trans ht₂.1 (le_of_lt hu.1), le_trans hu.2 ht₁.2⟩
    have hae : ∀ᵐ u ∂volume, u ∈ uIoc t₁ t₂ → ‖v u‖ ≤ M := by
      have h' := (ae_restrict_iff' measurableSet_Icc).mp hv_le
      filter_upwards [h'] with u hu hmem
      exact hu (hsub_icc hmem)
    rcases le_total t₁ t₂ with hle | hle
    · have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₁ t₂ → ‖v u‖ ≤ M := by
        filter_upwards [hae] with u hu hmem
        exact hu (by rw [uIoc_of_le hle]; exact hmem)
      have hb := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hle)] at *
      linarith
    · rw [intervalIntegral.integral_symm, norm_neg]
      have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₂ t₁ → ‖v u‖ ≤ M := by
        filter_upwards [hae] with u hu hmem
        exact hu (by rw [uIoc_of_ge hle]; exact hmem)
      have hb := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul] at hb
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    let K : NNReal := ⟨M, hM⟩
    have hL : LipschitzOnWith K x (Icc 0 T) := by
      intro t₁ ht₁ t₂ ht₂
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by
        change ‖x t₁ - x t₂‖ ≤ M * |t₁ - t₂|
        rw [norm_sub_rev, abs_sub_comm]
        exact hx_lip t₁ ht₁ t₂ ht₂)
    exact hL.continuousOn
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hcomp_cont : ContinuousOn (fun u => DG (x u)) (Icc 0 t) :=
    hDG_cont.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht.2))
  have hDG_bdd : ∃ C ≥ 0, ∀ u ∈ Icc 0 t, ‖DG (x u)‖ ≤ C := by
    have hcp : IsCompact ((fun u => ‖DG (x u)‖) '' Icc 0 t) :=
      isCompact_Icc.image_of_continuousOn hcomp_cont.norm
    obtain ⟨B, hB⟩ := hcp.isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right _ _, fun u hu => ?_⟩
    have hmem := hB ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
    exact le_trans hmem (le_max_left _ _)
  rcases hDG_bdd with ⟨C, _, hC_le⟩
  have hint_t : IntervalIntegrable v volume 0 t :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht))
  have hint_DGv : IntervalIntegrable (fun u => DG (x u) (v u)) volume 0 t := by
    constructor
    · have hDG_m : AEStronglyMeasurable (fun u => DG (x u)) (volume.restrict (Ioc 0 t)) :=
        (hcomp_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hv_m : AEStronglyMeasurable v (volume.restrict (Ioc 0 t)) :=
        hint_t.1.aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun u => DG (x u) (v u)) (volume.restrict (Ioc 0 t)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
          (hDG_m.prodMk hv_m)
      refine Integrable.mono' (hint_t.1.norm.const_mul C) hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (hC_le u (Ioc_subset_Icc_self hu)) (norm_nonneg _))
    · have hemp : Ioc t 0 = ∅ := Ioc_eq_empty (not_lt.mpr (le_of_lt ht_pos))
      rw [IntegrableOn, hemp, Measure.restrict_empty]
      exact integrable_zero_measure
  suffices hzero : ‖G (x t) - G (x 0) - ∫ u in (0 : ℝ)..t, DG (x u) (v u)‖ = 0 from
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  by_cases hM0 : M = 0
  · subst hM0
    have hconst : ∀ u ∈ Icc 0 t, x u = x 0 := by
      intro u hu
      have := hx_lip 0 ⟨le_refl 0, hT⟩ u ⟨hu.1, le_trans hu.2 ht.2⟩
      simp at this
      exact sub_eq_zero.mp this
    have hv0 : ∀ᵐ u ∂volume, u ∈ Ioc 0 t → v u = 0 := by
      have h' := (ae_restrict_iff' measurableSet_Icc).mp hv_le
      filter_upwards [h'] with u hu hmem
      have hnorm := hu ⟨le_of_lt hmem.1, le_trans hmem.2 ht.2⟩
      exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    have hint0 : ∫ u in (0 : ℝ)..t, DG (x u) (v u) = 0 := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht_pos)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mpr hv0] with u hu
      simp [hu]
    rw [hconst t ⟨le_of_lt ht_pos, le_refl t⟩, sub_self, hint0, sub_zero, norm_zero]
    exact le_of_lt hε
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  set ε' := ε / (2 * M * t) with hε'_def
  have hε'_pos : 0 < ε' := by positivity
  set R := ‖x 0‖ + M * t + 1
  have hx_ball : ∀ u ∈ Icc 0 t, x u ∈ Metric.closedBall (0 : E) R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hx_lip 0 ⟨le_refl 0, hT⟩ u ⟨hu.1, le_trans hu.2 ht.2⟩
    rw [sub_zero, abs_of_nonneg hu.1] at h1
    calc ‖x u‖ = ‖(x u - x 0) + x 0‖ := by congr 1; abel
      _ ≤ ‖x u - x 0‖ + ‖x 0‖ := norm_add_le _ _
      _ ≤ M * u + ‖x 0‖ := by linarith
      _ ≤ M * t + ‖x 0‖ := by nlinarith [hu.2]
      _ ≤ R := by linarith
  have hunif : UniformContinuousOn DG (Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hDG_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε' hε'_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (M * t / δ)
  have hn_pos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hstep_lt : M * (t / n) < δ := by
    have h1 : M * t / δ < n := hn
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [← mul_div_assoc, div_lt_iff₀ hn_pos]
    linarith
  set pt : ℕ → ℝ := fun i => (i : ℝ) * (t / n)
  have hpt_mem : ∀ i ≤ n, pt i ∈ Icc 0 t := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    have hi' : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
    calc (i : ℝ) * (t / n) ≤ n * (t / n) := mul_le_mul_of_nonneg_right hi' (by positivity)
      _ = t := mul_div_cancel₀ t (ne_of_gt hn_pos)
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptn : pt n = t := by simp [pt, mul_div_cancel₀ t (ne_of_gt hn_pos)]
  have hsum_G : G (x t) - G (x 0) =
      ∑ i ∈ Finset.range n, (G (x (pt (i + 1))) - G (x (pt i))) := by
    rw [Finset.sum_range_sub (fun i => G (x (pt i))), hpt0, hptn]
  have hsum_int : ∫ u in (0 : ℝ)..t, DG (x u) (v u) =
      ∑ i ∈ Finset.range n, ∫ u in pt i..pt (i + 1), DG (x u) (v u) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · rw [hpt0, hptn]
    · intro i hi
      exact hint_DGv.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (le_of_lt ht_pos)]; exact hpt_mem i (le_of_lt hi))
        (by rw [uIcc_of_le (le_of_lt ht_pos)]; exact hpt_mem (i + 1) hi))
  rw [hsum_G, hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range n,
      ‖(G (x (pt (i + 1))) - G (x (pt i))) - ∫ u in pt i..pt (i + 1), DG (x u) (v u)‖ ≤
        2 * ε' * M * (t / n) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hti := hpt_mem i (le_of_lt hi_lt)
    have hti1 := hpt_mem (i + 1) hi_lt
    have hti_T : pt i ∈ Icc 0 T := ⟨hti.1, le_trans hti.2 ht.2⟩
    have hti1_T : pt (i + 1) ∈ Icc 0 T := ⟨hti1.1, le_trans hti1.2 ht.2⟩
    have hle_pt : pt i ≤ pt (i + 1) := by
      dsimp [pt]
      have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hdiff_pt : pt (i + 1) - pt i = t / n := by
      dsimp [pt]; push_cast; ring
    set L := DG (x (pt i))
    set H : E → F := fun y => G y - L y
    have hseg_sub : segment ℝ (x (pt i)) (x (pt (i + 1))) ⊆ Metric.closedBall (0 : E) R :=
      (convex_closedBall (0 : E) R).segment_subset (hx_ball _ hti) (hx_ball _ hti1)
    have hH_bound : ∀ y ∈ segment ℝ (x (pt i)) (x (pt (i + 1))),
        HasFDerivWithinAt H (DG y - L) (segment ℝ (x (pt i)) (x (pt (i + 1)))) y ∧
        ‖DG y - L‖ ≤ ε' := by
      intro y hy
      refine ⟨((hG_deriv y).sub L.hasFDerivAt).hasFDerivWithinAt, ?_⟩
      have hdist : dist y (x (pt i)) < δ := by
        rw [dist_eq_norm]
        rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub_eq : a • x (pt i) + b • x (pt (i + 1)) - x (pt i) = b • (x (pt (i + 1)) - x (pt i)) := by
          have ha' : a = 1 - b := by linarith
          rw [ha']; module
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        have hb1 : b ≤ 1 := by linarith
        calc b * ‖x (pt (i + 1)) - x (pt i)‖
            ≤ 1 * ‖x (pt (i + 1)) - x (pt i)‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
          _ = ‖x (pt (i + 1)) - x (pt i)‖ := one_mul _
          _ ≤ M * |pt (i + 1) - pt i| := hx_lip _ hti_T _ hti1_T
          _ = M * (t / n) := by rw [hdiff_pt, abs_of_nonneg (by positivity)]
          _ < δ := hstep_lt
      exact le_of_lt (by simpa [dist_eq_norm] using hδ y (hseg_sub hy) (x (pt i)) (hx_ball _ hti) hdist)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := H) (f' := fun y => DG y - L) (s := segment ℝ (x (pt i)) (x (pt (i + 1))))
      (fun y hy => (hH_bound y hy).1) (fun y hy => (hH_bound y hy).2)
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hH_diff : H (x (pt (i + 1))) - H (x (pt i)) =
        (G (x (pt (i + 1))) - G (x (pt i))) - L (x (pt (i + 1)) - x (pt i)) := by
      simp only [H, map_sub]; abel
    rw [hH_diff] at hmvt
    have hpiece1 : ‖(G (x (pt (i + 1))) - G (x (pt i))) - L (x (pt (i + 1)) - x (pt i))‖ ≤
        ε' * M * (t / n) := by
      calc ‖(G (x (pt (i + 1))) - G (x (pt i))) - L (x (pt (i + 1)) - x (pt i))‖
          ≤ ε' * ‖x (pt (i + 1)) - x (pt i)‖ := hmvt
        _ ≤ ε' * (M * |pt (i + 1) - pt i|) := mul_le_mul_of_nonneg_left (hx_lip _ hti_T _ hti1_T) (le_of_lt hε'_pos)
        _ = ε' * M * (t / n) := by rw [hdiff_pt, abs_of_nonneg (by positivity)]; ring
    have hint_seg : IntervalIntegrable v volume (pt i) (pt (i + 1)) :=
      hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact hti_T)
        (by rw [uIcc_of_le hT]; exact hti1_T))
    have hx_diff : x (pt (i + 1)) - x (pt i) = ∫ u in pt i..pt (i + 1), v u := by
      rw [hx_eq _ hti1_T, hx_eq _ hti_T, add_sub_add_left_eq_sub]
      have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact hti_T))
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 hint_seg)).symm
    have hL_int : L (x (pt (i + 1)) - x (pt i)) = ∫ u in pt i..pt (i + 1), L (v u) := by
      rw [hx_diff, L.intervalIntegral_comp_comm hint_seg]
    have hint_Lv : IntervalIntegrable (fun u => L (v u)) volume (pt i) (pt (i + 1)) :=
      ⟨L.integrable_comp hint_seg.1, L.integrable_comp hint_seg.2⟩
    have hint_DGv_seg : IntervalIntegrable (fun u => DG (x u) (v u)) volume (pt i) (pt (i + 1)) :=
      hint_DGv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (le_of_lt ht_pos)]; exact hti)
        (by rw [uIcc_of_le (le_of_lt ht_pos)]; exact hti1))
    have hpiece2 : ‖L (x (pt (i + 1)) - x (pt i)) - ∫ u in pt i..pt (i + 1), DG (x u) (v u)‖ ≤
        ε' * M * (t / n) := by
      rw [hL_int, ← intervalIntegral.integral_sub hint_Lv hint_DGv_seg]
      have hae_sub : ∀ᵐ u ∂volume, u ∈ Ioc (pt i) (pt (i + 1)) →
          ‖L (v u) - DG (x u) (v u)‖ ≤ ε' * M := by
        have h' := (ae_restrict_iff' measurableSet_Icc).mp hv_le
        filter_upwards [h'] with u hu hmem
        have hu_t : u ∈ Icc 0 t := ⟨le_trans hti.1 (le_of_lt hmem.1), le_trans hmem.2 hti1.2⟩
        have hu_T : u ∈ Icc 0 T := ⟨hu_t.1, le_trans hu_t.2 ht.2⟩
        have hvu : ‖v u‖ ≤ M := hu hu_T
        have hDG_diff : ‖DG (x u) - L‖ ≤ ε' := by
          have hdist : dist (x u) (x (pt i)) < δ := by
            rw [dist_eq_norm]
            calc ‖x u - x (pt i)‖ ≤ M * |u - pt i| := hx_lip _ hti_T _ hu_T
              _ = M * (u - pt i) := by rw [abs_of_nonneg (by linarith [hmem.1])]
              _ ≤ M * (pt (i + 1) - pt i) := mul_le_mul_of_nonneg_left (by linarith [hmem.2]) hM
              _ = M * (t / n) := by rw [hdiff_pt]
              _ < δ := hstep_lt
          exact le_of_lt (by simpa [dist_eq_norm] using hδ (x u) (hx_ball u hu_t) (x (pt i)) (hx_ball _ hti) hdist)
        have heq_sub : L (v u) - DG (x u) (v u) = -(DG (x u) - L) (v u) := by simp
        rw [heq_sub, norm_neg]
        calc ‖(DG (x u) - L) (v u)‖ ≤ ‖DG (x u) - L‖ * ‖v u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε' * M := mul_le_mul hDG_diff hvu (norm_nonneg _) (le_of_lt hε'_pos)
      have hb := intervalIntegral.norm_integral_le_of_norm_le hle_pt hae_sub intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_pt] at hb
      linarith
    calc ‖(G (x (pt (i + 1))) - G (x (pt i))) - ∫ u in pt i..pt (i + 1), DG (x u) (v u)‖
        = ‖((G (x (pt (i + 1))) - G (x (pt i))) - L (x (pt (i + 1)) - x (pt i))) +
           (L (x (pt (i + 1)) - x (pt i)) - ∫ u in pt i..pt (i + 1), DG (x u) (v u))‖ := by
          congr 1; abel
      _ ≤ ‖(G (x (pt (i + 1))) - G (x (pt i))) - L (x (pt (i + 1)) - x (pt i))‖ +
          ‖L (x (pt (i + 1)) - x (pt i)) - ∫ u in pt i..pt (i + 1), DG (x u) (v u)‖ :=
          norm_add_le _ _
      _ ≤ ε' * M * (t / n) + ε' * M * (t / n) := add_le_add hpiece1 hpiece2
      _ = 2 * ε' * M * (t / n) := by ring
  calc ‖∑ i ∈ Finset.range n,
          ((G (x (pt (i + 1))) - G (x (pt i))) - ∫ u in pt i..pt (i + 1), DG (x u) (v u))‖
      ≤ ∑ i ∈ Finset.range n,
          ‖(G (x (pt (i + 1))) - G (x (pt i))) - ∫ u in pt i..pt (i + 1), DG (x u) (v u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, (2 * ε' * M * (t / n)) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (2 * ε' * M * (t / n)) := by simp
    _ = 2 * ε' * M * t := by field_simp [ne_of_gt hn_pos]
    _ = ε := by rw [hε'_def]; field_simp [ne_of_gt hM_pos, ne_of_gt ht_pos]

/-! ### Polar Representation Theorem -/

/-- Polar representation: `μ.r t = ‖μ.r t‖ • frameN (relVec A₀ B₀) η (polarAngle μ η t)`. -/
theorem rel_eq_norm_smul_frameN {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {η : ℝ} (hη : η = 1 ∨ η = -1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    μ.r t = ‖μ.r t‖ • frameN (relVec A₀ B₀) η (polarAngle μ η t) := by
  set θ := polarAngle μ η
  set θ' : ℝ → ℝ := fun u => η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2
  set ρ' : ℝ → ℝ := fun u => @inner ℝ Vec2 _ (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2
  have hρ'_int : IntervalIntegrable ρ' volume 0 T := by
    constructor
    · have hsub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
      have hr_m : AEStronglyMeasurable μ.r (volume.restrict (Ioc 0 T)) :=
        (μ.r_continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioc
      have hvr_m : AEStronglyMeasurable μ.vr (volume.restrict (Ioc 0 T)) :=
        μ.int_vr.1.aestronglyMeasurable
      have hinv_cont : ContinuousOn (fun u => (‖μ.r u‖ ^ 2)⁻¹) (Icc 0 T) := by
        apply ContinuousOn.inv₀ (μ.r_continuousOn.norm.pow 2)
        intro u hu
        exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le one_pos (μ.r_sep hu)))
      have hinv_m : AEStronglyMeasurable (fun u => (‖μ.r u‖ ^ 2)⁻¹) (volume.restrict (Ioc 0 T)) :=
        (hinv_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc
      have hm : AEStronglyMeasurable ρ' (volume.restrict (Ioc 0 T)) := by
        have heq : ρ' = fun u => @inner ℝ Vec2 _ (μ.r u) (μ.vr u) * (‖μ.r u‖ ^ 2)⁻¹ :=
          funext fun u => div_eq_mul_inv _ _
        rw [heq]
        exact (continuous_inner.comp_aestronglyMeasurable (hr_m.prodMk hvr_m)).mul hinv_m
      refine Integrable.mono' μ.int_vr.1.norm hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hr1 : 1 ≤ ‖μ.r u‖ := μ.r_sep (hsub hu)
      have hr_pos : 0 < ‖μ.r u‖ := lt_of_lt_of_le one_pos hr1
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr_pos]
      calc |@inner ℝ Vec2 _ (μ.r u) (μ.vr u)| / ‖μ.r u‖ ^ 2
          ≤ (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
        _ = ‖μ.vr u‖ / ‖μ.r u‖ := by field_simp [ne_of_gt hr_pos]
        _ ≤ ‖μ.vr u‖ := div_le_self (norm_nonneg _) hr1
    · have hemp : Ioc T 0 = ∅ := Ioc_eq_empty (not_lt.mpr μ.hT)
      rw [IntegrableOn, hemp, Measure.restrict_empty]
      exact integrable_zero_measure
  have hρ'_le : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), ‖ρ' u‖ ≤ 1 := by
    filter_upwards [μ.norm_vr_le_one, ae_restrict_mem measurableSet_Icc] with u hvr hu
    have hr1 : 1 ≤ ‖μ.r u‖ := μ.r_sep hu
    have hr_pos : 0 < ‖μ.r u‖ := lt_of_lt_of_le one_pos hr1
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr_pos]
    calc |@inner ℝ Vec2 _ (μ.r u) (μ.vr u)| / ‖μ.r u‖ ^ 2
        ≤ (‖μ.r u‖ * ‖μ.vr u‖) / ‖μ.r u‖ ^ 2 :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = ‖μ.vr u‖ / ‖μ.r u‖ := by field_simp [ne_of_gt hr_pos]
      _ ≤ ‖μ.vr u‖ := div_le_self (norm_nonneg _) hr1
      _ ≤ 1 := hvr
  set ρ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, ρ' u
  set x : ℝ → Vec2 × ℝ × ℝ := fun u => (μ.r u, θ u, ρ u)
  set v : ℝ → Vec2 × ℝ × ℝ := fun u => (μ.vr u, θ' u, ρ' u)
  have hθ'_int : IntervalIntegrable θ' volume 0 T := polarAngle_integrable μ η
  have hv_int : IntervalIntegrable v volume 0 T :=
    ⟨μ.int_vr.1.prodMk (hθ'_int.1.prodMk hρ'_int.1),
     μ.int_vr.2.prodMk (hθ'_int.2.prodMk hρ'_int.2)⟩
  have hx_eq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ u in (0 : ℝ)..s, v u := by
    intro s hs
    have hi_v : IntervalIntegrable v volume 0 s :=
      hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact hs))
    have hfst := (ContinuousLinearMap.fst ℝ Vec2 (ℝ × ℝ)).intervalIntegral_comp_comm hi_v
    have hsnd := (ContinuousLinearMap.snd ℝ Vec2 (ℝ × ℝ)).intervalIntegral_comp_comm hi_v
    have hθ_int_s : IntervalIntegrable (fun u => (v u).2) volume 0 s :=
      ⟨(ContinuousLinearMap.snd ℝ Vec2 (ℝ × ℝ)).integrable_comp hi_v.1,
       (ContinuousLinearMap.snd ℝ Vec2 (ℝ × ℝ)).integrable_comp hi_v.2⟩
    have h21 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hθ_int_s
    have h22 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hθ_int_s
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hfst hsnd h21 h22
    apply Prod.ext
    · simp only [x, Prod.fst_add, μ.r_zero, μ.r_eq hs, ← hfst]; rfl
    · apply Prod.ext
      · simp only [x, Prod.snd_add, Prod.fst_add, θ, polarAngle_zero, zero_add, ← hsnd, ← h21]; rfl
      · simp only [x, Prod.snd_add, ρ, intervalIntegral.integral_same, zero_add, ← hsnd, ← h22]; rfl
  have hη_abs : |η| = 1 := by rcases hη with rfl | rfl <;> simp
  have hv_le : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), ‖v u‖ ≤ 1 := by
    filter_upwards [μ.norm_vr_le_one, polarAngle_deriv_norm_le μ η, hρ'_le] with u h1 h2 h3
    rw [hη_abs] at h2
    simp only [v, Prod.norm_def]
    exact max_le h1 (max_le h2 h3)
  set G : Vec2 × ℝ × ℝ → Vec2 := fun z => Real.exp (-z.2.2) • rot (-η * z.2.1) z.1
  set proj1 : (Vec2 × ℝ × ℝ) →L[ℝ] Vec2 := ContinuousLinearMap.fst ℝ Vec2 (ℝ × ℝ)
  set proj2 : (Vec2 × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Vec2 (ℝ × ℝ))
  set proj3 : (Vec2 × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Vec2 (ℝ × ℝ))
  set DG : Vec2 × ℝ × ℝ → (Vec2 × ℝ × ℝ) →L[ℝ] Vec2 := fun z =>
    let e := Real.exp (-z.2.2)
    let c := Real.cos (-η * z.2.1)
    let s := Real.sin (-η * z.2.1)
    let R := c • ContinuousLinearMap.id ℝ Vec2 + s • JCLM
    (e • R).comp proj1 +
    proj2.smulRight (e • ((-η) • J (R z.1))) +
    proj3.smulRight ((-e) • R z.1)
  have hG_deriv : ∀ z : Vec2 × ℝ × ℝ, HasFDerivAt G (DG z) z := by
    intro ⟨r, w, s⟩
    have hfst : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => z.1) proj1 (r, w, s) := hasFDerivAt_fst
    have hw : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => z.2.1) proj2 (r, w, s) :=
      hasFDerivAt_fst.comp (r, w, s) hasFDerivAt_snd
    have hs : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => z.2.2) proj3 (r, w, s) :=
      hasFDerivAt_snd.comp (r, w, s) hasFDerivAt_snd
    have hexp : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => Real.exp (-z.2.2))
        ((-Real.exp (-s)) • proj3) (r, w, s) := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      exact h1.comp_hasFDerivAt (r, w, s) hs
    have hcos : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => Real.cos (-η * z.2.1))
        ((η * Real.sin (-η * w)) • proj2) (r, w, s) := by
      have h1 : HasDerivAt (fun t : ℝ => Real.cos (-η * t)) (η * Real.sin (-η * w)) w := by
        have hlin : HasDerivAt (fun t : ℝ => -η * t) (-η) w := by
          simpa using (hasDerivAt_id w).const_mul (-η)
        have hc := (Real.hasDerivAt_cos (-η * w)).comp w hlin
        have hfun : (Real.cos ∘ fun t => -η * t) = fun t => Real.cos (-η * t) := rfl
        rw [hfun] at hc
        convert hc using 1; ring
      exact h1.comp_hasFDerivAt (r, w, s) hw
    have hsin : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => Real.sin (-η * z.2.1))
        ((-η * Real.cos (-η * w)) • proj2) (r, w, s) := by
      have h1 : HasDerivAt (fun t : ℝ => Real.sin (-η * t)) (-η * Real.cos (-η * w)) w := by
        have hlin : HasDerivAt (fun t : ℝ => -η * t) (-η) w := by
          simpa using (hasDerivAt_id w).const_mul (-η)
        have hs' := (Real.hasDerivAt_sin (-η * w)).comp w hlin
        have hfun : (Real.sin ∘ fun t => -η * t) = fun t => Real.sin (-η * t) := rfl
        rw [hfun] at hs'
        convert hs' using 1; ring
      exact h1.comp_hasFDerivAt (r, w, s) hw
    have hJr : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => J z.1) (JCLM.comp proj1) (r, w, s) :=
      JCLM.hasFDerivAt.comp (r, w, s) hfst
    have hrot : HasFDerivAt (fun z : Vec2 × ℝ × ℝ => rot (-η * z.2.1) z.1)
        ((Real.cos (-η * w) • proj1 + ((η * Real.sin (-η * w)) • proj2).smulRight r) +
         (Real.sin (-η * w) • (JCLM.comp proj1) +
          ((-η * Real.cos (-η * w)) • proj2).smulRight (J r))) (r, w, s) := by
      unfold rot
      exact (hcos.smul hfst).add (hsin.smul hJr)
    have hprod := hexp.smul hrot
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dr, dw, ds⟩
    apply vec2_ext <;>
      simp [DG, proj1, proj2, proj3, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        JCLM_apply, rot, J] <;> ring
  have hDG_cont : Continuous DG := by
    have h1 : Continuous (fun z : Vec2 × ℝ × ℝ => Real.exp (-z.2.2)) :=
      Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg
    have h2 : Continuous (fun z : Vec2 × ℝ × ℝ => Real.cos (-η * z.2.1)) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
    have h3 : Continuous (fun z : Vec2 × ℝ × ℝ => Real.sin (-η * z.2.1)) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
    have hR : Continuous (fun z : Vec2 × ℝ × ℝ =>
        Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
        Real.sin (-η * z.2.1) • JCLM) :=
      (h2.smul continuous_const).add (h3.smul continuous_const)
    have hRz : Continuous (fun z : Vec2 × ℝ × ℝ =>
        (Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
          Real.sin (-η * z.2.1) • JCLM) z.1) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Vec2) (F := Vec2)).continuous.comp
        (hR.prodMk continuous_fst)
    have hJRz : Continuous (fun z : Vec2 × ℝ × ℝ =>
        (-η) • J ((Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
          Real.sin (-η * z.2.1) • JCLM) z.1)) := by
      have hJ' : Continuous (fun z : Vec2 × ℝ × ℝ =>
          J ((Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
            Real.sin (-η * z.2.1) • JCLM) z.1)) :=
        JCLM.continuous.comp hRz
      exact (continuous_const (y := (-η : ℝ))).smul hJ'
    have ht1 : Continuous (fun z : Vec2 × ℝ × ℝ =>
        (Real.exp (-z.2.2) • (Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
          Real.sin (-η * z.2.1) • JCLM)).comp proj1) :=
      ((ContinuousLinearMap.compL ℝ (Vec2 × ℝ × ℝ) Vec2 Vec2).flip proj1).continuous.comp
        (h1.smul hR)
    have ht2 : Continuous (fun z : Vec2 × ℝ × ℝ =>
        proj2.smulRight (Real.exp (-z.2.2) • ((-η) • J ((Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
          Real.sin (-η * z.2.1) • JCLM) z.1)))) :=
      (ContinuousLinearMap.smulRightL ℝ (Vec2 × ℝ × ℝ) Vec2 proj2).continuous.comp
        (h1.smul hJRz)
    have ht3 : Continuous (fun z : Vec2 × ℝ × ℝ =>
        proj3.smulRight ((-Real.exp (-z.2.2)) • (Real.cos (-η * z.2.1) • ContinuousLinearMap.id ℝ Vec2 +
          Real.sin (-η * z.2.1) • JCLM) z.1)) :=
      (ContinuousLinearMap.smulRightL ℝ (Vec2 × ℝ × ℝ) Vec2 proj3).continuous.comp
        (h1.neg.smul hRz)
    exact (ht1.add ht2).add ht3
  have hchain := integral_chain_rule μ.hT zero_le_one hv_int hx_eq hv_le hG_deriv hDG_cont ht
  have hintegrand_zero : ∀ u ∈ Icc 0 t, DG (x u) (v u) = 0 := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
    have hr1 : 1 ≤ ‖μ.r u‖ := μ.r_sep huT
    have hr_ne : ‖μ.r u‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hr1)
    have hη_sq : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
    set e := (‖μ.r u‖)⁻¹ • μ.r u
    set n := (‖μ.r u‖)⁻¹ • J (μ.r u)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le one_pos hr1)),
        inv_mul_cancel₀ hr_ne]
    have hn : ‖n‖ = 1 := by
      rw [norm_smul, norm_J, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le one_pos hr1)),
        inv_mul_cancel₀ hr_ne]
    have horth : @inner ℝ Vec2 _ e n = 0 := by
      simp only [e, n, inner_smul_left, inner_smul_right, inner_self_J, mul_zero]
    have hdecomp := orthonormal_decomp he hn horth (μ.vr u)
    have hvr_eq : μ.vr u = ρ' u • μ.r u + (η * θ' u) • J (μ.r u) := by
      have h1 : @inner ℝ Vec2 _ (μ.vr u) e • e = ρ' u • μ.r u := by
        simp only [e, ρ', inner_smul_right, smul_smul, real_inner_comm (μ.vr u) (μ.r u)]
        congr 1; field_simp [hr_ne]
      have h2 : @inner ℝ Vec2 _ (μ.vr u) n • n = (η * θ' u) • J (μ.r u) := by
        have hdet : @inner ℝ Vec2 _ (μ.vr u) (J (μ.r u)) = det2 (μ.r u) (μ.vr u) := by
          rw [real_inner_comm, ← det2_eq_inner_J]
        simp only [n, θ', inner_smul_right, smul_smul, hdet]
        congr 1
        have : η * (η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) =
            (η * η) * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2 := by ring
        rw [this, hη_sq, one_mul]
        field_simp [hr_ne]
      rw [← h1, ← h2]
      exact hdecomp
    simp only [DG, proj1, proj2, proj3, x, v, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply, JCLM_apply]
    have hlin : Real.exp (-ρ u) • (Real.cos (-η * θ u) • μ.vr u + Real.sin (-η * θ u) • J (μ.vr u)) +
        θ' u • (Real.exp (-ρ u) • ((-η) • J (Real.cos (-η * θ u) • μ.r u + Real.sin (-η * θ u) • J (μ.r u)))) +
        ρ' u • ((-Real.exp (-ρ u)) • (Real.cos (-η * θ u) • μ.r u + Real.sin (-η * θ u) • J (μ.r u))) =
        Real.exp (-ρ u) • rot (-η * θ u) (μ.vr u - ρ' u • μ.r u - (η * θ' u) • J (μ.r u)) := by
      apply vec2_ext <;> simp [rot, J] <;> ring
    rw [hlin, hvr_eq]
    have hzero_vec : ρ' u • μ.r u + (η * θ' u) • J (μ.r u) - ρ' u • μ.r u - (η * θ' u) • J (μ.r u) = 0 := by
      abel
    rw [hzero_vec, rot, smul_zero, J_zero, smul_zero, add_zero, smul_zero]
  have hint_zero : ∫ u in (0 : ℝ)..t, DG (x u) (v u) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hintegrand_zero u (Ioc_subset_Icc_self hu)
  rw [hint_zero] at hchain
  have hG_eq : G (x t) = G (x 0) := sub_eq_zero.mp hchain
  have hG0 : G (x 0) = relVec A₀ B₀ := by
    simp [G, x, θ, ρ, polarAngle_zero, μ.r_zero, rot_zero]
  rw [hG0] at hG_eq
  have hnorm_eq : Real.exp (-ρ t) * ‖μ.r t‖ = ‖relVec A₀ B₀‖ := by
    have h := congrArg norm hG_eq
    rw [norm_smul, norm_rot, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    exact h
  have hr0_pos : 0 < ‖relVec A₀ B₀‖ := by
    have := μ.r_sep ⟨le_refl 0, μ.hT⟩
    rw [μ.r_zero] at this
    exact lt_of_lt_of_le one_pos this
  have hrot_eq : Real.exp (-ρ t) • μ.r t = rot (η * θ t) (relVec A₀ B₀) := by
    have h := congrArg (rot (η * θ t)) hG_eq
    rw [rot_smul, ← rot_add] at h
    have harg : η * θ t + -η * θ t = 0 := by ring
    rw [harg, rot_zero] at h
    exact h
  have hexp_inv : (Real.exp (-ρ t))⁻¹ = ‖μ.r t‖ * (‖relVec A₀ B₀‖)⁻¹ := by
    have he_ne : Real.exp (-ρ t) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hr0_ne : ‖relVec A₀ B₀‖ ≠ 0 := ne_of_gt hr0_pos
    field_simp [he_ne, hr0_ne]
    linarith
  have hfinal : μ.r t = (Real.exp (-ρ t))⁻¹ • rot (η * θ t) (relVec A₀ B₀) := by
    rw [← hrot_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), one_smul]
  calc μ.r t = (Real.exp (-ρ t))⁻¹ • rot (η * θ t) (relVec A₀ B₀) := hfinal
    _ = ‖μ.r t‖ • ((‖relVec A₀ B₀‖)⁻¹ • rot (η * θ t) (relVec A₀ B₀)) := by
        rw [hexp_inv, mul_smul]
    _ = ‖μ.r t‖ • frameN (relVec A₀ B₀) η (θ t) := by
        rw [← rot_smul]; rfl

/-- Helper: if `Real.cos x = 1`, then `x = m * (2 * Real.pi)` for some `m : ℤ`. -/
private lemma cos_eq_one_exists_int {x : ℝ} (h : Real.cos x = 1) :
    ∃ m : ℤ, x = (m : ℝ) * (2 * Real.pi) := by
  set m : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hy_nonneg : 0 ≤ y := by
    have hm : (m : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi_pos).mp hm
    linarith
  have hy_lt : y < 2 * Real.pi := by
    have hm : x / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi_pos).mp hm
    linarith
  have hcos_y : Real.cos y = 1 := by
    have hrew : x = y + (m : ℝ) * (2 * Real.pi) := by ring
    rw [hrew, Real.cos_add_int_mul_two_pi] at h
    exact h
  have hy0 : y = 0 := by
    by_contra hy_ne
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne)
    rcases le_or_gt y Real.pi with hle | hgt
    · have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨hy_nonneg, hle⟩ hy_pos
      rw [Real.cos_zero, hcos_y] at hlt
      exact lt_irrefl 1 hlt
    · have hy'_pos : 0 < 2 * Real.pi - y := by linarith
      have hy'_le : 2 * Real.pi - y ≤ Real.pi := by linarith
      have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨le_of_lt hy'_pos, hy'_le⟩ hy'_pos
      rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_y] at hlt
      exact lt_irrefl 1 hlt
  exact ⟨m, by linarith⟩

/-- Winding class predicate: `μ` has endpoints matching `γ` and net polar turn `γ.D`. -/
def InWindingClass {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) : Prop :=
  γ.r₀ = relVec A₀ B₀ ∧ γ.r₁ = relVec A₁ B₁ ∧ polarAngle μ γ.η T = γ.D

/-- Every admissible motion between obstructed endpoints belongs to a `RefPath` class
with `D = Δ + 2πk` (`k : ℕ`, `Δ ∈ (0, 2π)`). -/
theorem exists_refPath_of_motion {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁)) :
    ∃ (γ : RefPath) (k : ℕ) (Δ : ℝ),
      Δ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      γ.D = Δ + 2 * Real.pi * (k : ℝ) ∧
      InWindingClass μ γ := by
  set r₀ := relVec A₀ B₀
  set r₁ := relVec A₁ B₁
  have h0 : 1 ≤ ‖r₀‖ := by simpa [r₀, μ.r_zero] using μ.r_sep ⟨le_refl 0, μ.hT⟩
  have h1 : 1 ≤ ‖r₁‖ := by simpa [r₁, μ.r_end] using μ.r_sep ⟨μ.hT, le_refl T⟩
  have hr₀_ne : r₀ ≠ 0 := ne_zero_of_one_le_norm h0
  have hr₁_ne : r₁ ≠ 0 := ne_zero_of_one_le_norm h1
  have hrep1 := rel_eq_norm_smul_frameN μ (Or.inl rfl) ⟨μ.hT, le_refl T⟩
  rw [μ.r_end] at hrep1
  have hframe1 : frameN r₀ 1 (polarAngle μ 1 T) = (‖r₁‖)⁻¹ • r₁ := by
    have hne : ‖r₁‖ ≠ 0 := norm_ne_zero_iff.mpr hr₁_ne
    calc frameN r₀ 1 (polarAngle μ 1 T)
        = (‖r₁‖)⁻¹ • (‖r₁‖ • frameN r₀ 1 (polarAngle μ 1 T)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (‖r₁‖)⁻¹ • r₁ := by rw [← hrep1]
  have hθ1_ne : polarAngle μ 1 T ≠ 0 := by
    intro h0'
    rw [h0', frameN_zero] at hframe1
    exact unit_ne_of_isObstructed h0 h1 hobs hframe1
  have hex_η : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ 0 < polarAngle μ η T := by
    rcases lt_or_gt_of_ne hθ1_ne with hlt | hgt
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [polarAngle_neg]; linarith
    · exact ⟨1, Or.inl rfl, hgt⟩
  rcases hex_η with ⟨η, hη, hD_pos⟩
  set D := polarAngle μ η T
  have hrep := rel_eq_norm_smul_frameN μ hη ⟨μ.hT, le_refl T⟩
  rw [μ.r_end] at hrep
  have hframeD : frameN r₀ η D = (‖r₁‖)⁻¹ • r₁ := by
    have hne : ‖r₁‖ ≠ 0 := norm_ne_zero_iff.mpr hr₁_ne
    calc frameN r₀ η D
        = (‖r₁‖)⁻¹ • (‖r₁‖ • frameN r₀ η D) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (‖r₁‖)⁻¹ • r₁ := by rw [← hrep]
  obtain ⟨Δ, hΔ_mem, hΔ_eq, hΔ_arc⟩ := exists_orientedTurn_obstructed h0 h1 hobs hη
  have hcos1 : Real.cos (D - Δ) = 1 := by
    rw [← inner_frameN_frameN hr₀_ne hη D Δ, hframeD, hΔ_eq, real_inner_self_eq_norm_sq]
    have hu1 : ‖(‖r₁‖)⁻¹ • r₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le one_pos h1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₁_ne)]
    rw [hu1]; norm_num
  obtain ⟨m, hm⟩ := cos_eq_one_exists_int hcos1
  have hm_nonneg : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hlt : (m : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
    linarith [hΔ_mem.2]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
  have hD_eq : D = Δ + 2 * Real.pi * (k : ℝ) := by
    have hm' : D - Δ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hm
    linarith
  have harc : alpha r₀ < D - alpha r₁ := by
    rw [hD_eq]
    exact (orientedTurn_add_winding hη hΔ_eq hΔ_arc k).2
  refine ⟨⟨r₀, r₁, η, D, hη, h0, h1, hframeD, harc⟩, k, Δ, hΔ_mem, hD_eq, rfl, rfl, rfl⟩

/-! ## 2. Calibration Field & Lemma 2 (`lem:calibration`) -/

/-- Symmetric positive-definite elliptic metric operator `C_p v = (1 - ‖p‖²) v + ⟪p, v⟫ p`. -/
noncomputable def C_op (p v : Vec2) : Vec2 :=
  (1 - ‖p‖ ^ 2) • v + (@inner ℝ Vec2 _ p v) • p

/-- Calibration vector field `q(w) = C_p(E(w)) / f_p(E(w))`. -/
noncomputable def calibQ (γ : RefPath) (p : Vec2) (w : ℝ) : Vec2 :=
  (fp p (frameE γ.r₀ γ.η w))⁻¹ • C_op p (frameE γ.r₀ γ.η w)

/-- Calibration curvature weight `c(w) = (1 - ‖p‖²) / f_p(E(w))³`. -/
noncomputable def calibC (γ : RefPath) (p : Vec2) (w : ℝ) : ℝ :=
  (1 - ‖p‖ ^ 2) / (fp p (frameE γ.r₀ γ.η w)) ^ 3

lemma inner_C_op (p u v : Vec2) :
    @inner ℝ Vec2 _ (C_op p u) v =
      (1 - ‖p‖ ^ 2) * @inner ℝ Vec2 _ u v + @inner ℝ Vec2 _ p u * @inner ℝ Vec2 _ p v := by
  unfold C_op
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]

lemma inner_C_op_comm (p u v : Vec2) :
    @inner ℝ Vec2 _ (C_op p u) v = @inner ℝ Vec2 _ (C_op p v) u := by
  rw [inner_C_op, inner_C_op, real_inner_comm u v]
  ring

lemma inner_C_op_self {p : Vec2} (hp : ‖p‖ ≤ 1) (v : Vec2) :
    @inner ℝ Vec2 _ (C_op p v) v = fp p v ^ 2 := by
  rw [inner_C_op, real_inner_self_eq_norm_sq, fp_sq hp]
  ring

lemma C_op_sub (p u v : Vec2) : C_op p (u - v) = C_op p u - C_op p v := by
  unfold C_op
  rw [inner_sub_right]
  module

lemma C_op_smul (p : Vec2) (c : ℝ) (v : Vec2) : C_op p (c • v) = c • C_op p v := by
  unfold C_op
  rw [inner_smul_right]
  module

lemma fp_frameE_pos (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) :
    0 < fp p (frameE γ.r₀ γ.η w) := by
  apply fp_pos_of_norm_lt_one hp
  intro h0
  have h1 := norm_frameE γ.r0_ne_zero γ.hη w
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma calibC_pos (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) :
    0 < calibC γ p w := by
  unfold calibC
  have h1 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h2 : 0 < fp p (frameE γ.r₀ γ.η w) ^ 3 := pow_pos (fp_frameE_pos γ hp w) 3
  exact div_pos h1 h2

lemma inner_calibQ_frameE (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) :
    @inner ℝ Vec2 _ (calibQ γ p w) (frameE γ.r₀ γ.η w) = fp p (frameE γ.r₀ γ.η w) := by
  unfold calibQ
  rw [inner_smul_left, RCLike.conj_to_real, inner_C_op_self (le_of_lt hp)]
  have hne : fp p (frameE γ.r₀ γ.η w) ≠ 0 := ne_of_gt (fp_frameE_pos γ hp w)
  field_simp [hne]

lemma inner_calibQ_le_fp (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) (v : Vec2) :
    @inner ℝ Vec2 _ (calibQ γ p w) v ≤ fp p v := by
  set e := frameE γ.r₀ γ.η w
  have hfe_pos : 0 < fp p e := fp_frameE_pos γ hp w
  have hfe_ne : fp p e ≠ 0 := ne_of_gt hfe_pos
  unfold calibQ
  rw [inner_smul_left, RCLike.conj_to_real]
  suffices h : @inner ℝ Vec2 _ (C_op p e) v ≤ fp p e * fp p v by
    calc (fp p e)⁻¹ * @inner ℝ Vec2 _ (C_op p e) v
        ≤ (fp p e)⁻¹ * (fp p e * fp p v) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hfe_pos))
      _ = fp p v := by field_simp [hfe_ne]
  set B := @inner ℝ Vec2 _ (C_op p e) v
  set t := B / fp p e ^ 2
  have hquad : 0 ≤ @inner ℝ Vec2 _ (C_op p (v - t • e)) (v - t • e) := by
    rw [inner_C_op_self (le_of_lt hp)]
    exact sq_nonneg _
  have hexpand : @inner ℝ Vec2 _ (C_op p (v - t • e)) (v - t • e) =
      fp p v ^ 2 - 2 * t * B + t ^ 2 * fp p e ^ 2 := by
    rw [C_op_sub, C_op_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [inner_C_op_self (le_of_lt hp) v, inner_C_op_self (le_of_lt hp) e, inner_C_op_comm p v e]
    ring
  rw [hexpand] at hquad
  have hB_sq : B ^ 2 ≤ fp p e ^ 2 * fp p v ^ 2 := by
    have hmul : fp p e ^ 2 * (fp p v ^ 2 - 2 * (B / fp p e ^ 2) * B + (B / fp p e ^ 2) ^ 2 * fp p e ^ 2) =
        fp p e ^ 2 * fp p v ^ 2 - B ^ 2 := by
      field_simp [hfe_ne]; ring
    have hnn : 0 ≤ fp p e ^ 2 * (fp p v ^ 2 - 2 * t * B + t ^ 2 * fp p e ^ 2) :=
      mul_nonneg (sq_nonneg _) hquad
    linarith
  nlinarith [fp_nonneg p v, hfe_pos, hB_sq, mul_nonneg (le_of_lt hfe_pos) (fp_nonneg p v)]

lemma inner_calibQ_eq_fp_iff (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) (v : Vec2) :
    @inner ℝ Vec2 _ (calibQ γ p w) v = fp p v ↔ ∃ a ≥ (0 : ℝ), v = a • frameE γ.r₀ γ.η w := by
  set e := frameE γ.r₀ γ.η w
  have hfe_pos : 0 < fp p e := fp_frameE_pos γ hp w
  have hfe_ne : fp p e ≠ 0 := ne_of_gt hfe_pos
  constructor
  · intro heq
    set a : ℝ := fp p v / fp p e
    have ha : 0 ≤ a := div_nonneg (fp_nonneg p v) (le_of_lt hfe_pos)
    refine ⟨a, ha, ?_⟩
    have hB : @inner ℝ Vec2 _ (C_op p e) v = fp p e * fp p v := by
      unfold calibQ at heq
      rw [inner_smul_left, RCLike.conj_to_real] at heq
      change (fp p e)⁻¹ * @inner ℝ Vec2 _ (C_op p e) v = fp p v at heq
      field_simp [hfe_ne] at heq ⊢
      linarith
    have hzero : @inner ℝ Vec2 _ (C_op p (v - a • e)) (v - a • e) = 0 := by
      rw [C_op_sub, C_op_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      rw [inner_C_op_self (le_of_lt hp) v, inner_C_op_self (le_of_lt hp) e, inner_C_op_comm p v e, hB]
      dsimp [a]
      field_simp [hfe_ne]
      ring
    rw [inner_C_op_self (le_of_lt hp), fp_sq (le_of_lt hp)] at hzero
    have hp2 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hnorm0 : ‖v - a • e‖ = 0 := by
      have : ‖v - a • e‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg (@inner ℝ Vec2 _ p (v - a • e)), sq_nonneg ‖v - a • e‖]
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro ⟨a, ha, rfl⟩
    rw [inner_smul_right, inner_calibQ_frameE γ hp w, fp_smul a ha]

private lemma hasDerivAt_real_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt Real.sqrt (2 * Real.sqrt x₀)⁻¹ x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun t : ℝ => (Real.sqrt (x₀ + t) + Real.sqrt x₀)⁻¹) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => Real.sqrt (x₀ + t) + Real.sqrt x₀) 0 :=
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)).add continuousAt_const
    exact h1.inv₀ (by positivity)
  have hlim : Tendsto (fun t : ℝ => (Real.sqrt (x₀ + t) + Real.sqrt x₀)⁻¹) (𝓝[≠] 0) (𝓝 (2 * Real.sqrt x₀)⁻¹) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa [add_zero, two_mul] using this
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : -x₀ < 0)),
    self_mem_nhdsWithin] with t ht_pos ht_ne
  simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff] at ht_pos ht_ne
  have hx0t : 0 ≤ x₀ + t := by linarith
  have hden : Real.sqrt (x₀ + t) + Real.sqrt x₀ ≠ 0 := by positivity
  rw [smul_eq_mul, ← div_eq_inv_mul, eq_div_iff ht_ne, inv_mul_eq_div, div_eq_iff hden]
  have hsq1 : Real.sqrt (x₀ + t) ^ 2 = x₀ + t := Real.sq_sqrt hx0t
  have hsq2 : Real.sqrt x₀ ^ 2 = x₀ := Real.sq_sqrt (le_of_lt hx₀)
  nlinarith

private lemma hasDerivAt_inner_vec2 {f g : ℝ → Vec2} {f' g' : Vec2} {w : ℝ}
    (hf : HasDerivAt f f' w) (hg : HasDerivAt g g' w) :
    HasDerivAt (fun t => @inner ℝ Vec2 _ (f t) (g t))
      (@inner ℝ Vec2 _ f' (g w) + @inner ℝ Vec2 _ (f w) g') w := by
  have hf_c : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) w := fun i => by
    simpa [Function.comp_def] using (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt w hf
  have hg_c : ∀ i : Fin 2, HasDerivAt (fun t => g t i) (g' i) w := fun i => by
    simpa [Function.comp_def] using (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt w hg
  have h0 := (hf_c 0).mul (hg_c 0)
  have h1 := (hf_c 1).mul (hg_c 1)
  have hsum := h0.add h1
  have hfun : (fun t => @inner ℝ Vec2 _ (f t) (g t)) = fun t => f t 0 * g t 0 + f t 1 * g t 1 := by
    ext t
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  ring

lemma hasDerivAt_calibQ (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) (w : ℝ) :
    HasDerivAt (calibQ γ p) (-(calibC γ p w) • frameN γ.r₀ γ.η w) w := by
  set e : ℝ → Vec2 := frameE γ.r₀ γ.η
  set n : ℝ → Vec2 := frameN γ.r₀ γ.η
  have he_norm : ‖e w‖ = 1 := norm_frameE γ.r0_ne_zero γ.hη w
  have hn_norm : ‖n w‖ = 1 := norm_frameN γ.r0_ne_zero γ.η w
  have horth : @inner ℝ Vec2 _ (e w) (n w) = 0 := by
    rw [real_inner_comm]; exact inner_frameN_frameE γ.r₀ γ.η w
  have hfe_pos : 0 < fp p (e w) := fp_frameE_pos γ hp w
  have hfe_ne : fp p (e w) ≠ 0 := ne_of_gt hfe_pos
  have hd_e : HasDerivAt e (-n w) w := hasDerivAt_frameE γ.r₀ γ.hη w
  have hd_pe : HasDerivAt (fun t => @inner ℝ Vec2 _ p (e t)) (-@inner ℝ Vec2 _ p (n w)) w := by
    have h1 := (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt w hd_e
    simpa [Function.comp_def, innerSL_apply_apply, inner_neg_right] using h1
  have hfp_eq : (fun t => fp p (e t)) =
      fun t => Real.sqrt ((1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (e t)) ^ 2) := by
    ext t
    unfold fp
    rw [norm_frameE γ.r0_ne_zero γ.hη t, one_pow, mul_one]
  have hrad_pos : 0 < (1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (e w)) ^ 2 := by
    have hp2 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    positivity
  have hd_rad : HasDerivAt (fun t => (1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (e t)) ^ 2)
      (2 * @inner ℝ Vec2 _ p (e w) * (-@inner ℝ Vec2 _ p (n w))) w := by
    have hsq := hd_pe.pow 2
    simpa [pow_one] using hsq.const_add (1 - ‖p‖ ^ 2)
  have hd_fp : HasDerivAt (fun t => fp p (e t))
      (-(@inner ℝ Vec2 _ p (e w) * @inner ℝ Vec2 _ p (n w)) / fp p (e w)) w := by
    rw [hfp_eq]
    have hcomp := HasDerivAt.comp w (hasDerivAt_real_sqrt hrad_pos) hd_rad
    have hval : Real.sqrt ((1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (e w)) ^ 2) = fp p (e w) :=
      (congrFun hfp_eq w).symm
    refine hcomp.congr_deriv ?_
    rw [hval]
    field_simp [hfe_ne]
  have hd_inv : HasDerivAt (fun t => (fp p (e t))⁻¹)
      ((@inner ℝ Vec2 _ p (e w) * @inner ℝ Vec2 _ p (n w)) / fp p (e w) ^ 3) w := by
    have hi := hd_fp.inv hfe_ne
    convert hi using 1
    field_simp [hfe_ne]
  have hd_Cop : HasDerivAt (fun t => C_op p (e t)) (-C_op p (n w)) w := by
    unfold C_op
    have h1 : HasDerivAt (fun t => (1 - ‖p‖ ^ 2) • e t) ((1 - ‖p‖ ^ 2) • (-n w)) w :=
      hd_e.const_smul (1 - ‖p‖ ^ 2)
    have h2 : HasDerivAt (fun t => (@inner ℝ Vec2 _ p (e t)) • p) ((-@inner ℝ Vec2 _ p (n w)) • p) w :=
      hd_pe.smul_const p
    have h3 := h1.add h2
    convert h3 using 1
    simp only [smul_neg, neg_smul]
    abel
  have hd_q := hd_inv.smul hd_Cop
  have hq_fun : calibQ γ p = (fun t => (fp p (e t))⁻¹) • fun t => C_op p (e t) := rfl
  rw [hq_fun]
  refine hd_q.congr_deriv ?_
  set pe := @inner ℝ Vec2 _ p (e w)
  set pn := @inner ℝ Vec2 _ p (n w)
  have hp_decomp : p = pe • e w + pn • n w := orthonormal_decomp he_norm hn_norm horth p
  have hp_sq : ‖p‖ ^ 2 = pe ^ 2 + pn ^ 2 := norm_sq_orthonormal_decomp he_norm hn_norm horth p
  have hfe_sq : fp p (e w) ^ 2 = 1 - pn ^ 2 := by
    rw [fp_sq (le_of_lt hp), he_norm, one_pow, mul_one, hp_sq]
    ring
  have hCop_e : C_op p (e w) = (1 - pn ^ 2) • e w + (pe * pn) • n w := by
    unfold C_op
    rw [hp_sq]
    change (1 - (pe ^ 2 + pn ^ 2)) • e w + pe • p = _
    conv_lhs => rw [hp_decomp]
    module
  have hCop_n : C_op p (n w) = (pe * pn) • e w + (1 - pe ^ 2) • n w := by
    unfold C_op
    rw [hp_sq]
    change (1 - (pe ^ 2 + pn ^ 2)) • n w + pn • p = _
    conv_lhs => rw [hp_decomp]
    module
  rw [hCop_e, hCop_n]
  unfold calibC
  have hcoef_e : pe * pn / fp p (e w) ^ 3 * (1 - pn ^ 2) + (fp p (e w))⁻¹ * -(pe * pn) = 0 := by
    field_simp [hfe_ne]
    rw [hfe_sq]; ring
  have hcoef_n : pe * pn / fp p (e w) ^ 3 * (pe * pn) + (fp p (e w))⁻¹ * -(1 - pe ^ 2) =
      -((1 - ‖p‖ ^ 2) / fp p (e w) ^ 3) := by
    field_simp [hfe_ne]
    rw [hfe_sq, hp_sq]; ring
  symm
  calc -((1 - ‖p‖ ^ 2) / fp p (e w) ^ 3) • n w
      = (0 : ℝ) • e w + (-((1 - ‖p‖ ^ 2) / fp p (e w) ^ 3)) • n w := by simp
    _ = (pe * pn / fp p (e w) ^ 3 * (1 - pn ^ 2) + (fp p (e w))⁻¹ * -(pe * pn)) • e w +
        (pe * pn / fp p (e w) ^ 3 * (pe * pn) + (fp p (e w))⁻¹ * -(1 - pe ^ 2)) • n w := by
        rw [hcoef_e, hcoef_n]
    _ = (fp p (e w))⁻¹ • -((pe * pn) • e w + (1 - pe ^ 2) • n w) +
        (pe * pn / fp p (e w) ^ 3) • ((1 - pn ^ 2) • e w + (pe * pn) • n w) := by
        module

lemma continuous_calibQ (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) :
    Continuous (calibQ γ p) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_calibQ γ hp w).continuousAt

lemma continuous_calibC (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) :
    Continuous (calibC γ p) := by
  unfold calibC
  apply Continuous.div continuous_const
  · exact ((continuous_fp_right p).comp (RefPath.continuous_frameE γ.r₀ γ.hη)).pow 3
  · intro w; exact pow_ne_zero 3 (ne_of_gt (fp_frameE_pos γ hp w))

/-- Helper: splitting `∫₀ᴸ f(γ.eVec s) ds` into arm0 + arc + arm1. -/
private lemma refPath_integral_split (γ : RefPath) {f : Vec2 → ℝ} (hf : Continuous f) :
    ∫ s in (0 : ℝ)..γ.totalLen, f (γ.eVec s) =
      γ.l0 * f (frameE γ.r₀ γ.η (alpha γ.r₀)) +
      (∫ w in (alpha γ.r₀)..(γ.D - alpha γ.r₁), f (frameE γ.r₀ γ.η w)) +
      γ.l1 * f (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) := by
  have hcont : Continuous (fun s => f (γ.eVec s)) := hf.comp γ.continuous_eVec
  have h1 : IntervalIntegrable (fun s => f (γ.eVec s)) volume 0 γ.l0 :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s => f (γ.eVec s)) volume γ.l0 (γ.l0 + γ.arcLen) :=
    hcont.intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun s => f (γ.eVec s)) volume (γ.l0 + γ.arcLen) γ.totalLen :=
    hcont.intervalIntegrable _ _
  have h12 : IntervalIntegrable (fun s => f (γ.eVec s)) volume 0 (γ.l0 + γ.arcLen) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h12 h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have harm0 : ∫ s in (0 : ℝ)..γ.l0, f (γ.eVec s) = γ.l0 * f (frameE γ.r₀ γ.η (alpha γ.r₀)) := by
    have hcongr : ∫ s in (0 : ℝ)..γ.l0, f (γ.eVec s) =
        ∫ _s in (0 : ℝ)..γ.l0, f (frameE γ.r₀ γ.η (alpha γ.r₀)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le γ.l0_nonneg] at hs
      dsimp only
      unfold RefPath.eVec
      rw [γ.angle_of_le_l0 hs.2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have harc : ∫ s in γ.l0..(γ.l0 + γ.arcLen), f (γ.eVec s) =
      ∫ w in (alpha γ.r₀)..(γ.D - alpha γ.r₁), f (frameE γ.r₀ γ.η w) := by
    have hcongr : ∫ s in γ.l0..(γ.l0 + γ.arcLen), f (γ.eVec s) =
        ∫ s in γ.l0..(γ.l0 + γ.arcLen), f (frameE γ.r₀ γ.η (s + (alpha γ.r₀ - γ.l0))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith [γ.arcLen_pos])] at hs
      dsimp only
      unfold RefPath.eVec
      rw [γ.angle_of_mem_arc hs.1 hs.2]
      congr 2; ring
    rw [hcongr, intervalIntegral.integral_comp_add_right
      (fun w => f (frameE γ.r₀ γ.η w)) (alpha γ.r₀ - γ.l0)]
    congr 1
    · ring
    · unfold RefPath.arcLen; ring
  have harm1 : ∫ s in (γ.l0 + γ.arcLen)..γ.totalLen, f (γ.eVec s) =
      γ.l1 * f (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) := by
    have hcongr : ∫ s in (γ.l0 + γ.arcLen)..γ.totalLen, f (γ.eVec s) =
        ∫ _s in (γ.l0 + γ.arcLen)..γ.totalLen, f (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by unfold RefPath.totalLen; linarith [γ.l1_nonneg])] at hs
      dsimp only
      unfold RefPath.eVec
      rw [γ.angle_of_ge_arc_end hs.1]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    unfold RefPath.totalLen; ring
  rw [harm0, harc, harm1]

/-- Exact reference path integral formula for `‖p‖ < 1`. -/
theorem refPath_integral_eq_calib (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1) :
    ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) =
      @inner ℝ Vec2 _ (calibQ γ p (γ.D - alpha γ.r₁)) γ.r₁ -
      @inner ℝ Vec2 _ (calibQ γ p (alpha γ.r₀)) γ.r₀ +
      ∫ w in (alpha γ.r₀)..(γ.D - alpha γ.r₁), calibC γ p w := by
  rw [refPath_integral_split γ (continuous_fp_right p)]
  have harm0 : γ.l0 * fp p (frameE γ.r₀ γ.η (alpha γ.r₀)) =
      @inner ℝ Vec2 _ (calibQ γ p (alpha γ.r₀)) (frameN γ.r₀ γ.η (alpha γ.r₀)) -
      @inner ℝ Vec2 _ (calibQ γ p (alpha γ.r₀)) γ.r₀ := by
    rw [← inner_calibQ_frameE γ hp, ← inner_smul_right, ← inner_sub_right]
    congr 1
    have h := r0_add_armLen_frameE γ.h0 γ.hη
    unfold RefPath.l0
    exact eq_sub_of_add_eq' h
  have harm1 : γ.l1 * fp p (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) =
      @inner ℝ Vec2 _ (calibQ γ p (γ.D - alpha γ.r₁)) γ.r₁ -
      @inner ℝ Vec2 _ (calibQ γ p (γ.D - alpha γ.r₁)) (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁)) := by
    rw [← inner_calibQ_frameE γ hp, ← inner_smul_right, ← inner_sub_right]
    congr 1
    have h := frameN_add_armLen_frameE_end γ.h1 γ.hη γ.hD
    unfold RefPath.l1
    exact eq_sub_of_add_eq' h
  have harc : ∫ w in (alpha γ.r₀)..(γ.D - alpha γ.r₁), fp p (frameE γ.r₀ γ.η w) =
      @inner ℝ Vec2 _ (calibQ γ p (γ.D - alpha γ.r₁)) (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁)) -
      @inner ℝ Vec2 _ (calibQ γ p (alpha γ.r₀)) (frameN γ.r₀ γ.η (alpha γ.r₀)) +
      ∫ w in (alpha γ.r₀)..(γ.D - alpha γ.r₁), calibC γ p w := by
    have hd : ∀ w ∈ uIcc (alpha γ.r₀) (γ.D - alpha γ.r₁),
        HasDerivAt (fun t => @inner ℝ Vec2 _ (calibQ γ p t) (frameN γ.r₀ γ.η t))
          (fp p (frameE γ.r₀ γ.η w) - calibC γ p w) w := by
      intro w _
      have h1 := hasDerivAt_calibQ γ hp w
      have h2 := hasDerivAt_frameN γ.r₀ γ.hη w
      have hprod := hasDerivAt_inner_vec2 h1 h2
      convert hprod using 1
      rw [inner_calibQ_frameE γ hp w, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_frameN γ.r0_ne_zero γ.η w]
      ring
    have hint_fp : IntervalIntegrable (fun w => fp p (frameE γ.r₀ γ.η w)) volume
        (alpha γ.r₀) (γ.D - alpha γ.r₁) :=
      ((continuous_fp_right p).comp (RefPath.continuous_frameE γ.r₀ γ.hη)).intervalIntegrable _ _
    have hint_c : IntervalIntegrable (calibC γ p) volume (alpha γ.r₀) (γ.D - alpha γ.r₁) :=
      (continuous_calibC γ hp).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_fp.sub hint_c)
    rw [intervalIntegral.integral_sub hint_fp hint_c] at hftc
    linarith
  linarith

/-! ### Clipped Running Maximum & Subinterval Calibration Bound -/

/-- Clipped running maximum of the polar angle `h(t) = min(D - α₁, max(α₀, sup_{u ∈ [0, t]} θ(u)))`. -/
private noncomputable def clippedMax {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) (t : ℝ) : ℝ :=
  min (γ.D - alpha γ.r₁) (max (alpha γ.r₀) (sSup (polarAngle μ γ.η '' Icc 0 t)))

private lemma bddAbove_polarAngle_image {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (η : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    BddAbove (polarAngle μ η '' Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn
    ((polarAngle_continuousOn μ η).mono (Icc_subset_Icc_right ht.2))).bddAbove

private lemma clippedMax_monotone {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) :
    MonotoneOn (clippedMax μ γ) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ hle
  unfold clippedMax
  have hsup : sSup (polarAngle μ γ.η '' Icc 0 t₁) ≤ sSup (polarAngle μ γ.η '' Icc 0 t₂) := by
    apply csSup_le_csSup (bddAbove_polarAngle_image μ γ.η ht₂)
    · exact ⟨polarAngle μ γ.η 0, ⟨0, ⟨le_refl 0, ht₁.1⟩, rfl⟩⟩
    · exact Set.image_mono (Icc_subset_Icc_right hle)
  exact min_le_min_left _ (max_le_max_left _ hsup)

private lemma clippedMax_lipschitz {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |clippedMax μ γ t₂ - clippedMax μ γ t₁| ≤ |t₂ - t₁| := by
  have hη_abs : |γ.η| = 1 := by rcases γ.hη with h | h <;> simp [h]
  suffices hord : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      clippedMax μ γ b - clippedMax μ γ a ≤ b - a by
    rcases le_total t₁ t₂ with hle | hle
    · have hmono := clippedMax_monotone μ γ ht₁ ht₂ hle
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord t₁ t₂ ht₁ ht₂ hle
    · have hmono := clippedMax_monotone μ γ ht₂ ht₁ hle
      rw [abs_sub_comm (clippedMax μ γ t₂), abs_sub_comm t₂ t₁,
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord t₂ t₁ ht₂ ht₁ hle
  intro a b ha hb hle
  set Ma := sSup (polarAngle μ γ.η '' Icc 0 a)
  set Mb := sSup (polarAngle μ γ.η '' Icc 0 b)
  have hMb_le : Mb ≤ Ma + (b - a) := by
    have hne : (polarAngle μ γ.η '' Icc 0 b).Nonempty := ⟨polarAngle μ γ.η 0, 0, ⟨le_refl 0, hb.1⟩, rfl⟩
    apply csSup_le hne
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u a with hua | hua
    · have h1 : polarAngle μ γ.η u ≤ Ma :=
        le_csSup (bddAbove_polarAngle_image μ γ.η ha) ⟨u, ⟨hu.1, hua⟩, rfl⟩
      linarith
    · have ha_le : polarAngle μ γ.η a ≤ Ma :=
        le_csSup (bddAbove_polarAngle_image μ γ.η ha) ⟨a, ⟨ha.1, le_refl a⟩, rfl⟩
      have hlip := polarAngle_lipschitz μ γ.η ha ⟨hu.1, le_trans hu.2 hb.2⟩
      rw [hη_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hua))] at hlip
      have hdiff : polarAngle μ γ.η u - polarAngle μ γ.η a ≤ u - a :=
        le_trans (le_abs_self _) hlip
      linarith [hu.2]
  unfold clippedMax
  have hmax : max (alpha γ.r₀) Mb ≤ max (alpha γ.r₀) Ma + (b - a) := by
    apply max_le
    · linarith [le_max_left (alpha γ.r₀) Ma]
    · linarith [le_max_right (alpha γ.r₀) Ma]
  have hmin : min (γ.D - alpha γ.r₁) (max (alpha γ.r₀) Mb) ≤
      min (γ.D - alpha γ.r₁) (max (alpha γ.r₀) Ma) + (b - a) := by
    rcases le_total (γ.D - alpha γ.r₁) (max (alpha γ.r₀) Ma) with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left (γ.D - alpha γ.r₁) (max (alpha γ.r₀) Mb)]
    · rw [min_eq_right h1]; linarith [min_le_right (γ.D - alpha γ.r₁) (max (alpha γ.r₀) Mb)]
  linarith

private lemma clippedMax_continuousOn {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) :
    ContinuousOn (clippedMax μ γ) (Icc 0 T) := by
  have hL : LipschitzOnWith 1 (clippedMax μ γ) (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by
      rw [abs_sub_comm t₁ t₂, abs_sub_comm]
      exact clippedMax_lipschitz μ γ ht₁ ht₂)
  exact hL.continuousOn

private lemma clippedMax_zero {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) :
    clippedMax μ γ 0 = alpha γ.r₀ := by
  unfold clippedMax
  have himg : polarAngle μ γ.η '' Icc (0 : ℝ) 0 = {0} := by
    rw [Icc_self, Set.image_singleton, polarAngle_zero]
  rw [himg, csSup_singleton, max_eq_left (alpha_nonneg γ.r₀), min_eq_right (le_of_lt γ.harc)]

private lemma clippedMax_end {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath) (hcls : InWindingClass μ γ) :
    clippedMax μ γ T = γ.D - alpha γ.r₁ := by
  unfold clippedMax
  have hD_le : γ.D ≤ sSup (polarAngle μ γ.η '' Icc 0 T) := by
    rw [← hcls.2.2]
    exact le_csSup (bddAbove_polarAngle_image μ γ.η ⟨μ.hT, le_refl T⟩)
      ⟨T, ⟨μ.hT, le_refl T⟩, rfl⟩
  have hle : γ.D - alpha γ.r₁ ≤ max (alpha γ.r₀) (sSup (polarAngle μ γ.η '' Icc 0 T)) :=
    le_trans (by linarith [alpha_nonneg γ.r₁]) (le_max_right _ _)
  exact min_eq_left hle

private lemma exists_polarAngle_eq_of_clippedMax_lt {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (γ : RefPath)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (_hle : t₁ ≤ t₂)
    (hlt : clippedMax μ γ t₁ < clippedMax μ γ t₂) :
    ∃ s ∈ Icc t₁ t₂, polarAngle μ γ.η s = clippedMax μ γ t₂ := by
  set θ := polarAngle μ γ.η
  set M₁ := sSup (θ '' Icc 0 t₁)
  set M₂ := sSup (θ '' Icc 0 t₂)
  have hM₁_lt_M₂ : M₁ < M₂ := by
    by_contra h
    push Not at h
    have hM_le : M₂ ≤ M₁ := h
    have hge : clippedMax μ γ t₂ ≤ clippedMax μ γ t₁ :=
      min_le_min_left _ (max_le_max_left _ hM_le)
    linarith
  have hcomp2 : IsCompact (Icc 0 t₂) := isCompact_Icc
  have hne2 : (Icc 0 t₂).Nonempty := ⟨0, le_refl 0, ht₂.1⟩
  obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := hcomp2.exists_isMaxOn hne2
    ((polarAngle_continuousOn μ γ.η).mono (Icc_subset_Icc_right ht₂.2))
  have hθs₂ : θ s₂ = M₂ := by
    apply le_antisymm
    · exact le_csSup (bddAbove_polarAngle_image μ γ.η ht₂) ⟨s₂, hs₂_mem, rfl⟩
    · have hne : (θ '' Icc 0 t₂).Nonempty := ⟨θ 0, 0, ⟨le_refl 0, ht₂.1⟩, rfl⟩
      apply csSup_le hne
      rintro _ ⟨u, hu, rfl⟩
      exact hs₂_max hu
  have hs₂_gt : t₁ < s₂ := by
    by_contra h
    push Not at h
    have hle1 : M₂ ≤ M₁ := by
      rw [← hθs₂]
      exact le_csSup (bddAbove_polarAngle_image μ γ.η ht₁) ⟨s₂, ⟨hs₂_mem.1, h⟩, rfl⟩
    linarith
  have hM₁_lt_top : M₁ < γ.D - alpha γ.r₁ := by
    by_contra h
    push Not at h
    have h1 : clippedMax μ γ t₁ = γ.D - alpha γ.r₁ :=
      min_eq_left (le_trans h (le_max_right _ _))
    have h2 : clippedMax μ γ t₂ ≤ γ.D - alpha γ.r₁ := min_le_left _ _
    linarith
  have hθt₁_le_h1 : θ t₁ ≤ clippedMax μ γ t₁ := by
    have h1 : θ t₁ ≤ M₁ :=
      le_csSup (bddAbove_polarAngle_image μ γ.η ht₁) ⟨t₁, ⟨ht₁.1, le_refl t₁⟩, rfl⟩
    have h2 : M₁ ≤ max (alpha γ.r₀) M₁ := le_max_right _ _
    unfold clippedMax
    exact le_min (le_of_lt (lt_of_le_of_lt h1 hM₁_lt_top)) (le_trans h1 h2)
  have hh2_le_M₂ : clippedMax μ γ t₂ ≤ M₂ := by
    have hα_lt_M₂ : alpha γ.r₀ < M₂ := by
      by_contra h
      push Not at h
      have h1 : clippedMax μ γ t₂ = alpha γ.r₀ := by
        unfold clippedMax
        rw [max_eq_left h, min_eq_right (le_of_lt γ.harc)]
      have h2 : alpha γ.r₀ ≤ clippedMax μ γ t₁ := by
        unfold clippedMax
        exact le_min (le_of_lt γ.harc) (le_max_left _ _)
      linarith
    unfold clippedMax
    exact le_trans (min_le_right _ _) (by rw [max_eq_right (le_of_lt hα_lt_M₂)])
  have hmem_Icc : clippedMax μ γ t₂ ∈ Icc (θ t₁) (θ s₂) :=
    ⟨le_of_lt (lt_of_le_of_lt hθt₁_le_h1 hlt), by rw [hθs₂]; exact hh2_le_M₂⟩
  have hcont_seg : ContinuousOn θ (Icc t₁ s₂) :=
    (polarAngle_continuousOn μ γ.η).mono (fun u hu => ⟨le_trans ht₁.1 hu.1, le_trans hu.2 (le_trans hs₂_mem.2 ht₂.2)⟩)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (le_of_lt hs₂_gt) hcont_seg hmem_Icc
  exact ⟨s, ⟨hs_mem.1, le_trans hs_mem.2 hs₂_mem.2⟩, hs_eq⟩

/-- Helper: `frameN r₀ η` is 1-Lipschitz. -/
private lemma norm_frameN_sub_le {r₀ : Vec2} (hr₀ : r₀ ≠ 0) {η : ℝ} (hη : η = 1 ∨ η = -1)
    (w₁ w₂ : ℝ) :
    ‖frameN r₀ η w₂ - frameN r₀ η w₁‖ ≤ |w₂ - w₁| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := frameN r₀ η) (f' := frameE r₀ η) (s := univ)
    (fun w _ => (hasDerivAt_frameN r₀ hη w).hasDerivWithinAt)
    (fun w _ => by rw [norm_frameE hr₀ hη w])
    convex_univ (mem_univ w₁) (mem_univ w₂)
  simpa [Real.norm_eq_abs] using h

/-- Helper: `t ↦ ⟪calibQ γ p (clippedMax μ γ t), μ.vr t⟫` is interval integrable on `[a, b] ⊆ [0, T]`. -/
private lemma intervalIntegrable_inner_calibQ_vr
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    IntervalIntegrable (fun t => @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t)) (μ.vr t)) volume a b := by
  have hq_cont_ab : ContinuousOn (fun t => calibQ γ p (clippedMax μ γ t)) (Icc a b) :=
    ((continuous_calibQ γ hp).comp_continuousOn (clippedMax_continuousOn μ γ)).mono
      (fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩)
  have hvr_int_ab : IntervalIntegrable μ.vr volume a b :=
    μ.int_vr.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ha)
      (by rw [uIcc_of_le μ.hT]; exact hb))
  have hq_bdd : ∃ C ≥ 0, ∀ t ∈ Icc a b, ‖calibQ γ p (clippedMax μ γ t)‖ ≤ C := by
    have hcp := isCompact_Icc.image_of_continuousOn hq_cont_ab.norm
    obtain ⟨B, hB⟩ := hcp.isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
    have hmem := hB ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
    exact le_trans hmem (le_max_left _ _)
  rcases hq_bdd with ⟨C, _, hC⟩
  constructor
  · have hqm : AEStronglyMeasurable (fun t => calibQ γ p (clippedMax μ γ t))
        (volume.restrict (Ioc a b)) :=
      (hq_cont_ab.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm_inner : AEStronglyMeasurable (fun t => @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t)) (μ.vr t))
        (volume.restrict (Ioc a b)) :=
      continuous_inner.comp_aestronglyMeasurable (hqm.prodMk hvr_int_ab.1.aestronglyMeasurable)
    refine Integrable.mono' (hvr_int_ab.1.norm.const_mul C) hm_inner ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
  · have hemp : Ioc b a = ∅ := Ioc_eq_empty (not_lt.mpr hab)
    rw [IntegrableOn, hemp, Measure.restrict_empty]
    exact integrable_zero_measure

/-- Helper for Piece 1 of `calibration_subinterval_le`: bound `⟪q(h t₁), r t₂ - r t₁⟫` on a single step `[t₁, t₂]`. -/
private lemma calibration_step_part1
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) {p : Vec2} (hp : ‖p‖ < 1)
    {t₁ t₂ ε₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂)
    (hε₁ : 0 ≤ ε₁)
    (hq_close : ∀ u ∈ Icc t₁ t₂, ‖calibQ γ p (clippedMax μ γ t₁) - calibQ γ p (clippedMax μ γ u)‖ ≤ ε₁) :
    @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t₁)) (μ.r t₂ - μ.r t₁) ≤
      (∫ u in t₁..t₂, @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ u)) (μ.vr u)) + ε₁ * (t₂ - t₁) := by
  set h := clippedMax μ γ
  have hint_vr_seg : IntervalIntegrable μ.vr volume t₁ t₂ :=
    μ.int_vr.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁)
      (by rw [uIcc_of_le μ.hT]; exact ht₂))
  have hr_diff : μ.r t₂ - μ.r t₁ = ∫ u in t₁..t₂, μ.vr u := by
    rw [μ.r_eq ht₂, μ.r_eq ht₁, add_sub_add_left_eq_sub]
    have h1 := μ.int_vr.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁))
    exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 hint_vr_seg)).symm
  have hcomm := (innerSL ℝ (calibQ γ p (h t₁))).intervalIntegral_comp_comm hint_vr_seg
  simp only [innerSL_apply_apply] at hcomm
  have hint_L : IntervalIntegrable (fun u => @inner ℝ Vec2 _ (calibQ γ p (h t₁)) (μ.vr u))
      volume t₁ t₂ := by
    have hgen : ∀ q₀ : Vec2, IntervalIntegrable (fun u => @inner ℝ Vec2 _ q₀ (μ.vr u)) volume t₁ t₂ := by
      intro q₀
      have hcont_in : Continuous (fun v : Vec2 => @inner ℝ Vec2 _ q₀ v) :=
        continuous_const.inner continuous_id
      refine ⟨?_, ?_⟩
      · refine (hint_vr_seg.1.norm.const_mul ‖q₀‖).mono'
          (hcont_in.comp_aestronglyMeasurable hint_vr_seg.1.aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm q₀ (μ.vr u)
      · refine (hint_vr_seg.2.norm.const_mul ‖q₀‖).mono'
          (hcont_in.comp_aestronglyMeasurable hint_vr_seg.2.aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm q₀ (μ.vr u)
    exact hgen (calibQ γ p (h t₁))
  have hint_R : IntervalIntegrable (fun u => @inner ℝ Vec2 _ (calibQ γ p (h u)) (μ.vr u))
      volume t₁ t₂ :=
    intervalIntegrable_inner_calibQ_vr μ γ hp ht₁ ht₂ hle
  have hae_le : (fun u => @inner ℝ Vec2 _ (calibQ γ p (h t₁)) (μ.vr u)) ≤ᵐ[volume.restrict (Icc t₁ t₂)]
      fun u => @inner ℝ Vec2 _ (calibQ γ p (h u)) (μ.vr u) + ε₁ := by
    have h' := (ae_restrict_iff' measurableSet_Icc).mp μ.norm_vr_le_one
    change ∀ᵐ u ∂(volume.restrict (Icc t₁ t₂)),
      @inner ℝ Vec2 _ (calibQ γ p (h t₁)) (μ.vr u) ≤
        @inner ℝ Vec2 _ (calibQ γ p (h u)) (μ.vr u) + ε₁
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h'] with u hu hmem
    have hu_T : u ∈ Icc 0 T := ⟨le_trans ht₁.1 hmem.1, le_trans hmem.2 ht₂.2⟩
    have hvr1 : ‖μ.vr u‖ ≤ 1 := hu hu_T
    have hsub_le : @inner ℝ Vec2 _ (calibQ γ p (h t₁)) (μ.vr u) -
        @inner ℝ Vec2 _ (calibQ γ p (h u)) (μ.vr u) ≤ ε₁ := by
      rw [← inner_sub_left]
      calc @inner ℝ Vec2 _ (calibQ γ p (h t₁) - calibQ γ p (h u)) (μ.vr u)
          ≤ ‖calibQ γ p (h t₁) - calibQ γ p (h u)‖ * ‖μ.vr u‖ := real_inner_le_norm _ _
        _ ≤ ε₁ * 1 := mul_le_mul (hq_close u hmem) hvr1 (norm_nonneg _) hε₁
        _ = ε₁ := mul_one _
    linarith
  have hpart1 := intervalIntegral.integral_mono_ae_restrict hle hint_L
    (hint_R.add intervalIntegrable_const) hae_le
  rw [hcomm, ← hr_diff, intervalIntegral.integral_add hint_R intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hpart1
  linarith

/-- Helper for Piece 2 of `calibration_subinterval_le`: bound the `calibQ` increment on a single step `[t₁, t₂]`. -/
private lemma calibration_step_part2
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    {t₁ t₂ m Rr : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂)
    (hm : ∀ s ∈ Icc t₁ t₂, m ≤ ‖μ.r s‖) (hRr : ‖μ.r t₂‖ ≤ Rr) :
    @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t₂) - calibQ γ p (clippedMax μ γ t₁)) (μ.r t₂) +
      (m - (Rr + 1) * (t₂ - t₁)) *
        ∫ w in (clippedMax μ γ t₁)..(clippedMax μ γ t₂), calibC γ p w ≤ 0 := by
  set h := clippedMax μ γ
  have hh_le : h t₁ ≤ h t₂ := clippedMax_monotone μ γ ht₁ ht₂ hle
  rcases eq_or_lt_of_le hh_le with hheq | hhlt
  · simp [hheq]
  have hint_dq : IntervalIntegrable (fun w => -(calibC γ p w) • frameN γ.r₀ γ.η w)
      volume (h t₁) (h t₂) :=
    ((continuous_calibC γ hp).neg.smul (RefPath.continuous_frameN γ.r₀ γ.hη)).intervalIntegrable _ _
  have hq_diff : calibQ γ p (h t₂) - calibQ γ p (h t₁) =
      ∫ w in (h t₁)..(h t₂), -(calibC γ p w) • frameN γ.r₀ γ.η w :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hasDerivAt_calibQ γ hp w) hint_dq).symm
  rw [hq_diff]
  have hcomm := (innerSL ℝ (μ.r t₂)).intervalIntegral_comp_comm hint_dq
  simp only [innerSL_apply_apply] at hcomm
  rw [real_inner_comm, ← hcomm]
  obtain ⟨s, hs_mem, hs_eq⟩ := exists_polarAngle_eq_of_clippedMax_lt μ γ ht₁ ht₂ hle hhlt
  have hs_T : s ∈ Icc 0 T := ⟨le_trans ht₁.1 hs_mem.1, le_trans hs_mem.2 ht₂.2⟩
  have hrs_rep : μ.r s = ‖μ.r s‖ • frameN γ.r₀ γ.η (h t₂) := by
    have := rel_eq_norm_smul_frameN μ γ.hη hs_T
    rw [← hcls.1, hs_eq] at this
    exact this
  have hinner_s : m ≤ @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂)) (μ.r s) := by
    rw [hrs_rep, inner_smul_right, real_inner_self_eq_norm_sq, norm_frameN γ.r0_ne_zero]
    simp only [one_pow, mul_one]
    exact hm s hs_mem
  have hint_lhs : IntervalIntegrable
      (fun w => @inner ℝ Vec2 _ (μ.r t₂) (-(calibC γ p w) • frameN γ.r₀ γ.η w))
      volume (h t₁) (h t₂) :=
    ((innerSL ℝ (μ.r t₂)).continuous.comp
      ((continuous_calibC γ hp).neg.smul (RefPath.continuous_frameN γ.r₀ γ.hη))).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun w => -(m - (Rr + 1) * (t₂ - t₁)) * calibC γ p w)
      volume (h t₁) (h t₂) :=
    ((continuous_calibC γ hp).intervalIntegrable _ _).const_mul _
  have hmono := intervalIntegral.integral_mono_on hh_le hint_lhs hint_rhs (fun w hw => ?_)
  · rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  · rw [inner_smul_right, real_inner_comm (frameN γ.r₀ γ.η w) (μ.r t₂)]
    have hstep_h : |w - h t₂| ≤ t₂ - t₁ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hw.2])]
      have hlip := clippedMax_lipschitz μ γ ht₁ ht₂
      rw [abs_of_nonneg (sub_nonneg.mpr hh_le), abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
      linarith [hw.1]
    have hN_diff : ‖frameN γ.r₀ γ.η w - frameN γ.r₀ γ.η (h t₂)‖ ≤ t₂ - t₁ :=
      le_trans (norm_frameN_sub_le γ.r0_ne_zero γ.hη _ _) hstep_h
    have hr_diff' : ‖μ.r t₂ - μ.r s‖ ≤ t₂ - t₁ := by
      have := μ.r_lipschitz hs_T ht₂
      rw [abs_of_nonneg (by linarith [hs_mem.2])] at this
      linarith [hs_mem.1]
    have hsplit : @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂)) (μ.r s) -
        @inner ℝ Vec2 _ (frameN γ.r₀ γ.η w) (μ.r t₂) =
        @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂) - frameN γ.r₀ γ.η w) (μ.r t₂) +
        @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂)) (μ.r s - μ.r t₂) := by
      rw [inner_sub_left, inner_sub_right]; ring
    have h1 : @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂) - frameN γ.r₀ γ.η w) (μ.r t₂) ≤
        Rr * (t₂ - t₁) := by
      calc _ ≤ ‖frameN γ.r₀ γ.η (h t₂) - frameN γ.r₀ γ.η w‖ * ‖μ.r t₂‖ := real_inner_le_norm _ _
        _ = ‖frameN γ.r₀ γ.η w - frameN γ.r₀ γ.η (h t₂)‖ * ‖μ.r t₂‖ := by rw [norm_sub_rev]
        _ ≤ (t₂ - t₁) * Rr := mul_le_mul hN_diff hRr (norm_nonneg _) (sub_nonneg.mpr hle)
        _ = Rr * (t₂ - t₁) := by ring
    have h2 : @inner ℝ Vec2 _ (frameN γ.r₀ γ.η (h t₂)) (μ.r s - μ.r t₂) ≤ t₂ - t₁ := by
      calc _ ≤ ‖frameN γ.r₀ γ.η (h t₂)‖ * ‖μ.r s - μ.r t₂‖ := real_inner_le_norm _ _
        _ = 1 * ‖μ.r t₂ - μ.r s‖ := by rw [norm_frameN γ.r0_ne_zero, norm_sub_rev]
        _ ≤ t₂ - t₁ := by linarith
    have hinner_ge : m - (Rr + 1) * (t₂ - t₁) ≤ @inner ℝ Vec2 _ (frameN γ.r₀ γ.η w) (μ.r t₂) := by
      linarith
    have hc_pos : 0 ≤ calibC γ p w := le_of_lt (calibC_pos γ hp w)
    have hmul := mul_le_mul_of_nonneg_left hinner_ge hc_pos
    linarith

/-- Core subinterval calibration inequality for `‖p‖ < 1`:
on any `[a, b] ⊆ [0, T]` where `m ≤ ‖μ.r t‖` (`m ≥ 1`),
`⟪q(h b), r b⟫ - ⟪q(h a), r a⟫ + m * ∫_{h a}^{h b} c(w) dw ≤ ∫_a^b ⟪q(h t), v_r(t)⟫ dt`. -/
private lemma calibration_subinterval_le
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    {a b m : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b)
    (hm : ∀ t ∈ Icc a b, m ≤ ‖μ.r t‖) :
    @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ b)) (μ.r b) -
      @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ a)) (μ.r a) +
      m * ∫ w in (clippedMax μ γ a)..(clippedMax μ γ b), calibC γ p w ≤
      ∫ t in a..b, @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t)) (μ.vr t) := by
  set h := clippedMax μ γ
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hq_cont_ab : ContinuousOn (fun t => calibQ γ p (h t)) (Icc a b) :=
    ((continuous_calibQ γ hp).comp_continuousOn (clippedMax_continuousOn μ γ)).mono
      (fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩)
  have hint_qvr := intervalIntegrable_inner_calibQ_vr μ γ hp ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  set Rr := ‖relVec A₀ B₀‖ + T + 1
  have hr_le_Rr : ∀ t ∈ Icc 0 T, ‖μ.r t‖ ≤ Rr := by
    intro t ht
    have h1 := μ.r_lipschitz ⟨le_refl 0, μ.hT⟩ ht
    rw [μ.r_zero, sub_zero, abs_of_nonneg ht.1] at h1
    calc ‖μ.r t‖ = ‖(μ.r t - relVec A₀ B₀) + relVec A₀ B₀‖ := by congr 1; abel
      _ ≤ ‖μ.r t - relVec A₀ B₀‖ + ‖relVec A₀ B₀‖ := norm_add_le _ _
      _ ≤ t + ‖relVec A₀ B₀‖ := by linarith
      _ ≤ Rr := by linarith [ht.2]
  have hc_int_nonneg : 0 ≤ ∫ w in (h a)..(h b), calibC γ p w :=
    intervalIntegral.integral_nonneg (clippedMax_monotone μ γ ha hb hab)
      (fun w _ => le_of_lt (calibC_pos γ hp w))
  set I_c := ∫ w in (h a)..(h b), calibC γ p w
  set ε₁ := ε / (2 * (b - a))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hunif : UniformContinuousOn (fun t => calibQ γ p (h t)) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hq_cont_ab
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif ε₁ hε₁_pos
  set K2 := (Rr + 1) * (b - a) * (I_c + 1)
  have hRr_pos : 0 < Rr + 1 := by linarith [norm_nonneg (relVec A₀ B₀), μ.hT]
  have hK2_pos : 0 < K2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((b - a) / δ₁) (2 * K2 / ε))
  have hn_pos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hstep_lt1 : (b - a) / n < δ₁ := by
    have h1 : (b - a) / δ₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
    rw [div_lt_iff₀ hδ₁_pos] at h1
    rw [div_lt_iff₀ hn_pos]; linarith
  have hstep_lt2 : (Rr + 1) * ((b - a) / n) * I_c ≤ ε / 2 := by
    have h1 : 2 * K2 / ε < n := lt_of_le_of_lt (le_max_right _ _) hn
    rw [div_lt_iff₀ hε] at h1
    have hrew : (Rr + 1) * ((b - a) / n) * I_c = ((Rr + 1) * (b - a) * I_c) / n := by ring
    rw [hrew]
    have h2 : ((Rr + 1) * (b - a) * I_c) / n ≤ K2 / n := by
      rw [div_le_div_iff_of_pos_right hn_pos]
      dsimp [K2]
      nlinarith
    have h3 : K2 / n ≤ ε / 2 := by rw [div_le_iff₀ hn_pos]; linarith
    linarith
  set pt : ℕ → ℝ := fun i => a + (i : ℝ) * ((b - a) / n)
  have hpt_mem : ∀ i ≤ n, pt i ∈ Icc a b := by
    intro i hi
    constructor
    · dsimp [pt]
      have h0 : 0 ≤ (i : ℝ) * ((b - a) / n) := by positivity
      linarith
    · dsimp [pt]
      have hi' : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
      have hmul : (i : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) :=
        mul_le_mul_of_nonneg_right hi' (by positivity)
      rw [mul_div_cancel₀ (b - a) (ne_of_gt hn_pos)] at hmul
      linarith
  have hpt0 : pt 0 = a := by simp [pt]
  have hptn : pt n = b := by simp [pt, mul_div_cancel₀ (b - a) (ne_of_gt hn_pos)]
  have htele : @inner ℝ Vec2 _ (calibQ γ p (h b)) (μ.r b) -
      @inner ℝ Vec2 _ (calibQ γ p (h a)) (μ.r a) =
      ∑ i ∈ Finset.range n,
        (@inner ℝ Vec2 _ (calibQ γ p (h (pt i))) (μ.r (pt (i + 1)) - μ.r (pt i)) +
         @inner ℝ Vec2 _ (calibQ γ p (h (pt (i + 1))) - calibQ γ p (h (pt i))) (μ.r (pt (i + 1)))) := by
    have hsum := Finset.sum_range_sub (fun i => @inner ℝ Vec2 _ (calibQ γ p (h (pt i))) (μ.r (pt i))) n
    rw [hpt0, hptn] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sub_right, inner_sub_left]; ring
  have hsum_rhs : ∫ t in a..b, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) =
      ∑ i ∈ Finset.range n, ∫ t in pt i..pt (i + 1), @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · rw [hpt0, hptn]
    · intro i hi
      exact hint_qvr.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (le_of_lt hab_lt)]; exact hpt_mem i (le_of_lt hi))
        (by rw [uIcc_of_le (le_of_lt hab_lt)]; exact hpt_mem (i + 1) hi))
  have hsum_c : I_c = ∑ i ∈ Finset.range n, ∫ w in (h (pt i))..(h (pt (i + 1))), calibC γ p w := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · rw [hpt0, hptn]
    · intro i _
      exact (continuous_calibC γ hp).intervalIntegrable _ _
  have hterm : ∀ i ∈ Finset.range n,
      @inner ℝ Vec2 _ (calibQ γ p (h (pt i))) (μ.r (pt (i + 1)) - μ.r (pt i)) +
      @inner ℝ Vec2 _ (calibQ γ p (h (pt (i + 1))) - calibQ γ p (h (pt i))) (μ.r (pt (i + 1))) +
      (m - (Rr + 1) * ((b - a) / n)) * ∫ w in (h (pt i))..(h (pt (i + 1))), calibC γ p w ≤
      (∫ t in pt i..pt (i + 1), @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) +
        ε₁ * ((b - a) / n) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hti := hpt_mem i (le_of_lt hi_lt)
    have hti1 := hpt_mem (i + 1) hi_lt
    have hti_T : pt i ∈ Icc 0 T := ⟨le_trans ha.1 hti.1, le_trans hti.2 hb.2⟩
    have hti1_T : pt (i + 1) ∈ Icc 0 T := ⟨le_trans ha.1 hti1.1, le_trans hti1.2 hb.2⟩
    have hdiff_pt : pt (i + 1) - pt i = (b - a) / n := by dsimp [pt]; push_cast; ring
    have hle_pt : pt i ≤ pt (i + 1) := by linarith [show 0 < (b - a) / n by positivity]
    have hpart2 := calibration_step_part2 μ γ hcls hp hti_T hti1_T hle_pt
      (fun s hs => hm s ⟨le_trans hti.1 hs.1, le_trans hs.2 hti1.2⟩) (hr_le_Rr _ hti1_T)
    rw [hdiff_pt] at hpart2
    -- Part 1
    have hpart1 := calibration_step_part1 μ γ hp hti_T hti1_T hle_pt (le_of_lt hε₁_pos) (fun u hu => by
      have hu_ab : u ∈ Icc a b := ⟨le_trans hti.1 hu.1, le_trans hu.2 hti1.2⟩
      have hdist : dist (pt i) u < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2, hdiff_pt, hstep_lt1]
      exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ (pt i) hti u hu_ab hdist))
    rw [hdiff_pt] at hpart1
    linarith
  have hsum_ineq := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib] at htele
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_ineq
  rw [← htele, ← hsum_c, ← hsum_rhs] at hsum_ineq
  have hε1_eq : ε₁ * ((n : ℝ) * ((b - a) / n)) = ε / 2 := by
    dsimp [ε₁]; field_simp [ne_of_gt hn_pos, ne_of_gt (sub_pos.mpr hab_lt)]
  rw [hε1_eq] at hsum_ineq
  linarith

/-- **Lemma 2 (Simultaneous shortest paths, `lem:calibration`)** for `‖p‖ < 1`. -/
private lemma calibration_lower_bound_lt_one
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1) :
    ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) ≤ ∫ t in (0 : ℝ)..T, fp p (μ.vr t) := by
  have hsub := calibration_subinterval_le μ γ hcls hp ⟨le_refl 0, μ.hT⟩ ⟨μ.hT, le_refl T⟩ μ.hT
    (fun t ht => μ.r_sep ht)
  rw [clippedMax_zero, clippedMax_end μ γ hcls, μ.r_zero, μ.r_end, ← hcls.1, ← hcls.2.1, one_mul,
    ← refPath_integral_eq_calib γ hp] at hsub
  have hint_qvr := intervalIntegrable_inner_calibQ_vr μ γ hp ⟨le_refl 0, μ.hT⟩ ⟨μ.hT, le_refl T⟩ μ.hT
  have hle2 : ∫ t in (0 : ℝ)..T, @inner ℝ Vec2 _ (calibQ γ p (clippedMax μ γ t)) (μ.vr t) ≤
      ∫ t in (0 : ℝ)..T, fp p (μ.vr t) := by
    apply intervalIntegral.integral_mono_on μ.hT hint_qvr (intervalIntegrable_fp_vr μ (le_of_lt hp))
    intro t _
    exact inner_calibQ_le_fp γ hp _ _
  exact le_trans hsub hle2

/-- **Lemma 2 (Simultaneous shortest paths, `lem:calibration`)** for ALL `‖p‖ ≤ 1`. -/
theorem calibration_lower_bound
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ ≤ 1) :
    ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) ≤ ∫ t in (0 : ℝ)..T, fp p (μ.vr t) := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact calibration_lower_bound_lt_one μ γ hcls hlt
  · set seq : ℕ → Vec2 := fun n => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • p
    have hseq_norm : ∀ n : ℕ, ‖seq n‖ < 1 := by
      intro n
      have hc_pos : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hc_lt : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, heq, mul_one]
      exact hc_lt
    have hseq_tendsto : Tendsto seq atTop (𝓝 p) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n => ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      simpa [seq, one_div] using h1.smul (tendsto_const_nhds (x := p))
    have hLHS : Tendsto (fun n => ∫ s in (0 : ℝ)..γ.totalLen, fp (seq n) (γ.eVec s))
        atTop (𝓝 (∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun n s => fp (seq n) (γ.eVec s)) (f := fun s => fp p (γ.eVec s))
        (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n => ?_
        exact ((continuous_fp_right (seq n)).comp γ.continuous_eVec).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg _ _)]
        calc fp (seq n) (γ.eVec s) ≤ ‖γ.eVec s‖ := fp_le_norm (le_of_lt (hseq_norm n)) _
          _ = 1 := γ.norm_eVec s
      · refine Eventually.of_forall fun s _ => ?_
        exact ((continuous_fp_left (γ.eVec s)).tendsto p).comp hseq_tendsto
    have hRHS : Tendsto (fun n => ∫ t in (0 : ℝ)..T, fp (seq n) (μ.vr t))
        atTop (𝓝 (∫ t in (0 : ℝ)..T, fp p (μ.vr t))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun n t => fp (seq n) (μ.vr t)) (f := fun t => fp p (μ.vr t))
        (fun t => ‖μ.vr t‖) ?_ ?_ μ.int_vr.norm ?_
      · refine Eventually.of_forall fun n => ?_
        have hvr_m : AEStronglyMeasurable μ.vr (volume.restrict (uIoc 0 T)) := by
          rw [uIoc_of_le μ.hT]; exact μ.int_vr.1.aestronglyMeasurable
        exact (continuous_fp_right (seq n)).comp_aestronglyMeasurable hvr_m
      · refine Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg _ _)]
        exact fp_le_norm (le_of_lt (hseq_norm n)) _
      · refine Eventually.of_forall fun t _ => ?_
        exact ((continuous_fp_left (μ.vr t)).tendsto p).comp hseq_tendsto
    exact le_of_tendsto_of_tendsto hLHS hRHS
      (Eventually.of_forall fun n => calibration_lower_bound_lt_one μ γ hcls (hseq_norm n))


/-! ### Lemma 2 Equality Rigidity (`‖p‖ < 1`) -/

/-- Under equality in Lemma 2 (`‖p‖ < 1`), the relative velocity aligns with `frameE (h t)` a.e. -/
private lemma calibration_eq_vr_ae
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    (heq : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) = ∫ t in (0 : ℝ)..T, fp p (μ.vr t)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      μ.vr t = ‖μ.vr t‖ • frameE γ.r₀ γ.η (clippedMax μ γ t) := by
  set h := clippedMax μ γ
  have hsub := calibration_subinterval_le μ γ hcls hp ⟨le_refl 0, μ.hT⟩ ⟨μ.hT, le_refl T⟩ μ.hT
    (fun t ht => μ.r_sep ht)
  rw [clippedMax_zero, clippedMax_end μ γ hcls, μ.r_zero, μ.r_end, ← hcls.1, ← hcls.2.1, one_mul,
    ← refPath_integral_eq_calib γ hp] at hsub
  have hint_qvr := intervalIntegrable_inner_calibQ_vr μ γ hp ⟨le_refl 0, μ.hT⟩ ⟨μ.hT, le_refl T⟩ μ.hT
  have hint_fp := intervalIntegrable_fp_vr μ (le_of_lt hp)
  have hle2 : ∫ t in (0 : ℝ)..T, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) ≤
      ∫ t in (0 : ℝ)..T, fp p (μ.vr t) :=
    intervalIntegral.integral_mono_on μ.hT hint_qvr hint_fp (fun t _ => inner_calibQ_le_fp γ hp _ _)
  have hint_diff_zero : ∫ t in (0 : ℝ)..T,
      (fp p (μ.vr t) - @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) = 0 := by
    rw [intervalIntegral.integral_sub hint_fp hint_qvr]
    linarith
  rw [intervalIntegral.integral_of_le μ.hT] at hint_diff_zero
  have hdiff_int : IntegrableOn (fun t => fp p (μ.vr t) - @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t))
      (Ioc 0 T) volume :=
    (hint_fp.sub hint_qvr).1
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)]
      fun t => fp p (μ.vr t) - @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) :=
    Eventually.of_forall fun t => sub_nonneg.mpr (inner_calibQ_le_fp γ hp _ _)
  have hae_zero : (fun t => fp p (μ.vr t) - @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hint_diff_zero
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae_zero
  filter_upwards [hae_zero] with t ht
  have hinner_eq : @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) = fp p (μ.vr t) := by
    have : fp p (μ.vr t) - @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) = 0 := ht
    linarith
  obtain ⟨a, ha, hvr_eq⟩ := (inner_calibQ_eq_fp_iff γ hp (h t) (μ.vr t)).mp hinner_eq
  have ha_eq : ‖μ.vr t‖ = a := by
    rw [hvr_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_frameE γ.r0_ne_zero γ.hη, mul_one]
  rw [ha_eq]
  exact hvr_eq

/-- Under equality in Lemma 2 (`‖p‖ < 1`), `clippedMax μ γ` is constant on any closed subinterval
where `‖μ.r t‖ ≥ m > 1`. -/
private lemma calibration_eq_h_const_of_norm_ge
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    (heq : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) = ∫ t in (0 : ℝ)..T, fp p (μ.vr t))
    {a b m : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) (hm1 : 1 < m)
    (hm : ∀ t ∈ Icc a b, m ≤ ‖μ.r t‖) :
    clippedMax μ γ a = clippedMax μ γ b := by
  set h := clippedMax μ γ
  have h1 := calibration_subinterval_le μ γ hcls hp ⟨le_refl 0, μ.hT⟩ ha ha.1
    (fun t ht => μ.r_sep ⟨ht.1, le_trans ht.2 ha.2⟩)
  have h2 := calibration_subinterval_le μ γ hcls hp ha hb hab hm
  have h3 := calibration_subinterval_le μ γ hcls hp hb ⟨μ.hT, le_refl T⟩ hb.2
    (fun t ht => μ.r_sep ⟨le_trans hb.1 ht.1, ht.2⟩)
  have hint_q0a := intervalIntegrable_inner_calibQ_vr μ γ hp ⟨le_refl 0, μ.hT⟩ ha ha.1
  have hint_qab := intervalIntegrable_inner_calibQ_vr μ γ hp ha hb hab
  have hint_qbT := intervalIntegrable_inner_calibQ_vr μ γ hp hb ⟨μ.hT, le_refl T⟩ hb.2
  have hint_q0b := intervalIntegrable_inner_calibQ_vr μ γ hp ⟨le_refl 0, μ.hT⟩ hb hb.1
  have hrhs_sum :
      (∫ t in (0 : ℝ)..a, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) +
      (∫ t in a..b, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) +
      (∫ t in b..T, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t)) =
      ∫ t in (0 : ℝ)..T, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_q0a hint_qab,
        intervalIntegral.integral_add_adjacent_intervals hint_q0b hint_qbT]
  have hint_c : ∀ x y : ℝ, IntervalIntegrable (calibC γ p) volume x y :=
    fun x y => (continuous_calibC γ hp).intervalIntegrable x y
  have hc_sum :
      (∫ w in (h 0)..(h a), calibC γ p w) +
      (∫ w in (h a)..(h b), calibC γ p w) +
      (∫ w in (h b)..(h T), calibC γ p w) =
      ∫ w in (h 0)..(h T), calibC γ p w := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_c _ _) (hint_c _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint_c _ _) (hint_c _ _)]
  have hint_qvr := intervalIntegrable_inner_calibQ_vr μ γ hp ⟨le_refl 0, μ.hT⟩ ⟨μ.hT, le_refl T⟩ μ.hT
  have hle_rhs : ∫ t in (0 : ℝ)..T, @inner ℝ Vec2 _ (calibQ γ p (h t)) (μ.vr t) ≤
      ∫ t in (0 : ℝ)..T, fp p (μ.vr t) :=
    intervalIntegral.integral_mono_on μ.hT hint_qvr (intervalIntegrable_fp_vr μ (le_of_lt hp))
      (fun t _ => inner_calibQ_le_fp γ hp _ _)
  have href := refPath_integral_eq_calib γ hp
  rw [← clippedMax_zero μ γ, ← clippedMax_end μ γ hcls, hcls.1, hcls.2.1, ← μ.r_zero, ← μ.r_end] at href
  have hmul_le : (m - 1) * ∫ w in (h a)..(h b), calibC γ p w ≤ 0 := by
    linarith
  have hc_le_zero : ∫ w in (h a)..(h b), calibC γ p w ≤ 0 := by
    nlinarith
  have hle_ab : h a ≤ h b := clippedMax_monotone μ γ ha hb hab
  rcases eq_or_lt_of_le hle_ab with heq_ab | hlt_ab
  · exact heq_ab
  · exfalso
    have hc_pos : 0 < ∫ w in (h a)..(h b), calibC γ p w :=
      intervalIntegral.integral_pos hlt_ab (continuous_calibC γ hp).continuousOn
        (fun w _ => le_of_lt (calibC_pos γ hp w))
        ⟨h a, ⟨le_refl _, le_of_lt hlt_ab⟩, calibC_pos γ hp (h a)⟩
    linarith

/-- Under equality in Lemma 2 (`‖p‖ < 1`), `clippedMax μ γ` is constant on `[u, v]` whenever
`1 < ‖μ.r t‖` on `(u, v)`. -/
private lemma calibration_eq_h_const_on_open_gt_one
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    (heq : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) = ∫ t in (0 : ℝ)..T, fp p (μ.vr t))
    {u v : ℝ} (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (huv : u < v)
    (hgt : ∀ t ∈ Ioo u v, 1 < ‖μ.r t‖) :
    ∀ t ∈ Icc u v, clippedMax μ γ t = clippedMax μ γ u := by
  set h := clippedMax μ γ
  have h_open_eq : ∀ a b : ℝ, a ∈ Ioo u v → b ∈ Ioo u v → a ≤ b → h a = h b := by
    intro a b ha hb hab
    have hab_sub : Icc a b ⊆ Icc 0 T :=
      fun t ht => ⟨le_trans hu.1 (le_trans (le_of_lt ha.1) ht.1),
                   le_trans ht.2 (le_trans (le_of_lt hb.2) hv.2)⟩
    have hcont : ContinuousOn (fun t => ‖μ.r t‖) (Icc a b) :=
      (μ.r_continuousOn.mono hab_sub).norm
    obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hcont
    have ht_min_open : t_min ∈ Ioo u v :=
      ⟨lt_of_lt_of_le ha.1 ht_min_mem.1, lt_of_le_of_lt ht_min_mem.2 hb.2⟩
    exact calibration_eq_h_const_of_norm_ge μ γ hcls hp heq
      (hab_sub (left_mem_Icc.mpr hab)) (hab_sub (right_mem_Icc.mpr hab)) hab
      (hgt t_min ht_min_open) (fun t ht => ht_min ht)
  -- Pick midpoint `c ∈ Ioo u v`; then `h t = h c` on `Ioo u v`, hence by continuity on `Icc u v`.
  let c := (u + v) / 2
  have hc_mem : c ∈ Ioo u v := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have h_eq_c_open : ∀ t ∈ Ioo u v, h t = h c := by
    intro t ht
    rcases le_total t c with hle | hle
    · exact h_open_eq t c ht hc_mem hle
    · exact (h_open_eq c t hc_mem ht hle).symm
  have hcont_h : ContinuousOn h (Icc u v) :=
    (clippedMax_continuousOn μ γ).mono (fun t ht => ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩)
  have h_eq_c_closed : ∀ t ∈ Icc u v, h t = h c := by
    intro t ht
    have ht_cl : t ∈ closure (Ioo u v) := by
      rw [closure_Ioo (ne_of_lt huv)]; exact ht
    have hlim_sub : Tendsto h (𝓝[Ioo u v] t) (𝓝 (h t)) :=
      (hcont_h t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
    have hlim_const : Tendsto h (𝓝[Ioo u v] t) (𝓝 (h c)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (h_eq_c_open x hx).symm
    have : (𝓝[Ioo u v] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
    exact tendsto_nhds_unique hlim_sub hlim_const
  intro t ht
  rw [h_eq_c_closed t ht, h_eq_c_closed u (left_mem_Icc.mpr (le_of_lt huv))]

/-- On any interval where `clippedMax μ γ` is constant `w₀`, `μ.r` moves strictly along `frameE w₀`. -/
private lemma calibration_eq_r_diff_of_h_const
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath)
    (hvr_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      μ.vr t = ‖μ.vr t‖ • frameE γ.r₀ γ.η (clippedMax μ γ t))
    {a b w₀ : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b)
    (hconst : ∀ t ∈ Icc a b, clippedMax μ γ t = w₀) :
    μ.r b - μ.r a = (∫ u in a..b, ‖μ.vr u‖) • frameE γ.r₀ γ.η w₀ := by
  have hint_ab : IntervalIntegrable μ.vr volume a b :=
    μ.int_vr.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ha)
      (by rw [uIcc_of_le μ.hT]; exact hb))
  have hr_diff : μ.r b - μ.r a = ∫ u in a..b, μ.vr u := by
    rw [μ.r_eq hb, μ.r_eq ha, add_sub_add_left_eq_sub]
    have h1 := μ.int_vr.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ha))
    exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 hint_ab)).symm
  rw [hr_diff]
  have hae_ab : ∀ᵐ u ∂volume, u ∈ uIoc a b → μ.vr u = ‖μ.vr u‖ • frameE γ.r₀ γ.η w₀ := by
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hvr_ae
    filter_upwards [h'] with u hu hmem
    rw [uIoc_of_le hab] at hmem
    have hu_ab : u ∈ Icc a b := ⟨le_of_lt hmem.1, hmem.2⟩
    have hu_T : u ∈ Icc 0 T := ⟨le_trans ha.1 hu_ab.1, le_trans hu_ab.2 hb.2⟩
    conv_lhs => rw [hu hu_T, hconst u hu_ab]
  rw [intervalIntegral.integral_congr_ae hae_ab, intervalIntegral.integral_smul_const]

/-- **Lemma 2 Equality Rigidity (`‖p‖ < 1`)**: if an admissible motion achieves the calibration lower
bound for some `‖p‖ < 1`, then it is a monotone continuous reparameterization of `γ.pos` with
velocity a.e. nonnegatively aligned with `γ.eVec`. -/
theorem calibration_eq_rigidity
    {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ} (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    (γ : RefPath) (hcls : InWindingClass μ γ)
    {p : Vec2} (hp : ‖p‖ < 1)
    (heq : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) = ∫ t in (0 : ℝ)..T, fp p (μ.vr t)) :
    ∃ s : ℝ → ℝ, MonotoneOn s (Set.Icc 0 T) ∧ ContinuousOn s (Set.Icc 0 T) ∧
      s 0 = 0 ∧ s T = γ.totalLen ∧
      (∀ t ∈ Set.Icc 0 T, μ.r t = γ.pos (s t)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∃ a ≥ (0 : ℝ), μ.vr t = a • γ.eVec (s t)) := by
  set h := clippedMax μ γ
  set θ := polarAngle μ γ.η
  set s : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ‖μ.vr u‖
  have hvr_ae := calibration_eq_vr_ae μ γ hcls hp heq
  -- Basic properties of `s`
  have hs_zero : s 0 = 0 := intervalIntegral.integral_same
  have hs_diff : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → s b - s a = ∫ u in a..b, ‖μ.vr u‖ := by
    intro a b ha hb
    have h1 : IntervalIntegrable (fun u => ‖μ.vr u‖) volume 0 a :=
      μ.int_vr.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ha))
    have h2 : IntervalIntegrable (fun u => ‖μ.vr u‖) volume a b :=
      μ.int_vr.norm.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ha)
        (by rw [uIcc_of_le μ.hT]; exact hb))
    exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
  have hs_mono : MonotoneOn s (Icc 0 T) := by
    intro a ha b hb hab
    have hnn : 0 ≤ ∫ u in a..b, ‖μ.vr u‖ :=
      intervalIntegral.integral_nonneg hab (fun u _ => norm_nonneg _)
    linarith [hs_diff ha hb]
  have hs_lip : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → |s b - s a| ≤ |b - a| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (s b), abs_sub_comm b]; exact this hb ha (le_of_not_ge hab)
    rw [hs_diff ha hb, abs_of_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have hle_ae : (fun u => ‖μ.vr u‖) ≤ᵐ[volume.restrict (Icc a b)] fun _ => (1 : ℝ) := by
      have h' := (ae_restrict_iff' measurableSet_Icc).mp μ.norm_vr_le_one
      change ∀ᵐ u ∂(volume.restrict (Icc a b)), ‖μ.vr u‖ ≤ 1
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h'] with u hu hmem
      exact hu ⟨le_trans ha.1 hmem.1, le_trans hmem.2 hb.2⟩
    have hle := intervalIntegral.integral_mono_ae_restrict hab
      (μ.int_vr.norm.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ha)
        (by rw [uIcc_of_le μ.hT]; exact hb)))
      intervalIntegrable_const hle_ae
    simpa [smul_eq_mul] using hle
  have hs_cont : ContinuousOn s (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact lt_of_le_of_lt (hs_lip hx hy) hdist
  -- Transition times `t_a` and `t_b`
  set S_a : Set ℝ := {t ∈ Icc 0 T | h t = alpha γ.r₀}
  set t_a : ℝ := sSup S_a
  have hSa_ne : S_a.Nonempty := ⟨0, ⟨⟨le_refl 0, μ.hT⟩, clippedMax_zero μ γ⟩⟩
  have hSa_bdd : BddAbove S_a := ⟨T, fun _ ht => ht.1.2⟩
  have hSa_closed : IsClosed S_a := by
    have hpre := (clippedMax_continuousOn μ γ).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := alpha γ.r₀))
    have hEq : S_a = Icc 0 T ∩ clippedMax μ γ ⁻¹' {alpha γ.r₀} := by ext t; simp [S_a, h]
    rw [hEq]; exact hpre
  have hta_mem_Sa : t_a ∈ S_a := hSa_closed.csSup_mem hSa_ne hSa_bdd
  have hta_T : t_a ∈ Icc 0 T := hta_mem_Sa.1
  have hta_val : h t_a = alpha γ.r₀ := hta_mem_Sa.2
  have hh_seg1 : ∀ t ∈ Icc 0 t_a, h t = alpha γ.r₀ := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨ht.1, le_trans ht.2 hta_T.2⟩
    have h1 := clippedMax_monotone μ γ ⟨le_refl 0, μ.hT⟩ ht_T ht.1
    have h2 := clippedMax_monotone μ γ ht_T hta_T ht.2
    rw [clippedMax_zero] at h1
    linarith [hta_val]
  have hh_gt_ta : ∀ t ∈ Ioc t_a T, alpha γ.r₀ < h t := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨le_trans hta_T.1 (le_of_lt ht.1), ht.2⟩
    have hge : alpha γ.r₀ ≤ h t := by
      rw [← hta_val]; exact clippedMax_monotone μ γ hta_T ht_T (le_of_lt ht.1)
    rcases eq_or_lt_of_le hge with heq_a | hlt_a
    · exfalso
      have hle_sup : t ≤ t_a := le_csSup hSa_bdd ⟨ht_T, heq_a.symm⟩
      linarith [ht.1]
    · exact hlt_a
  set S_b : Set ℝ := {t ∈ Icc 0 T | h t = γ.D - alpha γ.r₁}
  set t_b : ℝ := sInf S_b
  have hSb_ne : S_b.Nonempty := ⟨T, ⟨⟨μ.hT, le_refl T⟩, clippedMax_end μ γ hcls⟩⟩
  have hSb_bdd : BddBelow S_b := ⟨0, fun _ ht => ht.1.1⟩
  have hSb_closed : IsClosed S_b := by
    have hpre := (clippedMax_continuousOn μ γ).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := γ.D - alpha γ.r₁))
    have hEq : S_b = Icc 0 T ∩ clippedMax μ γ ⁻¹' {γ.D - alpha γ.r₁} := by ext t; simp [S_b, h]
    rw [hEq]; exact hpre
  have htb_mem_Sb : t_b ∈ S_b := hSb_closed.csInf_mem hSb_ne hSb_bdd
  have htb_T : t_b ∈ Icc 0 T := htb_mem_Sb.1
  have htb_val : h t_b = γ.D - alpha γ.r₁ := htb_mem_Sb.2
  have hh_seg3 : ∀ t ∈ Icc t_b T, h t = γ.D - alpha γ.r₁ := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨le_trans htb_T.1 ht.1, ht.2⟩
    have h1 := clippedMax_monotone μ γ htb_T ht_T ht.1
    have h2 := clippedMax_monotone μ γ ht_T ⟨μ.hT, le_refl T⟩ ht.2
    rw [clippedMax_end μ γ hcls] at h2
    linarith [htb_val]
  have hh_lt_tb : ∀ t ∈ Ico 0 t_b, h t < γ.D - alpha γ.r₁ := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨ht.1, le_trans (le_of_lt ht.2) htb_T.2⟩
    have hle : h t ≤ γ.D - alpha γ.r₁ := by
      rw [← htb_val]; exact clippedMax_monotone μ γ ht_T htb_T (le_of_lt ht.2)
    rcases eq_or_lt_of_le hle with heq_b | hlt_b
    · exfalso
      have hge_inf : t_b ≤ t := csInf_le hSb_bdd ⟨ht_T, heq_b⟩
      linarith [ht.2]
    · exact hlt_b
  have hta_lt_tb : t_a < t_b := by
    by_contra hge
    push Not at hge
    have hmono : h t_b ≤ h t_a := clippedMax_monotone μ γ htb_T hta_T hge
    rw [hta_val, htb_val] at hmono
    linarith [γ.harc]
  -- `‖μ.r t_a‖ = 1` and `‖μ.r t_b‖ = 1`
  have hnorm_ta : ‖μ.r t_a‖ = 1 := by
    have hge1 := μ.r_sep hta_T
    rcases eq_or_lt_of_le hge1 with heq1 | hgt1
    · exact heq1.symm
    · exfalso
      let m := (1 + ‖μ.r t_a‖) / 2
      have hm1 : 1 < m := by dsimp [m]; linarith
      have hm_lt : m < ‖μ.r t_a‖ := by dsimp [m]; linarith
      have hcont := μ.r_continuousOn.norm t_a hta_T
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (‖μ.r t_a‖ - m) (by linarith)
      set t' := min (t_a + δ / 2) t_b
      have ht'_gt : t_a < t' := lt_min (by linarith) hta_lt_tb
      have ht'_T : t' ∈ Icc 0 T := ⟨le_trans hta_T.1 (le_of_lt ht'_gt), le_trans (min_le_right _ _) htb_T.2⟩
      have hm_seg : ∀ t ∈ Icc t_a t', m ≤ ‖μ.r t‖ := by
        intro t ht
        have ht_T : t ∈ Icc 0 T := ⟨le_trans hta_T.1 ht.1, le_trans ht.2 ht'_T.2⟩
        have hd : dist t t_a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2, min_le_left (t_a + δ / 2) t_b]
        have hclose := hδ ht_T hd
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hconst := calibration_eq_h_const_of_norm_ge μ γ hcls hp heq hta_T ht'_T (le_of_lt ht'_gt) hm1 hm_seg
      have hgt_ta := hh_gt_ta t' ⟨ht'_gt, ht'_T.2⟩
      linarith [hta_val, hconst]
  have hnorm_tb : ‖μ.r t_b‖ = 1 := by
    have hge1 := μ.r_sep htb_T
    rcases eq_or_lt_of_le hge1 with heq1 | hgt1
    · exact heq1.symm
    · exfalso
      let m := (1 + ‖μ.r t_b‖) / 2
      have hm1 : 1 < m := by dsimp [m]; linarith
      have hcont := μ.r_continuousOn.norm t_b htb_T
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (‖μ.r t_b‖ - m) (by dsimp [m]; linarith)
      set t' := max (t_b - δ / 2) t_a
      have ht'_lt : t' < t_b := max_lt (by linarith) hta_lt_tb
      have ht'_T : t' ∈ Icc 0 T := ⟨le_trans hta_T.1 (le_max_right _ _), le_trans (le_of_lt ht'_lt) htb_T.2⟩
      have hm_seg : ∀ t ∈ Icc t' t_b, m ≤ ‖μ.r t‖ := by
        intro t ht
        have ht_T : t ∈ Icc 0 T := ⟨le_trans ht'_T.1 ht.1, le_trans ht.2 htb_T.2⟩
        have hd : dist t t_b < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1, le_max_left (t_b - δ / 2) t_a]
        have hclose := hδ ht_T hd
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hconst := calibration_eq_h_const_of_norm_ge μ γ hcls hp heq ht'_T htb_T (le_of_lt ht'_lt) hm1 hm_seg
      have hlt_tb := hh_lt_tb t' ⟨ht'_T.1, ht'_lt⟩
      linarith [htb_val, hconst]
  -- Segment 1 (`[0, t_a]`): `s t_a = γ.l0` and `μ.r t = γ.r₀ + s t • frameE α₀`
  have hr_seg1 : ∀ t ∈ Icc 0 t_a, μ.r t = γ.r₀ + s t • frameE γ.r₀ γ.η (alpha γ.r₀) := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨ht.1, le_trans ht.2 hta_T.2⟩
    have hd := calibration_eq_r_diff_of_h_const μ γ hvr_ae ⟨le_refl 0, μ.hT⟩ ht_T ht.1
      (fun u hu => hh_seg1 u ⟨hu.1, le_trans hu.2 ht.2⟩)
    rw [μ.r_zero, ← hcls.1] at hd
    exact eq_add_of_sub_eq' hd
  have hs_ta : s t_a = γ.l0 := by
    have hrta := hr_seg1 t_a ⟨hta_T.1, le_refl t_a⟩
    have harm := r0_add_armLen_frameE γ.h0 γ.hη
    have hdecomp : μ.r t_a = frameN γ.r₀ γ.η (alpha γ.r₀) +
        (s t_a - γ.l0) • frameE γ.r₀ γ.η (alpha γ.r₀) := by
      rw [hrta, ← harm]; unfold RefPath.l0; module
    have hnorm_sq : ‖μ.r t_a‖ ^ 2 = 1 + (s t_a - γ.l0) ^ 2 := by
      rw [hdecomp, norm_add_sq_real, norm_frameN γ.r0_ne_zero, norm_smul, Real.norm_eq_abs,
        norm_frameE γ.r0_ne_zero γ.hη, mul_one, sq_abs, inner_smul_right,
        inner_frameN_frameE]
      ring
    rw [hnorm_ta] at hnorm_sq
    nlinarith
  -- Segment 3 (`[t_b, T]`): `s T - s t_b = γ.l1` and `μ.r t = γ.r₁ - (s T - s t) • frameE (D - α₁)`
  have hr_seg3 : ∀ t ∈ Icc t_b T, μ.r t = γ.r₁ - (s T - s t) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨le_trans htb_T.1 ht.1, ht.2⟩
    have hd := calibration_eq_r_diff_of_h_const μ γ hvr_ae ht_T ⟨μ.hT, le_refl T⟩ ht.2
      (fun u hu => hh_seg3 u ⟨le_trans ht.1 hu.1, hu.2⟩)
    rw [μ.r_end, ← hcls.2.1, ← hs_diff ht_T ⟨μ.hT, le_refl T⟩] at hd
    exact (sub_eq_of_eq_add' (eq_add_of_sub_eq hd)).symm
  have hs_seg3_len : s T - s t_b = γ.l1 := by
    have hrtb := hr_seg3 t_b ⟨le_refl t_b, htb_T.2⟩
    have harm := frameN_add_armLen_frameE_end γ.h1 γ.hη γ.hD
    have hdecomp : μ.r t_b = frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
        (γ.l1 - (s T - s t_b)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
      rw [hrtb]; conv_lhs => arg 1; rw [← harm]
      unfold RefPath.l1; module
    have hnorm_sq : ‖μ.r t_b‖ ^ 2 = 1 + (γ.l1 - (s T - s t_b)) ^ 2 := by
      rw [hdecomp, norm_add_sq_real, norm_frameN γ.r0_ne_zero, norm_smul, Real.norm_eq_abs,
        norm_frameE γ.r0_ne_zero γ.hη, mul_one, sq_abs, inner_smul_right,
        inner_frameN_frameE]
      ring
    rw [hnorm_tb] at hnorm_sq
    nlinarith
  -- Segment 2 (`[t_a, t_b]`): `‖μ.r t‖ = 1` everywhere
  have hnorm_seg2 : ∀ t ∈ Icc t_a t_b, ‖μ.r t‖ = 1 := by
    intro t₀ ht₀
    have ht₀_T : t₀ ∈ Icc 0 T := ⟨le_trans hta_T.1 ht₀.1, le_trans ht₀.2 htb_T.2⟩
    rcases eq_or_lt_of_le (μ.r_sep ht₀_T) with heq1 | hgt1
    · exact heq1.symm
    · exfalso
      have ht₀_gt : t_a < t₀ := lt_of_le_of_ne ht₀.1 (fun heq_a => by rw [← heq_a, hnorm_ta] at hgt1; exact lt_irrefl _ hgt1)
      have ht₀_lt : t₀ < t_b := lt_of_le_of_ne ht₀.2 (fun heq_b => by rw [heq_b, hnorm_tb] at hgt1; exact lt_irrefl _ hgt1)
      set U := {t ∈ Icc t_a t₀ | ‖μ.r t‖ = 1}
      set V := {t ∈ Icc t₀ t_b | ‖μ.r t‖ = 1}
      set u := sSup U
      set v := sInf V
      have hU_ne : U.Nonempty := ⟨t_a, ⟨⟨le_refl _, le_of_lt ht₀_gt⟩, hnorm_ta⟩⟩
      have hU_bdd : BddAbove U := ⟨t₀, fun _ hx => hx.1.2⟩
      have hU_cl : IsClosed U := by
        have hcont_u : ContinuousOn (fun t => ‖μ.r t‖) (Icc t_a t₀) :=
          (μ.r_continuousOn.mono (fun t (ht : t ∈ Icc t_a t₀) => ⟨le_trans hta_T.1 ht.1, le_trans ht.2 ht₀_T.2⟩)).norm
        have hEq : U = Icc t_a t₀ ∩ (fun t => ‖μ.r t‖) ⁻¹' {1} := by ext t; simp [U]
        rw [hEq]; exact hcont_u.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (1 : ℝ)))
      have hu_mem : u ∈ U := hU_cl.csSup_mem hU_ne hU_bdd
      have hu_lt : u < t₀ := lt_of_le_of_ne hu_mem.1.2 (fun heq_u => by rw [heq_u] at hu_mem; linarith [hu_mem.2])
      have hV_ne : V.Nonempty := ⟨t_b, ⟨⟨le_of_lt ht₀_lt, le_refl _⟩, hnorm_tb⟩⟩
      have hV_bdd : BddBelow V := ⟨t₀, fun _ hx => hx.1.1⟩
      have hV_cl : IsClosed V := by
        have hcont_v : ContinuousOn (fun t => ‖μ.r t‖) (Icc t₀ t_b) :=
          (μ.r_continuousOn.mono (fun t (ht : t ∈ Icc t₀ t_b) => ⟨le_trans ht₀_T.1 ht.1, le_trans ht.2 htb_T.2⟩)).norm
        have hEq : V = Icc t₀ t_b ∩ (fun t => ‖μ.r t‖) ⁻¹' {1} := by ext t; simp [V]
        rw [hEq]; exact hcont_v.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (1 : ℝ)))
      have hv_mem : v ∈ V := hV_cl.csInf_mem hV_ne hV_bdd
      have hv_gt : t₀ < v := lt_of_le_of_ne hv_mem.1.1 (fun heq_v => by rw [← heq_v] at hv_mem; linarith [hv_mem.2])
      have hu_T : u ∈ Icc 0 T := ⟨le_trans hta_T.1 hu_mem.1.1, le_trans hu_mem.1.2 ht₀_T.2⟩
      have hv_T : v ∈ Icc 0 T := ⟨le_trans ht₀_T.1 hv_mem.1.1, le_trans hv_mem.1.2 htb_T.2⟩
      have hgt_uv : ∀ t ∈ Ioo u v, 1 < ‖μ.r t‖ := by
        intro t ht
        have ht_T : t ∈ Icc 0 T := ⟨le_trans hu_T.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hv_T.2⟩
        rcases eq_or_lt_of_le (μ.r_sep ht_T) with heq1 | hlt1
        · exfalso
          rcases le_total t t₀ with hle | hle
          · have : t ≤ u := le_csSup hU_bdd ⟨⟨le_trans hu_mem.1.1 (le_of_lt ht.1), hle⟩, heq1.symm⟩
            linarith [ht.1]
          · have : v ≤ t := csInf_le hV_bdd ⟨⟨hle, le_trans (le_of_lt ht.2) hv_mem.1.2⟩, heq1.symm⟩
            linarith [ht.2]
        · exact hlt1
      have hh_uv := calibration_eq_h_const_on_open_gt_one μ γ hcls hp heq hu_T hv_T (lt_trans hu_lt hv_gt) hgt_uv
      have hd1 := calibration_eq_r_diff_of_h_const μ γ hvr_ae hu_T ht₀_T (le_of_lt hu_lt)
        (fun t ht => hh_uv t ⟨ht.1, le_trans ht.2 (le_of_lt hv_gt)⟩)
      have hd2 := calibration_eq_r_diff_of_h_const μ γ hvr_ae hu_T hv_T (le_of_lt (lt_trans hu_lt hv_gt)) hh_uv
      rw [← hs_diff hu_T ht₀_T] at hd1
      rw [← hs_diff hu_T hv_T] at hd2
      have hs1_nn : 0 ≤ s t₀ - s u := sub_nonneg.mpr (hs_mono hu_T ht₀_T (le_of_lt hu_lt))
      have hs2_ge : s t₀ - s u ≤ s v - s u := sub_le_sub_right (hs_mono ht₀_T hv_T (le_of_lt hv_gt)) _
      rcases eq_or_lt_of_le (le_trans hs1_nn hs2_ge) with hs_zero_uv | hs_pos_uv
      · have : s t₀ - s u = 0 := by linarith
        rw [this, zero_smul] at hd1
        have hreq : μ.r t₀ = μ.r u := sub_eq_zero.mp hd1
        rw [hreq, hu_mem.2] at hgt1
        exact lt_irrefl _ hgt1
      · set lam := (s t₀ - s u) / (s v - s u)
        have hlam0 : 0 ≤ lam := div_nonneg hs1_nn (le_of_lt hs_pos_uv)
        have hlam1 : lam ≤ 1 := (div_le_one hs_pos_uv).mpr hs2_ge
        have hconv : μ.r t₀ = (1 - lam) • μ.r u + lam • μ.r v := by
          have h1 : μ.r t₀ = μ.r u + (s t₀ - s u) • frameE γ.r₀ γ.η (h u) := eq_add_of_sub_eq' hd1
          have h2 : μ.r v = μ.r u + (s v - s u) • frameE γ.r₀ γ.η (h u) := eq_add_of_sub_eq' hd2
          have hmul : lam * (s v - s u) = s t₀ - s u := div_mul_cancel₀ _ (ne_of_gt hs_pos_uv)
          rw [h1, h2, smul_add, smul_smul, hmul]
          module
        have hnorm_le : ‖μ.r t₀‖ ≤ 1 := by
          calc ‖μ.r t₀‖ = ‖(1 - lam) • μ.r u + lam • μ.r v‖ := by rw [hconv]
            _ ≤ ‖(1 - lam) • μ.r u‖ + ‖lam • μ.r v‖ := norm_add_le _ _
            _ = (1 - lam) * ‖μ.r u‖ + lam * ‖μ.r v‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
            _ = 1 := by rw [hu_mem.2, hv_mem.2]; ring
        linarith
  -- Segment 2 (`[t_a, t_b]`): `θ t = h t` everywhere
  have hθ_le_h_seg2 : ∀ t ∈ Icc t_a t_b, θ t ≤ h t := by
    have h_ico : ∀ t ∈ Ico t_a t_b, θ t ≤ h t := by
      intro t ht
      have ht_T : t ∈ Icc 0 T := ⟨le_trans hta_T.1 ht.1, le_trans (le_of_lt ht.2) htb_T.2⟩
      have hlt := hh_lt_tb t ⟨ht_T.1, ht.2⟩
      have hmin : h t = max (alpha γ.r₀) (sSup (θ '' Icc 0 t)) := by
        unfold h clippedMax at hlt ⊢
        exact min_eq_right (le_of_not_gt fun hgt => by
          have : min (γ.D - alpha γ.r₁) (max (alpha γ.r₀) (sSup (θ '' Icc 0 t))) = γ.D - alpha γ.r₁ :=
            min_eq_left (le_of_lt hgt)
          linarith)
      rw [hmin]
      exact le_trans (le_csSup (bddAbove_polarAngle_image μ γ.η ht_T) ⟨t, ⟨ht_T.1, le_refl t⟩, rfl⟩)
        (le_max_right _ _)
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hcont_diff : ContinuousOn (fun x => h x - θ x) (Icc t_a t_b) :=
        ((clippedMax_continuousOn μ γ).sub (polarAngle_continuousOn μ γ.η)).mono
          (fun x hx => ⟨le_trans hta_T.1 hx.1, le_trans hx.2 htb_T.2⟩)
      have hlim : Tendsto (fun x => h x - θ x) (𝓝[Ico t_a t_b] t_b) (𝓝 (h t_b - θ t_b)) :=
        (hcont_diff t_b (right_mem_Icc.mpr (le_of_lt hta_lt_tb))).mono_left
          (nhdsWithin_mono t_b Ico_subset_Icc_self)
      have htb_cl : t_b ∈ closure (Ico t_a t_b) := by
        rw [closure_Ico (ne_of_lt hta_lt_tb)]; exact right_mem_Icc.mpr (le_of_lt hta_lt_tb)
      have : (𝓝[Ico t_a t_b] t_b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp htb_cl
      have hnn : 0 ≤ h t_b - θ t_b :=
        ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with x hx; linarith [h_ico x hx])
      linarith
    · exact h_ico t ⟨ht.1, hlt⟩
  have hθ_ta : θ t_a = h t_a := by
    have hle := hθ_le_h_seg2 t_a (left_mem_Icc.mpr (le_of_lt hta_lt_tb))
    suffices hge : h t_a ≤ θ t_a by linarith
    by_contra hlt
    push Not at hlt
    let ε := (h t_a - θ t_a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcont_θ := polarAngle_continuousOn μ γ.η t_a hta_T
    rw [Metric.continuousWithinAt_iff] at hcont_θ
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_θ ε hε
    set t' := min (t_a + δ / 2) t_b
    have ht'_gt : t_a < t' := lt_min (by linarith) hta_lt_tb
    have ht'_T : t' ∈ Icc 0 T := ⟨le_trans hta_T.1 (le_of_lt ht'_gt), le_trans (min_le_right _ _) htb_T.2⟩
    have hh_lt' : h t_a < h t' := by
      rw [hta_val]; exact hh_gt_ta t' ⟨ht'_gt, ht'_T.2⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := exists_polarAngle_eq_of_clippedMax_lt μ γ hta_T ht'_T (le_of_lt ht'_gt) hh_lt'
    have hz_T : z ∈ Icc 0 T := ⟨le_trans hta_T.1 hz_mem.1, le_trans hz_mem.2 ht'_T.2⟩
    have hdist : dist z t_a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hz_mem.1])]
      linarith [hz_mem.2, min_le_left (t_a + δ / 2) t_b]
    have hclose := hδ hz_T hdist
    rw [Real.dist_eq] at hclose
    change θ z = h t' at hz_eq
    have : θ z < θ t_a + ε := by linarith [(abs_lt.mp hclose).2]
    dsimp [ε] at this
    linarith [hz_eq, hh_lt']
  have hθ_eq_h_seg2 : ∀ t ∈ Icc t_a t_b, θ t = h t := by
    intro t₀ ht₀
    rcases eq_or_lt_of_le (hθ_le_h_seg2 t₀ ht₀) with heq_t | hlt_t
    · exact heq_t
    · exfalso
      have ht₀_gt : t_a < t₀ := lt_of_le_of_ne ht₀.1 (fun heq_a => by rw [← heq_a] at hlt_t; linarith [hθ_ta])
      have ht₀_T : t₀ ∈ Icc 0 T := ⟨le_trans hta_T.1 ht₀.1, le_trans ht₀.2 htb_T.2⟩
      set W := {t ∈ Icc t_a t₀ | θ t = h t}
      set u := sSup W
      have hW_ne : W.Nonempty := ⟨t_a, ⟨⟨le_refl _, le_of_lt ht₀_gt⟩, hθ_ta⟩⟩
      have hW_bdd : BddAbove W := ⟨t₀, fun _ hx => hx.1.2⟩
      have hW_cl : IsClosed W := by
        have hcont_w : ContinuousOn (fun t => θ t - h t) (Icc t_a t₀) :=
          ((polarAngle_continuousOn μ γ.η).sub (clippedMax_continuousOn μ γ)).mono
            (fun t ht => ⟨le_trans hta_T.1 ht.1, le_trans ht.2 ht₀_T.2⟩)
        have hpre := hcont_w.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
        have hW_eq : W = Icc t_a t₀ ∩ (fun t => θ t - h t) ⁻¹' {0} := by
          ext t; simp [W, sub_eq_zero]
        rw [hW_eq]; exact hpre
      have hu_mem : u ∈ W := hW_cl.csSup_mem hW_ne hW_bdd
      have hu_lt : u < t₀ := lt_of_le_of_ne hu_mem.1.2 (fun heq_u => by rw [heq_u] at hu_mem; linarith [hu_mem.2])
      have hu_T : u ∈ Icc 0 T := ⟨le_trans hta_T.1 hu_mem.1.1, le_trans hu_mem.1.2 ht₀_T.2⟩
      have hh_const_u : h u = h t₀ := by
        have hle := clippedMax_monotone μ γ hu_T ht₀_T (le_of_lt hu_lt)
        rcases eq_or_lt_of_le hle with heq_h | hlt_h
        · exact heq_h
        · exfalso
          obtain ⟨z, hz_mem, hz_eq⟩ := exists_polarAngle_eq_of_clippedMax_lt μ γ hu_T ht₀_T (le_of_lt hu_lt) hlt_h
          have hz_gt : u < z := lt_of_le_of_ne hz_mem.1 (fun heq_z => by rw [← heq_z] at hz_eq; linarith [hu_mem.2])
          have hz_T : z ∈ Icc 0 T := ⟨le_trans hu_T.1 hz_mem.1, le_trans hz_mem.2 ht₀_T.2⟩
          have hz_seg2 : z ∈ Icc t_a t_b := ⟨le_trans hu_mem.1.1 hz_mem.1, le_trans hz_mem.2 ht₀.2⟩
          have hz_eq_h : θ z = h z := by
            have h1 := hθ_le_h_seg2 z hz_seg2
            have h2 := clippedMax_monotone μ γ hz_T ht₀_T hz_mem.2
            linarith [hz_eq]
          have : z ≤ u := le_csSup hW_bdd ⟨⟨le_trans hu_mem.1.1 hz_mem.1, hz_mem.2⟩, hz_eq_h⟩
          linarith
      have hh_seg_u : ∀ t ∈ Icc u t₀, h t = h u := by
        intro t ht
        have ht_T : t ∈ Icc 0 T := ⟨le_trans hu_T.1 ht.1, le_trans ht.2 ht₀_T.2⟩
        have h1 := clippedMax_monotone μ γ hu_T ht_T ht.1
        have h2 := clippedMax_monotone μ γ ht_T ht₀_T ht.2
        linarith [hh_const_u]
      have hd_r := calibration_eq_r_diff_of_h_const μ γ hvr_ae hu_T ht₀_T (le_of_lt hu_lt) hh_seg_u
      have hru_rep : μ.r u = frameN γ.r₀ γ.η (h u) := by
        have hrep := rel_eq_norm_smul_frameN μ γ.hη hu_T
        rw [hnorm_seg2 u ⟨hu_mem.1.1, le_trans hu_mem.1.2 ht₀.2⟩, one_smul, ← hcls.1] at hrep
        change μ.r u = frameN γ.r₀ γ.η (θ u) at hrep
        rw [hu_mem.2] at hrep
        exact hrep
      have hrt0_eq : μ.r t₀ = frameN γ.r₀ γ.η (h u) + (∫ x in u..t₀, ‖μ.vr x‖) • frameE γ.r₀ γ.η (h u) := by
        rw [← hru_rep]; exact eq_add_of_sub_eq' hd_r
      have hint_zero : ∫ x in u..t₀, ‖μ.vr x‖ = 0 := by
        have hnorm_sq : ‖μ.r t₀‖ ^ 2 = 1 + (∫ x in u..t₀, ‖μ.vr x‖) ^ 2 := by
          rw [hrt0_eq, norm_add_sq_real, norm_frameN γ.r0_ne_zero, norm_smul, Real.norm_eq_abs,
            norm_frameE γ.r0_ne_zero γ.hη, mul_one, sq_abs, inner_smul_right,
            inner_frameN_frameE]
          ring
        rw [hnorm_seg2 t₀ ht₀] at hnorm_sq
        nlinarith
      rw [intervalIntegral.integral_of_le (le_of_lt hu_lt)] at hint_zero
      have hint_norm_u : IntegrableOn (fun x => ‖μ.vr x‖) (Ioc u t₀) volume :=
        (μ.int_vr.norm.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact hu_T)
          (by rw [uIcc_of_le μ.hT]; exact ht₀_T))).1
      have hvr_zero_ae : (fun x => ‖μ.vr x‖) =ᵐ[volume.restrict (Ioc u t₀)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _) hint_norm_u).mp hint_zero
      have hθ_diff : θ t₀ - θ u = ∫ x in u..t₀, γ.η * det2 (μ.r x) (μ.vr x) / ‖μ.r x‖ ^ 2 := by
        have h1 := (polarAngle_integrable μ γ.η).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact hu_T))
        have h2 := (polarAngle_integrable μ γ.η).mono_set
          (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact hu_T) (by rw [uIcc_of_le μ.hT]; exact ht₀_T))
        exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
      have hθ_int_zero : ∫ x in u..t₀, γ.η * det2 (μ.r x) (μ.vr x) / ‖μ.r x‖ ^ 2 = 0 := by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc u t₀ → γ.η * det2 (μ.r x) (μ.vr x) / ‖μ.r x‖ ^ 2 = 0 := by
          have h' := (ae_restrict_iff' measurableSet_Ioc).mp hvr_zero_ae
          filter_upwards [h'] with x hx hmem
          rw [uIoc_of_le (le_of_lt hu_lt)] at hmem
          have hnorm0 : ‖μ.vr x‖ = 0 := hx hmem
          rw [norm_eq_zero.mp hnorm0, det2_eq_inner_J, inner_zero_right, mul_zero, zero_div]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      linarith [hθ_diff, hθ_int_zero, hu_mem.2, hh_const_u]
  -- Segment 2 (`[t_a, t_b]`): `h t - alpha γ.r₀ = s t - γ.l0`
  have hh_eq_s_seg2 : ∀ t ∈ Icc t_a t_b, h t - alpha γ.r₀ = s t - γ.l0 := by
    intro t ht
    have ht_T : t ∈ Icc 0 T := ⟨le_trans hta_T.1 ht.1, le_trans ht.2 htb_T.2⟩
    have hθ_diff : θ t - θ t_a = ∫ u in t_a..t, γ.η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2 := by
      have h1 := (polarAngle_integrable μ γ.η).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact hta_T))
      have h2 := (polarAngle_integrable μ γ.η).mono_set
        (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact hta_T) (by rw [uIcc_of_le μ.hT]; exact ht_T))
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
    have hae_eq : ∀ᵐ u ∂volume, u ∈ uIoc t_a t →
        γ.η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2 = ‖μ.vr u‖ := by
      have h' := (ae_restrict_iff' measurableSet_Icc).mp hvr_ae
      filter_upwards [h'] with u hu hmem
      rw [uIoc_of_le ht.1] at hmem
      have hu_seg2 : u ∈ Icc t_a t_b := ⟨le_of_lt hmem.1, le_trans hmem.2 ht.2⟩
      have hu_T : u ∈ Icc 0 T := ⟨le_trans hta_T.1 hu_seg2.1, le_trans hu_seg2.2 htb_T.2⟩
      have hnorm_u : ‖μ.r u‖ = 1 := hnorm_seg2 u hu_seg2
      have hru_eq : μ.r u = frameN γ.r₀ γ.η (h u) := by
        have hrep := rel_eq_norm_smul_frameN μ γ.hη hu_T
        rw [hnorm_u, one_smul, ← hcls.1] at hrep
        change μ.r u = frameN γ.r₀ γ.η (θ u) at hrep
        rw [hθ_eq_h_seg2 u hu_seg2] at hrep
        exact hrep
      rw [hnorm_u, one_pow, div_one]
      conv_lhs => rw [hu hu_T, hru_eq]
      rw [det2_eq_inner_J]
      unfold frameE
      rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_J,
        norm_frameN γ.r0_ne_zero, one_pow, mul_one]
      rcases γ.hη with hη1 | hη1 <;> rw [hη1] <;> ring
    rw [intervalIntegral.integral_congr_ae hae_eq, ← hs_diff hta_T ht_T] at hθ_diff
    rw [hθ_eq_h_seg2 t ht, hθ_ta, hta_val, hs_ta] at hθ_diff
    exact hθ_diff
  have hs_tb : s t_b = γ.l0 + γ.arcLen := by
    have h := hh_eq_s_seg2 t_b (right_mem_Icc.mpr (le_of_lt hta_lt_tb))
    rw [htb_val] at h
    unfold RefPath.arcLen
    linarith
  have hs_T : s T = γ.totalLen := by
    unfold RefPath.totalLen
    linarith [hs_tb, hs_seg3_len]
  -- Check `μ.r t = γ.pos (s t)` and `γ.eVec (s t) = frameE (h t)` on all `[0, T]`
  have hpos_eq : ∀ t ∈ Icc 0 T, μ.r t = γ.pos (s t) := by
    intro t ht
    by_cases h1 : t ≤ t_a
    · have hs_le : s t ≤ γ.l0 := by rw [← hs_ta]; exact hs_mono ht hta_T h1
      rw [hr_seg1 t ⟨ht.1, h1⟩]
      simp [RefPath.pos, hs_le]
    · have h1' : t_a < t := not_le.mp h1
      by_cases h2 : t ≤ t_b
      · have hs_ge : γ.l0 ≤ s t := by rw [← hs_ta]; exact hs_mono hta_T ht (le_of_lt h1')
        have hs_le : s t ≤ γ.l0 + γ.arcLen := by rw [← hs_tb]; exact hs_mono ht htb_T h2
        have hangle : alpha γ.r₀ + (s t - γ.l0) = h t := by
          linarith [hh_eq_s_seg2 t ⟨le_of_lt h1', h2⟩]
        have hrt : μ.r t = frameN γ.r₀ γ.η (h t) := by
          have hrep := rel_eq_norm_smul_frameN μ γ.hη ht
          rw [hnorm_seg2 t ⟨le_of_lt h1', h2⟩, one_smul, ← hcls.1] at hrep
          change μ.r t = frameN γ.r₀ γ.η (θ t) at hrep
          rw [hθ_eq_h_seg2 t ⟨le_of_lt h1', h2⟩] at hrep
          exact hrep
        rw [hrt, ← hangle]
        rcases eq_or_lt_of_le hs_ge with heq_l0 | hgt_l0
        · rw [← heq_l0, γ.pos_l0]; simp
        · have hnot : ¬ (s t ≤ γ.l0) := not_le.mpr hgt_l0
          simp [RefPath.pos, hnot, hs_le]
      · have h2' : t_b < t := not_le.mp h2
        have hs_ge : γ.l0 + γ.arcLen ≤ s t := by rw [← hs_tb]; exact hs_mono htb_T ht (le_of_lt h2')
        have hrt := hr_seg3 t ⟨le_of_lt h2', ht.2⟩
        have harm := frameN_add_armLen_frameE_end γ.h1 γ.hη γ.hD
        have hst_eq : s t - (γ.l0 + γ.arcLen) = γ.l1 - (s T - s t) := by
          unfold RefPath.totalLen at hs_T; linarith
        have htarget : μ.r t = frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
            (s t - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
          rw [hrt, hst_eq]; conv_lhs => arg 1; rw [← harm]
          unfold RefPath.l1; module
        rw [htarget]
        rcases eq_or_lt_of_le hs_ge with heq_end | hgt_end
        · rw [← heq_end, γ.pos_arc_end]; simp
        · have hnot1 : ¬ (s t ≤ γ.l0) := by linarith [γ.arcLen_pos]
          have hnot2 : ¬ (s t ≤ γ.l0 + γ.arcLen) := not_le.mpr hgt_end
          simp [RefPath.pos, hnot1, hnot2]
  have heVec_eq : ∀ t ∈ Icc 0 T, γ.eVec (s t) = frameE γ.r₀ γ.η (h t) := by
    intro t ht
    unfold RefPath.eVec
    congr 1
    by_cases h1 : t ≤ t_a
    · have hs_le : s t ≤ γ.l0 := by rw [← hs_ta]; exact hs_mono ht hta_T h1
      rw [γ.angle_of_le_l0 hs_le, hh_seg1 t ⟨ht.1, h1⟩]
    · have h1' : t_a < t := not_le.mp h1
      by_cases h2 : t ≤ t_b
      · have hs_ge : γ.l0 ≤ s t := by rw [← hs_ta]; exact hs_mono hta_T ht (le_of_lt h1')
        have hs_le : s t ≤ γ.l0 + γ.arcLen := by rw [← hs_tb]; exact hs_mono ht htb_T h2
        rw [γ.angle_of_mem_arc hs_ge hs_le]
        linarith [hh_eq_s_seg2 t ⟨le_of_lt h1', h2⟩]
      · have h2' : t_b < t := not_le.mp h2
        have hs_ge : γ.l0 + γ.arcLen ≤ s t := by rw [← hs_tb]; exact hs_mono htb_T ht (le_of_lt h2')
        rw [γ.angle_of_ge_arc_end hs_ge, hh_seg3 t ⟨le_of_lt h2', ht.2⟩]
  refine ⟨s, hs_mono, hs_cont, hs_zero, hs_T, hpos_eq, ?_⟩
  have hvr_ae' := (ae_restrict_iff' measurableSet_Icc).mp hvr_ae
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hvr_ae'] with t ht hmem
  exact ⟨‖μ.vr t‖, norm_nonneg _, by rw [heVec_eq t hmem]; exact ht hmem⟩

/-! ## 3. Extra Winding Lower Bound (`+4` per Extra Turn) -/

/-- Each extra full turn of `2π` contributes at least `4` to the `f_p`-integral. -/
theorem extra_winding_period_ge_four (r₀ : Vec2) (hr₀ : r₀ ≠ 0)
    {η : ℝ} (hη : η = 1 ∨ η = -1) {p : Vec2} (hp : ‖p‖ ≤ 1) (w₀ : ℝ) :
    4 ≤ ∫ w in w₀..(w₀ + 2 * Real.pi), fp p (frameE r₀ η w) := by
  set u₀ : Vec2 := (‖r₀‖)⁻¹ • r₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀)
  set v₀ : Vec2 := η • J u₀
  have hv₀ : ‖v₀‖ = 1 := by rw [norm_signed_J η hη, hu₀]
  have horth : @inner ℝ Vec2 _ u₀ v₀ = 0 := inner_self_signed_J η u₀
  set u : Vec2 := if p = 0 then u₀ else (‖p‖)⁻¹ • p
  have hu_norm : ‖u‖ = 1 := by
    by_cases hp0 : p = 0
    · simp [u, hp0, hu₀]
    · simp only [u, hp0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp0))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)
  have hp_eq : p = ‖p‖ • u := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · simp [u, hp0, smul_smul]
  have hpt : ∀ w : ℝ, |@inner ℝ Vec2 _ u (frameE r₀ η w)| ≤ fp p (frameE r₀ η w) := by
    intro w
    set e := frameE r₀ η w
    have he : ‖e‖ = 1 := norm_frameE hr₀ hη w
    have hcs : (@inner ℝ Vec2 _ u e) ^ 2 ≤ 1 := by
      have h1 := abs_real_inner_le_norm u e
      rw [hu_norm, he, mul_one] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa using h2
    have hpe : @inner ℝ Vec2 _ p e = ‖p‖ * @inner ℝ Vec2 _ u e := by
      conv_lhs => rw [hp_eq]
      rw [inner_smul_left, RCLike.conj_to_real]
    unfold fp
    rw [he, one_pow, mul_one, hpe, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hp_sq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    nlinarith [sq_nonneg (@inner ℝ Vec2 _ u e)]
  set c := @inner ℝ Vec2 _ u u₀
  set s := @inner ℝ Vec2 _ u v₀
  have hu_decomp : u = c • u₀ + s • v₀ := orthonormal_decomp hu₀ hv₀ horth u
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have := norm_sq_orthonormal_decomp hu₀ hv₀ horth u
    rw [hu_norm] at this; linarith
  have hex_φ : ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
    have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
    have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
    by_cases hs : 0 ≤ s
    · refine ⟨Real.arccos c, Real.cos_arccos hc_ge hc_le, ?_⟩
      rw [Real.sin_arccos]
      have : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [this, Real.sqrt_sq hs]
    · push Not at hs
      refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc_ge hc_le], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos]
      have : 1 - c ^ 2 = (-s) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith)]; ring
  rcases hex_φ with ⟨φ, hcosφ, hsinφ⟩
  have hinner_sin : ∀ w : ℝ, |@inner ℝ Vec2 _ u (frameE r₀ η w)| = |Real.sin (w - φ)| := by
    intro w
    have hE_eq : frameE r₀ η w = (-Real.sin w) • u₀ + Real.cos w • v₀ := frameE_eq_sin_cos r₀ hη w
    rw [hu_decomp, hE_eq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hu0_self : @inner ℝ Vec2 _ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀]; norm_num
    have hv0_self : @inner ℝ Vec2 _ v₀ v₀ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀]; norm_num
    have horth' : @inner ℝ Vec2 _ v₀ u₀ = 0 := by rw [real_inner_comm]; exact horth
    rw [hu0_self, hv0_self, horth, horth', ← hcosφ, ← hsinφ]
    have harg : -Real.sin w * (Real.cos φ * 1) + Real.cos w * (Real.cos φ * 0) +
        (-Real.sin w * (Real.sin φ * 0) + Real.cos w * (Real.sin φ * 1)) = -Real.sin (w - φ) := by
      rw [Real.sin_sub]; ring
    rw [harg, abs_neg]
  have hint_sin_eq : ∀ a b : ℝ, ∫ x in a..b, Real.sin x = Real.cos a - Real.cos b := by
    intro a b
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := -Real.cos) (f' := Real.sin)
      (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg)
      (Real.continuous_sin.intervalIntegrable a b)
    simp only [Pi.neg_apply] at h
    linarith
  have hint_abs_sin : ∫ w in w₀..(w₀ + 2 * Real.pi), |Real.sin (w - φ)| = 4 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.sin x|) φ]
    have hper : Function.Periodic (fun x => |Real.sin x|) (2 * Real.pi) := by
      intro x; simp [Real.sin_add_two_pi]
    have hrew : w₀ + 2 * Real.pi - φ = (w₀ - φ) + 2 * Real.pi := by ring
    rw [hrew, hper.intervalIntegral_add_eq (w₀ - φ) 0, zero_add]
    have hcont : Continuous (fun x => |Real.sin x|) := Real.continuous_sin.abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
    have h1 : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
      have hcongr : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = ∫ x in (0 : ℝ)..Real.pi, Real.sin x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (le_of_lt Real.pi_pos)] at hx
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)
      rw [hcongr, hint_sin_eq, Real.cos_zero, Real.cos_pi]; ring
    have h2 : ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| = 2 := by
      have hcongr : ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| =
          ∫ x in Real.pi..(2 * Real.pi), -Real.sin x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
        have hnp : Real.sin x ≤ 0 := by
          have hmem : x - Real.pi ∈ Icc 0 Real.pi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hnn := Real.sin_nonneg_of_mem_Icc hmem
          rw [Real.sin_sub_pi] at hnn
          linarith
        exact abs_of_nonpos hnp
      rw [hcongr, intervalIntegral.integral_neg, hint_sin_eq, Real.cos_pi, Real.cos_two_pi]; ring
    rw [h1, h2]; norm_num
  have hmono : ∫ w in w₀..(w₀ + 2 * Real.pi), |Real.sin (w - φ)| ≤
      ∫ w in w₀..(w₀ + 2 * Real.pi), fp p (frameE r₀ η w) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).abs.intervalIntegrable _ _)
      (((continuous_fp_right p).comp (RefPath.continuous_frameE r₀ hη)).intervalIntegrable _ _)
    intro w _
    dsimp only [Function.comp_def, id_eq, Pi.sub_apply]
    rw [← hinner_sin w]
    exact hpt w
  linarith

/-- Extra-winding lower bound for reference paths differing by `2πk` in total turn. -/
theorem refPath_extra_winding_ge (γ₀ γₖ : RefPath) (k : ℕ)
    (hr₀ : γₖ.r₀ = γ₀.r₀) (hr₁ : γₖ.r₁ = γ₀.r₁) (hη : γₖ.η = γ₀.η)
    (hD : γₖ.D = γ₀.D + 2 * Real.pi * (k : ℝ))
    {p : Vec2} (hp : ‖p‖ ≤ 1) :
    4 * (k : ℝ) + ∫ s in (0 : ℝ)..γ₀.totalLen, fp p (γ₀.eVec s) ≤
      ∫ s in (0 : ℝ)..γₖ.totalLen, fp p (γₖ.eVec s) := by
  rw [refPath_integral_split γ₀ (continuous_fp_right p),
      refPath_integral_split γₖ (continuous_fp_right p)]
  have hl0 : γₖ.l0 = γ₀.l0 := by simp [RefPath.l0, hr₀]
  have hl1 : γₖ.l1 = γ₀.l1 := by simp [RefPath.l1, hr₁]
  have hE1 : frameE γₖ.r₀ γₖ.η (γₖ.D - alpha γₖ.r₁) = frameE γ₀.r₀ γ₀.η (γ₀.D - alpha γ₀.r₁) := by
    rw [hr₀, hr₁, hη, hD]
    have harg : γ₀.D + 2 * Real.pi * (k : ℝ) - alpha γ₀.r₁ = (γ₀.D - alpha γ₀.r₁) + 2 * Real.pi * k := by
      ring
    rw [harg]
    unfold frameE
    rw [frameN_add_nat_two_pi γ₀.r₀ γ₀.hη]
  rw [hl0, hl1, hE1, hr₀, hr₁, hη]
  suffices harc : 4 * (k : ℝ) + ∫ w in (alpha γ₀.r₀)..(γ₀.D - alpha γ₀.r₁), fp p (frameE γ₀.r₀ γ₀.η w) ≤
      ∫ w in (alpha γ₀.r₀)..(γₖ.D - alpha γ₀.r₁), fp p (frameE γ₀.r₀ γ₀.η w) by
    linarith
  have hcont : Continuous (fun w => fp p (frameE γ₀.r₀ γ₀.η w)) :=
    (continuous_fp_right p).comp (RefPath.continuous_frameE γ₀.r₀ γ₀.hη)
  rw [hD]
  have hrew : γ₀.D + 2 * Real.pi * (k : ℝ) - alpha γ₀.r₁ = (γ₀.D - alpha γ₀.r₁) + 2 * Real.pi * (k : ℝ) := by
    ring
  rw [hrew]
  have hsplit_arc := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (alpha γ₀.r₀) (γ₀.D - alpha γ₀.r₁))
    (hcont.intervalIntegrable (μ := volume) (γ₀.D - alpha γ₀.r₁) ((γ₀.D - alpha γ₀.r₁) + 2 * Real.pi * (k : ℝ)))
  rw [← hsplit_arc]
  suffices hper : ∀ (m : ℕ) (w₀ : ℝ),
      4 * (m : ℝ) ≤ ∫ w in w₀..(w₀ + 2 * Real.pi * (m : ℝ)), fp p (frameE γ₀.r₀ γ₀.η w) by
    linarith [hper k (γ₀.D - alpha γ₀.r₁)]
  intro m
  induction m with
  | zero => intro w₀; simp
  | succ m ih =>
    intro w₀
    push_cast
    have hsplit : w₀ + 2 * Real.pi * ((m : ℝ) + 1) = (w₀ + 2 * Real.pi * m) + 2 * Real.pi := by ring
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)]
    have h1 := ih w₀
    have h2 := extra_winding_period_ge_four γ₀.r₀ γ₀.r0_ne_zero γ₀.hη hp (w₀ + 2 * Real.pi * m)
    linarith

end F7A
