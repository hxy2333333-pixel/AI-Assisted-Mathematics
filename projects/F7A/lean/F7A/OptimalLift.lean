import F7A.PointwiseSupport
import F7A.ReferencePath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Lifted Trajectory, Duality Gap Identity, and Arc Curvature Formulas

Formalizes Sections 3 and 5 of F7A:
1. Time reparameterization `timeOfArc γ p s = ∫₀ˢ (fp p (γ.eVec u))⁻¹ du`, total duration
   `liftDuration γ p`, lifted midpoint displacement `liftMidpointDisp γ p`, and the
   strictly increasing `C¹` inverse `arcOfTime γ p hp hf`.
2. General feasible lifted motion `exists_lifted_motion_general` (with optional terminal
   unit-speed translation along the residual midpoint vector `W`), achieving unit speed,
   exact polar angle integral `γ.D`, and tracking `γ.pos ∘ arcOfTime`.
3. Residual gap identity (`lift_gap_identity`, Eq. 3 / `eq:gap`) and exact duration
   equality at interior or aligned boundary maximizers.
4. Explicit arc curvature formulas (`hasDerivAt_lifted_vA_arc`, `hasDerivAt_lifted_vB_arc`,
   and `curvature_product_arc`, Eq. 2 / `eq:curve`).
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## Helper: FTC derivative on `[0, L]` for continuous functions -/

private lemma hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : ℝ → E} {L : ℝ} (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    HasDerivWithinAt (fun x => ∫ u in (0 : ℝ)..x, g u) (g s) (Icc 0 L) s := by
  have hint : IntervalIntegrable g volume 0 s :=
    (hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · subst hs0
    have hnhds : 𝓝[Icc 0 L] (0 : ℝ) = 𝓝[≥] (0 : ℝ) := nhdsWithin_Icc_eq_nhdsGE hL
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] (0 : ℝ)) volume := by
      rcases hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0 with ⟨t, ht, htm⟩
      exact ⟨t, nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self (hnhds ▸ ht), htm⟩
    have hcont : ContinuousWithinAt g (Ioi 0) 0 :=
      (show ContinuousWithinAt g (Ici 0) 0 by
        rw [ContinuousWithinAt, ← hnhds]; exact hg 0 hs).mono Ioi_subset_Ici_self
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hs.2 with hsL | hs_lt
    · subst hsL
      have hnhds : 𝓝[Icc 0 s] s = 𝓝[≤] s := nhdsWithin_Icc_eq_nhdsLE hL
      have hmeas : StronglyMeasurableAtFilter g (𝓝[≤] s) volume := by
        rw [← hnhds]
        exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
      have hcont : ContinuousWithinAt g (Iic s) s := by
        rw [ContinuousWithinAt, ← hnhds]
        exact hg s hs
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont).mono
        Icc_subset_Iic_self
    · have hmem : Icc 0 L ∈ 𝓝 s := Icc_mem_nhds hs_pos hs_lt
      have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume := by
        rw [← nhdsWithin_eq_nhds.mpr hmem]
        exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
      have hcont : ContinuousAt g s := hg.continuousAt hmem
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

private lemma hasDerivAt_integral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : ℝ → E} {L : ℝ} (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    {s : ℝ} (hs : s ∈ Ioo 0 L) :
    HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, g u) (g s) s :=
  (hasDerivWithinAt_integral_Icc hL hg ⟨le_of_lt hs.1, le_of_lt hs.2⟩).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-! ## 1. Time Reparameterization `timeOfArc` and Its Inverse `arcOfTime` -/

/-- Arc-to-time map `t(s) = ∫₀ˢ (f_p(e(u)))⁻¹ du`. -/
noncomputable def timeOfArc (γ : RefPath) (p : Vec2) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (fp p (γ.eVec u))⁻¹

/-- Total duration of the lifted reference path `T₀ = t(L)`. -/
noncomputable def liftDuration (γ : RefPath) (p : Vec2) : ℝ :=
  timeOfArc γ p γ.totalLen

/-- Net midpoint displacement produced along the lifted reference path. -/
noncomputable def liftMidpointDisp (γ : RefPath) (p : Vec2) : Vec2 :=
  ∫ s in (0 : ℝ)..γ.totalLen,
    ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s

lemma fp_eVec_le_one (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    fp p (γ.eVec s) ≤ 1 := by
  calc fp p (γ.eVec s) ≤ ‖γ.eVec s‖ := fp_le_norm hp (γ.eVec s)
    _ = 1 := γ.norm_eVec s

lemma fp_eVec_eq_sqrt (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    fp p (γ.eVec s) = Real.sqrt (1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2) := by
  have horth : @inner ℝ Vec2 _ (γ.eVec s) (γ.nVec s) = 0 := by
    rw [real_inner_comm]; exact γ.inner_nVec_eVec s
  exact fp_unit_eq_sqrt_one_sub_sq hp (γ.norm_eVec s) (γ.norm_nVec s) horth

lemma fp_eVec_sq_add_inner_sq (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    fp p (γ.eVec s) ^ 2 + (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 = 1 := by
  rw [fp_eVec_eq_sqrt γ hp s]
  have hle : (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 ≤ 1 := by
    have horth : @inner ℝ Vec2 _ (γ.eVec s) (γ.nVec s) = 0 := by
      rw [real_inner_comm]; exact γ.inner_nVec_eVec s
    have hsq := norm_sq_orthonormal_decomp (γ.norm_eVec s) (γ.norm_nVec s) horth p
    nlinarith [norm_nonneg p, sq_nonneg (@inner ℝ Vec2 _ p (γ.eVec s))]
  rw [Real.sq_sqrt (by linarith)]
  ring

lemma one_le_inv_fp (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s : ℝ} (hs : s ∈ Icc 0 γ.totalLen) :
    1 ≤ (fp p (γ.eVec s))⁻¹ :=
  (one_le_inv₀ (hf s hs)).mpr (fp_eVec_le_one γ hp s)

lemma continuousOn_inv_fp (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn (fun u => (fp p (γ.eVec u))⁻¹) (Icc 0 γ.totalLen) := by
  have hc : Continuous (fun u => fp p (γ.eVec u)) :=
    (continuous_fp_right p).comp γ.continuous_eVec
  exact hc.continuousOn.inv₀ (fun u hu => ne_of_gt (hf u hu))

lemma intervalIntegrable_inv_fp (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {a b : ℝ} (ha : a ∈ Icc 0 γ.totalLen) (hb : b ∈ Icc 0 γ.totalLen) :
    IntervalIntegrable (fun u => (fp p (γ.eVec u))⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_inv_fp γ hf).mono ?_
  rw [← uIcc_of_le (le_of_lt γ.totalLen_pos)]
  exact uIcc_subset_uIcc (by rw [uIcc_of_le (le_of_lt γ.totalLen_pos)]; exact ha)
    (by rw [uIcc_of_le (le_of_lt γ.totalLen_pos)]; exact hb)

lemma timeOfArc_zero (γ : RefPath) (p : Vec2) : timeOfArc γ p 0 = 0 := by
  simp [timeOfArc]

lemma hasDerivWithinAt_timeOfArc (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s : ℝ} (hs : s ∈ Icc 0 γ.totalLen) :
    HasDerivWithinAt (timeOfArc γ p) (fp p (γ.eVec s))⁻¹ (Icc 0 γ.totalLen) s :=
  hasDerivWithinAt_integral_Icc γ.totalLen_pos (continuousOn_inv_fp γ hf) hs

lemma hasDerivAt_timeOfArc (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s : ℝ} (hs : s ∈ Ioo 0 γ.totalLen) :
    HasDerivAt (timeOfArc γ p) (fp p (γ.eVec s))⁻¹ s :=
  hasDerivAt_integral_Ioo γ.totalLen_pos (continuousOn_inv_fp γ hf) hs

lemma continuousOn_timeOfArc (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn (timeOfArc γ p) (Icc 0 γ.totalLen) :=
  fun _ hs => (hasDerivWithinAt_timeOfArc γ hf hs).continuousWithinAt

lemma sub_le_timeOfArc_sub (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 γ.totalLen) (hs₂ : s₂ ∈ Icc 0 γ.totalLen) (hle : s₁ ≤ s₂) :
    s₂ - s₁ ≤ timeOfArc γ p s₂ - timeOfArc γ p s₁ := by
  have h0 : (0 : ℝ) ∈ Icc 0 γ.totalLen := ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩
  have h1 := intervalIntegrable_inv_fp γ hf h0 hs₁
  have h2 := intervalIntegrable_inv_fp γ hf hs₁ hs₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hdiff : timeOfArc γ p s₂ - timeOfArc γ p s₁ =
      ∫ u in s₁..s₂, (fp p (γ.eVec u))⁻¹ := by
    unfold timeOfArc
    exact (eq_sub_of_add_eq' hadd).symm
  rw [hdiff]
  have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const h2
    (fun u hu => one_le_inv_fp γ hp hf ⟨le_trans hs₁.1 hu.1, le_trans hu.2 hs₂.2⟩)
  simpa using hmono

lemma strictMonoOn_timeOfArc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    StrictMonoOn (timeOfArc γ p) (Icc 0 γ.totalLen) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hsub := sub_le_timeOfArc_sub γ hp hf hs₁ hs₂ (le_of_lt hlt)
  linarith

lemma totalLen_le_liftDuration (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    γ.totalLen ≤ liftDuration γ p := by
  have h := sub_le_timeOfArc_sub γ hp hf ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩
    ⟨le_of_lt γ.totalLen_pos, le_refl _⟩ (le_of_lt γ.totalLen_pos)
  rw [timeOfArc_zero, sub_zero, sub_zero] at h
  exact h

lemma liftDuration_pos (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    0 < liftDuration γ p :=
  lt_of_lt_of_le γ.totalLen_pos (totalLen_le_liftDuration γ hp hf)

lemma exists_arcOfTime (γ : RefPath) (p : Vec2)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Icc 0 (liftDuration γ p)) :
    ∃ s ∈ Icc 0 γ.totalLen, timeOfArc γ p s = t := by
  have hIVT := intermediate_value_Icc (le_of_lt γ.totalLen_pos) (continuousOn_timeOfArc γ hf)
  rw [timeOfArc_zero] at hIVT
  exact hIVT ht

/-- Inverse time-to-arc map `s(t)` on `[0, liftDuration γ p]`. -/
noncomputable def arcOfTime (γ : RefPath) (p : Vec2) (_hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc 0 (liftDuration γ p) then
    (exists_arcOfTime γ p hf ht).choose
  else
    0

lemma arcOfTime_mem (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Icc 0 (liftDuration γ p)) :
    arcOfTime γ p hp hf t ∈ Icc 0 γ.totalLen := by
  simp only [arcOfTime, ht, ↓reduceDIte]
  exact (exists_arcOfTime γ p hf ht).choose_spec.1

lemma timeOfArc_arcOfTime (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Icc 0 (liftDuration γ p)) :
    timeOfArc γ p (arcOfTime γ p hp hf t) = t := by
  simp only [arcOfTime, ht, ↓reduceDIte]
  exact (exists_arcOfTime γ p hf ht).choose_spec.2

lemma timeOfArc_mem (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s : ℝ} (hs : s ∈ Icc 0 γ.totalLen) :
    timeOfArc γ p s ∈ Icc 0 (liftDuration γ p) := by
  have hmono := (strictMonoOn_timeOfArc γ hp hf).monotoneOn
  have h0 : (0 : ℝ) ∈ Icc 0 γ.totalLen := ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩
  have hL : γ.totalLen ∈ Icc 0 γ.totalLen := ⟨le_of_lt γ.totalLen_pos, le_refl _⟩
  exact ⟨by rw [← timeOfArc_zero γ p]; exact hmono h0 hs hs.1, hmono hs hL hs.2⟩

lemma arcOfTime_timeOfArc (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {s : ℝ} (hs : s ∈ Icc 0 γ.totalLen) :
    arcOfTime γ p hp hf (timeOfArc γ p s) = s := by
  have ht := timeOfArc_mem γ p hp hf hs
  have hmem := arcOfTime_mem γ p hp hf ht
  have heq := timeOfArc_arcOfTime γ p hp hf ht
  exact (strictMonoOn_timeOfArc γ hp hf).injOn hmem hs heq

lemma arcOfTime_zero (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    arcOfTime γ p hp hf 0 = 0 := by
  nth_rw 1 [← timeOfArc_zero γ p]
  exact arcOfTime_timeOfArc γ p hp hf ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩

lemma arcOfTime_liftDuration (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    arcOfTime γ p hp hf (liftDuration γ p) = γ.totalLen :=
  arcOfTime_timeOfArc γ p hp hf ⟨le_of_lt γ.totalLen_pos, le_refl _⟩

lemma strictMonoOn_arcOfTime (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    StrictMonoOn (arcOfTime γ p hp hf) (Icc 0 (liftDuration γ p)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hs₁ := arcOfTime_mem γ p hp hf ht₁
  have hs₂ := arcOfTime_mem γ p hp hf ht₂
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_timeOfArc γ hp hf).monotoneOn hs₂ hs₁ hle
  rw [timeOfArc_arcOfTime γ p hp hf ht₁, timeOfArc_arcOfTime γ p hp hf ht₂] at hmono
  linarith

lemma arcOfTime_mem_Ioo (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Ioo 0 (liftDuration γ p)) :
    arcOfTime γ p hp hf t ∈ Ioo 0 γ.totalLen := by
  have hmono := strictMonoOn_arcOfTime γ p hp hf
  have hTpos := liftDuration_pos γ hp hf
  have h0 : (0 : ℝ) ∈ Icc 0 (liftDuration γ p) := ⟨le_refl 0, le_of_lt hTpos⟩
  have hT : liftDuration γ p ∈ Icc 0 (liftDuration γ p) := ⟨le_of_lt hTpos, le_refl _⟩
  have ht_icc : t ∈ Icc 0 (liftDuration γ p) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  constructor
  · rw [← arcOfTime_zero γ p hp hf]; exact hmono h0 ht_icc ht.1
  · rw [← arcOfTime_liftDuration γ p hp hf]; exact hmono ht_icc hT ht.2

lemma arcOfTime_lipschitz (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (liftDuration γ p)) (ht₂ : t₂ ∈ Icc 0 (liftDuration γ p)) :
    |arcOfTime γ p hp hf t₂ - arcOfTime γ p hp hf t₁| ≤ |t₂ - t₁| := by
  have hs₁ := arcOfTime_mem γ p hp hf ht₁
  have hs₂ := arcOfTime_mem γ p hp hf ht₂
  rcases le_total t₁ t₂ with hle | hle
  · have hsle : arcOfTime γ p hp hf t₁ ≤ arcOfTime γ p hp hf t₂ :=
      (strictMonoOn_arcOfTime γ p hp hf).monotoneOn ht₁ ht₂ hle
    have hsub := sub_le_timeOfArc_sub γ hp hf hs₁ hs₂ hsle
    rw [timeOfArc_arcOfTime γ p hp hf ht₁, timeOfArc_arcOfTime γ p hp hf ht₂] at hsub
    rw [abs_of_nonneg (sub_nonneg.mpr hsle), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hsub
  · have hsle : arcOfTime γ p hp hf t₂ ≤ arcOfTime γ p hp hf t₁ :=
      (strictMonoOn_arcOfTime γ p hp hf).monotoneOn ht₂ ht₁ hle
    have hsub := sub_le_timeOfArc_sub γ hp hf hs₂ hs₁ hsle
    rw [timeOfArc_arcOfTime γ p hp hf ht₁, timeOfArc_arcOfTime γ p hp hf ht₂] at hsub
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsle),
      abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hsub

lemma continuousOn_arcOfTime (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn (arcOfTime γ p hp hf) (Icc 0 (liftDuration γ p)) := by
  have hL : LipschitzOnWith 1 (arcOfTime γ p hp hf) (Icc 0 (liftDuration γ p)) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal
      (by rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact arcOfTime_lipschitz γ p hp hf ht₁ ht₂)
  exact hL.continuousOn

lemma hasDerivAt_arcOfTime (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Ioo 0 (liftDuration γ p)) :
    HasDerivAt (arcOfTime γ p hp hf) (fp p (γ.eVec (arcOfTime γ p hp hf t))) t := by
  have hs_ioo := arcOfTime_mem_Ioo γ p hp hf ht
  have hd_t : HasDerivAt (timeOfArc γ p) (fp p (γ.eVec (arcOfTime γ p hp hf t)))⁻¹
      (arcOfTime γ p hp hf t) :=
    hasDerivAt_timeOfArc γ hf hs_ioo
  have hne : (fp p (γ.eVec (arcOfTime γ p hp hf t)))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (hf _ ⟨le_of_lt hs_ioo.1, le_of_lt hs_ioo.2⟩))
  have hcont : ContinuousAt (arcOfTime γ p hp hf) t :=
    (continuousOn_arcOfTime γ p hp hf).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hev : ∀ᶠ y in 𝓝 t, timeOfArc γ p (arcOfTime γ p hp hf y) = y := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
    exact timeOfArc_arcOfTime γ p hp hf hy
  have hinv := HasDerivAt.of_local_left_inverse hcont hd_t hne hev
  simpa only [inv_inv] using hinv

/-! ## 2. Polar Angle Antiderivative Along `RefPath` -/

private lemma arctan_armLen {r : Vec2} (hr : 1 ≤ ‖r‖) :
    Real.arctan (armLen r) = alpha r := by
  have hpos : 0 < ‖r‖ := lt_of_lt_of_le one_pos hr
  have htan : Real.tan (alpha r) = armLen r := by
    rw [Real.tan_eq_sin_div_cos, sin_alpha hr, cos_alpha hr]
    field_simp [ne_of_gt hpos]
  rw [← htan]
  exact Real.arctan_tan (by linarith [alpha_nonneg r, Real.pi_pos]) (alpha_lt_pi_div_two hr)

/-- Continuous piecewise-`C¹` polar angle antiderivative along `γ`. -/
private noncomputable def polarAntideriv (γ : RefPath) (s : ℝ) : ℝ :=
  if s ≤ γ.l0 then
    alpha γ.r₀ + Real.arctan (s - γ.l0)
  else if s ≤ γ.l0 + γ.arcLen then
    alpha γ.r₀ + (s - γ.l0)
  else
    (γ.D - alpha γ.r₁) + Real.arctan (s - (γ.l0 + γ.arcLen))

private lemma polarAntideriv_zero (γ : RefPath) : polarAntideriv γ 0 = 0 := by
  simp only [polarAntideriv, γ.l0_nonneg, ↓reduceIte, zero_sub, Real.arctan_neg]
  unfold RefPath.l0
  rw [arctan_armLen γ.h0]
  ring

private lemma polarAntideriv_l0 (γ : RefPath) : polarAntideriv γ γ.l0 = alpha γ.r₀ := by
  simp [polarAntideriv]

private lemma polarAntideriv_arc_end (γ : RefPath) :
    polarAntideriv γ (γ.l0 + γ.arcLen) = γ.D - alpha γ.r₁ := by
  have hnot : ¬ (γ.l0 + γ.arcLen ≤ γ.l0) := by linarith [γ.arcLen_pos]
  simp only [polarAntideriv, hnot, le_refl, ↓reduceIte]
  unfold RefPath.arcLen; ring

private lemma polarAntideriv_totalLen (γ : RefPath) : polarAntideriv γ γ.totalLen = γ.D := by
  by_cases hl1 : γ.l1 = 0
  · have htot : γ.totalLen = γ.l0 + γ.arcLen := by unfold RefPath.totalLen; linarith
    have ha1 : alpha γ.r₁ = 0 := by
      have : armLen γ.r₁ = 0 := hl1
      rw [← arctan_armLen γ.h1, this, Real.arctan_zero]
    rw [htot, polarAntideriv_arc_end, ha1, sub_zero]
  · have hl1_pos : 0 < γ.l1 := lt_of_le_of_ne γ.l1_nonneg (Ne.symm hl1)
    have hnot1 : ¬ (γ.totalLen ≤ γ.l0) := by unfold RefPath.totalLen; linarith [γ.arcLen_pos]
    have hnot2 : ¬ (γ.totalLen ≤ γ.l0 + γ.arcLen) := by unfold RefPath.totalLen; linarith
    simp only [polarAntideriv, hnot1, hnot2, ↓reduceIte]
    have hdiff : γ.totalLen - (γ.l0 + γ.arcLen) = armLen γ.r₁ := by
      unfold RefPath.totalLen RefPath.l1; ring
    rw [hdiff, arctan_armLen γ.h1]
    ring

private lemma det2_frameN_frameE (r₀ : Vec2) (hr₀ : r₀ ≠ 0) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    η * det2 (frameN r₀ η w) (frameE r₀ η w) = 1 := by
  rw [det2_eq_inner_J, frameE, inner_smul_right, real_inner_self_eq_norm_sq, norm_J,
    norm_frameN hr₀]
  rcases hη with rfl | rfl <;> norm_num

private lemma polar_integrand_eq (γ : RefPath) (s : ℝ) :
    γ.η * det2 (γ.pos s) (γ.eVec s) / ‖γ.pos s‖ ^ 2 =
      if s ≤ γ.l0 then (1 + (s - γ.l0) ^ 2)⁻¹
      else if s ≤ γ.l0 + γ.arcLen then 1
      else (1 + (s - (γ.l0 + γ.arcLen)) ^ 2)⁻¹ := by
  split_ifs with h1 h2
  · have hpos : γ.pos s = frameN γ.r₀ γ.η (alpha γ.r₀) +
        (s - γ.l0) • frameE γ.r₀ γ.η (alpha γ.r₀) := by
      simp only [RefPath.pos, h1, ↓reduceIte]
      have hid := r0_add_armLen_frameE γ.h0 γ.hη
      rw [← hid, RefPath.l0, add_assoc, ← add_smul]
      congr 2; ring
    have he : γ.eVec s = frameE γ.r₀ γ.η (alpha γ.r₀) := by
      unfold RefPath.eVec; rw [γ.angle_of_le_l0 h1]
    have hdet : γ.η * det2 (γ.pos s) (γ.eVec s) = 1 := by
      rw [hpos, he, det2_eq_inner_J, J_add, J_smul, inner_add_left, inner_smul_left,
        inner_J_self, mul_zero, add_zero, ← det2_eq_inner_J]
      exact det2_frameN_frameE γ.r₀ γ.r0_ne_zero γ.hη (alpha γ.r₀)
    have hnorm : ‖γ.pos s‖ ^ 2 = 1 + (s - γ.l0) ^ 2 := by
      rw [hpos, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hn := norm_frameN γ.r0_ne_zero γ.η (alpha γ.r₀)
      have he' := norm_frameE γ.r0_ne_zero γ.hη (alpha γ.r₀)
      have horth := inner_frameN_frameE γ.r₀ γ.η (alpha γ.r₀)
      have horth' : @inner ℝ Vec2 _ (frameE γ.r₀ γ.η (alpha γ.r₀))
          (frameN γ.r₀ γ.η (alpha γ.r₀)) = 0 := by rw [real_inner_comm]; exact horth
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, he', horth, horth']
      ring
    rw [hdet, hnorm, one_div]
  · have hpos : γ.pos s = frameN γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0)) := by
      simp only [RefPath.pos, h1, h2, ↓reduceIte]
    have he : γ.eVec s = frameE γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0)) := by
      unfold RefPath.eVec; rw [γ.angle_of_mem_arc (le_of_lt (not_le.mp h1)) h2]
    rw [hpos, he, det2_frameN_frameE γ.r₀ γ.r0_ne_zero γ.hη, norm_frameN γ.r0_ne_zero]
    norm_num
  · have hpos : γ.pos s = frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
        (s - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
      simp only [RefPath.pos, h1, h2, ↓reduceIte]
    have he : γ.eVec s = frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
      unfold RefPath.eVec; rw [γ.angle_of_ge_arc_end (le_of_lt (not_le.mp h2))]
    have hdet : γ.η * det2 (γ.pos s) (γ.eVec s) = 1 := by
      rw [hpos, he, det2_eq_inner_J, J_add, J_smul, inner_add_left, inner_smul_left,
        inner_J_self, mul_zero, add_zero, ← det2_eq_inner_J]
      exact det2_frameN_frameE γ.r₀ γ.r0_ne_zero γ.hη (γ.D - alpha γ.r₁)
    have hnorm : ‖γ.pos s‖ ^ 2 = 1 + (s - (γ.l0 + γ.arcLen)) ^ 2 := by
      rw [hpos, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hn := norm_frameN γ.r0_ne_zero γ.η (γ.D - alpha γ.r₁)
      have he' := norm_frameE γ.r0_ne_zero γ.hη (γ.D - alpha γ.r₁)
      have horth := inner_frameN_frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)
      have horth' : @inner ℝ Vec2 _ (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
          (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁)) = 0 := by rw [real_inner_comm]; exact horth
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, he', horth, horth']
      ring
    rw [hdet, hnorm, one_div]

private lemma hasDerivAt_const_add_arctan_sub (c a x : ℝ) :
    HasDerivAt (fun u => c + Real.arctan (u - a)) (1 + (x - a) ^ 2)⁻¹ x := by
  have h1 : HasDerivAt (fun u => u - a) 1 x := (hasDerivAt_id x).sub_const a
  have h2 := (Real.hasDerivAt_arctan (x - a)).comp x h1
  rw [mul_one, one_div] at h2
  exact h2.const_add c

private lemma hasDerivAt_const_add_sub (c a x : ℝ) :
    HasDerivAt (fun u => c + (u - a)) 1 x :=
  ((hasDerivAt_id x).sub_const a).const_add c

private lemma hasDerivAt_polarAntideriv (γ : RefPath) (s : ℝ) :
    HasDerivAt (polarAntideriv γ) (γ.η * det2 (γ.pos s) (γ.eVec s) / ‖γ.pos s‖ ^ 2) s := by
  rw [polar_integrand_eq]
  by_cases h1 : s < γ.l0
  · have hle : s ≤ γ.l0 := le_of_lt h1
    simp only [hle, ↓reduceIte]
    have hev : polarAntideriv γ =ᶠ[𝓝 s] fun u => alpha γ.r₀ + Real.arctan (u - γ.l0) := by
      filter_upwards [Iio_mem_nhds h1] with u hu
      have hule : u ≤ γ.l0 := le_of_lt (mem_Iio.mp hu)
      simp only [polarAntideriv, hule, ↓reduceIte]
    exact (hasDerivAt_const_add_arctan_sub (alpha γ.r₀) γ.l0 s).congr_of_eventuallyEq hev
  · by_cases h2 : s = γ.l0
    · subst h2
      have h1val : (1 + (γ.l0 - γ.l0) ^ 2)⁻¹ = (1 : ℝ) := by norm_num
      simp only [le_refl, ↓reduceIte, h1val]
      have hleft : HasDerivWithinAt (polarAntideriv γ) 1 (Iic γ.l0) γ.l0 := by
        have hEq : EqOn (polarAntideriv γ) (fun u => alpha γ.r₀ + Real.arctan (u - γ.l0))
            (Iic γ.l0) := fun u hu => by simp only [polarAntideriv, mem_Iic.mp hu, ↓reduceIte]
        have hd0 := (hasDerivAt_const_add_arctan_sub (alpha γ.r₀) γ.l0 γ.l0).hasDerivWithinAt
          (s := Iic γ.l0)
        rw [h1val] at hd0
        exact hd0.congr hEq (hEq self_mem_Iic)
      have hright : HasDerivWithinAt (polarAntideriv γ) 1 (Ici γ.l0) γ.l0 := by
        have hnhds : Icc γ.l0 (γ.l0 + γ.arcLen) ∈ 𝓝[≥] γ.l0 :=
          Icc_mem_nhdsGE (by linarith [γ.arcLen_pos])
        have hev : polarAntideriv γ =ᶠ[𝓝[≥] γ.l0] fun u => alpha γ.r₀ + (u - γ.l0) := by
          filter_upwards [hnhds] with u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hlt
          · rw [polarAntideriv_l0]; ring
          · have hn : ¬ (u ≤ γ.l0) := not_le.mpr hlt
            simp only [polarAntideriv, hn, hu.2, ↓reduceIte]
        have hval : polarAntideriv γ γ.l0 = alpha γ.r₀ + (γ.l0 - γ.l0) := by
          rw [polarAntideriv_l0]; ring
        exact (hasDerivAt_const_add_sub (alpha γ.r₀) γ.l0 γ.l0).hasDerivWithinAt.congr_of_eventuallyEq
          hev hval
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := γ.l0)]
      exact hleft.union hright
    · have hs_gt : γ.l0 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : s < γ.l0 + γ.arcLen
      · have hn1 : ¬ (s ≤ γ.l0) := not_le.mpr hs_gt
        have hle2 : s ≤ γ.l0 + γ.arcLen := le_of_lt h3
        simp only [hn1, hle2, ↓reduceIte]
        have hev : polarAntideriv γ =ᶠ[𝓝 s] fun u => alpha γ.r₀ + (u - γ.l0) := by
          filter_upwards [Ioo_mem_nhds hs_gt h3] with u hu
          have hnu : ¬ (u ≤ γ.l0) := not_le.mpr hu.1
          have hleu : u ≤ γ.l0 + γ.arcLen := le_of_lt hu.2
          simp only [polarAntideriv, hnu, hleu, ↓reduceIte]
        exact (hasDerivAt_const_add_sub (alpha γ.r₀) γ.l0 s).congr_of_eventuallyEq hev
      · by_cases h4 : s = γ.l0 + γ.arcLen
        · subst h4
          have hnot1 : ¬ (γ.l0 + γ.arcLen ≤ γ.l0) := by linarith [γ.arcLen_pos]
          simp only [hnot1, le_refl, ↓reduceIte]
          have hleft : HasDerivWithinAt (polarAntideriv γ) 1
              (Iic (γ.l0 + γ.arcLen)) (γ.l0 + γ.arcLen) := by
            have hnhds : Icc γ.l0 (γ.l0 + γ.arcLen) ∈ 𝓝[≤] (γ.l0 + γ.arcLen) :=
              Icc_mem_nhdsLE (by linarith [γ.arcLen_pos])
            have hev : polarAntideriv γ =ᶠ[𝓝[≤] (γ.l0 + γ.arcLen)]
                fun u => alpha γ.r₀ + (u - γ.l0) := by
              filter_upwards [hnhds] with u hu
              rcases eq_or_lt_of_le hu.1 with rfl | hlt
              · rw [polarAntideriv_l0]; ring
              · have hnu : ¬ (u ≤ γ.l0) := not_le.mpr hlt
                simp only [polarAntideriv, hnu, hu.2, ↓reduceIte]
            have hval : polarAntideriv γ (γ.l0 + γ.arcLen) =
                alpha γ.r₀ + ((γ.l0 + γ.arcLen) - γ.l0) := by
              rw [polarAntideriv_arc_end]; unfold RefPath.arcLen; ring
            exact (hasDerivAt_const_add_sub (alpha γ.r₀) γ.l0
              (γ.l0 + γ.arcLen)).hasDerivWithinAt.congr_of_eventuallyEq hev hval
          have hright : HasDerivWithinAt (polarAntideriv γ) 1
              (Ici (γ.l0 + γ.arcLen)) (γ.l0 + γ.arcLen) := by
            have hEq : EqOn (polarAntideriv γ)
                (fun u => (γ.D - alpha γ.r₁) + Real.arctan (u - (γ.l0 + γ.arcLen)))
                (Ici (γ.l0 + γ.arcLen)) := by
              intro u hu
              rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hlt
              · dsimp only
                rw [polarAntideriv_arc_end, sub_self, Real.arctan_zero, add_zero]
              · have hn1' : ¬ (u ≤ γ.l0) := by linarith [γ.arcLen_pos]
                have hn2' : ¬ (u ≤ γ.l0 + γ.arcLen) := not_le.mpr hlt
                simp only [polarAntideriv, hn1', hn2', ↓reduceIte]
            have hd1 := (hasDerivAt_const_add_arctan_sub (γ.D - alpha γ.r₁)
              (γ.l0 + γ.arcLen) (γ.l0 + γ.arcLen)).hasDerivWithinAt (s := Ici (γ.l0 + γ.arcLen))
            have h1val : (1 + ((γ.l0 + γ.arcLen) - (γ.l0 + γ.arcLen)) ^ 2)⁻¹ = (1 : ℝ) := by
              norm_num
            rw [h1val] at hd1
            exact hd1.congr hEq (hEq self_mem_Ici)
          rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := γ.l0 + γ.arcLen)]
          exact hleft.union hright
        · have hs_gt2 : γ.l0 + γ.arcLen < s := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hn1 : ¬ (s ≤ γ.l0) := not_le.mpr hs_gt
          have hn2 : ¬ (s ≤ γ.l0 + γ.arcLen) := not_le.mpr hs_gt2
          simp only [hn1, hn2, ↓reduceIte]
          have hev : polarAntideriv γ =ᶠ[𝓝 s]
              fun u => (γ.D - alpha γ.r₁) + Real.arctan (u - (γ.l0 + γ.arcLen)) := by
            filter_upwards [Ioi_mem_nhds hs_gt2] with u hu
            have hgt : γ.l0 + γ.arcLen < u := mem_Ioi.mp hu
            have hn1' : ¬ (u ≤ γ.l0) := by linarith [γ.arcLen_pos]
            have hn2' : ¬ (u ≤ γ.l0 + γ.arcLen) := not_le.mpr hgt
            simp only [polarAntideriv, hn1', hn2', ↓reduceIte]
          exact (hasDerivAt_const_add_arctan_sub (γ.D - alpha γ.r₁)
            (γ.l0 + γ.arcLen) s).congr_of_eventuallyEq hev

/-! ## 3. Explicit Lifted Trajectory and Terminal Translation -/

/-- Helper: orthonormal velocity norm identity `‖b • n ± f • e‖ = 1` when `b² + f² = 1`. -/
private lemma norm_lifted_vel {n e : Vec2} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (horth : @inner ℝ Vec2 _ n e = 0) {b f : ℝ} (hunit : b ^ 2 + f ^ 2 = 1) :
    ‖b • n + f • e‖ = 1 ∧ ‖b • n - f • e‖ = 1 := by
  have horth' : @inner ℝ Vec2 _ e n = 0 := by rw [real_inner_comm]; exact horth
  have h1 : ‖b • n + f • e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hn, he, horth, horth']
    linarith
  have h2 : ‖b • n - f • e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hn, he, horth, horth']
    linarith
  exact ⟨by nlinarith [norm_nonneg (b • n + f • e)], by nlinarith [norm_nonneg (b • n - f • e)]⟩

/-- Helper: continuity of the midpoint-displacement integrand along `γ`. -/
private lemma continuousOn_liftMidpointIntegrand (γ : RefPath) {p : Vec2}
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn
      (fun u => ((@inner ℝ Vec2 _ p (γ.nVec u)) / fp p (γ.eVec u)) • γ.nVec u)
      (Icc 0 γ.totalLen) := by
  have hnum : ContinuousOn (fun u => @inner ℝ Vec2 _ p (γ.nVec u)) (Icc 0 γ.totalLen) :=
    (continuous_const.inner γ.continuous_nVec).continuousOn
  have hden : ContinuousOn (fun u => fp p (γ.eVec u)) (Icc 0 γ.totalLen) :=
    ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
  exact (hnum.div hden (fun u hu => ne_of_gt (hf u hu))).smul γ.continuous_nVec.continuousOn

/-- Helper: polar angle integral on `[0, T0]` equals `γ.D`. -/
private lemma polar_integral_lift_head (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ∫ u in (0 : ℝ)..(liftDuration γ p),
      γ.η * det2 (γ.pos (arcOfTime γ p hp hf u))
        (fp p (γ.eVec (arcOfTime γ p hp hf u)) • γ.eVec (arcOfTime γ p hp hf u)) /
        ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2 = γ.D := by
  have hT0_nonneg : 0 ≤ liftDuration γ p := le_of_lt (liftDuration_pos γ hp hf)
  set φ : ℝ → ℝ := fun u =>
    γ.η * det2 (γ.pos (arcOfTime γ p hp hf u))
      (fp p (γ.eVec (arcOfTime γ p hp hf u)) • γ.eVec (arcOfTime γ p hp hf u)) /
      ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 (liftDuration γ p)) := by
    have hEq : EqOn φ (fun u =>
        γ.η * (fp p (γ.eVec (arcOfTime γ p hp hf u)) *
          det2 (γ.pos (arcOfTime γ p hp hf u)) (γ.eVec (arcOfTime γ p hp hf u))) /
          ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2)
        (Icc 0 (liftDuration γ p)) := by
      intro u _
      simp only [φ]
      congr 2
      rw [det2_eq_inner_J, inner_smul_right, ← det2_eq_inner_J]
    have hc_s := continuousOn_arcOfTime γ p hp hf
    have hc_pos : ContinuousOn (fun u => γ.pos (arcOfTime γ p hp hf u)) (Icc 0 (liftDuration γ p)) :=
      γ.continuous_pos.comp_continuousOn hc_s
    have hc_e : ContinuousOn (fun u => γ.eVec (arcOfTime γ p hp hf u)) (Icc 0 (liftDuration γ p)) :=
      γ.continuous_eVec.comp_continuousOn hc_s
    have hc_fp : ContinuousOn (fun u => fp p (γ.eVec (arcOfTime γ p hp hf u))) (Icc 0 (liftDuration γ p)) :=
      ((continuous_fp_right p).comp γ.continuous_eVec).comp_continuousOn hc_s
    have hc_det : ContinuousOn
        (fun u => det2 (γ.pos (arcOfTime γ p hp hf u)) (γ.eVec (arcOfTime γ p hp hf u)))
        (Icc 0 (liftDuration γ p)) := by
      have hdet_eq : ∀ u, det2 (γ.pos (arcOfTime γ p hp hf u)) (γ.eVec (arcOfTime γ p hp hf u)) =
          @inner ℝ Vec2 _ (JCLM (γ.pos (arcOfTime γ p hp hf u))) (γ.eVec (arcOfTime γ p hp hf u)) :=
        fun u => det2_eq_inner_J _ _
      simp_rw [hdet_eq]
      exact (JCLM.continuous.comp_continuousOn hc_pos).inner hc_e
    have hc_num : ContinuousOn
        (fun u => γ.η * (fp p (γ.eVec (arcOfTime γ p hp hf u)) *
          det2 (γ.pos (arcOfTime γ p hp hf u)) (γ.eVec (arcOfTime γ p hp hf u))))
        (Icc 0 (liftDuration γ p)) :=
      continuousOn_const.mul (hc_fp.mul hc_det)
    have hc_den : ContinuousOn (fun u => ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2)
        (Icc 0 (liftDuration γ p)) := (hc_pos.norm).pow 2
    have hden_ne : ∀ u ∈ Icc 0 (liftDuration γ p), ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2 ≠ 0 := by
      intro u hu
      have hge := γ.norm_pos_ge_one (arcOfTime γ p hp hf u) (arcOfTime_mem γ p hp hf hu)
      positivity
    exact (hc_num.div hc_den hden_ne).congr hEq
  have hφ_int : IntervalIntegrable φ volume 0 (liftDuration γ p) :=
    hφ_cont.intervalIntegrable_of_Icc hT0_nonneg
  have hcont_θ : ContinuousOn (fun u => polarAntideriv γ (arcOfTime γ p hp hf u))
      (Icc 0 (liftDuration γ p)) := by
    have hθ_cont : Continuous (polarAntideriv γ) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_polarAntideriv γ x).continuousAt
    exact hθ_cont.comp_continuousOn (continuousOn_arcOfTime γ p hp hf)
  have hderiv_θ : ∀ u ∈ Ioo 0 (liftDuration γ p),
      HasDerivAt (fun x => polarAntideriv γ (arcOfTime γ p hp hf x)) (φ u) u := by
    intro u hu
    have hd1 := hasDerivAt_polarAntideriv γ (arcOfTime γ p hp hf u)
    have hd2 := hasDerivAt_arcOfTime γ p hp hf hu
    have hcomp := hd1.comp u hd2
    have hval : (γ.η * det2 (γ.pos (arcOfTime γ p hp hf u)) (γ.eVec (arcOfTime γ p hp hf u)) /
        ‖γ.pos (arcOfTime γ p hp hf u)‖ ^ 2) *
        fp p (γ.eVec (arcOfTime γ p hp hf u)) = φ u := by
      simp only [φ, det2_eq_inner_J, inner_smul_right]
      ring
    rw [hval] at hcomp
    exact hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hT0_nonneg hcont_θ hderiv_θ hφ_int
  rw [hftc, arcOfTime_liftDuration, arcOfTime_zero, polarAntideriv_totalLen,
    polarAntideriv_zero, sub_zero]

/-- Helper: FTC for a general `Vec2`-valued antiderivative composed with `arcOfTime`. -/
private lemma integral_comp_arcOfTime_eq {γ : RefPath} {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {g : ℝ → Vec2} (hg : ContinuousOn g (Icc 0 γ.totalLen))
    {v : ℝ → Vec2} (hv_cont : ContinuousOn v (Icc 0 (liftDuration γ p)))
    (hv_eq : ∀ u ∈ Ioo 0 (liftDuration γ p),
      fp p (γ.eVec (arcOfTime γ p hp hf u)) • g (arcOfTime γ p hp hf u) = v u)
    {t : ℝ} (ht : t ∈ Icc 0 (liftDuration γ p)) :
    (∫ x in (0 : ℝ)..(arcOfTime γ p hp hf t), g x) = ∫ u in (0 : ℝ)..t, v u := by
  have hT0_nonneg : 0 ≤ liftDuration γ p := le_of_lt (liftDuration_pos γ hp hf)
  have hc_s := continuousOn_arcOfTime γ p hp hf
  have hF_cont : ContinuousOn (fun u => ∫ x in (0 : ℝ)..u, g x) (Icc 0 γ.totalLen) :=
    fun _ hu => (hasDerivWithinAt_integral_Icc γ.totalLen_pos hg hu).continuousWithinAt
  have hcont_sub : ContinuousOn (fun u => ∫ x in (0 : ℝ)..(arcOfTime γ p hp hf u), g x) (Icc 0 t) :=
    (hF_cont.comp hc_s (fun u hu => arcOfTime_mem γ p hp hf hu)).mono (Icc_subset_Icc_right ht.2)
  have hderiv_sub : ∀ u ∈ Ioo 0 t,
      HasDerivAt (fun y => ∫ x in (0 : ℝ)..(arcOfTime γ p hp hf y), g x) (v u) u := by
    intro u hu
    have hu_ioo : u ∈ Ioo 0 (liftDuration γ p) := ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
    have hsu_ioo := arcOfTime_mem_Ioo γ p hp hf hu_ioo
    have hd1 := hasDerivAt_integral_Ioo γ.totalLen_pos hg hsu_ioo
    have hd2 := hasDerivAt_arcOfTime γ p hp hf hu_ioo
    have hcomp := hd1.scomp u hd2
    rw [hv_eq u hu_ioo] at hcomp
    exact hcomp
  have hv_int : IntervalIntegrable v volume 0 (liftDuration γ p) :=
    hv_cont.intervalIntegrable_of_Icc hT0_nonneg
  have hint_sub : IntervalIntegrable v volume 0 t :=
    hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT0_nonneg]; exact ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_sub hderiv_sub hint_sub
  rw [arcOfTime_zero, intervalIntegral.integral_same, sub_zero] at hftc
  exact hftc.symm

/-- Helper: FTC for the lifted midpoint trajectory on `[0, T0]`. -/
private lemma lift_midpoint_ftc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn
      (fun t => (@inner ℝ Vec2 _ p (γ.nVec (arcOfTime γ p hp hf t))) •
        γ.nVec (arcOfTime γ p hp hf t))
      (Icc 0 (liftDuration γ p)) ∧
    ∀ t ∈ Icc 0 (liftDuration γ p),
      (∫ v in (0 : ℝ)..(arcOfTime γ p hp hf t),
        ((@inner ℝ Vec2 _ p (γ.nVec v)) / fp p (γ.eVec v)) • γ.nVec v) =
      ∫ u in (0 : ℝ)..t,
        (@inner ℝ Vec2 _ p (γ.nVec (arcOfTime γ p hp hf u))) •
          γ.nVec (arcOfTime γ p hp hf u) := by
  have hc_v : Continuous (fun s => (@inner ℝ Vec2 _ p (γ.nVec s)) • γ.nVec s) :=
    ((innerSL ℝ p).continuous.comp γ.continuous_nVec).smul γ.continuous_nVec
  have hvm_cont : ContinuousOn
      (fun t => (@inner ℝ Vec2 _ p (γ.nVec (arcOfTime γ p hp hf t))) •
        γ.nVec (arcOfTime γ p hp hf t))
      (Icc 0 (liftDuration γ p)) :=
    hc_v.comp_continuousOn (continuousOn_arcOfTime γ p hp hf)
  refine ⟨hvm_cont, fun t ht => ?_⟩
  exact integral_comp_arcOfTime_eq hp hf (continuousOn_liftMidpointIntegrand γ hf) hvm_cont
    (fun u hu => by
      have hsu := arcOfTime_mem_Ioo γ p hp hf hu
      have hfp_ne : fp p (γ.eVec (arcOfTime γ p hp hf u)) ≠ 0 :=
        ne_of_gt (hf _ ⟨le_of_lt hsu.1, le_of_lt hsu.2⟩)
      rw [smul_smul, mul_div_cancel₀ _ hfp_ne]) ht

/-- Helper: FTC for the lifted relative trajectory on `[0, T0]`. -/
private lemma lift_rel_ftc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    ContinuousOn
      (fun t => fp p (γ.eVec (arcOfTime γ p hp hf t)) • γ.eVec (arcOfTime γ p hp hf t))
      (Icc 0 (liftDuration γ p)) ∧
    ∀ t ∈ Icc 0 (liftDuration γ p),
      γ.pos (arcOfTime γ p hp hf t) =
        γ.r₀ + ∫ u in (0 : ℝ)..t,
          fp p (γ.eVec (arcOfTime γ p hp hf u)) • γ.eVec (arcOfTime γ p hp hf u) := by
  have hT0_nonneg : 0 ≤ liftDuration γ p := le_of_lt (liftDuration_pos γ hp hf)
  have hc_s := continuousOn_arcOfTime γ p hp hf
  have hc_e : ContinuousOn (fun t => γ.eVec (arcOfTime γ p hp hf t)) (Icc 0 (liftDuration γ p)) :=
    γ.continuous_eVec.comp_continuousOn hc_s
  have hc_fp : ContinuousOn (fun t => fp p (γ.eVec (arcOfTime γ p hp hf t)))
      (Icc 0 (liftDuration γ p)) :=
    (continuous_fp_right p).comp_continuousOn hc_e
  have hvr_cont := hc_fp.smul hc_e
  refine ⟨hvr_cont, ?_⟩
  have hvr_int : IntervalIntegrable
      (fun t => fp p (γ.eVec (arcOfTime γ p hp hf t)) • γ.eVec (arcOfTime γ p hp hf t))
      volume 0 (liftDuration γ p) := hvr_cont.intervalIntegrable_of_Icc hT0_nonneg
  intro t ht
  have hcont_sub : ContinuousOn (fun u => γ.pos (arcOfTime γ p hp hf u)) (Icc 0 t) :=
    (γ.continuous_pos.comp_continuousOn hc_s).mono (Icc_subset_Icc_right ht.2)
  have hderiv_sub : ∀ u ∈ Ioo 0 t,
      HasDerivAt (fun x => γ.pos (arcOfTime γ p hp hf x))
        (fp p (γ.eVec (arcOfTime γ p hp hf u)) • γ.eVec (arcOfTime γ p hp hf u)) u := by
    intro u hu
    have hu_ioo : u ∈ Ioo 0 (liftDuration γ p) := ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
    exact (γ.hasDerivAt_pos (arcOfTime γ p hp hf u)).scomp u (hasDerivAt_arcOfTime γ p hp hf hu_ioo)
  have hint_sub := hvr_int.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT0_nonneg]; exact ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_sub hderiv_sub hint_sub
  rw [arcOfTime_zero, γ.pos_zero] at hftc
  rw [hftc]
  abel

/-- **General feasible lifted motion**: for any non-singular `p` (`‖p‖ ≤ 1`, `fp p (γ.eVec s) > 0`
on `[0, L]`), lifting `γ` at time scale `t(s)` and appending a unit-speed common translation by
the residual midpoint vector `W = netM - liftMidpointDisp γ p` produces a unit-speed
`AdmissibleMotion` of total duration `liftDuration γ p + ‖W‖`, with exact polar angle integral
`γ.D` and relative trajectory tracking `γ.pos ∘ arcOfTime`. -/
theorem exists_lifted_motion_general
    {A₀ A₁ B₀ B₁ : Vec2} (γ : RefPath)
    (hr₀ : γ.r₀ = relVec A₀ B₀) (hr₁ : γ.r₁ = relVec A₁ B₁)
    {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    let W := netM A₀ A₁ B₀ B₁ - liftMidpointDisp γ p
    ∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ (liftDuration γ p + ‖W‖),
      μ.IsUnitSpeed ∧
      (∫ u in (0 : ℝ)..(liftDuration γ p + ‖W‖),
        γ.η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2) = γ.D ∧
      (∀ t ∈ Set.Icc 0 (liftDuration γ p),
        μ.r t = γ.pos (arcOfTime γ p hp hf t)) ∧
      (∀ t ∈ Set.Icc (liftDuration γ p) (liftDuration γ p + ‖W‖),
        μ.r t = γ.r₁) := by
  intro W
  set T0 := liftDuration γ p with hT0_def
  set T := T0 + ‖W‖ with hT_def
  have hT0_nonneg : 0 ≤ T0 := le_of_lt (liftDuration_pos γ hp hf)
  have hW_nonneg : 0 ≤ ‖W‖ := norm_nonneg W
  have hT0_le_T : T0 ≤ T := by linarith
  have hT_nonneg : 0 ≤ T := by linarith
  set s := arcOfTime γ p hp hf with hs_def
  have hs_T0 : s T0 = γ.totalLen := by rw [hs_def, hT0_def, arcOfTime_liftDuration]
  set uW : Vec2 := if W = 0 then 0 else (‖W‖)⁻¹ • W with huW_def
  have huW_smul : ‖W‖ • uW = W := by
    by_cases hW : W = 0
    · simp [huW_def, hW]
    · simp only [huW_def, hW, ↓reduceIte, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hW), one_smul]
  have huW_norm : W ≠ 0 → ‖uW‖ = 1 := by
    intro hW
    simp only [huW_def, hW, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg W)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW)]
  set gM : ℝ → Vec2 := fun u => ((@inner ℝ Vec2 _ p (γ.nVec u)) / fp p (γ.eVec u)) • γ.nVec u
  set mArc : ℝ → Vec2 := fun u => midpoint A₀ B₀ + ∫ v in (0 : ℝ)..u, gM v
  set m_fn : ℝ → Vec2 := fun t =>
    if t ≤ T0 then mArc (s t) else mArc γ.totalLen + (t - T0) • uW
  set r_fn : ℝ → Vec2 := fun t =>
    if t ≤ T0 then γ.pos (s t) else γ.r₁
  set A_fn : ℝ → Vec2 := fun t => m_fn t + r_fn t
  set B_fn : ℝ → Vec2 := fun t => m_fn t - r_fn t
  set vm_fn : ℝ → Vec2 := fun t =>
    if t ≤ T0 then (@inner ℝ Vec2 _ p (γ.nVec (s t))) • γ.nVec (s t) else uW
  set vr_fn : ℝ → Vec2 := fun t =>
    if t ≤ T0 then fp p (γ.eVec (s t)) • γ.eVec (s t) else 0
  set vA_fn : ℝ → Vec2 := fun t => vm_fn t + vr_fn t
  set vB_fn : ℝ → Vec2 := fun t => vm_fn t - vr_fn t
  -- FTC and continuity on [0, T0] from helpers
  rcases lift_midpoint_ftc γ hp hf with ⟨hvm0_cont, hvm0_ftc⟩
  rcases lift_rel_ftc γ hp hf with ⟨hvr0_cont, hvr0_ftc⟩
  have hvm_cont0 : ContinuousOn vm_fn (Icc 0 T0) :=
    hvm0_cont.congr (fun t ht => by
      have hle : t ≤ T0 := by rw [hT0_def]; exact ht.2
      simp only [vm_fn, hle, ↓reduceIte, hs_def])
  have hvr_cont0 : ContinuousOn vr_fn (Icc 0 T0) :=
    hvr0_cont.congr (fun t ht => by
      have hle : t ≤ T0 := by rw [hT0_def]; exact ht.2
      simp only [vr_fn, hle, ↓reduceIte, hs_def])
  have hvm_int0 : IntervalIntegrable vm_fn volume 0 T0 := hvm_cont0.intervalIntegrable_of_Icc hT0_nonneg
  have hvr_int0 : IntervalIntegrable vr_fn volume 0 T0 := hvr_cont0.intervalIntegrable_of_Icc hT0_nonneg
  have hvm_int1 : IntervalIntegrable vm_fn volume T0 T := by
    refine (intervalIntegrable_const (c := uW)).congr ?_
    intro t ht; rw [uIoc_of_le hT0_le_T] at ht; simp [vm_fn, not_le.mpr ht.1]
  have hvr_int1 : IntervalIntegrable vr_fn volume T0 T := by
    refine (intervalIntegrable_const (c := (0 : Vec2))).congr ?_
    intro t ht; rw [uIoc_of_le hT0_le_T] at ht; simp [vr_fn, not_le.mpr ht.1]
  have hvm_int : IntervalIntegrable vm_fn volume 0 T := hvm_int0.trans hvm_int1
  have hvr_int : IntervalIntegrable vr_fn volume 0 T := hvr_int0.trans hvr_int1
  have hm_eq0 : ∀ t ∈ Icc 0 T0, m_fn t = midpoint A₀ B₀ + ∫ u in (0 : ℝ)..t, vm_fn u := by
    intro t ht
    simp only [m_fn, ht.2, ↓reduceIte, mArc]
    congr 1
    have h1 := hvm0_ftc t ht
    have hcongr : ∫ u in (0 : ℝ)..t, (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u) =
        ∫ u in (0 : ℝ)..t, vm_fn u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      simp [vm_fn, le_trans hu.2 ht.2]
    rw [← hcongr]
    exact h1
  have hr_eq0 : ∀ t ∈ Icc 0 T0, r_fn t = relVec A₀ B₀ + ∫ u in (0 : ℝ)..t, vr_fn u := by
    intro t ht
    simp only [r_fn, ht.2, ↓reduceIte]
    have h1 := hvr0_ftc t ht
    have hcongr : ∫ u in (0 : ℝ)..t, fp p (γ.eVec (s u)) • γ.eVec (s u) =
        ∫ u in (0 : ℝ)..t, vr_fn u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      simp [vr_fn, le_trans hu.2 ht.2]
    rw [← hcongr, ← hr₀]
    exact h1
  have hm_eq : ∀ t ∈ Icc 0 T, m_fn t = midpoint A₀ B₀ + ∫ u in (0 : ℝ)..t, vm_fn u := by
    intro t ht
    by_cases hle : t ≤ T0
    · exact hm_eq0 t ⟨ht.1, hle⟩
    · push Not at hle
      have hi2 : IntervalIntegrable vm_fn volume T0 t :=
        hvm_int1.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hT0_le_T]; exact ⟨le_of_lt hle, ht.2⟩))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hvm_int0 hi2).symm
      have htail : ∫ u in T0..t, vm_fn u = (t - T0) • uW := by
        have hcongr : ∫ u in T0..t, vm_fn u = ∫ _ in T0..t, uW := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with u hu
          rw [uIoc_of_le (le_of_lt hle)] at hu
          simp [vm_fn, not_le.mpr hu.1]
        rw [hcongr, intervalIntegral.integral_const]
      have hmT0 := hm_eq0 T0 ⟨hT0_nonneg, le_refl T0⟩
      simp only [m_fn, le_refl, ↓reduceIte] at hmT0
      rw [hs_T0] at hmT0
      simp only [m_fn, not_le.mpr hle, ↓reduceIte]
      rw [hsplit, htail, hmT0, add_assoc]
  have hr_eq : ∀ t ∈ Icc 0 T, r_fn t = relVec A₀ B₀ + ∫ u in (0 : ℝ)..t, vr_fn u := by
    intro t ht
    by_cases hle : t ≤ T0
    · exact hr_eq0 t ⟨ht.1, hle⟩
    · push Not at hle
      have hi2 : IntervalIntegrable vr_fn volume T0 t :=
        hvr_int1.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hT0_le_T]; exact ⟨le_of_lt hle, ht.2⟩))
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hvr_int0 hi2).symm
      have htail : ∫ u in T0..t, vr_fn u = 0 := by
        have hcongr : ∫ u in T0..t, vr_fn u = ∫ _ in T0..t, (0 : Vec2) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with u hu
          rw [uIoc_of_le (le_of_lt hle)] at hu
          simp [vr_fn, not_le.mpr hu.1]
        rw [hcongr, intervalIntegral.integral_zero]
      have hrT0 := hr_eq0 T0 ⟨hT0_nonneg, le_refl T0⟩
      simp only [r_fn, le_refl, ↓reduceIte] at hrT0
      rw [hs_T0, γ.pos_totalLen] at hrT0
      simp only [r_fn, not_le.mpr hle, ↓reduceIte]
      rw [hsplit, htail, add_zero, hrT0]
  have hA_eq : ∀ t ∈ Icc 0 T, A_fn t = A₀ + ∫ u in (0 : ℝ)..t, vA_fn u := by
    intro t ht
    have hi1 := hvm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT_nonneg]; exact ht))
    have hi2 := hvr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT_nonneg]; exact ht))
    simp only [A_fn, vA_fn]
    rw [hm_eq t ht, hr_eq t ht, intervalIntegral.integral_add hi1 hi2]
    have h0 := midpoint_add_relVec A₀ B₀
    calc (midpoint A₀ B₀ + ∫ u in (0 : ℝ)..t, vm_fn u) +
          (relVec A₀ B₀ + ∫ u in (0 : ℝ)..t, vr_fn u)
        = (midpoint A₀ B₀ + relVec A₀ B₀) +
          ((∫ u in (0 : ℝ)..t, vm_fn u) + ∫ u in (0 : ℝ)..t, vr_fn u) := by abel
      _ = A₀ + ((∫ u in (0 : ℝ)..t, vm_fn u) + ∫ u in (0 : ℝ)..t, vr_fn u) := by rw [h0]
  have hB_eq : ∀ t ∈ Icc 0 T, B_fn t = B₀ + ∫ u in (0 : ℝ)..t, vB_fn u := by
    intro t ht
    have hi1 := hvm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT_nonneg]; exact ht))
    have hi2 := hvr_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT_nonneg]; exact ht))
    simp only [B_fn, vB_fn]
    rw [hm_eq t ht, hr_eq t ht, intervalIntegral.integral_sub hi1 hi2]
    have h0 := midpoint_sub_relVec A₀ B₀
    calc (midpoint A₀ B₀ + ∫ u in (0 : ℝ)..t, vm_fn u) -
          (relVec A₀ B₀ + ∫ u in (0 : ℝ)..t, vr_fn u)
        = (midpoint A₀ B₀ - relVec A₀ B₀) +
          ((∫ u in (0 : ℝ)..t, vm_fn u) - ∫ u in (0 : ℝ)..t, vr_fn u) := by abel
      _ = B₀ + ((∫ u in (0 : ℝ)..t, vm_fn u) - ∫ u in (0 : ℝ)..t, vr_fn u) := by rw [h0]
  have hm_end : m_fn T = midpoint A₁ B₁ := by
    by_cases hW : W = 0
    · have hTeq : T = T0 := by simp [hT_def, hW]
      rw [hTeq]
      simp only [m_fn, le_refl, ↓reduceIte]
      rw [hs_T0]
      have hdisp : liftMidpointDisp γ p = netM A₀ A₁ B₀ B₁ := (sub_eq_zero.mp hW).symm
      change midpoint A₀ B₀ + liftMidpointDisp γ p = midpoint A₁ B₁
      rw [hdisp, netM]; abel
    · have hlt : T0 < T := by have := norm_pos_iff.mpr hW; linarith
      simp only [m_fn, not_le.mpr hlt, ↓reduceIte]
      have hdiff : T - T0 = ‖W‖ := by linarith
      rw [hdiff, huW_smul]
      change (midpoint A₀ B₀ + liftMidpointDisp γ p) +
          (netM A₀ A₁ B₀ B₁ - liftMidpointDisp γ p) = midpoint A₁ B₁
      unfold netM; abel
  have hr_end : r_fn T = relVec A₁ B₁ := by
    by_cases hle : T ≤ T0
    · rw [le_antisymm hle hT0_le_T]
      simp only [r_fn, le_refl, ↓reduceIte]
      rw [hs_T0, γ.pos_totalLen, hr₁]
    · simp only [r_fn, hle, ↓reduceIte, hr₁]
  have hsep : ∀ t ∈ Icc 0 T, 2 ≤ ‖A_fn t - B_fn t‖ := by
    intro t ht
    have hdiff : A_fn t - B_fn t = (2 : ℝ) • r_fn t := by
      simp only [A_fn, B_fn, two_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hr_ge : 1 ≤ ‖r_fn t‖ := by
      by_cases hle : t ≤ T0
      · simp only [r_fn, hle, ↓reduceIte]
        exact γ.norm_pos_ge_one (s t) (arcOfTime_mem γ p hp hf ⟨ht.1, hle⟩)
      · simp only [r_fn, hle, ↓reduceIte]; exact γ.h1
    linarith
  have hunit_spd : ∀ t ∈ Icc 0 T, ‖vA_fn t‖ = 1 ∧ ‖vB_fn t‖ = 1 := by
    intro t ht
    by_cases hle : t ≤ T0
    · simp only [vA_fn, vB_fn, vm_fn, vr_fn, hle, ↓reduceIte]
      have hsq := fp_eVec_sq_add_inner_sq γ hp (s t)
      exact norm_lifted_vel (γ.norm_nVec (s t)) (γ.norm_eVec (s t))
        (γ.inner_nVec_eVec (s t)) (by linarith)
    · have hW : W ≠ 0 := by
        intro h0
        have hTeq : T = T0 := by simp [hT_def, h0]
        exact hle (hTeq ▸ ht.2)
      simp only [vA_fn, vB_fn, vm_fn, vr_fn, hle, ↓reduceIte, add_zero, sub_zero]
      exact ⟨huW_norm hW, huW_norm hW⟩
  let μ : AdmissibleMotion A₀ A₁ B₀ B₁ T :=
    { hT := hT_nonneg
      A := A_fn
      B := B_fn
      vA := vA_fn
      vB := vB_fn
      int_vA := hvm_int.add hvr_int
      int_vB := hvm_int.sub hvr_int
      A_eq := hA_eq
      B_eq := hB_eq
      A_end := by simp only [A_fn, hm_end, hr_end, midpoint_add_relVec]
      B_end := by simp only [B_fn, hm_end, hr_end, midpoint_sub_relVec]
      sep := hsep
      spdA := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun t ht => le_of_eq (hunit_spd t ht).1
      spdB := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun t ht => le_of_eq (hunit_spd t ht).2 }
  have hμr : ∀ u, μ.r u = r_fn u := by
    intro u
    change relVec (m_fn u + r_fn u) (m_fn u - r_fn u) = r_fn u
    unfold relVec
    have : (m_fn u + r_fn u) - (m_fn u - r_fn u) = (2 : ℝ) • r_fn u := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hμvr : ∀ u, μ.vr u = vr_fn u := by
    intro u
    change relVec (vm_fn u + vr_fn u) (vm_fn u - vr_fn u) = vr_fn u
    unfold relVec
    have : (vm_fn u + vr_fn u) - (vm_fn u - vr_fn u) = (2 : ℝ) • vr_fn u := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht => Or.inr (hunit_spd t ht).1
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht => Or.inr (hunit_spd t ht).2
  · set φ : ℝ → ℝ := fun u => γ.η * det2 (μ.r u) (μ.vr u) / ‖μ.r u‖ ^ 2
    have hφ_int0 : IntervalIntegrable φ volume 0 T0 := by
      have hEq : EqOn φ (fun u =>
          γ.η * (fp p (γ.eVec (s u)) * det2 (γ.pos (s u)) (γ.eVec (s u))) / ‖γ.pos (s u)‖ ^ 2)
          (Icc 0 T0) := by
        intro u hu
        simp only [φ, hμr, hμvr, r_fn, vr_fn, hu.2, ↓reduceIte]
        congr 2
        rw [det2_eq_inner_J, inner_smul_right, ← det2_eq_inner_J]
      have hc_s := continuousOn_arcOfTime γ p hp hf
      have hc_pos := γ.continuous_pos.comp_continuousOn hc_s
      have hc_e := γ.continuous_eVec.comp_continuousOn hc_s
      have hc_fp := ((continuous_fp_right p).comp γ.continuous_eVec).comp_continuousOn hc_s
      have hc_det : ContinuousOn (fun u => det2 (γ.pos (s u)) (γ.eVec (s u))) (Icc 0 T0) := by
        have hdet_eq : ∀ u, det2 (γ.pos (s u)) (γ.eVec (s u)) =
            @inner ℝ Vec2 _ (JCLM (γ.pos (s u))) (γ.eVec (s u)) := fun u => det2_eq_inner_J _ _
        simp_rw [hdet_eq]
        exact (JCLM.continuous.comp_continuousOn hc_pos).inner hc_e
      have hc_num : ContinuousOn
          (fun u => γ.η * (fp p (γ.eVec (s u)) * det2 (γ.pos (s u)) (γ.eVec (s u)))) (Icc 0 T0) :=
        continuousOn_const.mul (hc_fp.mul hc_det)
      have hden_ne : ∀ u ∈ Icc 0 T0, ‖γ.pos (s u)‖ ^ 2 ≠ 0 := by
        intro u hu
        have hge := γ.norm_pos_ge_one (s u) (arcOfTime_mem γ p hp hf hu)
        positivity
      exact (hc_num.div ((hc_pos.norm).pow 2) hden_ne).congr hEq
        |>.intervalIntegrable_of_Icc hT0_nonneg
    have hφ_int1 : IntervalIntegrable φ volume T0 T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
      intro u hu; rw [uIoc_of_le hT0_le_T] at hu
      simp [φ, hμr, hμvr, vr_fn, not_le.mpr hu.1, det2]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hφ_int0 hφ_int1).symm
    have htail : ∫ u in T0..T, φ u = 0 := by
      have hcongr : ∫ u in T0..T, φ u = ∫ _ in T0..T, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [uIoc_of_le hT0_le_T] at hu
        simp [φ, hμr, hμvr, vr_fn, not_le.mpr hu.1, det2]
      rw [hcongr, intervalIntegral.integral_zero]
    have hhead : ∫ u in (0 : ℝ)..T0, φ u = γ.D := by
      have hcongr : ∫ u in (0 : ℝ)..T0, φ u =
          ∫ u in (0 : ℝ)..T0,
            γ.η * det2 (γ.pos (s u)) (fp p (γ.eVec (s u)) • γ.eVec (s u)) / ‖γ.pos (s u)‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hT0_nonneg] at hu
        simp [φ, hμr, hμvr, r_fn, vr_fn, hu.2]
      rw [hcongr]
      exact polar_integral_lift_head γ hp hf
    change ∫ u in (0 : ℝ)..T, φ u = γ.D
    rw [hsplit, hhead, htail, add_zero]
  · intro t ht
    rw [hμr]; simp [r_fn, ht.2, hs_def]
  · intro t ht
    rw [hμr]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [r_fn, le_refl, ↓reduceIte]
      rw [hs_T0, γ.pos_totalLen]
    · simp [r_fn, not_le.mpr hlt]

/-! ## 4. Duality Gap Identity and Exact Optimality Duration Equality -/

lemma liftDuration_eq_integral_fp_add_inner (γ : RefPath)
    {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    liftDuration γ p =
      (∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) +
        @inner ℝ Vec2 _ p (liftMidpointDisp γ p) := by
  have hint_fp : IntervalIntegrable (fun s => fp p (γ.eVec s)) volume 0 γ.totalLen :=
    ((continuous_fp_right p).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
  have hint_g : IntervalIntegrable
      (fun s => ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s)
      volume 0 γ.totalLen :=
    (continuousOn_liftMidpointIntegrand γ hf).intervalIntegrable_of_Icc (le_of_lt γ.totalLen_pos)
  have hinner_comm : @inner ℝ Vec2 _ p (liftMidpointDisp γ p) =
      ∫ s in (0 : ℝ)..γ.totalLen, (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 / fp p (γ.eVec s) := by
    unfold liftMidpointDisp
    have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm hint_g
    change (innerSL ℝ p) (∫ s in (0 : ℝ)..γ.totalLen,
      ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s) = _
    rw [← hcomm]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [innerSL_apply_apply, inner_smul_right]
    ring
  have hint_sq : IntervalIntegrable
      (fun s => (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 / fp p (γ.eVec s))
      volume 0 γ.totalLen := by
    have hnum : ContinuousOn (fun s => (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2) (Icc 0 γ.totalLen) :=
      ((continuous_const.inner γ.continuous_nVec).pow 2).continuousOn
    have hden : ContinuousOn (fun s => fp p (γ.eVec s)) (Icc 0 γ.totalLen) :=
      ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
    exact (hnum.div hden (fun s hs => ne_of_gt (hf s hs))).intervalIntegrable_of_Icc
      (le_of_lt γ.totalLen_pos)
  rw [hinner_comm, ← intervalIntegral.integral_add hint_fp hint_sq]
  unfold liftDuration timeOfArc
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
  have hf_ne : fp p (γ.eVec s) ≠ 0 := ne_of_gt (hf s hs)
  have hsq := fp_eVec_sq_add_inner_sq γ hp s
  field_simp [hf_ne]
  linarith

/-- **Residual Gap Identity (Eq. 3 / `eq:gap`)**:
`(T₀ + ‖W‖) - (⟪p, M⟫ + ∫₀ᴸ f_p(e(s)) ds) = ‖W‖ - ⟪p, W⟫`. -/
theorem lift_gap_identity {M : Vec2} (γ : RefPath)
    {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    let W := M - liftMidpointDisp γ p
    (liftDuration γ p + ‖W‖) -
      (@inner ℝ Vec2 _ p M + ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) =
      ‖W‖ - @inner ℝ Vec2 _ p W := by
  intro W
  have hdur := liftDuration_eq_integral_fp_add_inner γ hp hf
  have hW : @inner ℝ Vec2 _ p W =
      @inner ℝ Vec2 _ p M - @inner ℝ Vec2 _ p (liftMidpointDisp γ p) :=
    inner_sub_right p M (liftMidpointDisp γ p)
  linarith

/-- **Exact Optimality Duration Equality**:
If either `W = 0` (interior maximizer) or `‖p‖ = 1` with `W = λ • p` for some `λ ≥ 0`
(boundary maximizer), then the lifted duration equals the dual objective value. -/
theorem lift_duration_eq_of_optimal {M : Vec2} (γ : RefPath)
    {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    (hopt : let W := M - liftMidpointDisp γ p
      W = 0 ∨ (‖p‖ = 1 ∧ ∃ lam : ℝ, 0 ≤ lam ∧ W = lam • p)) :
    let W := M - liftMidpointDisp γ p
    liftDuration γ p + ‖W‖ =
      @inner ℝ Vec2 _ p M + ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) := by
  intro W
  have hgap := lift_gap_identity (M := M) γ hp hf
  have hzero : ‖W‖ - @inner ℝ Vec2 _ p W = 0 := by
    dsimp only [W]
    rcases hopt with hW0 | ⟨hp1, lam, hlam, hWlam⟩
    · simp [hW0]
    · rw [hWlam, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam, hp1, mul_one,
        inner_smul_right, real_inner_self_eq_norm_sq, hp1, one_pow, mul_one, sub_self]
  linarith

/-! ## 5. Curvature Formulas on the Circular Arc (Eq. 2 / `eq:curve`) -/

private lemma hasDerivAt_nVec_arc (γ : RefPath) {s : ℝ}
    (hs : s ∈ Ioo γ.l0 (γ.l0 + γ.arcLen)) :
    HasDerivAt γ.nVec (γ.eVec s) s := by
  have hev : γ.nVec =ᶠ[𝓝 s] fun u => frameN γ.r₀ γ.η (alpha γ.r₀ + (u - γ.l0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    unfold RefPath.nVec
    rw [γ.angle_of_mem_arc (le_of_lt hu.1) (le_of_lt hu.2)]
  have hlin : HasDerivAt (fun u : ℝ => alpha γ.r₀ + (u - γ.l0)) 1 s :=
    ((hasDerivAt_id s).sub_const γ.l0).const_add (alpha γ.r₀)
  have hcomp := (hasDerivAt_frameN γ.r₀ γ.hη (alpha γ.r₀ + (s - γ.l0))).scomp s hlin
  have he : γ.eVec s = (1 : ℝ) • frameE γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0)) := by
    rw [one_smul]; unfold RefPath.eVec
    rw [γ.angle_of_mem_arc (le_of_lt hs.1) (le_of_lt hs.2)]
  rw [he]
  exact hcomp.congr_of_eventuallyEq hev

private lemma hasDerivAt_eVec_arc (γ : RefPath) {s : ℝ}
    (hs : s ∈ Ioo γ.l0 (γ.l0 + γ.arcLen)) :
    HasDerivAt γ.eVec (-γ.nVec s) s := by
  have hev : γ.eVec =ᶠ[𝓝 s] fun u => frameE γ.r₀ γ.η (alpha γ.r₀ + (u - γ.l0)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    unfold RefPath.eVec
    rw [γ.angle_of_mem_arc (le_of_lt hu.1) (le_of_lt hu.2)]
  have hlin : HasDerivAt (fun u : ℝ => alpha γ.r₀ + (u - γ.l0)) 1 s :=
    ((hasDerivAt_id s).sub_const γ.l0).const_add (alpha γ.r₀)
  have hcomp := (hasDerivAt_frameE γ.r₀ γ.hη (alpha γ.r₀ + (s - γ.l0))).scomp s hlin
  have hn : -γ.nVec s = (1 : ℝ) • (-frameN γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0))) := by
    rw [one_smul]; unfold RefPath.nVec
    rw [γ.angle_of_mem_arc (le_of_lt hs.1) (le_of_lt hs.2)]
  rw [hn]
  exact hcomp.congr_of_eventuallyEq hev

private lemma hasDerivAt_sqrt_one_sub_sq {g : ℝ → ℝ} {x g' : ℝ}
    (hg : HasDerivAt g g' x) (hpos : 0 < 1 - g x ^ 2) :
    HasDerivAt (fun u => Real.sqrt (1 - g u ^ 2))
      (-(g x) * g' / Real.sqrt (1 - g x ^ 2)) x := by
  have hsq : HasDerivAt (fun u => g u ^ 2) (2 * g x * g') x := by
    have hmul := hg.mul hg
    have hfun : (fun u => g u ^ 2) = fun u => g u * g u := funext fun u => sq (g u)
    have hv : g' * g x + g x * g' = 2 * g x * g' := by ring
    rw [hfun, ← hv]
    exact hmul
  have harg : HasDerivAt (fun u => 1 - g u ^ 2) (-(2 * g x * g')) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub hsq
    rwa [zero_sub] at h
  have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp x harg
  have hne : Real.sqrt (1 - g x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hval : 1 / (2 * Real.sqrt (1 - g x ^ 2)) * -(2 * g x * g') =
      -(g x) * g' / Real.sqrt (1 - g x ^ 2) := by
    field_simp [hne]
  rw [hval] at hsqrt
  exact hsqrt

private lemma hasDerivAt_fp_eVec_arc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo γ.l0 (γ.l0 + γ.arcLen))
    (hfp : 0 < fp p (γ.eVec s)) :
    HasDerivAt (fun u => fp p (γ.eVec u))
      (-(@inner ℝ Vec2 _ p (γ.nVec s)) * (@inner ℝ Vec2 _ p (γ.eVec s)) / fp p (γ.eVec s)) s := by
  have hEq : (fun u => fp p (γ.eVec u)) =
      fun u => Real.sqrt (1 - (@inner ℝ Vec2 _ p (γ.nVec u)) ^ 2) :=
    funext fun u => fp_eVec_eq_sqrt γ hp u
  rw [hEq]
  have hinner_d : HasDerivAt (fun u => @inner ℝ Vec2 _ p (γ.nVec u))
      (@inner ℝ Vec2 _ p (γ.eVec s)) s :=
    (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_nVec_arc γ hs)
  have hpos : 0 < 1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 := by
    have hsq := fp_eVec_sq_add_inner_sq γ hp s
    have hfp2 : 0 < fp p (γ.eVec s) ^ 2 := sq_pos_of_pos hfp
    linarith
  have hd := hasDerivAt_sqrt_one_sub_sq hinner_d hpos
  rwa [← fp_eVec_eq_sqrt γ hp s] at hd

private lemma J_nVec (γ : RefPath) (s : ℝ) : J (γ.nVec s) = γ.η • γ.eVec s := by
  unfold RefPath.nVec RefPath.eVec frameE
  rcases γ.hη with h | h <;> rw [h] <;> simp

private lemma J_eVec (γ : RefPath) (s : ℝ) : J (γ.eVec s) = (-γ.η) • γ.nVec s := by
  unfold RefPath.nVec RefPath.eVec frameE
  rcases γ.hη with h | h <;> rw [h] <;> simp

private lemma arcOfTime_mem_arc_Ioo (γ : RefPath) (p : Vec2) (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Ioo (timeOfArc γ p γ.l0) (timeOfArc γ p (γ.l0 + γ.arcLen))) :
    t ∈ Ioo 0 (liftDuration γ p) ∧
      arcOfTime γ p hp hf t ∈ Ioo γ.l0 (γ.l0 + γ.arcLen) := by
  have hl0_mem : γ.l0 ∈ Icc 0 γ.totalLen :=
    ⟨γ.l0_nonneg, by unfold RefPath.totalLen; linarith [γ.arcLen_pos, γ.l1_nonneg]⟩
  have harc_mem : γ.l0 + γ.arcLen ∈ Icc 0 γ.totalLen :=
    ⟨by linarith [γ.l0_nonneg, γ.arcLen_pos], by unfold RefPath.totalLen; linarith [γ.l1_nonneg]⟩
  have htl0_mem := timeOfArc_mem γ p hp hf hl0_mem
  have htarc_mem := timeOfArc_mem γ p hp hf harc_mem
  have ht_ioo : t ∈ Ioo 0 (liftDuration γ p) :=
    ⟨lt_of_le_of_lt htl0_mem.1 ht.1, lt_of_lt_of_le ht.2 htarc_mem.2⟩
  have ht_icc : t ∈ Icc 0 (liftDuration γ p) := ⟨le_of_lt ht_ioo.1, le_of_lt ht_ioo.2⟩
  have hmono := strictMonoOn_arcOfTime γ p hp hf
  refine ⟨ht_ioo, ?_, ?_⟩
  · rw [← arcOfTime_timeOfArc γ p hp hf hl0_mem]
    exact hmono htl0_mem ht_icc ht.1
  · rw [← arcOfTime_timeOfArc γ p hp hf harc_mem]
    exact hmono ht_icc htarc_mem ht.2

/-- **Arc curvature formula for disc A (Eq. 2 / `eq:curve`)**:
on the open circular arc interval, `vA'(t) = η (f - ⟪p, e⟫) • J(vA(t))`. -/
theorem hasDerivAt_lifted_vA_arc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Ioo (timeOfArc γ p γ.l0) (timeOfArc γ p (γ.l0 + γ.arcLen))) :
    let s := arcOfTime γ p hp hf
    let vA : ℝ → Vec2 := fun u =>
      (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u) +
        fp p (γ.eVec (s u)) • γ.eVec (s u)
    HasDerivAt vA
      ((γ.η * (fp p (γ.eVec (s t)) - @inner ℝ Vec2 _ p (γ.eVec (s t)))) • J (vA t)) t := by
  intro s vA
  rcases arcOfTime_mem_arc_Ioo γ p hp hf ht with ⟨ht_ioo, hs_arc⟩
  have hs_icc : s t ∈ Icc 0 γ.totalLen := arcOfTime_mem γ p hp hf ⟨le_of_lt ht_ioo.1, le_of_lt ht_ioo.2⟩
  have hfp_pos : 0 < fp p (γ.eVec (s t)) := hf (s t) hs_icc
  have hfp_ne : fp p (γ.eVec (s t)) ≠ 0 := ne_of_gt hfp_pos
  have hd_n := hasDerivAt_nVec_arc γ hs_arc
  have hd_e := hasDerivAt_eVec_arc γ hs_arc
  have hd_b : HasDerivAt (fun u => @inner ℝ Vec2 _ p (γ.nVec u))
      (@inner ℝ Vec2 _ p (γ.eVec (s t))) (s t) :=
    (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt (s t) hd_n
  have hd_f := hasDerivAt_fp_eVec_arc γ hp hs_arc hfp_pos
  have hd_s := hasDerivAt_arcOfTime γ p hp hf ht_ioo
  have hd_sum := ((hd_b.smul hd_n).add (hd_f.smul hd_e)).scomp t hd_s
  have hη2 : γ.η ^ 2 = 1 := by rcases γ.hη with h | h <;> rw [h] <;> norm_num
  have hval :
      fp p (γ.eVec (s t)) •
        ((@inner ℝ Vec2 _ p (γ.nVec (s t)) • γ.eVec (s t) +
            @inner ℝ Vec2 _ p (γ.eVec (s t)) • γ.nVec (s t)) +
          (fp p (γ.eVec (s t)) • -γ.nVec (s t) +
            (-@inner ℝ Vec2 _ p (γ.nVec (s t)) * @inner ℝ Vec2 _ p (γ.eVec (s t)) /
              fp p (γ.eVec (s t))) • γ.eVec (s t))) =
      (γ.η * (fp p (γ.eVec (s t)) - @inner ℝ Vec2 _ p (γ.eVec (s t)))) • J (vA t) := by
    apply vec2_ext
    · simp only [vA, J_add, J_smul, J_nVec, J_eVec, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      field_simp [hfp_ne]
      rw [hη2]
      ring
    · simp only [vA, J_add, J_smul, J_nVec, J_eVec, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      field_simp [hfp_ne]
      rw [hη2]
      ring
  exact hval ▸ hd_sum

/-- **Arc curvature formula for disc B (Eq. 2 / `eq:curve`)**:
on the open circular arc interval, `vB'(t) = η (f + ⟪p, e⟫) • J(vB(t))`. -/
theorem hasDerivAt_lifted_vB_arc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    {t : ℝ} (ht : t ∈ Ioo (timeOfArc γ p γ.l0) (timeOfArc γ p (γ.l0 + γ.arcLen))) :
    let s := arcOfTime γ p hp hf
    let vB : ℝ → Vec2 := fun u =>
      (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u) -
        fp p (γ.eVec (s u)) • γ.eVec (s u)
    HasDerivAt vB
      ((γ.η * (fp p (γ.eVec (s t)) + @inner ℝ Vec2 _ p (γ.eVec (s t)))) • J (vB t)) t := by
  intro s vB
  rcases arcOfTime_mem_arc_Ioo γ p hp hf ht with ⟨ht_ioo, hs_arc⟩
  have hs_icc : s t ∈ Icc 0 γ.totalLen := arcOfTime_mem γ p hp hf ⟨le_of_lt ht_ioo.1, le_of_lt ht_ioo.2⟩
  have hfp_pos : 0 < fp p (γ.eVec (s t)) := hf (s t) hs_icc
  have hfp_ne : fp p (γ.eVec (s t)) ≠ 0 := ne_of_gt hfp_pos
  have hd_n := hasDerivAt_nVec_arc γ hs_arc
  have hd_e := hasDerivAt_eVec_arc γ hs_arc
  have hd_b : HasDerivAt (fun u => @inner ℝ Vec2 _ p (γ.nVec u))
      (@inner ℝ Vec2 _ p (γ.eVec (s t))) (s t) :=
    (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt (s t) hd_n
  have hd_f := hasDerivAt_fp_eVec_arc γ hp hs_arc hfp_pos
  have hd_s := hasDerivAt_arcOfTime γ p hp hf ht_ioo
  have hd_diff := ((hd_b.smul hd_n).sub (hd_f.smul hd_e)).scomp t hd_s
  have hη2 : γ.η ^ 2 = 1 := by rcases γ.hη with h | h <;> rw [h] <;> norm_num
  have hval :
      fp p (γ.eVec (s t)) •
        ((@inner ℝ Vec2 _ p (γ.nVec (s t)) • γ.eVec (s t) +
            @inner ℝ Vec2 _ p (γ.eVec (s t)) • γ.nVec (s t)) -
          (fp p (γ.eVec (s t)) • -γ.nVec (s t) +
            (-@inner ℝ Vec2 _ p (γ.nVec (s t)) * @inner ℝ Vec2 _ p (γ.eVec (s t)) /
              fp p (γ.eVec (s t))) • γ.eVec (s t))) =
      (γ.η * (fp p (γ.eVec (s t)) + @inner ℝ Vec2 _ p (γ.eVec (s t)))) • J (vB t) := by
    apply vec2_ext
    · simp only [vB, J_sub, J_smul, J_nVec, J_eVec, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      field_simp [hfp_ne]
      rw [hη2]
      ring
    · simp only [vB, J_sub, J_smul, J_nVec, J_eVec, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      field_simp [hfp_ne]
      rw [hη2]
      ring
  exact hval ▸ hd_diff

/-- **Curvature product identity on the arc (Eq. 2 / `eq:curve`)**:
`κ_A(t) * κ_B(t) = 1 - ‖p‖²`. -/
theorem curvature_product_arc (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    (γ.η * (fp p (γ.eVec s) - @inner ℝ Vec2 _ p (γ.eVec s))) *
      (γ.η * (fp p (γ.eVec s) + @inner ℝ Vec2 _ p (γ.eVec s))) = 1 - ‖p‖ ^ 2 := by
  have hη2 : γ.η * γ.η = 1 := by rcases γ.hη with h | h <;> rw [h] <;> norm_num
  have hfp2 : fp p (γ.eVec s) ^ 2 = (1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (γ.eVec s)) ^ 2 := by
    have h := fp_sq hp (γ.eVec s)
    rw [γ.norm_eVec s, one_pow, mul_one] at h
    exact h
  calc (γ.η * (fp p (γ.eVec s) - @inner ℝ Vec2 _ p (γ.eVec s))) *
        (γ.η * (fp p (γ.eVec s) + @inner ℝ Vec2 _ p (γ.eVec s)))
      = (γ.η * γ.η) * (fp p (γ.eVec s) ^ 2 - (@inner ℝ Vec2 _ p (γ.eVec s)) ^ 2) := by ring
    _ = 1 * (((1 - ‖p‖ ^ 2) + (@inner ℝ Vec2 _ p (γ.eVec s)) ^ 2) -
          (@inner ℝ Vec2 _ p (γ.eVec s)) ^ 2) := by rw [hη2, hfp2]
    _ = 1 - ‖p‖ ^ 2 := by ring

end F7A
