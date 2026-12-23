import F7A.Calibration
import F7A.ConcaveOpt
import F7A.OptimalLift

/-!
# Straight-Line Forcing, Corollary 4 (`cor:straight`), and Optimizer Characterization

Formalizes Section 3 (lines 292–330) of F7A:
1. Straight-line forcing lemmas (`straight_line_forcing_A`, `straight_line_forcing_B`):
   equality in the triangle inequality forces unit-speed straight-line motion.
2. Corollary 4 (`corollary_straight_line_iff`): exact criterion for when an obstructed
   instance achieves makespan `T = d = max(‖A₁ - A₀‖, ‖B₁ - B₀‖)` (a robot can go straight).
3. Full characterization of all optimizers when `T = d > 0` (`straight_line_optimizer_char`),
   including the exact condition for strict unit-speed optimality.
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## 1. Straight-Line Forcing Lemma -/

/-- General straight-line forcing for an integral curve `f t = f₀ + ∫₀ᵗ v u du`
of speed `≤ 1` a.e. traveling distance `T > 0` in time `T`. -/
private lemma straight_line_forcing_curve {f v : ℝ → Vec2} {f₀ f₁ : Vec2} {T : ℝ}
    (hT : 0 < T)
    (hint : IntervalIntegrable v volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, f t = f₀ + ∫ u in (0 : ℝ)..t, v u)
    (hend : f T = f₁)
    (hdist : ‖f₁ - f₀‖ = T)
    (hspd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖v t‖ ≤ 1) :
    let p := T⁻¹ • (f₁ - f₀)
    ‖p‖ = 1 ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), v t = p) ∧
    (∀ t ∈ Icc 0 T, f t = f₀ + t • p) := by
  intro p
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hp_norm : ‖p‖ = 1 := by
    simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), hdist,
      inv_mul_cancel₀ hT_ne]
  have hdisp : ∫ u in (0 : ℝ)..T, v u = f₁ - f₀ := by
    have h := heq T ⟨le_of_lt hT, le_refl T⟩
    rw [hend] at h
    exact (eq_sub_of_add_eq' h.symm)
  have hinner_disp : @inner ℝ Vec2 _ p (f₁ - f₀) = T := by
    simp only [p, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hdist]
    field_simp [hT_ne]
  have hint_inner : IntervalIntegrable (fun u => @inner ℝ Vec2 _ p (v u)) volume 0 T := by
    have h : IntervalIntegrable (fun u => (innerSL ℝ p) (v u)) volume 0 T :=
      ⟨(innerSL ℝ p).integrable_comp hint.1, (innerSL ℝ p).integrable_comp hint.2⟩
    simpa [innerSL_apply_apply] using h
  have hinner_int : ∫ u in (0 : ℝ)..T, @inner ℝ Vec2 _ p (v u) = T := by
    have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm hint
    have h1 : ∫ u in (0 : ℝ)..T, @inner ℝ Vec2 _ p (v u) = @inner ℝ Vec2 _ p (∫ u in (0 : ℝ)..T, v u) := by
      simpa [innerSL_apply_apply] using hcomm
    rw [h1, hdisp, hinner_disp]
  set g : ℝ → ℝ := fun u => 1 - @inner ℝ Vec2 _ p (v u)
  have hg_int_Icc : IntegrableOn g (Icc 0 T) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_const.sub hint_inner).1
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Icc 0 T)] g := by
    filter_upwards [hspd] with u hu
    have hcs : @inner ℝ Vec2 _ p (v u) ≤ 1 := by
      calc @inner ℝ Vec2 _ p (v u) ≤ ‖p‖ * ‖v u‖ := real_inner_le_norm p (v u)
        _ = ‖v u‖ := by rw [hp_norm, one_mul]
        _ ≤ 1 := hu
    dsimp [g]; linarith
  have hg_int_zero : ∫ u in Icc 0 T, g u = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hT)]
    change ∫ u in (0 : ℝ)..T, ((1 : ℝ) - @inner ℝ Vec2 _ p (v u)) = 0
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_inner,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hinner_int, sub_self]
  have hg_ae_zero : g =ᵐ[volume.restrict (Icc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int_Icc).mp hg_int_zero
  have hv_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), v u = p := by
    filter_upwards [hg_ae_zero, hspd] with u hgu hu
    have h1 : @inner ℝ Vec2 _ p (v u) = 1 := by
      change 1 - @inner ℝ Vec2 _ p (v u) = 0 at hgu
      linarith
    have hsq : ‖v u - p‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm p (v u), h1, hp_norm]
      nlinarith [norm_nonneg (v u)]
    have hnorm0 : ‖v u - p‖ = 0 := by nlinarith [norm_nonneg (v u - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine ⟨hp_norm, hv_ae, ?_⟩
  intro t ht
  rw [heq t ht]
  have hcongr : ∫ u in (0 : ℝ)..t, v u = ∫ _ in (0 : ℝ)..t, p := by
    apply intervalIntegral.integral_congr_ae
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hv_ae
    filter_upwards [h'] with u hu hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hu ⟨le_of_lt hmem.1, le_trans hmem.2 ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, sub_zero]

/-- **Straight-line forcing for disc A**: if `d = endpointDist A₀ A₁ B₀ B₁ > 0` and
`‖A₁ - A₀‖ = d`, then any admissible motion of duration `d` moves disc A straight at unit
velocity `p = d⁻¹ • (A₁ - A₀)`. -/
theorem straight_line_forcing_A
    {A₀ A₁ B₀ B₁ : Vec2}
    (hd : 0 < endpointDist A₀ A₁ B₀ B₁)
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁))
    (hA : ‖A₁ - A₀‖ = endpointDist A₀ A₁ B₀ B₁) :
    let d := endpointDist A₀ A₁ B₀ B₁
    let p := d⁻¹ • (A₁ - A₀)
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 d)), μ.vA t = p) ∧
    (∀ t ∈ Set.Icc 0 d, μ.A t = A₀ + t • p) := by
  have h := straight_line_forcing_curve hd μ.int_vA μ.A_eq μ.A_end hA μ.spdA
  exact ⟨h.2.1, h.2.2⟩

/-- **Straight-line forcing for disc B**: if `d = endpointDist A₀ A₁ B₀ B₁ > 0` and
`‖B₁ - B₀‖ = d`, then any admissible motion of duration `d` moves disc B straight at unit
velocity `p = d⁻¹ • (B₁ - B₀)`. -/
theorem straight_line_forcing_B
    {A₀ A₁ B₀ B₁ : Vec2}
    (hd : 0 < endpointDist A₀ A₁ B₀ B₁)
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁))
    (hB : ‖B₁ - B₀‖ = endpointDist A₀ A₁ B₀ B₁) :
    let d := endpointDist A₀ A₁ B₀ B₁
    let p := d⁻¹ • (B₁ - B₀)
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 d)), μ.vB t = p) ∧
    (∀ t ∈ Set.Icc 0 d, μ.B t = B₀ + t • p) := by
  have h := straight_line_forcing_curve hd μ.int_vB μ.B_eq μ.B_end hB μ.spdB
  exact ⟨h.2.1, h.2.2⟩

/-! ## 2. Helpers for Corollary 4 -/

/-- In the obstructed case, `d = endpointDist A₀ A₁ B₀ B₁ > 0`. -/
lemma endpointDist_pos_of_isObstructed
    {A₀ A₁ B₀ B₁ : Vec2}
    (h0 : 2 ≤ ‖A₀ - B₀‖) (h1 : 2 ≤ ‖A₁ - B₁‖)
    (hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁)) :
    0 < endpointDist A₀ A₁ B₀ B₁ := by
  have hr0 : 1 ≤ ‖relVec A₀ B₀‖ := (sep_iff_relVec_ge_one A₀ B₀).mp h0
  have hr1 : 1 ≤ ‖relVec A₁ B₁‖ := (sep_iff_relVec_ge_one A₁ B₁).mp h1
  have hne_u := unit_ne_of_isObstructed hr0 hr1 hobs
  have hne_r : relVec A₀ B₀ ≠ relVec A₁ B₁ := by
    intro heq; apply hne_u; rw [heq]
  have hV_ne : netV A₀ A₁ B₀ B₁ ≠ 0 := by
    unfold netV; exact sub_ne_zero.mpr (Ne.symm hne_r)
  have hV_pos : 0 < ‖netV A₀ A₁ B₀ B₁‖ := norm_pos_iff.mpr hV_ne
  have h2V : (2 : ℝ) • netV A₀ A₁ B₀ B₁ = D_sigma A₀ A₁ B₀ B₁ 1 - D_sigma A₀ A₁ B₀ B₁ (-1) := by
    unfold D_sigma; module
  have hnorm_2V : 2 * ‖netV A₀ A₁ B₀ B₁‖ ≤
      ‖D_sigma A₀ A₁ B₀ B₁ 1‖ + ‖D_sigma A₀ A₁ B₀ B₁ (-1)‖ := by
    calc 2 * ‖netV A₀ A₁ B₀ B₁‖
        = ‖(2 : ℝ) • netV A₀ A₁ B₀ B₁‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = ‖D_sigma A₀ A₁ B₀ B₁ 1 - D_sigma A₀ A₁ B₀ B₁ (-1)‖ := by rw [h2V]
      _ ≤ ‖D_sigma A₀ A₁ B₀ B₁ 1‖ + ‖D_sigma A₀ A₁ B₀ B₁ (-1)‖ := norm_sub_le _ _
  have h1_le : ‖D_sigma A₀ A₁ B₀ B₁ 1‖ ≤ endpointDist A₀ A₁ B₀ B₁ := by
    rw [endpointDist_eq_max_D]; exact le_max_left _ _
  have h2_le : ‖D_sigma A₀ A₁ B₀ B₁ (-1)‖ ≤ endpointDist A₀ A₁ B₀ B₁ := by
    rw [endpointDist_eq_max_D]; exact le_max_right _ _
  linarith

/-- On `(0, 2π)`, `frameN r₀ η` is injective. -/
private lemma frameN_inj_Ioo {r₀ : Vec2} (hr₀ : r₀ ≠ 0) {η : ℝ} (hη : η = 1 ∨ η = -1)
    {a b : ℝ} (ha : a ∈ Ioo 0 (2 * Real.pi)) (hb : b ∈ Ioo 0 (2 * Real.pi))
    (heq : frameN r₀ η a = frameN r₀ η b) : a = b := by
  have hcos : Real.cos (a - b) = 1 := by
    rw [← inner_frameN_frameN hr₀ hη a b, heq, real_inner_self_eq_norm_sq, norm_frameN hr₀]
    norm_num
  have hcos_abs : Real.cos |a - b| = 1 := by
    rcases le_total 0 (a - b) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, Real.cos_neg]
  by_contra hne
  have habs_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs_lt : |a - b| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  rcases le_or_gt |a - b| Real.pi with hle | hgt
  · have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt habs_pos, hle⟩ habs_pos
    rw [Real.cos_zero, hcos_abs] at hlt
    exact lt_irrefl 1 hlt
  · have hy_pos : 0 < 2 * Real.pi - |a - b| := by linarith
    have hy_le : 2 * Real.pi - |a - b| ≤ Real.pi := by linarith
    have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hy_pos, hy_le⟩ hy_pos
    rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_abs] at hlt
    exact lt_irrefl 1 hlt

/-- When `‖p‖ = 1`, `fp p v = |⟪p, v⟫|`. -/
private lemma fp_eq_abs_inner_of_norm_eq_one {p : Vec2} (hp : ‖p‖ = 1) (v : Vec2) :
    fp p v = |@inner ℝ Vec2 _ p v| := by
  unfold fp
  rw [hp, one_pow, sub_self, zero_mul, zero_add, Real.sqrt_sq_eq_abs]

/-- A continuous function on `[a, b]` (`a < b`) that is nonnegative and has integral `0`
vanishes identically on `[a, b]`. -/
private lemma eq_zero_of_continuousOn_nonneg_integral_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hnn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hzero : ∫ t in a..b, g t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
  have hnhds : {t ∈ Icc a b | g t₀ / 2 < g t} ∈ 𝓝[Icc a b] t₀ :=
    inter_mem self_mem_nhdsWithin ((hcont t₀ ht₀).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos)))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  rcases hnhds with ⟨r, hr_pos, hr_sub⟩
  set u := max a (t₀ - r / 2)
  set v := min b (t₀ + r / 2)
  have huv : u < v := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hint_ab : IntervalIntegrable g volume a b := hcont.intervalIntegrable_of_Icc (le_of_lt hab)
  have hint_au : IntervalIntegrable g volume a u :=
    hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le (le_of_lt hab)]; exact ⟨hau, le_trans (le_of_lt huv) hvb⟩))
  have hint_uv : IntervalIntegrable g volume u v :=
    hint_ab.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (le_of_lt hab)]; exact ⟨hau, le_trans (le_of_lt huv) hvb⟩)
      (by rw [uIcc_of_le (le_of_lt hab)]; exact ⟨le_trans hau (le_of_lt huv), hvb⟩))
  have hint_vb : IntervalIntegrable g volume v b :=
    hint_ab.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (le_of_lt hab)]; exact ⟨le_trans hau (le_of_lt huv), hvb⟩)
      right_mem_uIcc)
  have hsplit : ∫ t in a..b, g t =
      (∫ t in a..u, g t) + (∫ t in u..v, g t) + (∫ t in v..b, g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have h1 : 0 ≤ ∫ t in a..u, g t :=
    intervalIntegral.integral_nonneg hau fun t ht => hnn t ⟨ht.1, le_trans ht.2 (le_trans (le_of_lt huv) hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, g t :=
    intervalIntegral.integral_nonneg hvb fun t ht => hnn t ⟨le_trans (le_trans hau (le_of_lt huv)) ht.1, ht.2⟩
  have h2 : (v - u) * (g t₀ / 2) ≤ ∫ t in u..v, g t := by
    have hconst := intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const hint_uv
      (fun t ht => by
        have ht_icc : t ∈ Icc a b := ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩
        have hdist : dist t t₀ < r := by
          rw [Real.dist_eq, abs_lt]
          have htu : t₀ - r / 2 ≤ t := le_trans (le_max_right _ _) ht.1
          have htv : t ≤ t₀ + r / 2 := le_trans ht.2 (min_le_right _ _)
          constructor <;> linarith
        exact le_of_lt (hr_sub ⟨hdist, ht_icc⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    exact hconst
  have h2_pos : 0 < (v - u) * (g t₀ / 2) := by positivity
  linarith

/-- If a continuous unit-speed velocity `v` on `[0, d]` (`d > 0`) integrates to a vector `D`
of norm `d`, then `v` is identically equal to `d⁻¹ • D` on `[0, d]`. -/
private lemma const_unit_vel_of_integral_eq {v : ℝ → Vec2} {D : Vec2} {d : ℝ}
    (hd : 0 < d)
    (hv_cont : ContinuousOn v (Icc 0 d))
    (hv_norm : ∀ u, ‖v u‖ = 1)
    (hv_int : ∫ u in (0 : ℝ)..d, v u = D)
    (hD : ‖D‖ = d) :
    ∀ u ∈ Icc 0 d, v u = d⁻¹ • D := by
  set q := d⁻¹ • D
  have hq_norm : ‖q‖ = 1 := by
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hD,
      inv_mul_cancel₀ (ne_of_gt hd)]
  have hg_cont : ContinuousOn (fun u => 1 - @inner ℝ Vec2 _ q (v u)) (Icc 0 d) :=
    continuousOn_const.sub ((innerSL ℝ q).continuous.comp_continuousOn hv_cont)
  have hg_nn : ∀ u ∈ Icc 0 d, 0 ≤ 1 - @inner ℝ Vec2 _ q (v u) := by
    intro u _
    have hcs := real_inner_le_norm q (v u)
    rw [hq_norm, hv_norm u, mul_one] at hcs
    linarith
  have hg_int : ∫ u in (0 : ℝ)..d, (1 - @inner ℝ Vec2 _ q (v u)) = 0 := by
    have hv_ii : IntervalIntegrable v volume 0 d := hv_cont.intervalIntegrable_of_Icc (le_of_lt hd)
    have hint_in : IntervalIntegrable (fun u => @inner ℝ Vec2 _ q (v u)) volume 0 d :=
      ((innerSL ℝ q).continuous.comp_continuousOn hv_cont).intervalIntegrable_of_Icc (le_of_lt hd)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_in,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hcomm := (innerSL ℝ q).intervalIntegral_comp_comm hv_ii
    have h1 : ∫ u in (0 : ℝ)..d, @inner ℝ Vec2 _ q (v u) =
        @inner ℝ Vec2 _ q (∫ u in (0 : ℝ)..d, v u) := by
      simpa [innerSL_apply_apply] using hcomm
    rw [h1, hv_int]
    simp only [q, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hD]
    field_simp [ne_of_gt hd]
    ring
  intro u hu
  have h0 := eq_zero_of_continuousOn_nonneg_integral_zero hd hg_cont hg_nn hg_int u hu
  have h1 : @inner ℝ Vec2 _ q (v u) = 1 := by linarith
  have hsq : ‖v u - q‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_comm q (v u), h1, hv_norm u, hq_norm]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- FTC for the lifted midpoint velocity on `[0, liftDuration γ p]`:
`∫₀^{T₀} ⟪p, n(s(u))⟫ • n(s(u)) du = liftMidpointDisp γ p`. -/
private lemma integral_lifted_vm_eq_liftMidpointDisp (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    let s := arcOfTime γ p hp hf
    ∫ u in (0 : ℝ)..(liftDuration γ p),
      (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u) = liftMidpointDisp γ p := by
  intro s
  set T0 := liftDuration γ p
  have hT0_pos : 0 < T0 := liftDuration_pos γ hp hf
  have hT0_nn : 0 ≤ T0 := le_of_lt hT0_pos
  set gM : ℝ → Vec2 := fun x => ((@inner ℝ Vec2 _ p (γ.nVec x)) / fp p (γ.eVec x)) • γ.nVec x
  have hgM_cont : ContinuousOn gM (Icc 0 γ.totalLen) := by
    have hnum : ContinuousOn (fun x => @inner ℝ Vec2 _ p (γ.nVec x)) (Icc 0 γ.totalLen) :=
      (continuous_const.inner γ.continuous_nVec).continuousOn
    have hden : ContinuousOn (fun x => fp p (γ.eVec x)) (Icc 0 γ.totalLen) :=
      ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
    exact (hnum.div hden fun x hx => ne_of_gt (hf x hx)).smul γ.continuous_nVec.continuousOn
  have hgM_int : IntervalIntegrable gM volume 0 γ.totalLen :=
    hgM_cont.intervalIntegrable_of_Icc (le_of_lt γ.totalLen_pos)
  set F : ℝ → Vec2 := fun x => ∫ y in (0 : ℝ)..x, gM y
  have hF_cont : ContinuousOn F (Icc 0 γ.totalLen) := by
    have hcont_at : Continuous (fun y => ∫ z in (0 : ℝ)..y, Set.indicator (Icc 0 γ.totalLen) gM z) := by
      apply intervalIntegral.continuous_primitive
      intro a b
      have hbdd : ∃ C, ∀ z ∈ Icc 0 γ.totalLen, ‖gM z‖ ≤ C := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hgM_cont.norm).isBounded.subset_closedBall 0
        refine ⟨max C 0, fun z hz => ?_⟩
        have hm := hC ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
        exact le_trans hm (le_max_left _ _)
      rcases hbdd with ⟨C, hC⟩
      have hm : AEStronglyMeasurable (Set.indicator (Icc 0 γ.totalLen) gM) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
          (hgM_cont.aestronglyMeasurable measurableSet_Icc)
      refine IntervalIntegrable.mono_fun' (g := fun _ => max C 0) intervalIntegrable_const hm.restrict ?_
      filter_upwards with z
      by_cases hz : z ∈ Icc 0 γ.totalLen
      · rw [Set.indicator_of_mem hz]; exact le_trans (hC z hz) (le_max_left _ _)
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
    refine hcont_at.continuousOn.congr fun y hy => ?_
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy.1] at hz
    have hz_mem : z ∈ Icc 0 γ.totalLen := ⟨hz.1, le_trans hz.2 hy.2⟩
    rw [Set.indicator_of_mem hz_mem]
  have hF_deriv : ∀ x ∈ Ioo 0 γ.totalLen, HasDerivAt F (gM x) x := by
    intro x hx
    have hint : IntervalIntegrable gM volume 0 x :=
      hgM_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (le_of_lt γ.totalLen_pos)]; exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have hmem : Icc 0 γ.totalLen ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hmeas : StronglyMeasurableAtFilter gM (𝓝 x) volume := by
      rw [← nhdsWithin_eq_nhds.mpr hmem]
      exact hgM_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hgM_cont.continuousAt hmem)
  have hvm_cont : ContinuousOn (fun u => (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u)) (Icc 0 T0) :=
    (((innerSL ℝ p).continuous.comp γ.continuous_nVec).smul γ.continuous_nVec).comp_continuousOn
      (continuousOn_arcOfTime γ p hp hf)
  have hcomp_cont : ContinuousOn (fun u => F (s u)) (Icc 0 T0) :=
    hF_cont.comp (continuousOn_arcOfTime γ p hp hf) (fun u hu => arcOfTime_mem γ p hp hf hu)
  have hcomp_deriv : ∀ u ∈ Ioo 0 T0,
      HasDerivAt (fun t => F (s t)) ((@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u)) u := by
    intro u hu
    have hsu := arcOfTime_mem_Ioo γ p hp hf hu
    have hd1 := hF_deriv (s u) hsu
    have hd2 := hasDerivAt_arcOfTime γ p hp hf hu
    have hcomp := hd1.scomp u hd2
    have hfp_ne : fp p (γ.eVec (s u)) ≠ 0 := ne_of_gt (hf (s u) ⟨le_of_lt hsu.1, le_of_lt hsu.2⟩)
    have hval : fp p (γ.eVec (s u)) • gM (s u) = (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u) := by
      simp only [gM, smul_smul, mul_div_cancel₀ _ hfp_ne]
    rwa [hval] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT0_nn hcomp_cont hcomp_deriv
    (hvm_cont.intervalIntegrable_of_Icc hT0_nn)
  rw [hftc]
  have hs0 : s 0 = 0 := arcOfTime_zero γ p hp hf
  have hsT : s T0 = γ.totalLen := arcOfTime_liftDuration γ p hp hf
  simp only [F, hs0, hsT, intervalIntegral.integral_same, sub_zero]
  rfl

/-- FTC for the lifted relative velocity on `[0, liftDuration γ p]`:
`∫₀^{T₀} fp p (γ.eVec (s u)) • γ.eVec (s u) du = γ.r₁ - γ.r₀`. -/
private lemma integral_lifted_vr_eq_sub (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    let s := arcOfTime γ p hp hf
    ∫ u in (0 : ℝ)..(liftDuration γ p),
      fp p (γ.eVec (s u)) • γ.eVec (s u) = γ.r₁ - γ.r₀ := by
  intro s
  set T0 := liftDuration γ p
  have hT0_nn : 0 ≤ T0 := le_of_lt (liftDuration_pos γ hp hf)
  have hvr_cont : ContinuousOn (fun u => fp p (γ.eVec (s u)) • γ.eVec (s u)) (Icc 0 T0) :=
    (((continuous_fp_right p).comp γ.continuous_eVec).smul γ.continuous_eVec).comp_continuousOn
      (continuousOn_arcOfTime γ p hp hf)
  have hcomp_cont : ContinuousOn (fun u => γ.pos (s u)) (Icc 0 T0) :=
    γ.continuous_pos.comp_continuousOn (continuousOn_arcOfTime γ p hp hf)
  have hcomp_deriv : ∀ u ∈ Ioo 0 T0,
      HasDerivAt (fun t => γ.pos (s t)) (fp p (γ.eVec (s u)) • γ.eVec (s u)) u := by
    intro u hu
    exact (γ.hasDerivAt_pos (s u)).scomp u (hasDerivAt_arcOfTime γ p hp hf hu)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT0_nn hcomp_cont hcomp_deriv
    (hvr_cont.intervalIntegrable_of_Icc hT0_nn)
  rw [hftc, show s T0 = γ.totalLen from arcOfTime_liftDuration γ p hp hf,
    show s 0 = 0 from arcOfTime_zero γ p hp hf, γ.pos_totalLen, γ.pos_zero]

/-- Ruling out an interior maximizer `‖p‖ < 1` when `H_obj (netM) γ p = endpointDist`:
if `‖p‖ < 1` and `liftDuration γ p = d` with `M = liftMidpointDisp γ p`, then one of the
two lifted velocities `vA` or `vB` is forced to be constant on `[0, d]`, so its curvature
vanishes on the circular arc, contradicting `κ_A * κ_B = 1 - ‖p‖² > 0`. -/
private lemma interior_maximizer_impossible_of_eq_endpointDist
    {A₀ A₁ B₀ B₁ : Vec2} {γ : RefPath}
    (hr₀ : γ.r₀ = relVec A₀ B₀) (hr₁ : γ.r₁ = relVec A₁ B₁)
    (hd : 0 < endpointDist A₀ A₁ B₀ B₁)
    {p : Vec2} (hp_lt : ‖p‖ < 1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    (hM : netM A₀ A₁ B₀ B₁ = liftMidpointDisp γ p)
    (hT0 : liftDuration γ p = endpointDist A₀ A₁ B₀ B₁) :
    False := by
  set d := endpointDist A₀ A₁ B₀ B₁
  have hp_le : ‖p‖ ≤ 1 := le_of_lt hp_lt
  set s := arcOfTime γ p hp_le hf
  set vm : ℝ → Vec2 := fun u => (@inner ℝ Vec2 _ p (γ.nVec (s u))) • γ.nVec (s u)
  set vr : ℝ → Vec2 := fun u => fp p (γ.eVec (s u)) • γ.eVec (s u)
  set vA : ℝ → Vec2 := fun u => vm u + vr u
  set vB : ℝ → Vec2 := fun u => vm u - vr u
  have hvm_cont : ContinuousOn vm (Icc 0 d) := by
    rw [← hT0]
    exact (((innerSL ℝ p).continuous.comp γ.continuous_nVec).smul γ.continuous_nVec).comp_continuousOn
      (continuousOn_arcOfTime γ p hp_le hf)
  have hvr_cont : ContinuousOn vr (Icc 0 d) := by
    rw [← hT0]
    exact (((continuous_fp_right p).comp γ.continuous_eVec).smul γ.continuous_eVec).comp_continuousOn
      (continuousOn_arcOfTime γ p hp_le hf)
  have hvA_cont : ContinuousOn vA (Icc 0 d) := hvm_cont.add hvr_cont
  have hvB_cont : ContinuousOn vB (Icc 0 d) := hvm_cont.sub hvr_cont
  have hvA_norm : ∀ u : ℝ, ‖vA u‖ = 1 := by
    intro u
    have hsq : ‖vA u‖ ^ 2 = 1 := by
      dsimp [vA, vm, vr]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, γ.norm_nVec, γ.norm_eVec, γ.inner_nVec_eVec]
      have horth' : @inner ℝ Vec2 _ (γ.eVec (s u)) (γ.nVec (s u)) = 0 := by
        rw [real_inner_comm]; exact γ.inner_nVec_eVec (s u)
      rw [horth']
      have hfp := fp_eVec_sq_add_inner_sq γ hp_le (s u)
      linarith
    nlinarith [norm_nonneg (vA u)]
  have hvB_norm : ∀ u : ℝ, ‖vB u‖ = 1 := by
    intro u
    have hsq : ‖vB u‖ ^ 2 = 1 := by
      dsimp [vB, vm, vr]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, γ.norm_nVec, γ.norm_eVec, γ.inner_nVec_eVec]
      have horth' : @inner ℝ Vec2 _ (γ.eVec (s u)) (γ.nVec (s u)) = 0 := by
        rw [real_inner_comm]; exact γ.inner_nVec_eVec (s u)
      rw [horth']
      have hfp := fp_eVec_sq_add_inner_sq γ hp_le (s u)
      linarith
    nlinarith [norm_nonneg (vB u)]
  have hint_vm : ∫ u in (0 : ℝ)..d, vm u = netM A₀ A₁ B₀ B₁ := by
    rw [hM, ← hT0]
    exact integral_lifted_vm_eq_liftMidpointDisp γ hp_le hf
  have hint_vr : ∫ u in (0 : ℝ)..d, vr u = netV A₀ A₁ B₀ B₁ := by
    rw [← hT0]
    have h := integral_lifted_vr_eq_sub γ hp_le hf
    rw [hr₀, hr₁] at h
    exact h
  have hint_vA : ∫ u in (0 : ℝ)..d, vA u = A₁ - A₀ := by
    dsimp [vA]
    rw [intervalIntegral.integral_add (hvm_cont.intervalIntegrable_of_Icc (le_of_lt hd))
      (hvr_cont.intervalIntegrable_of_Icc (le_of_lt hd)), hint_vm, hint_vr]
    have h := D_sigma_pos A₀ A₁ B₀ B₁
    unfold D_sigma at h
    simpa using h
  have hint_vB : ∫ u in (0 : ℝ)..d, vB u = B₁ - B₀ := by
    dsimp [vB]
    rw [intervalIntegral.integral_sub (hvm_cont.intervalIntegrable_of_Icc (le_of_lt hd))
      (hvr_cont.intervalIntegrable_of_Icc (le_of_lt hd)), hint_vm, hint_vr]
    have h := D_sigma_neg A₀ A₁ B₀ B₁
    unfold D_sigma at h
    simpa [sub_eq_add_neg] using h
  -- Pick the midpoint t₀ of the open arc interval
  set t1 := timeOfArc γ p γ.l0
  set t2 := timeOfArc γ p (γ.l0 + γ.arcLen)
  have hl0_mem : γ.l0 ∈ Icc 0 γ.totalLen :=
    ⟨γ.l0_nonneg, by unfold RefPath.totalLen; linarith [γ.arcLen_pos, γ.l1_nonneg]⟩
  have harc_mem : γ.l0 + γ.arcLen ∈ Icc 0 γ.totalLen :=
    ⟨by linarith [γ.l0_nonneg, γ.arcLen_pos], by unfold RefPath.totalLen; linarith [γ.l1_nonneg]⟩
  have ht1_lt_t2 : t1 < t2 :=
    strictMonoOn_timeOfArc γ hp_le hf hl0_mem harc_mem (by linarith [γ.arcLen_pos])
  set t₀ := (t1 + t2) / 2
  have ht₀_arc : t₀ ∈ Ioo t1 t2 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht1_mem := timeOfArc_mem γ p hp_le hf hl0_mem
  have ht2_mem := timeOfArc_mem γ p hp_le hf harc_mem
  have ht₀_ioo : t₀ ∈ Ioo 0 d := by
    rw [← hT0]
    exact ⟨lt_of_le_of_lt ht1_mem.1 ht₀_arc.1, lt_of_lt_of_le ht₀_arc.2 ht2_mem.2⟩
  -- Either ‖A₁ - A₀‖ = d or ‖B₁ - B₀‖ = d
  have hmax_cases : ‖A₁ - A₀‖ = d ∨ ‖B₁ - B₀‖ = d :=
    (max_choice ‖A₁ - A₀‖ ‖B₁ - B₀‖).imp Eq.symm Eq.symm
  have hcurv := curvature_product_arc γ hp_le (s t₀)
  have h1mp2 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  rcases hmax_cases with hA | hB
  · have hvA_const : ∀ u ∈ Icc 0 d, vA u = d⁻¹ • (A₁ - A₀) :=
      const_unit_vel_of_integral_eq hd hvA_cont hvA_norm hint_vA hA
    have hd_zero : HasDerivAt vA 0 t₀ := by
      have hev : vA =ᶠ[𝓝 t₀] fun _ => d⁻¹ • (A₁ - A₀) := by
        filter_upwards [Icc_mem_nhds ht₀_ioo.1 ht₀_ioo.2] with u hu
        exact hvA_const u hu
      exact (hasDerivAt_const t₀ (d⁻¹ • (A₁ - A₀))).congr_of_eventuallyEq hev
    have hd_arc := hasDerivAt_lifted_vA_arc γ hp_le hf ht₀_arc
    have heq_deriv : (γ.η * (fp p (γ.eVec (s t₀)) - @inner ℝ Vec2 _ p (γ.eVec (s t₀)))) •
        J (vA t₀) = 0 := hd_arc.unique hd_zero
    have hJvA_ne : J (vA t₀) ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_J, hvA_norm t₀, norm_zero] at this
      norm_num at this
    have hκ0 : γ.η * (fp p (γ.eVec (s t₀)) - @inner ℝ Vec2 _ p (γ.eVec (s t₀))) = 0 :=
      (smul_eq_zero.mp heq_deriv).resolve_right hJvA_ne
    rw [hκ0, zero_mul] at hcurv
    linarith
  · have hvB_const : ∀ u ∈ Icc 0 d, vB u = d⁻¹ • (B₁ - B₀) :=
      const_unit_vel_of_integral_eq hd hvB_cont hvB_norm hint_vB hB
    have hd_zero : HasDerivAt vB 0 t₀ := by
      have hev : vB =ᶠ[𝓝 t₀] fun _ => d⁻¹ • (B₁ - B₀) := by
        filter_upwards [Icc_mem_nhds ht₀_ioo.1 ht₀_ioo.2] with u hu
        exact hvB_const u hu
      exact (hasDerivAt_const t₀ (d⁻¹ • (B₁ - B₀))).congr_of_eventuallyEq hev
    have hd_arc := hasDerivAt_lifted_vB_arc γ hp_le hf ht₀_arc
    have heq_deriv : (γ.η * (fp p (γ.eVec (s t₀)) + @inner ℝ Vec2 _ p (γ.eVec (s t₀)))) •
        J (vB t₀) = 0 := hd_arc.unique hd_zero
    have hJvB_ne : J (vB t₀) ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_J, hvB_norm t₀, norm_zero] at this
      norm_num at this
    have hκ0 : γ.η * (fp p (γ.eVec (s t₀)) + @inner ℝ Vec2 _ p (γ.eVec (s t₀))) = 0 :=
      (smul_eq_zero.mp heq_deriv).resolve_right hJvB_ne
    rw [hκ0, mul_zero] at hcurv
    linarith

/-- For a unit vector `p` with `fp p (γ.eVec s) = σ ⟪p, γ.eVec s⟫ > 0` on `[0, L]`,
`liftMidpointDisp γ p + σ • (γ.r₁ - γ.r₀) = liftDuration γ p • p`. -/
private lemma liftMidpointDisp_add_smul_sub (γ : RefPath) {p : Vec2} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    (hfp_eq : ∀ s ∈ Icc 0 γ.totalLen, fp p (γ.eVec s) = σ * @inner ℝ Vec2 _ p (γ.eVec s)) :
    liftMidpointDisp γ p + σ • (γ.r₁ - γ.r₀) = liftDuration γ p • p := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpt_decomp : ∀ s ∈ Icc 0 γ.totalLen,
      ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s + σ • γ.eVec s =
        (fp p (γ.eVec s))⁻¹ • p := by
    intro s hs
    have hfp_ne : fp p (γ.eVec s) ≠ 0 := ne_of_gt (hf s hs)
    have hpe : @inner ℝ Vec2 _ p (γ.eVec s) = σ * fp p (γ.eVec s) := by
      rw [hfp_eq s hs, ← mul_assoc, hσ2, one_mul]
    have horth : @inner ℝ Vec2 _ (γ.eVec s) (γ.nVec s) = 0 := by
      rw [real_inner_comm]; exact γ.inner_nVec_eVec s
    have hp_dec := orthonormal_decomp (γ.norm_eVec s) (γ.norm_nVec s) horth p
    conv_rhs => arg 2; rw [hp_dec]
    rw [smul_add, smul_smul, smul_smul, hpe, add_comm]
    congr 1
    · congr 1; field_simp [hfp_ne]
    · rw [div_eq_inv_mul]
  have hden_cont : ContinuousOn (fun s => fp p (γ.eVec s)) (Icc 0 γ.totalLen) :=
    ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
  have hint_U : IntervalIntegrable
      (fun s => ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s)
      volume 0 γ.totalLen := by
    have hnum_cont : ContinuousOn (fun s => @inner ℝ Vec2 _ p (γ.nVec s)) (Icc 0 γ.totalLen) :=
      ((innerSL ℝ p).continuous.comp γ.continuous_nVec).continuousOn
    exact ((hnum_cont.div hden_cont fun s hs => ne_of_gt (hf s hs)).smul
      γ.continuous_nVec.continuousOn).intervalIntegrable_of_Icc (le_of_lt γ.totalLen_pos)
  have hint_e : IntervalIntegrable (fun s => σ • γ.eVec s) volume 0 γ.totalLen :=
    (γ.continuous_eVec.const_smul σ).intervalIntegrable 0 γ.totalLen
  have hV : γ.r₁ - γ.r₀ = ∫ s in (0 : ℝ)..γ.totalLen, γ.eVec s := by
    have h := γ.pos_eq_integral γ.totalLen
    rw [γ.pos_totalLen] at h
    exact (eq_sub_of_add_eq' h.symm).symm
  rw [hV, ← intervalIntegral.integral_smul]
  unfold liftMidpointDisp liftDuration timeOfArc
  rw [← intervalIntegral.integral_add hint_U hint_e, ← intervalIntegral.integral_smul_const]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
  exact hpt_decomp s hs

/-! ## 3. Corollary 4 (`cor:straight`): When a Robot Can Go Straight -/

/-- **Corollary 4 (`cor:straight`)**: In the obstructed case, an admissible motion of
duration `d = endpointDist A₀ A₁ B₀ B₁` exists if and only if for one of the two
zero-winding reference paths `γ ∈ {γ_pos, γ_neg}` and a sign `σ ∈ {1, -1}` achieving
`‖D_σ‖ = d`, the unit vector `p = d⁻¹ • D_σ` satisfies `σ ⟪p, e(s)⟫ > 0` along `γ`
and `∫₀^L (σ ⟪p, e(s)⟫)⁻¹ ds ≤ d`. -/
theorem corollary_straight_line_iff
    {A₀ A₁ B₀ B₁ : Vec2}
    (h0 : 2 ≤ ‖A₀ - B₀‖) (h1 : 2 ≤ ‖A₁ - B₁‖)
    (hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁))
    (γ_pos γ_neg : RefPath)
    (hγ_pos : γ_pos.r₀ = relVec A₀ B₀ ∧ γ_pos.r₁ = relVec A₁ B₁ ∧ γ_pos.η = 1 ∧
      γ_pos.D ∈ Set.Ioo 0 (2 * Real.pi))
    (hγ_neg : γ_neg.r₀ = relVec A₀ B₀ ∧ γ_neg.r₁ = relVec A₁ B₁ ∧ γ_neg.η = -1 ∧
      γ_neg.D ∈ Set.Ioo 0 (2 * Real.pi)) :
    (∃ _μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁), True) ↔
    (∃ γ ∈ ({γ_pos, γ_neg} : Set RefPath), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖D_sigma A₀ A₁ B₀ B₁ σ‖ = endpointDist A₀ A₁ B₀ B₁ ∧
      let d := endpointDist A₀ A₁ B₀ B₁
      let p := d⁻¹ • D_sigma A₀ A₁ B₀ B₁ σ
      (∀ s ∈ Set.Icc 0 γ.totalLen, 0 < σ * @inner ℝ Vec2 _ p (γ.eVec s)) ∧
      ∫ s in (0 : ℝ)..γ.totalLen, (σ * @inner ℝ Vec2 _ p (γ.eVec s))⁻¹ ≤ d) := by
  have hd_pos : 0 < endpointDist A₀ A₁ B₀ B₁ := endpointDist_pos_of_isObstructed h0 h1 hobs
  set d := endpointDist A₀ A₁ B₀ B₁
  constructor
  · -- Necessity (`→`)
    rintro ⟨μ, _⟩
    obtain ⟨γₖ, k, Δ, hΔ_mem, hγₖ_D, hcls⟩ := exists_refPath_of_motion μ hobs
    -- Select the matching zero-winding reference path γ ∈ {γ_pos, γ_neg}
    have hγ_ex : ∃ γ ∈ ({γ_pos, γ_neg} : Set RefPath),
        γ.r₀ = γₖ.r₀ ∧ γ.r₁ = γₖ.r₁ ∧ γ.η = γₖ.η ∧ γ.D ∈ Set.Ioo 0 (2 * Real.pi) := by
      rcases γₖ.hη with hη1 | hηm1
      · refine ⟨γ_pos, Set.mem_insert _ _, ?_, ?_, ?_, hγ_pos.2.2.2⟩
        · rw [hγ_pos.1, hcls.1]
        · rw [hγ_pos.2.1, hcls.2.1]
        · rw [hγ_pos.2.2.1, hη1]
      · refine ⟨γ_neg, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_, ?_, ?_, hγ_neg.2.2.2⟩
        · rw [hγ_neg.1, hcls.1]
        · rw [hγ_neg.2.1, hcls.2.1]
        · rw [hγ_neg.2.2.1, hηm1]
    rcases hγ_ex with ⟨γ, hγ_mem, hr₀_eq, hr₁_eq, hη_eq, hγ_D_mem⟩
    have hr₀ : γ.r₀ = relVec A₀ B₀ := hr₀_eq.trans hcls.1
    have hr₁ : γ.r₁ = relVec A₁ B₁ := hr₁_eq.trans hcls.2.1
    -- Show γ.D = Δ using injectivity of frameN on (0, 2π)
    have hγ_D_eq : γ.D = Δ := by
      apply frameN_inj_Ioo γ.r0_ne_zero γ.hη hγ_D_mem hΔ_mem
      have h1' : frameN γ.r₀ γ.η Δ = frameN γₖ.r₀ γₖ.η (Δ + 2 * Real.pi * (k : ℝ)) := by
        rw [hr₀_eq, hη_eq, frameN_add_nat_two_pi γₖ.r₀ γₖ.hη Δ k]
      rw [h1', ← hγₖ_D, γₖ.hD, γ.hD, hr₁_eq]
    have hD_shift : γₖ.D = γ.D + 2 * Real.pi * (k : ℝ) := by rw [hγ_D_eq, hγₖ_D]
    -- Take the unique maximizer p* of H_obj (netM) γ on closedUnitDisk
    set M := netM A₀ A₁ B₀ B₁
    obtain ⟨p, ⟨hp_mem, hp_max⟩, _⟩ := existsUnique_maximizer_H_obj M γ
    have hp_le : ‖p‖ ≤ 1 := mem_closedUnitDisk_iff.mp hp_mem
    have hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s) := maximizer_fp_pos hp_mem hp_max
    -- Upper bound: H_obj M γ p ≤ d
    have hH_le : H_obj M γ p ≤ d := by
      have hw := refPath_extra_winding_ge γ γₖ k hr₀_eq.symm hr₁_eq.symm hη_eq.symm hD_shift hp_le
      have hk_nn : 0 ≤ 4 * (k : ℝ) := by positivity
      have hcal := calibration_lower_bound μ γₖ hcls hp_le
      have hmob := motion_lower_bound μ hp_le
      unfold H_obj
      linarith
    -- Lower bound: d ≤ H_obj M γ p via the lifted motion of γ at p
    have hopt_cond : let W := M - liftMidpointDisp γ p
        W = 0 ∨ (‖p‖ = 1 ∧ ∃ lam : ℝ, 0 ≤ lam ∧ W = lam • p) := by
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · left
        have hMU := maximizer_interior_first_order hlt hp_max
        exact sub_eq_zero.mpr hMU
      · right
        obtain ⟨lam, hlam, hMU⟩ := maximizer_boundary_first_order heq hp_max
        exact ⟨heq, lam, hlam, hMU⟩
    have hdur_eq : liftDuration γ p + ‖M - liftMidpointDisp γ p‖ = H_obj M γ p :=
      lift_duration_eq_of_optimal (M := M) γ hp_le hf hopt_cond
    have hd_le_H : d ≤ H_obj M γ p := by
      obtain ⟨μ_lift, _, _, _, _⟩ := exists_lifted_motion_general γ hr₀ hr₁ hp_le hf
      have h := μ_lift.endpointDist_le_T
      linarith
    have hH_eq : H_obj M γ p = d := le_antisymm hH_le hd_le_H
    -- Rule out ‖p‖ < 1 using the arc curvature formulas
    have hp_norm : ‖p‖ = 1 := by
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · exfalso
        have hMU : M = liftMidpointDisp γ p := maximizer_interior_first_order hlt hp_max
        have hT0 : liftDuration γ p = d := by
          have hW0 : M - liftMidpointDisp γ p = 0 := sub_eq_zero.mpr hMU
          rw [hW0, norm_zero, add_zero, hH_eq] at hdur_eq
          exact hdur_eq
        exact interior_maximizer_impossible_of_eq_endpointDist hr₀ hr₁ hd_pos hlt hf hMU hT0
      · exact heq
    -- Since ‖p‖ = 1 and fp p (γ.eVec s) = |⟪p, γ.eVec s⟫| > 0 on [0, L], ⟪p, γ.eVec s⟫ has constant sign σ
    have hinner_ne : ∀ s ∈ Icc 0 γ.totalLen, @inner ℝ Vec2 _ p (γ.eVec s) ≠ 0 := by
      intro s hs h0
      have hpos := hf s hs
      rw [fp_eq_abs_inner_of_norm_eq_one hp_norm, h0, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hsign : (∀ s ∈ Icc 0 γ.totalLen, 0 < @inner ℝ Vec2 _ p (γ.eVec s)) ∨
        (∀ s ∈ Icc 0 γ.totalLen, @inner ℝ Vec2 _ p (γ.eVec s) < 0) := by
      have h0_mem : (0 : ℝ) ∈ Icc 0 γ.totalLen := ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩
      have hcont : ContinuousOn (fun s => @inner ℝ Vec2 _ p (γ.eVec s)) (Icc 0 γ.totalLen) :=
        ((innerSL ℝ p).continuous.comp γ.continuous_eVec).continuousOn
      rcases lt_or_gt_of_ne (hinner_ne 0 h0_mem) with hneg0 | hpos0
      · right
        intro s hs
        by_contra hge
        push Not at hge
        have h0_in : (0 : ℝ) ∈ Icc (@inner ℝ Vec2 _ p (γ.eVec 0)) (@inner ℝ Vec2 _ p (γ.eVec s)) :=
          ⟨le_of_lt hneg0, hge⟩
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs.1 (hcont.mono (Icc_subset_Icc_right hs.2)) h0_in
        exact hinner_ne u ⟨hu.1, le_trans hu.2 hs.2⟩ hu0
      · left
        intro s hs
        by_contra hle
        push Not at hle
        have h0_in : (0 : ℝ) ∈ Icc (@inner ℝ Vec2 _ p (γ.eVec s)) (@inner ℝ Vec2 _ p (γ.eVec 0)) :=
          ⟨hle, le_of_lt hpos0⟩
        obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.1 (hcont.mono (Icc_subset_Icc_right hs.2)) h0_in
        exact hinner_ne u ⟨hu.1, le_trans hu.2 hs.2⟩ hu0
    have hσ_ex : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ s ∈ Icc 0 γ.totalLen, 0 < σ * @inner ℝ Vec2 _ p (γ.eVec s) := by
      rcases hsign with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun s hs => by simpa using hpos s hs⟩
      · exact ⟨-1, Or.inr rfl, fun s hs => by have := hneg s hs; linarith⟩
    rcases hσ_ex with ⟨σ, hσ, hσ_pos⟩
    have hfp_eq : ∀ s ∈ Icc 0 γ.totalLen, fp p (γ.eVec s) = σ * @inner ℝ Vec2 _ p (γ.eVec s) := by
      intro s hs
      rw [fp_eq_abs_inner_of_norm_eq_one hp_norm]
      rcases hσ with rfl | rfl
      · have h := hσ_pos s hs; rw [one_mul] at h ⊢; exact abs_of_pos h
      · have h := hσ_pos s hs; rw [neg_one_mul] at h ⊢; exact abs_of_neg (by linarith)
    -- Integrate fp p (γ.eVec s) = σ ⟪p, γ.eVec s⟫ to get H_obj M γ p = ⟪p, D_σ⟫
    have hint_fp : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) =
        @inner ℝ Vec2 _ p (σ • netV A₀ A₁ B₀ B₁) := by
      have hcongr : ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) =
          ∫ s in (0 : ℝ)..γ.totalLen, σ * @inner ℝ Vec2 _ p (γ.eVec s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
        exact hfp_eq s hs
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm
        (γ.continuous_eVec.intervalIntegrable (μ := volume) 0 γ.totalLen)
      have h1 : ∫ s in (0 : ℝ)..γ.totalLen, @inner ℝ Vec2 _ p (γ.eVec s) =
          @inner ℝ Vec2 _ p (∫ s in (0 : ℝ)..γ.totalLen, γ.eVec s) := by
        simpa [innerSL_apply_apply] using hcomm
      have hdisp : ∫ s in (0 : ℝ)..γ.totalLen, γ.eVec s = netV A₀ A₁ B₀ B₁ := by
        have h := γ.pos_eq_integral γ.totalLen
        rw [γ.pos_totalLen, hr₀, hr₁] at h
        unfold netV
        exact (eq_sub_of_add_eq' h.symm)
      rw [h1, hdisp, inner_smul_right]
    have hinner_D : @inner ℝ Vec2 _ p (D_sigma A₀ A₁ B₀ B₁ σ) = d := by
      have h1 : H_obj M γ p = @inner ℝ Vec2 _ p (D_sigma A₀ A₁ B₀ B₁ σ) := by
        unfold H_obj D_sigma
        rw [hint_fp, ← inner_add_right]
      linarith
    have hD_le : ‖D_sigma A₀ A₁ B₀ B₁ σ‖ ≤ d := by
      dsimp [d]; rw [endpointDist_eq_max_D]
      rcases hσ with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hD_norm : ‖D_sigma A₀ A₁ B₀ B₁ σ‖ = d := by
      have hcs := real_inner_le_norm p (D_sigma A₀ A₁ B₀ B₁ σ)
      rw [hp_norm, one_mul, hinner_D] at hcs
      exact le_antisymm hD_le hcs
    have hp_eq : p = d⁻¹ • D_sigma A₀ A₁ B₀ B₁ σ := by
      have hsq : ‖D_sigma A₀ A₁ B₀ B₁ σ - d • p‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hp_norm, mul_one,
          inner_smul_right, real_inner_comm p (D_sigma A₀ A₁ B₀ B₁ σ), hinner_D, hD_norm]
        ring
      have hD_eq : D_sigma A₀ A₁ B₀ B₁ σ = d • p :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      rw [hD_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hd_pos), one_smul]
    have hint_inv_le : ∫ s in (0 : ℝ)..γ.totalLen,
        (σ * @inner ℝ Vec2 _ p (γ.eVec s))⁻¹ ≤ d := by
      have hcongr : ∫ s in (0 : ℝ)..γ.totalLen, (σ * @inner ℝ Vec2 _ p (γ.eVec s))⁻¹ =
          liftDuration γ p := by
        unfold liftDuration timeOfArc
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
        dsimp only
        rw [hfp_eq s hs]
      rw [hcongr]
      have hW_nn : 0 ≤ ‖M - liftMidpointDisp γ p‖ := norm_nonneg _
      linarith
    refine ⟨γ, hγ_mem, σ, hσ, hD_norm, ?_, ?_⟩
    · rw [← hp_eq]; exact hσ_pos
    · rw [← hp_eq]; exact hint_inv_le
  · -- Sufficiency (`←`)
    rintro ⟨γ, hγ_mem, σ, hσ, hD_norm, hσ_pos, hT0_le⟩
    have hr₀ : γ.r₀ = relVec A₀ B₀ := by
      rcases Set.mem_insert_iff.mp hγ_mem with rfl | hmem
      · exact hγ_pos.1
      · rw [Set.mem_singleton_iff.mp hmem]; exact hγ_neg.1
    have hr₁ : γ.r₁ = relVec A₁ B₁ := by
      rcases Set.mem_insert_iff.mp hγ_mem with rfl | hmem
      · exact hγ_pos.2.1
      · rw [Set.mem_singleton_iff.mp hmem]; exact hγ_neg.2.1
    set p := d⁻¹ • D_sigma A₀ A₁ B₀ B₁ σ
    have hp_norm : ‖p‖ = 1 := by
      simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), hD_norm,
        inv_mul_cancel₀ (ne_of_gt hd_pos)]
    have hfp_eq : ∀ s ∈ Icc 0 γ.totalLen, fp p (γ.eVec s) = σ * @inner ℝ Vec2 _ p (γ.eVec s) := by
      intro s hs
      rw [fp_eq_abs_inner_of_norm_eq_one hp_norm]
      rcases hσ with rfl | rfl
      · have h := hσ_pos s hs; rw [one_mul] at h ⊢; exact abs_of_pos h
      · have h := hσ_pos s hs; rw [neg_one_mul] at h ⊢; exact abs_of_neg (by linarith)
    have hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s) := by
      intro s hs; rw [hfp_eq s hs]; exact hσ_pos s hs
    have hT0_eq : liftDuration γ p =
        ∫ s in (0 : ℝ)..γ.totalLen, (σ * @inner ℝ Vec2 _ p (γ.eVec s))⁻¹ := by
      unfold liftDuration timeOfArc
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
      dsimp only
      rw [hfp_eq s hs]
    have hT0_le_d : liftDuration γ p ≤ d := by rwa [hT0_eq]
    have hdisp_id : liftMidpointDisp γ p + σ • netV A₀ A₁ B₀ B₁ = liftDuration γ p • p := by
      have h := liftMidpointDisp_add_smul_sub γ hσ hf hfp_eq
      rwa [hr₀, hr₁] at h
    set W := netM A₀ A₁ B₀ B₁ - liftMidpointDisp γ p
    have hW_eq : W = (d - liftDuration γ p) • p := by
      have hD_eq : D_sigma A₀ A₁ B₀ B₁ σ = d • p := by
        simp only [p, smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]
      have hM_eq : netM A₀ A₁ B₀ B₁ = d • p - σ • netV A₀ A₁ B₀ B₁ := by
        unfold D_sigma at hD_eq
        exact eq_sub_of_add_eq hD_eq
      have hU_eq : liftMidpointDisp γ p = liftDuration γ p • p - σ • netV A₀ A₁ B₀ B₁ :=
        eq_sub_of_add_eq hdisp_id
      dsimp only [W]
      rw [hM_eq, hU_eq]
      module
    have hdur_eq : liftDuration γ p + ‖W‖ = d := by
      rw [hW_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hp_norm, mul_one]
      ring
    obtain ⟨μ, _, _, _, _⟩ := exists_lifted_motion_general γ hr₀ hr₁ (le_of_eq hp_norm) hf
    rw [hdur_eq] at μ
    exact ⟨μ, trivial⟩

/-! ## 4. Full Characterization of All Optimizers When `T = d > 0` -/

/-- **Full characterization of all optimizers when `T = d > 0`** (paper §3 lines 319–330):
if `‖D_σ‖ = d > 0` and `p = d⁻¹ • D_σ`, then every admissible motion `μ` of duration `d`
satisfies:
1. `v_m(t) + σ v_r(t) = p` a.e. on `[0, d]`,
2. `‖v_r(t)‖² ≤ σ ⟪p, v_r(t)⟫` a.e. on `[0, d]`,
3. `μ.IsUnitSpeed` holds iff `‖v_r(t)‖² = σ ⟪p, v_r(t)⟫` or `v_r(t) = (σ / 2) • p` a.e. -/
theorem straight_line_optimizer_char
    {A₀ A₁ B₀ B₁ : Vec2}
    (hd : 0 < endpointDist A₀ A₁ B₀ B₁)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hDσ : ‖D_sigma A₀ A₁ B₀ B₁ σ‖ = endpointDist A₀ A₁ B₀ B₁)
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁)) :
    let d := endpointDist A₀ A₁ B₀ B₁
    let p := d⁻¹ • D_sigma A₀ A₁ B₀ B₁ σ
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 d)), μ.vm t + σ • μ.vr t = p) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc 0 d)), ‖μ.vr t‖ ^ 2 ≤ σ * @inner ℝ Vec2 _ p (μ.vr t)) ∧
    (μ.IsUnitSpeed ↔
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 d)),
        ‖μ.vr t‖ ^ 2 = σ * @inner ℝ Vec2 _ p (μ.vr t) ∨ μ.vr t = (σ / 2 : ℝ) • p) := by
  intro d p
  have hd' : 0 < d := hd
  have hDσ' : ‖D_sigma A₀ A₁ B₀ B₁ σ‖ = d := hDσ
  have hp_norm : ‖p‖ = 1 := by
    change ‖d⁻¹ • D_sigma A₀ A₁ B₀ B₁ σ‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd'), hDσ',
      inv_mul_cancel₀ (ne_of_gt hd')]
  rcases hσ with rfl | rfl
  · -- Case σ = 1: disc A goes straight at velocity p
    have hA : ‖A₁ - A₀‖ = d := by rwa [D_sigma_pos] at hDσ'
    have hp_eq : p = d⁻¹ • (A₁ - A₀) := by simp only [p, D_sigma_pos]
    have hvA_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vA t = p := by
      rw [hp_eq]
      exact (straight_line_forcing_A hd μ hA).1
    have h1 : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vm t + (1 : ℝ) • μ.vr t = p := by
      filter_upwards [hvA_ae] with t ht
      rw [one_smul, AdmissibleMotion.vm, AdmissibleMotion.vr, midpoint_add_relVec, ht]
    have hvB_eq : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vB t = p - (2 : ℝ) • μ.vr t := by
      filter_upwards [hvA_ae] with t ht
      have hsub : μ.vB t = μ.vA t - (2 : ℝ) • μ.vr t := by
        simp only [AdmissibleMotion.vr, relVec, smul_smul]
        norm_num
      rw [hsub, ht]
    have hnorm_vB_sq : ∀ᵐ t ∂(volume.restrict (Icc 0 d)),
        ‖μ.vB t‖ ^ 2 = 1 + 4 * (‖μ.vr t‖ ^ 2 - @inner ℝ Vec2 _ p (μ.vr t)) := by
      filter_upwards [hvB_eq] with t ht
      rw [ht, norm_sub_sq_real, hp_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), inner_smul_right]
      ring
    have h2 : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), ‖μ.vr t‖ ^ 2 ≤ 1 * @inner ℝ Vec2 _ p (μ.vr t) := by
      filter_upwards [hnorm_vB_sq, μ.spdB] with t hsq hle
      have hsq_le : ‖μ.vB t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ.vB t)]
      linarith
    refine ⟨h1, h2, ?_⟩
    constructor
    · rintro ⟨_, hunitB⟩
      filter_upwards [hunitB, hnorm_vB_sq, hvB_eq] with t hB hsq heq
      rcases hB with hB0 | hB1
      · right
        have hvB0 : μ.vB t = 0 := norm_eq_zero.mp hB0
        rw [hvB0] at heq
        have h2vr : (2 : ℝ) • μ.vr t = p := (sub_eq_zero.mp heq.symm).symm
        calc μ.vr t = (1 / 2 : ℝ) • ((2 : ℝ) • μ.vr t) := by rw [smul_smul]; norm_num
          _ = (1 / 2 : ℝ) • p := by rw [h2vr]
      · left
        rw [hB1] at hsq
        linarith
    · intro hchar
      constructor
      · filter_upwards [hvA_ae] with t ht
        right; rw [ht, hp_norm]
      · filter_upwards [hchar, hnorm_vB_sq, hvB_eq] with t ht hsq heq
        rcases ht with heq_sq | heq_vr
        · right
          have hsq1 : ‖μ.vB t‖ ^ 2 = 1 := by linarith
          nlinarith [norm_nonneg (μ.vB t)]
        · left
          rw [heq, heq_vr, smul_smul]
          norm_num
  · -- Case σ = -1: disc B goes straight at velocity p
    have hB : ‖B₁ - B₀‖ = d := by rwa [D_sigma_neg] at hDσ'
    have hp_eq : p = d⁻¹ • (B₁ - B₀) := by simp only [p, D_sigma_neg]
    have hvB_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vB t = p := by
      rw [hp_eq]
      exact (straight_line_forcing_B hd μ hB).1
    have h1 : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vm t + (-1 : ℝ) • μ.vr t = p := by
      filter_upwards [hvB_ae] with t ht
      rw [neg_one_smul, ← sub_eq_add_neg, AdmissibleMotion.vm, AdmissibleMotion.vr,
        midpoint_sub_relVec, ht]
    have hvA_eq : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), μ.vA t = p + (2 : ℝ) • μ.vr t := by
      filter_upwards [hvB_ae] with t ht
      have hadd : μ.vA t = μ.vB t + (2 : ℝ) • μ.vr t := by
        simp only [AdmissibleMotion.vr, relVec, smul_smul]
        norm_num
      rw [hadd, ht]
    have hnorm_vA_sq : ∀ᵐ t ∂(volume.restrict (Icc 0 d)),
        ‖μ.vA t‖ ^ 2 = 1 + 4 * (‖μ.vr t‖ ^ 2 + @inner ℝ Vec2 _ p (μ.vr t)) := by
      filter_upwards [hvA_eq] with t ht
      rw [ht, norm_add_sq_real, hp_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), inner_smul_right]
      ring
    have h2 : ∀ᵐ t ∂(volume.restrict (Icc 0 d)),
        ‖μ.vr t‖ ^ 2 ≤ (-1) * @inner ℝ Vec2 _ p (μ.vr t) := by
      filter_upwards [hnorm_vA_sq, μ.spdA] with t hsq hle
      have hsq_le : ‖μ.vA t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ.vA t)]
      linarith
    refine ⟨h1, h2, ?_⟩
    constructor
    · rintro ⟨hunitA, _⟩
      filter_upwards [hunitA, hnorm_vA_sq, hvA_eq] with t hA hsq heq
      rcases hA with hA0 | hA1
      · right
        have hvA0 : μ.vA t = 0 := norm_eq_zero.mp hA0
        rw [hvA0] at heq
        have h2vr : (2 : ℝ) • μ.vr t = -p := eq_neg_of_add_eq_zero_right heq.symm
        calc μ.vr t = (1 / 2 : ℝ) • ((2 : ℝ) • μ.vr t) := by rw [smul_smul]; norm_num
          _ = (1 / 2 : ℝ) • (-p) := by rw [h2vr]
          _ = (-1 / 2 : ℝ) • p := by rw [smul_neg, ← neg_smul]; congr 1; norm_num
      · left
        rw [hA1] at hsq
        linarith
    · intro hchar
      constructor
      · filter_upwards [hchar, hnorm_vA_sq, hvA_eq] with t ht hsq heq
        rcases ht with heq_sq | heq_vr
        · right
          have hsq1 : ‖μ.vA t‖ ^ 2 = 1 := by linarith
          nlinarith [norm_nonneg (μ.vA t)]
        · left
          rw [heq, heq_vr, smul_smul]
          norm_num
      · filter_upwards [hvB_ae] with t ht
        right; rw [ht, hp_norm]

end F7A
