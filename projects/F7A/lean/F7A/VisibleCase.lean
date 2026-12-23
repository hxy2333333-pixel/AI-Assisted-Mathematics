import F7A.MotionModel

/-!
# Visible Case: Separating Unit-Normal Characterization and Optimal Unit-Speed Motion

Formalizes the visible-segment characterization and optimal makespan `T = d`
unit-speed motion construction in the visible case (`IsVisibleSegment r₀ r₁`).
-/

open MeasureTheory Set

namespace F7A

/-- The relative-position segment between `r₀` and `r₁` is visible (clears the open unit disc). -/
def IsVisibleSegment (r₀ r₁ : Vec2) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖(1 - t) • r₀ + t • r₁‖

/-- Separating unit-normal characterization of visibility (paper §1):
when `‖r₀‖ ≥ 1` and `‖r₁‖ ≥ 1`, the segment `[r₀, r₁]` clears the open unit disc
if and only if there exists a unit vector `n` with `⟪n, r₀⟫ ≥ 1` and `⟪n, r₁⟫ ≥ 1`. -/
theorem isVisibleSegment_iff_exists_unit_normal {r₀ r₁ : Vec2}
    (h0 : 1 ≤ ‖r₀‖) (h1 : 1 ≤ ‖r₁‖) :
    IsVisibleSegment r₀ r₁ ↔
      ∃ n : Vec2, ‖n‖ = 1 ∧ 1 ≤ @inner ℝ Vec2 _ n r₀ ∧ 1 ≤ @inner ℝ Vec2 _ n r₁ := by
  have _ := h1
  constructor
  · intro hvis
    by_cases hw : r₁ - r₀ = 0
    · have hr : r₁ = r₀ := sub_eq_zero.mp hw
      have hr0_pos : 0 < ‖r₀‖ := by linarith
      refine ⟨‖r₀‖⁻¹ • r₀, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0_pos),
            inv_mul_cancel₀ (ne_of_gt hr0_pos)]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have : ‖r₀‖⁻¹ * ‖r₀‖ ^ 2 = ‖r₀‖ := by field_simp
        linarith
      · rw [hr, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        have : ‖r₀‖⁻¹ * ‖r₀‖ ^ 2 = ‖r₀‖ := by field_simp
        linarith
    · set w : Vec2 := r₁ - r₀
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
      set t₀ : ℝ := -(@inner ℝ Vec2 _ r₀ w) / ‖w‖ ^ 2
      set tStar : ℝ := max 0 (min 1 t₀)
      have htStar_mem : tStar ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      set x : Vec2 := (1 - tStar) • r₀ + tStar • r₁
      have hx_eq : x = r₀ + tStar • w := by
        simp only [x, w, sub_smul, one_smul, smul_sub]
        abel
      have hx_ge : 1 ≤ ‖x‖ := hvis tStar htStar_mem
      have hx_pos : 0 < ‖x‖ := by linarith
      have hxw : @inner ℝ Vec2 _ x w = (tStar - t₀) * ‖w‖ ^ 2 := by
        rw [hx_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
        have ht₀_mul : t₀ * ‖w‖ ^ 2 = -@inner ℝ Vec2 _ r₀ w := by
          simp only [t₀]
          exact div_mul_cancel₀ _ (ne_of_gt hw_sq_pos)
        linarith
      have h_inner_0 : 0 ≤ @inner ℝ Vec2 _ x (r₀ - x) := by
        have hsub : r₀ - x = (-tStar) • w := by
          rw [hx_eq, neg_smul]
          abel
        rw [hsub, inner_smul_right, hxw]
        by_cases hle0 : t₀ ≤ 0
        · have htStar0 : tStar = 0 := by
            simp only [tStar]
            have : min (1 : ℝ) t₀ ≤ 0 := le_trans (min_le_right _ _) hle0
            exact max_eq_left this
          simp [htStar0]
        · push Not at hle0
          by_cases hle1 : t₀ ≤ 1
          · have htStar_eq : tStar = t₀ := by
              simp only [tStar, min_eq_right hle1, max_eq_right (le_of_lt hle0)]
            simp [htStar_eq]
          · push Not at hle1
            have htStar1 : tStar = 1 := by
              simp only [tStar, min_eq_left (le_of_lt hle1), max_eq_right zero_le_one]
            rw [htStar1]
            nlinarith
      have h_inner_1 : 0 ≤ @inner ℝ Vec2 _ x (r₁ - x) := by
        have hsub : r₁ - x = (1 - tStar) • w := by
          rw [hx_eq, sub_smul, one_smul]
          simp only [w]
          abel
        rw [hsub, inner_smul_right, hxw]
        by_cases hle0 : t₀ ≤ 0
        · have htStar0 : tStar = 0 := by
            simp only [tStar]
            have : min (1 : ℝ) t₀ ≤ 0 := le_trans (min_le_right _ _) hle0
            exact max_eq_left this
          rw [htStar0]
          nlinarith
        · push Not at hle0
          by_cases hle1 : t₀ ≤ 1
          · have htStar_eq : tStar = t₀ := by
              simp only [tStar, min_eq_right hle1, max_eq_right (le_of_lt hle0)]
            simp [htStar_eq]
          · push Not at hle1
            have htStar1 : tStar = 1 := by
              simp only [tStar, min_eq_left (le_of_lt hle1), max_eq_right zero_le_one]
            simp [htStar1]
      have hx_r0 : ‖x‖ ^ 2 ≤ @inner ℝ Vec2 _ x r₀ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq] at h_inner_0
        linarith
      have hx_r1 : ‖x‖ ^ 2 ≤ @inner ℝ Vec2 _ x r₁ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq] at h_inner_1
        linarith
      refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ (ne_of_gt hx_pos)]
      · rw [inner_smul_left, RCLike.conj_to_real]
        have h1' : ‖x‖⁻¹ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * @inner ℝ Vec2 _ x r₀ :=
          mul_le_mul_of_nonneg_left hx_r0 (inv_nonneg.mpr (le_of_lt hx_pos))
        have h2' : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
        linarith
      · rw [inner_smul_left, RCLike.conj_to_real]
        have h1' : ‖x‖⁻¹ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * @inner ℝ Vec2 _ x r₁ :=
          mul_le_mul_of_nonneg_left hx_r1 (inv_nonneg.mpr (le_of_lt hx_pos))
        have h2' : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
        linarith
  · rintro ⟨n, hn, hn0, hn1⟩ t ht
    have hinner : 1 ≤ @inner ℝ Vec2 _ n ((1 - t) • r₀ + t • r₁) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      nlinarith
    have hcs : @inner ℝ Vec2 _ n ((1 - t) • r₀ + t • r₁) ≤
        ‖n‖ * ‖(1 - t) • r₀ + t • r₁‖ :=
      real_inner_le_norm n ((1 - t) • r₀ + t • r₁)
    rw [hn, one_mul] at hcs
    exact le_trans hinner hcs

/-- Helper: reflection of a unit vector `p` across the hyperplane orthogonal to a unit vector `e`
has unit norm: `‖p - (2 * ⟪p, e⟫) • e‖ = 1`. -/
private lemma norm_reflect_unit {p e : Vec2} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) :
    ‖p - (2 * @inner ℝ Vec2 _ p e) • e‖ = 1 := by
  have hsq : ‖p - (2 * @inner ℝ Vec2 _ p e) • e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hp, he]
    rw [real_inner_comm e p]
    ring
  nlinarith [norm_nonneg (p - (2 * @inner ℝ Vec2 _ p e) • e)]

/-- Helper: integrability and exact value of a two-piece step function `u ↦ if u ≤ τ then c₁ else c₂`
integrated from `0` to `t` for `0 ≤ τ` and `0 ≤ t`. -/
private lemma intervalIntegral_step (c₁ c₂ : Vec2) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => if u ≤ τ then c₁ else c₂) volume 0 t ∧
    (∫ u in (0 : ℝ)..t, if u ≤ τ then c₁ else c₂) =
      min t τ • c₁ + max (t - τ) 0 • c₂ := by
  by_cases hle : t ≤ τ
  · have heq : EqOn (fun u => if u ≤ τ then c₁ else c₂) (fun _ => c₁) (uIoc 0 t) := by
      intro u hu
      rw [uIoc_of_le ht] at hu
      simp [le_trans hu.2 hle]
    have hint : IntervalIntegrable (fun u => if u ≤ τ then c₁ else c₂) volume 0 t :=
      intervalIntegrable_const.congr heq.symm
    have hval : (∫ u in (0 : ℝ)..t, if u ≤ τ then c₁ else c₂) = t • c₁ := by
      have hcongr : (∫ u in (0 : ℝ)..t, if u ≤ τ then c₁ else c₂) =
          ∫ _ in (0 : ℝ)..t, c₁ := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun u hu => heq hu)
      rw [hcongr, intervalIntegral.integral_const, sub_zero]
    refine ⟨hint, ?_⟩
    rw [hval, min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), zero_smul, add_zero]
  · push Not at hle
    have hle' : τ ≤ t := le_of_lt hle
    have heq1 : EqOn (fun u => if u ≤ τ then c₁ else c₂) (fun _ => c₁) (uIoc 0 τ) := by
      intro u hu
      rw [uIoc_of_le hτ] at hu
      simp [hu.2]
    have heq2 : EqOn (fun u => if u ≤ τ then c₁ else c₂) (fun _ => c₂) (uIoc τ t) := by
      intro u hu
      rw [uIoc_of_le hle'] at hu
      simp [not_le.mpr hu.1]
    have hint1 : IntervalIntegrable (fun u => if u ≤ τ then c₁ else c₂) volume 0 τ :=
      intervalIntegrable_const.congr heq1.symm
    have hint2 : IntervalIntegrable (fun u => if u ≤ τ then c₁ else c₂) volume τ t :=
      intervalIntegrable_const.congr heq2.symm
    have hint : IntervalIntegrable (fun u => if u ≤ τ then c₁ else c₂) volume 0 t :=
      hint1.trans hint2
    have hval1 : (∫ u in (0 : ℝ)..τ, if u ≤ τ then c₁ else c₂) = τ • c₁ := by
      have hcongr : (∫ u in (0 : ℝ)..τ, if u ≤ τ then c₁ else c₂) =
          ∫ _ in (0 : ℝ)..τ, c₁ := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun u hu => heq1 hu)
      rw [hcongr, intervalIntegral.integral_const, sub_zero]
    have hval2 : (∫ u in τ..t, if u ≤ τ then c₁ else c₂) = (t - τ) • c₂ := by
      have hcongr : (∫ u in τ..t, if u ≤ τ then c₁ else c₂) =
          ∫ _ in τ..t, c₂ := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun u hu => heq2 hu)
      rw [hcongr, intervalIntegral.integral_const]
    have hval : (∫ u in (0 : ℝ)..t, if u ≤ τ then c₁ else c₂) = τ • c₁ + (t - τ) • c₂ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2]
    refine ⟨hint, ?_⟩
    rw [hval, min_eq_right hle', max_eq_left (sub_nonneg.mpr hle')]

/-- Visible-case optimal unit-speed motion construction (paper §1):
when `‖A₀ - B₀‖ ≥ 2`, `‖A₁ - B₁‖ ≥ 2`, and the relative segment `[r₀, r₁]` is visible,
there exists an admissible unit-speed motion achieving the endpoint lower bound
`T = d = max(‖A₁ - A₀‖, ‖B₁ - B₀‖)`. -/
theorem visible_optimal_motion {A₀ A₁ B₀ B₁ : Vec2}
    (h0 : 2 ≤ ‖A₀ - B₀‖) (h1 : 2 ≤ ‖A₁ - B₁‖)
    (hvis : IsVisibleSegment (relVec A₀ B₀) (relVec A₁ B₁)) :
    ∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁), μ.IsUnitSpeed := by
  have _ := h1
  set M : Vec2 := netM A₀ A₁ B₀ B₁
  set V : Vec2 := netV A₀ A₁ B₀ B₁
  set d : ℝ := endpointDist A₀ A₁ B₀ B₁
  have hA_diff : A₁ - A₀ = M + V := by
    have := D_sigma_pos A₀ A₁ B₀ B₁
    simp only [D_sigma, one_smul] at this
    exact this.symm
  have hB_diff : B₁ - B₀ = M - V := by
    have := D_sigma_neg A₀ A₁ B₀ B₁
    simp only [D_sigma, neg_one_smul, ← sub_eq_add_neg] at this
    exact this.symm
  by_cases hV : V = 0
  · by_cases hM : M = 0
    · -- Case 1: V = 0 and M = 0 (stationary motion, d = 0)
      have hA_eq : A₁ = A₀ := sub_eq_zero.mp (by rw [hA_diff, hM, hV, add_zero])
      have hB_eq : B₁ = B₀ := sub_eq_zero.mp (by rw [hB_diff, hM, hV, sub_zero])
      refine ⟨{
        hT := endpointDist_nonneg A₀ A₁ B₀ B₁
        A := fun _ => A₀
        B := fun _ => B₀
        vA := fun _ => 0
        vB := fun _ => 0
        int_vA := intervalIntegrable_const
        int_vB := intervalIntegrable_const
        A_eq := fun t _ => by simp
        B_eq := fun t _ => by simp
        A_end := hA_eq.symm
        B_end := hB_eq.symm
        sep := fun _ _ => h0
        spdA := Filter.Eventually.of_forall (fun _ => by simp)
        spdB := Filter.Eventually.of_forall (fun _ => by simp)
      }, ?_⟩
      exact ⟨Filter.Eventually.of_forall (fun _ => Or.inl (by simp)),
             Filter.Eventually.of_forall (fun _ => Or.inl (by simp))⟩
    · -- Case 2: V = 0 and M ≠ 0 (rigid unit-speed translation, d = ‖M‖)
      have hA_M : A₁ - A₀ = M := by rw [hA_diff, hV, add_zero]
      have hB_M : B₁ - B₀ = M := by rw [hB_diff, hV, sub_zero]
      have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
      have hd_eq : d = ‖M‖ := by
        simp [d, endpointDist, hA_M, hB_M]
      set p : Vec2 := ‖M‖⁻¹ • M
      have hp_norm : ‖p‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
            inv_mul_cancel₀ (ne_of_gt hM_pos)]
      have hdp : d • p = M := by
        rw [hd_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hM_pos), one_smul]
      refine ⟨{
        hT := endpointDist_nonneg A₀ A₁ B₀ B₁
        A := fun t => A₀ + t • p
        B := fun t => B₀ + t • p
        vA := fun _ => p
        vB := fun _ => p
        int_vA := intervalIntegrable_const
        int_vB := intervalIntegrable_const
        A_eq := fun t _ => by simp [intervalIntegral.integral_const]
        B_eq := fun t _ => by simp [intervalIntegral.integral_const]
        A_end := by rw [hdp, ← hA_M]; abel
        B_end := by rw [hdp, ← hB_M]; abel
        sep := fun t _ => by
          have : (A₀ + t • p) - (B₀ + t • p) = A₀ - B₀ := by abel
          rw [this]
          exact h0
        spdA := Filter.Eventually.of_forall (fun _ => le_of_eq hp_norm)
        spdB := Filter.Eventually.of_forall (fun _ => le_of_eq hp_norm)
      }, ?_⟩
      exact ⟨Filter.Eventually.of_forall (fun _ => Or.inr hp_norm),
             Filter.Eventually.of_forall (fun _ => Or.inr hp_norm)⟩
  · -- Case 3: V ≠ 0 (two-phase unit-speed construction)
    have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV
    set σ : ℝ := if 0 ≤ @inner ℝ Vec2 _ M V then 1 else -1
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      by_cases h : 0 ≤ @inner ℝ Vec2 _ M V
      · left; simp [σ, h]
      · right; simp [σ, h]
    have hσ_sq : σ ^ 2 = 1 := by
      rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hσ_inner : 0 ≤ σ * @inner ℝ Vec2 _ M V := by
      by_cases h : 0 ≤ @inner ℝ Vec2 _ M V
      · simp [σ, h]
      · push Not at h
        have hσ_neg : σ = -1 := by simp [σ, not_le.mpr h]
        rw [hσ_neg]
        linarith
    set D : Vec2 := M + σ • V
    have hD_norm_sq : ‖D‖ ^ 2 = ‖M‖ ^ 2 + 2 * (σ * @inner ℝ Vec2 _ M V) + ‖V‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm V M]
      have : σ * (σ * ‖V‖ ^ 2) = σ ^ 2 * ‖V‖ ^ 2 := by ring
      rw [this, hσ_sq, one_mul]
      ring
    have hD_other_sq : ‖M - σ • V‖ ^ 2 = ‖M‖ ^ 2 - 2 * (σ * @inner ℝ Vec2 _ M V) + ‖V‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm V M]
      have : σ * (σ * ‖V‖ ^ 2) = σ ^ 2 * ‖V‖ ^ 2 := by ring
      rw [this, hσ_sq, one_mul]
      ring
    have hD_ge_other : ‖M - σ • V‖ ≤ ‖D‖ := by
      nlinarith [norm_nonneg D, norm_nonneg (M - σ • V)]
    have hd_eq : d = ‖D‖ := by
      rw [show d = max ‖M + V‖ ‖M - V‖ by rw [← hA_diff, ← hB_diff]; rfl]
      rcases hσ_cases with hσ | hσ
      · have hD1 : D = M + V := by simp [D, hσ]
        have hD2 : M - σ • V = M - V := by simp [hσ]
        rw [← hD1, ← hD2, max_eq_left hD_ge_other]
      · have hD1 : D = M - V := by simp [D, hσ, sub_eq_add_neg]
        have hD2 : M - σ • V = M + V := by simp [hσ, sub_eq_add_neg]
        rw [← hD1, ← hD2, max_eq_right hD_ge_other]
    have hV_le_d : ‖V‖ ≤ d := by
      rw [hd_eq]
      nlinarith [norm_nonneg D, norm_nonneg M, sq_nonneg ‖M‖]
    have hd_pos : 0 < d := lt_of_lt_of_le hV_pos hV_le_d
    set p : Vec2 := d⁻¹ • D
    set e : Vec2 := ‖V‖⁻¹ • V
    have hp_norm : ‖p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← hd_eq,
          inv_mul_cancel₀ (ne_of_gt hd_pos)]
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hV_pos),
          inv_mul_cancel₀ (ne_of_gt hV_pos)]
    have hdp : d • p = M + σ • V := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]
    have hVe : ‖V‖ • e = V := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hV_pos), one_smul]
    set a : ℝ := σ * @inner ℝ Vec2 _ p e
    have ha_formula : a = (σ * @inner ℝ Vec2 _ M V + ‖V‖ ^ 2) / (d * ‖V‖) := by
      simp only [a, p, e, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [show D = M + σ • V from rfl, inner_add_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have h1' : σ * (‖V‖⁻¹ * (d⁻¹ * (@inner ℝ Vec2 _ M V + σ * ‖V‖ ^ 2))) =
          (σ * @inner ℝ Vec2 _ M V + σ ^ 2 * ‖V‖ ^ 2) / (d * ‖V‖) := by
        field_simp
      rw [h1', hσ_sq, one_mul]
    have ha_pos : 0 < a := by
      rw [ha_formula]
      exact div_pos (by nlinarith [sq_pos_of_pos hV_pos]) (mul_pos hd_pos hV_pos)
    have ha_ge : ‖V‖ / d ≤ a := by
      rw [ha_formula]
      have hnum : ‖V‖ ^ 2 ≤ σ * @inner ℝ Vec2 _ M V + ‖V‖ ^ 2 := by linarith
      have hdiv : ‖V‖ ^ 2 / (d * ‖V‖) ≤ (σ * @inner ℝ Vec2 _ M V + ‖V‖ ^ 2) / (d * ‖V‖) :=
        div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hd_pos hV_pos))
      have hsimp : ‖V‖ ^ 2 / (d * ‖V‖) = ‖V‖ / d := by
        field_simp
      linarith
    set τ : ℝ := ‖V‖ / a
    have hτ_pos : 0 < τ := div_pos hV_pos ha_pos
    have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
    have hτ_le_d : τ ≤ d := by
      rw [show τ = ‖V‖ / a from rfl, div_le_iff₀ ha_pos]
      have := (div_le_iff₀ hd_pos).mp ha_ge
      linarith
    have hτa : τ * a = ‖V‖ := div_mul_cancel₀ ‖V‖ (ne_of_gt ha_pos)
    set vA₁ : Vec2 := p + ((1 - σ) * a) • e
    set vB₁ : Vec2 := p - ((1 + σ) * a) • e
    have hvA₁_norm : ‖vA₁‖ = 1 := by
      rcases hσ_cases with hσ | hσ
      · have : vA₁ = p := by simp [vA₁, hσ]
        rw [this, hp_norm]
      · have : vA₁ = p - (2 * @inner ℝ Vec2 _ p e) • e := by
          simp only [vA₁, a, hσ]
          rw [show (1 - (-1 : ℝ)) * (-1 * @inner ℝ Vec2 _ p e) = -(2 * @inner ℝ Vec2 _ p e) by ring,
              neg_smul, ← sub_eq_add_neg]
        rw [this]
        exact norm_reflect_unit hp_norm he_norm
    have hvB₁_norm : ‖vB₁‖ = 1 := by
      rcases hσ_cases with hσ | hσ
      · have : vB₁ = p - (2 * @inner ℝ Vec2 _ p e) • e := by
          simp only [vB₁, a, hσ]
          congr 2
          ring
        rw [this]
        exact norm_reflect_unit hp_norm he_norm
      · have : vB₁ = p := by simp [vB₁, hσ]
        rw [this, hp_norm]
    set vA : ℝ → Vec2 := fun t => if t ≤ τ then vA₁ else p
    set vB : ℝ → Vec2 := fun t => if t ≤ τ then vB₁ else p
    have hvA_norm : ∀ t, ‖vA t‖ = 1 := by
      intro t
      by_cases ht : t ≤ τ
      · simp [vA, ht, hvA₁_norm]
      · simp [vA, ht, hp_norm]
    have hvB_norm : ∀ t, ‖vB t‖ = 1 := by
      intro t
      by_cases ht : t ≤ τ
      · simp [vB, ht, hvB₁_norm]
      · simp [vB, ht, hp_norm]
    set A : ℝ → Vec2 := fun t => A₀ + (min t τ • vA₁ + max (t - τ) 0 • p)
    set B : ℝ → Vec2 := fun t => B₀ + (min t τ • vB₁ + max (t - τ) 0 • p)
    have hstepA := fun t (ht : 0 ≤ t) => intervalIntegral_step vA₁ p hτ_nonneg ht
    have hstepB := fun t (ht : 0 ≤ t) => intervalIntegral_step vB₁ p hτ_nonneg ht
    refine ⟨{
      hT := endpointDist_nonneg A₀ A₁ B₀ B₁
      A := A
      B := B
      vA := vA
      vB := vB
      int_vA := (hstepA d (le_of_lt hd_pos)).1
      int_vB := (hstepB d (le_of_lt hd_pos)).1
      A_eq := fun t ht => by
        simp only [A]
        rw [(hstepA t ht.1).2]
      B_eq := fun t ht => by
        simp only [B]
        rw [(hstepB t ht.1).2]
      A_end := by
        simp only [A, min_eq_right hτ_le_d, max_eq_left (sub_nonneg.mpr hτ_le_d)]
        have hcomb : τ • vA₁ + (d - τ) • p = M + V := by
          simp only [vA₁, smul_add, smul_smul]
          calc τ • p + (τ * ((1 - σ) * a)) • e + (d - τ) • p
              = (τ + (d - τ)) • p + ((1 - σ) * (τ * a)) • e := by
                  rw [add_smul]; ring_nf; abel
            _ = d • p + (1 - σ) • (‖V‖ • e) := by
                  rw [add_sub_cancel, hτa, mul_smul]
            _ = (M + σ • V) + (1 - σ) • V := by rw [hdp, hVe]
            _ = M + V := by
                  rw [sub_smul, one_smul]; abel
        rw [hcomb, ← hA_diff]
        abel
      B_end := by
        simp only [B, min_eq_right hτ_le_d, max_eq_left (sub_nonneg.mpr hτ_le_d)]
        have hcomb : τ • vB₁ + (d - τ) • p = M - V := by
          simp only [vB₁, smul_sub, smul_smul]
          calc τ • p - (τ * ((1 + σ) * a)) • e + (d - τ) • p
              = (τ + (d - τ)) • p - ((1 + σ) * (τ * a)) • e := by
                  rw [add_smul]; ring_nf; abel
            _ = d • p - (1 + σ) • (‖V‖ • e) := by
                  rw [add_sub_cancel, hτa, mul_smul]
            _ = (M + σ • V) - (1 + σ) • V := by rw [hdp, hVe]
            _ = M - V := by
                  rw [add_smul, one_smul]; abel
        rw [hcomb, ← hB_diff]
        abel
      sep := fun t ht => by
        rw [sep_iff_relVec_ge_one]
        set s : ℝ := min t τ / τ
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (le_min ht.1 hτ_nonneg) hτ_nonneg
          · exact (div_le_one hτ_pos).mpr (min_le_right t τ)
        have hrel : relVec (A t) (B t) = (1 - s) • relVec A₀ B₀ + s • relVec A₁ B₁ := by
          have hdiff : A t - B t = (A₀ - B₀) + (2 * (min t τ * a)) • e := by
            simp only [A, B, vA₁, vB₁]
            have hvdiff : (p + ((1 - σ) * a) • e) - (p - ((1 + σ) * a) • e) = (2 * a) • e := by
              calc (p + ((1 - σ) * a) • e) - (p - ((1 + σ) * a) • e)
                  = ((1 - σ) * a) • e + ((1 + σ) * a) • e := by abel
                _ = ((1 - σ) * a + (1 + σ) * a) • e := (add_smul _ _ _).symm
                _ = (2 * a) • e := by congr 1; ring
            calc (A₀ + (min t τ • (p + ((1 - σ) * a) • e) + max (t - τ) 0 • p)) -
                 (B₀ + (min t τ • (p - ((1 + σ) * a) • e) + max (t - τ) 0 • p))
                = (A₀ - B₀) + (min t τ • (p + ((1 - σ) * a) • e) -
                    min t τ • (p - ((1 + σ) * a) • e)) := by abel
              _ = (A₀ - B₀) + min t τ • ((p + ((1 - σ) * a) • e) -
                    (p - ((1 + σ) * a) • e)) := by rw [← smul_sub]
              _ = (A₀ - B₀) + min t τ • ((2 * a) • e) := by rw [hvdiff]
              _ = (A₀ - B₀) + (2 * (min t τ * a)) • e := by
                    rw [smul_smul]; congr 2; ring
          have hmin_eq : min t τ * a = s * ‖V‖ := by
            simp only [s]
            rw [← hτa]
            field_simp [ne_of_gt hτ_pos]
          simp only [relVec]
          rw [hdiff, smul_add, smul_smul, hmin_eq]
          have hhalf : (1 / 2 : ℝ) * (2 * (s * ‖V‖)) = s * ‖V‖ := by ring
          rw [hhalf, mul_smul, hVe]
          simp only [V, netV, relVec, sub_smul, one_smul, smul_sub]
          abel
        rw [hrel]
        exact hvis s hs_mem
      spdA := Filter.Eventually.of_forall (fun t => le_of_eq (hvA_norm t))
      spdB := Filter.Eventually.of_forall (fun t => le_of_eq (hvB_norm t))
    }, ?_⟩
    exact ⟨Filter.Eventually.of_forall (fun t => Or.inr (hvA_norm t)),
           Filter.Eventually.of_forall (fun t => Or.inr (hvB_norm t))⟩

end F7A
