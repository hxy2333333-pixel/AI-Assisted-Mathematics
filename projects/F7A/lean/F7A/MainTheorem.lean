import F7A.VisibleCase
import F7A.Calibration
import F7A.ConcaveOpt
import F7A.OptimalLift

/-!
# End-to-End Main Theorem for F7A

Combines the visible case (`F7A.VisibleCase`), calibration lower bound and rigidity
(`F7A.Calibration`), concave dual optimization (`F7A.ConcaveOpt`), and optimal trajectory lift
(`F7A.OptimalLift`) to establish:

1. Class-level exact makespan (`class_optimal_makespan`).
2. Boundary maximizer characterization (`boundary_maximizer_eq_endpointDist`).
3. Strict suboptimality of extra winding (`extra_winding_strictly_worse`).
4. Trajectory uniqueness within each minimizing class whenever `T_γ > d`
   (`class_uniqueness_of_gt_endpointDist`).
5. End-to-end obstructed and unified global makespan theorems
   (`theorem_main_makespan_obstructed`, `theorem_main_makespan`).
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## 1. Class-Level Maximizer and Exact Makespan -/

/-- Unique dual maximizer `p*(γ)` of `H_obj M γ` on the closed unit disk. -/
noncomputable def classMaximizer (M : Vec2) (γ : RefPath) : Vec2 :=
  Classical.choose (existsUnique_maximizer_H_obj M γ)

/-- Optimal makespan `T_γ = H_obj M γ (p*(γ))` for winding class `γ`. -/
noncomputable def classOptTime (M : Vec2) (γ : RefPath) : ℝ :=
  H_obj M γ (classMaximizer M γ)

lemma classMaximizer_mem (M : Vec2) (γ : RefPath) :
    classMaximizer M γ ∈ closedUnitDisk :=
  (Classical.choose_spec (existsUnique_maximizer_H_obj M γ)).1.1

lemma classMaximizer_norm_le (M : Vec2) (γ : RefPath) :
    ‖classMaximizer M γ‖ ≤ 1 :=
  mem_closedUnitDisk_iff.mp (classMaximizer_mem M γ)

lemma classMaximizer_isMax (M : Vec2) (γ : RefPath) {q : Vec2} (hq : q ∈ closedUnitDisk) :
    H_obj M γ q ≤ classOptTime M γ :=
  (Classical.choose_spec (existsUnique_maximizer_H_obj M γ)).1.2 q hq

lemma classMaximizer_unique (M : Vec2) (γ : RefPath) {q : Vec2} (hq : q ∈ closedUnitDisk)
    (hmax : ∀ r ∈ closedUnitDisk, H_obj M γ r ≤ H_obj M γ q) :
    q = classMaximizer M γ :=
  (Classical.choose_spec (existsUnique_maximizer_H_obj M γ)).2 q ⟨hq, hmax⟩

lemma classMaximizer_fp_pos (M : Vec2) (γ : RefPath) :
    ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp (classMaximizer M γ) (γ.eVec s) :=
  maximizer_fp_pos (classMaximizer_mem M γ) (fun _ hq => classMaximizer_isMax M γ hq)

lemma U_vec_eq_liftMidpointDisp (γ : RefPath) (p : Vec2) :
    U_vec γ p = liftMidpointDisp γ p := rfl

lemma classMaximizer_first_order (M : Vec2) (γ : RefPath) :
    let p := classMaximizer M γ
    let W := M - liftMidpointDisp γ p
    W = 0 ∨ (‖p‖ = 1 ∧ ∃ lam : ℝ, 0 ≤ lam ∧ W = lam • p) := by
  intro p W
  rcases lt_or_eq_of_le (classMaximizer_norm_le M γ) with hlt | heq
  · left
    have hM := maximizer_interior_first_order hlt (fun _ hq => classMaximizer_isMax M γ hq)
    exact sub_eq_zero.mpr hM
  · right
    exact ⟨heq, maximizer_boundary_first_order heq (fun _ hq => classMaximizer_isMax M γ hq)⟩

/-- **Exact Class Makespan**: in winding class `γ`, `T_γ = classOptTime M γ` is a lower bound
for every relaxed admissible motion in class `γ` and is attained by a strict unit-speed motion
in class `γ`. -/
theorem class_optimal_makespan
    {A₀ A₁ B₀ B₁ : Vec2} (γ : RefPath)
    (hr₀ : γ.r₀ = relVec A₀ B₀) (hr₁ : γ.r₁ = relVec A₁ B₁) :
    let M := netM A₀ A₁ B₀ B₁
    let Tγ := classOptTime M γ
    (∀ (T : ℝ) (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T), InWindingClass μ γ → Tγ ≤ T) ∧
    (∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ Tγ, μ.IsUnitSpeed ∧ InWindingClass μ γ) := by
  intro M Tγ
  set p := classMaximizer M γ with hp_def
  have hp : ‖p‖ ≤ 1 := classMaximizer_norm_le M γ
  have hf := classMaximizer_fp_pos M γ
  constructor
  · intro T μ hcls
    have h1 := motion_lower_bound μ hp
    have h2 := calibration_lower_bound μ γ hcls hp
    change @inner ℝ Vec2 _ p M + ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) ≤ T
    linarith
  · have hdur : liftDuration γ p + ‖M - liftMidpointDisp γ p‖ = Tγ :=
      lift_duration_eq_of_optimal (M := M) γ hp hf (classMaximizer_first_order M γ)
    rcases exists_lifted_motion_general γ hr₀ hr₁ hp hf with ⟨μ, hunit, hpol, _, _⟩
    rw [← hdur]
    exact ⟨μ, hunit, hr₀, hr₁, hpol⟩

/-! ## 2. Boundary Maximizer Implies Class Optimum Equals `d` -/

/-- If the dual maximizer lies on the unit circle (`‖p*(γ)‖ = 1`), then the class optimum equals
the endpoint lower bound `d = max(‖A₁ - A₀‖, ‖B₁ - B₀‖)`. -/
theorem boundary_maximizer_eq_endpointDist
    {A₀ A₁ B₀ B₁ : Vec2} (γ : RefPath)
    (hr₀ : γ.r₀ = relVec A₀ B₀) (hr₁ : γ.r₁ = relVec A₁ B₁)
    (hbdry : ‖classMaximizer (netM A₀ A₁ B₀ B₁) γ‖ = 1) :
    classOptTime (netM A₀ A₁ B₀ B₁) γ = endpointDist A₀ A₁ B₀ B₁ := by
  set M := netM A₀ A₁ B₀ B₁
  set p := classMaximizer M γ
  have hp : ‖p‖ ≤ 1 := le_of_eq hbdry
  have hf : ∀ s ∈ Icc 0 γ.totalLen, 0 < fp p (γ.eVec s) := classMaximizer_fp_pos M γ
  have hfp_abs : ∀ s : ℝ, fp p (γ.eVec s) = |@inner ℝ Vec2 _ p (γ.eVec s)| := by
    intro s
    unfold fp
    rw [hbdry, one_pow, sub_self, zero_mul, zero_add, Real.sqrt_sq_eq_abs]
  have hinner_ne : ∀ s ∈ Icc 0 γ.totalLen, @inner ℝ Vec2 _ p (γ.eVec s) ≠ 0 := by
    intro s hs h0
    have hpos := hf s hs
    rw [hfp_abs s, h0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have h0_mem : (0 : ℝ) ∈ Icc 0 γ.totalLen := ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩
  set g : ℝ → ℝ := fun s => @inner ℝ Vec2 _ p (γ.eVec s)
  have hg_cont : Continuous g := continuous_const.inner γ.continuous_eVec
  set σ : ℝ := if 0 < g 0 then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < g 0
    · left; simp [σ, h]
    · right; simp [σ, h]
  have hσ_pos : ∀ s ∈ Icc 0 γ.totalLen, 0 < σ * g s := by
    intro s hs
    by_cases h0 : 0 < g 0
    · have hσ1 : σ = 1 := by simp [σ, h0]
      rw [hσ1, one_mul]
      by_contra hle
      push Not at hle
      have h0_mem_Icc : (0 : ℝ) ∈ Icc (g s) (g 0) := ⟨hle, le_of_lt h0⟩
      rcases intermediate_value_Icc' hs.1 (hg_cont.continuousOn.mono (Icc_subset_Icc_right hs.2))
          h0_mem_Icc with ⟨u, hu, hgu⟩
      exact hinner_ne u ⟨hu.1, le_trans hu.2 hs.2⟩ hgu
    · have hσm : σ = -1 := by simp [σ, h0]
      rw [hσm]
      have hg0_neg : g 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hinner_ne 0 h0_mem)
      suffices hgs_neg : g s < 0 by linarith
      by_contra hge
      push Not at hge
      have h0_mem_Icc : (0 : ℝ) ∈ Icc (g 0) (g s) := ⟨le_of_lt hg0_neg, hge⟩
      rcases intermediate_value_Icc hs.1 (hg_cont.continuousOn.mono (Icc_subset_Icc_right hs.2))
          h0_mem_Icc with ⟨u, hu, hgu⟩
      exact hinner_ne u ⟨hu.1, le_trans hu.2 hs.2⟩ hgu
  have hinner_eq : ∀ s ∈ Icc 0 γ.totalLen, g s = σ * fp p (γ.eVec s) := by
    intro s hs
    have hpos := hσ_pos s hs
    rw [hfp_abs s]
    rcases hσ_cases with hσ | hσ
    · rw [hσ, one_mul] at hpos ⊢
      exact (abs_of_pos hpos).symm
    · rw [hσ] at hpos ⊢
      have hneg : g s < 0 := by linarith
      rw [abs_of_neg hneg]; ring
  have hptwise : ∀ s ∈ Icc 0 γ.totalLen,
      (fp p (γ.eVec s))⁻¹ • p =
        ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s + σ • γ.eVec s := by
    intro s hs
    have hfp_ne : fp p (γ.eVec s) ≠ 0 := ne_of_gt (hf s hs)
    have hdecomp := orthonormal_decomp (γ.norm_nVec s) (γ.norm_eVec s) (γ.inner_nVec_eVec s) p
    have hge : @inner ℝ Vec2 _ p (γ.eVec s) = σ * fp p (γ.eVec s) := hinner_eq s hs
    rw [hge] at hdecomp
    calc (fp p (γ.eVec s))⁻¹ • p
        = (fp p (γ.eVec s))⁻¹ • (@inner ℝ Vec2 _ p (γ.nVec s) • γ.nVec s +
            (σ * fp p (γ.eVec s)) • γ.eVec s) := by nth_rw 2 [hdecomp]
      _ = ((fp p (γ.eVec s))⁻¹ * @inner ℝ Vec2 _ p (γ.nVec s)) • γ.nVec s +
            ((fp p (γ.eVec s))⁻¹ * (σ * fp p (γ.eVec s))) • γ.eVec s := by
          rw [smul_add, smul_smul, smul_smul]
      _ = ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s + σ • γ.eVec s := by
          congr 2
          · rw [div_eq_inv_mul]
          · field_simp [hfp_ne]
  have hint_lhs : (∫ s in (0 : ℝ)..γ.totalLen, (fp p (γ.eVec s))⁻¹ • p) = liftDuration γ p • p := by
    rw [intervalIntegral.integral_smul_const]
    rfl
  have hint_U : IntervalIntegrable
      (fun s => ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s)
      volume 0 γ.totalLen := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (le_of_lt γ.totalLen_pos)]
    have hnum : ContinuousOn (fun s => @inner ℝ Vec2 _ p (γ.nVec s)) (Icc 0 γ.totalLen) :=
      (continuous_const.inner γ.continuous_nVec).continuousOn
    have hden : ContinuousOn (fun s => fp p (γ.eVec s)) (Icc 0 γ.totalLen) :=
      ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
    exact (hnum.div hden fun s hs => ne_of_gt (hf s hs)).smul γ.continuous_nVec.continuousOn
  have hint_e : IntervalIntegrable (fun s => σ • γ.eVec s) volume 0 γ.totalLen :=
    (γ.continuous_eVec.const_smul σ).intervalIntegrable (μ := volume) 0 γ.totalLen
  have hint_e_val : (∫ s in (0 : ℝ)..γ.totalLen, σ • γ.eVec s) = σ • netV A₀ A₁ B₀ B₁ := by
    rw [intervalIntegral.integral_smul]
    congr 1
    have hpos := γ.pos_eq_integral γ.totalLen
    rw [γ.pos_totalLen, hr₀, hr₁] at hpos
    unfold netV
    rw [hpos, add_sub_cancel_left]
  have hvec_eq : liftDuration γ p • p = liftMidpointDisp γ p + σ • netV A₀ A₁ B₀ B₁ := by
    rw [← hint_lhs]
    have hcongr : (∫ s in (0 : ℝ)..γ.totalLen, (fp p (γ.eVec s))⁻¹ • p) =
        ∫ s in (0 : ℝ)..γ.totalLen,
          (((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s + σ • γ.eVec s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_of_lt γ.totalLen_pos)] at hs
      exact hptwise s hs
    rw [hcongr, intervalIntegral.integral_add hint_U hint_e, hint_e_val]
    rfl
  rcases maximizer_boundary_first_order hbdry (fun _ hq => classMaximizer_isMax M γ hq) with
    ⟨lam, hlam, hW⟩
  have hdur : liftDuration γ p + lam = classOptTime M γ := by
    have hopt := lift_duration_eq_of_optimal (M := M) γ hp hf (Or.inr ⟨hbdry, lam, hlam, hW⟩)
    dsimp only at hopt
    have hW_norm : ‖M - liftMidpointDisp γ p‖ = lam := by
      rw [show M - liftMidpointDisp γ p = lam • p from hW, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hlam, hbdry, mul_one]
    rw [hW_norm] at hopt
    exact hopt
  have hD_eq : D_sigma A₀ A₁ B₀ B₁ σ = classOptTime M γ • p := by
    have hM_eq : M = liftMidpointDisp γ p + lam • p := by
      have : M - liftMidpointDisp γ p = lam • p := hW
      calc M = liftMidpointDisp γ p + (M - liftMidpointDisp γ p) := by abel
        _ = liftMidpointDisp γ p + lam • p := by rw [this]
    unfold D_sigma
    change M + σ • netV A₀ A₁ B₀ B₁ = classOptTime M γ • p
    rw [← hdur, add_smul]
    nth_rw 1 [hM_eq]
    calc (liftMidpointDisp γ p + lam • p) + σ • netV A₀ A₁ B₀ B₁
        = (liftMidpointDisp γ p + σ • netV A₀ A₁ B₀ B₁) + lam • p := by abel
      _ = liftDuration γ p • p + lam • p := by rw [hvec_eq]
  have hT_nonneg : 0 ≤ classOptTime M γ := by
    linarith [liftDuration_pos γ hp hf, hlam, hdur]
  have hle_d : classOptTime M γ ≤ endpointDist A₀ A₁ B₀ B₁ := by
    have hnorm : ‖D_sigma A₀ A₁ B₀ B₁ σ‖ = classOptTime M γ := by
      rw [hD_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT_nonneg, hbdry, mul_one]
    rw [← hnorm, endpointDist_eq_max_D]
    rcases hσ_cases with hσ | hσ
    · rw [hσ]; exact le_max_left _ _
    · rw [hσ]; exact le_max_right _ _
  rcases (class_optimal_makespan γ hr₀ hr₁).2 with ⟨μ, _, _⟩
  exact le_antisymm hle_d μ.endpointDist_le_T

/-! ## 3. No Extra Winding Is Optimal -/

/-- Adding `k ≥ 1` full windings increases the class optimal makespan by at least `4k`. -/
theorem extra_winding_strictly_worse
    (M : Vec2) (γ₀ γₖ : RefPath) (k : ℕ) (hk : 1 ≤ k)
    (hr₀ : γₖ.r₀ = γ₀.r₀) (hr₁ : γₖ.r₁ = γ₀.r₁) (hη : γₖ.η = γ₀.η)
    (hD : γₖ.D = γ₀.D + 2 * Real.pi * (k : ℝ)) :
    classOptTime M γ₀ + 4 * (k : ℝ) ≤ classOptTime M γₖ := by
  have _ := hk
  set p₀ := classMaximizer M γ₀
  have hp₀_mem : p₀ ∈ closedUnitDisk := classMaximizer_mem M γ₀
  have hp₀_norm : ‖p₀‖ ≤ 1 := classMaximizer_norm_le M γ₀
  have hge := refPath_extra_winding_ge γ₀ γₖ k hr₀ hr₁ hη hD hp₀_norm
  have hmax := classMaximizer_isMax M γₖ hp₀_mem
  unfold classOptTime H_obj at hmax ⊢
  linarith

/-! ## 4. Uniqueness Within Each Minimizing Class When `T_γ > d` -/

/-- Helper: if `s : ℝ → ℝ` is continuous and monotone on `[0, T]` with `s 0 = 0`, `s T = γ.totalLen`,
and `γ.pos (s t) = γ.r₀ + ∫ u in 0..t, f u • γ.eVec (s u)` where `f` is continuous and nonnegative,
then `s t = ∫ u in 0..t, f u` for every `t ∈ [0, T]`. -/
private lemma arc_eq_integral_of_pos_eq_integral
    (γ : RefPath) {T : ℝ} (hT : 0 ≤ T) {s f : ℝ → ℝ}
    (hs_mono : MonotoneOn s (Icc 0 T))
    (hs_cont : ContinuousOn s (Icc 0 T))
    (hs0 : s 0 = 0) (hsT : s T = γ.totalLen)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nn : ∀ u ∈ Icc 0 T, 0 ≤ f u)
    (hpos_eq : ∀ t ∈ Icc 0 T, γ.pos (s t) = γ.r₀ + ∫ u in (0 : ℝ)..t, f u • γ.eVec (s u)) :
    ∀ t ∈ Icc 0 T, s t = ∫ u in (0 : ℝ)..t, f u := by
  have hs_mem : ∀ u ∈ Icc 0 T, s u ∈ Icc 0 γ.totalLen := fun u hu =>
    ⟨hs0 ▸ hs_mono ⟨le_refl 0, hT⟩ hu hu.1, hsT ▸ hs_mono hu ⟨hT, le_refl T⟩ hu.2⟩
  have hfe_cont : ContinuousOn (fun u => f u • γ.eVec (s u)) (Icc 0 T) :=
    hf_cont.smul (γ.continuous_eVec.comp_continuousOn hs_cont)
  have hfe_int : IntervalIntegrable (fun u => f u • γ.eVec (s u)) volume 0 T :=
    hfe_cont.intervalIntegrable_of_Icc hT
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT
  have hstep_rel : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      ∀ {ε : ℝ}, 0 < ε →
      (∀ x ∈ Icc (s t₁) (s t₂), ‖γ.eVec x - γ.eVec (s t₁)‖ ≤ ε) →
      (1 - ε) * (s t₂ - s t₁) ≤ (∫ u in t₁..t₂, f u) ∧
      (1 - ε) * (∫ u in t₁..t₂, f u) ≤ s t₂ - s t₁ := by
    intro t₁ t₂ ht₁ ht₂ hle ε hε hclose
    set e₀ := γ.eVec (s t₁)
    have he₀ : ‖e₀‖ = 1 := γ.norm_eVec (s t₁)
    have hdiff_r : γ.pos (s t₂) - γ.pos (s t₁) = ∫ u in t₁..t₂, f u • γ.eVec (s u) := by
      rw [hpos_eq t₂ ht₂, hpos_eq t₁ ht₁, add_sub_add_left_eq_sub]
      have h1 := hfe_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht₁))
      have h2 := hfe_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
        (by rw [uIcc_of_le hT]; exact ht₂))
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
    have hdiff_γ : γ.pos (s t₂) - γ.pos (s t₁) = ∫ x in (s t₁)..(s t₂), γ.eVec x := by
      rw [γ.pos_eq_integral (s t₂), γ.pos_eq_integral (s t₁), add_sub_add_left_eq_sub]
      have h1 := γ.continuous_eVec.intervalIntegrable (μ := volume) 0 (s t₁)
      have h2 := γ.continuous_eVec.intervalIntegrable (μ := volume) (s t₁) (s t₂)
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)).symm
    have hint_fe_seg : IntervalIntegrable (fun u => f u • γ.eVec (s u)) volume t₁ t₂ :=
      hfe_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
        (by rw [uIcc_of_le hT]; exact ht₂))
    have hint_f_seg : IntervalIntegrable f volume t₁ t₂ :=
      hf_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
        (by rw [uIcc_of_le hT]; exact ht₂))
    have hint_e_seg : IntervalIntegrable γ.eVec volume (s t₁) (s t₂) :=
      γ.continuous_eVec.intervalIntegrable (μ := volume) (s t₁) (s t₂)
    have hinner_eq : (∫ x in (s t₁)..(s t₂), @inner ℝ Vec2 _ e₀ (γ.eVec x)) =
        ∫ u in t₁..t₂, f u * @inner ℝ Vec2 _ e₀ (γ.eVec (s u)) := by
      have h1 := (innerSL ℝ e₀).intervalIntegral_comp_comm hint_e_seg
      have h2 := (innerSL ℝ e₀).intervalIntegral_comp_comm hint_fe_seg
      have heq_int : (innerSL ℝ e₀) (∫ x in (s t₁)..(s t₂), γ.eVec x) =
          (innerSL ℝ e₀) (∫ u in t₁..t₂, f u • γ.eVec (s u)) := by
        rw [← hdiff_γ, hdiff_r]
      rw [← h1, ← h2] at heq_int
      simpa only [innerSL_apply_apply, inner_smul_right] using heq_int
    have hinner_bounds : ∀ x ∈ Icc (s t₁) (s t₂),
        1 - ε ≤ @inner ℝ Vec2 _ e₀ (γ.eVec x) ∧ @inner ℝ Vec2 _ e₀ (γ.eVec x) ≤ 1 := by
      intro x hx
      constructor
      · have hsub : 1 - @inner ℝ Vec2 _ e₀ (γ.eVec x) = @inner ℝ Vec2 _ e₀ (e₀ - γ.eVec x) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀, one_pow]
        have hcs : @inner ℝ Vec2 _ e₀ (e₀ - γ.eVec x) ≤ ε := by
          calc @inner ℝ Vec2 _ e₀ (e₀ - γ.eVec x)
              ≤ |@inner ℝ Vec2 _ e₀ (e₀ - γ.eVec x)| := le_abs_self _
            _ ≤ ‖e₀‖ * ‖e₀ - γ.eVec x‖ := abs_real_inner_le_norm _ _
            _ = ‖γ.eVec x - e₀‖ := by rw [he₀, one_mul, norm_sub_rev]
            _ ≤ ε := hclose x hx
        linarith
      · calc @inner ℝ Vec2 _ e₀ (γ.eVec x)
            ≤ |@inner ℝ Vec2 _ e₀ (γ.eVec x)| := le_abs_self _
          _ ≤ ‖e₀‖ * ‖γ.eVec x‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [he₀, γ.norm_eVec x, mul_one]
    have hs_le : s t₁ ≤ s t₂ := hs_mono ht₁ ht₂ hle
    have hint_in_x : IntervalIntegrable (fun x => @inner ℝ Vec2 _ e₀ (γ.eVec x)) volume (s t₁) (s t₂) :=
      (continuous_const.inner γ.continuous_eVec).intervalIntegrable (μ := volume) (s t₁) (s t₂)
    have hint_in_u : IntervalIntegrable (fun u => f u * @inner ℝ Vec2 _ e₀ (γ.eVec (s u))) volume t₁ t₂ := by
      have hc : ContinuousOn (fun u => f u * @inner ℝ Vec2 _ e₀ (γ.eVec (s u))) (Icc t₁ t₂) :=
        (hf_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)).mul
          ((continuous_const.inner γ.continuous_eVec).comp_continuousOn
            (hs_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)))
      exact hc.intervalIntegrable_of_Icc hle
    have hL1 : (1 - ε) * (s t₂ - s t₁) ≤ ∫ x in (s t₁)..(s t₂), @inner ℝ Vec2 _ e₀ (γ.eVec x) := by
      have h := intervalIntegral.integral_mono_on hs_le intervalIntegrable_const hint_in_x
        (fun x hx => (hinner_bounds x hx).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    have hU1 : (∫ x in (s t₁)..(s t₂), @inner ℝ Vec2 _ e₀ (γ.eVec x)) ≤ s t₂ - s t₁ := by
      have h := intervalIntegral.integral_mono_on hs_le hint_in_x intervalIntegrable_const
        (fun x hx => (hinner_bounds x hx).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      exact h
    have hL2 : (1 - ε) * (∫ u in t₁..t₂, f u) ≤ ∫ u in t₁..t₂, f u * @inner ℝ Vec2 _ e₀ (γ.eVec (s u)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hle (hint_f_seg.const_mul (1 - ε)) hint_in_u
      intro u hu
      have hu_T : u ∈ Icc 0 T := ⟨le_trans ht₁.1 hu.1, le_trans hu.2 ht₂.2⟩
      have hsu_mem : s u ∈ Icc (s t₁) (s t₂) := ⟨hs_mono ht₁ hu_T hu.1, hs_mono hu_T ht₂ hu.2⟩
      have := (hinner_bounds (s u) hsu_mem).1
      nlinarith [hf_nn u hu_T]
    have hU2 : (∫ u in t₁..t₂, f u * @inner ℝ Vec2 _ e₀ (γ.eVec (s u))) ≤ ∫ u in t₁..t₂, f u := by
      apply intervalIntegral.integral_mono_on hle hint_in_u hint_f_seg
      intro u hu
      have hu_T : u ∈ Icc 0 T := ⟨le_trans ht₁.1 hu.1, le_trans hu.2 ht₂.2⟩
      have hsu_mem : s u ∈ Icc (s t₁) (s t₂) := ⟨hs_mono ht₁ hu_T hu.1, hs_mono hu_T ht₂ hu.2⟩
      have := (hinner_bounds (s u) hsu_mem).2
      nlinarith [hf_nn u hu_T]
    exact ⟨by linarith, by linarith⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hs0]
  have heps : ∀ ε : ℝ, 0 < ε →
      (1 - ε) * s t ≤ (∫ u in (0 : ℝ)..t, f u) ∧ (1 - ε) * (∫ u in (0 : ℝ)..t, f u) ≤ s t := by
    intro ε hε
    have hunif_e : UniformContinuousOn γ.eVec (Icc 0 γ.totalLen) :=
      isCompact_Icc.uniformContinuousOn_of_continuous γ.continuous_eVec.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif_e
    obtain ⟨η, hη_pos, hη⟩ := hunif_e ε hε
    have hunif_s : UniformContinuousOn s (Icc 0 T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hs_cont
    rw [Metric.uniformContinuousOn_iff] at hunif_s
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif_s η hη_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have hn_pos : 0 < (n : ℝ) := lt_trans (div_pos ht_pos hδ_pos) hn
    have hstep_lt : t / n < δ := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hδ_pos).mp hn
      linarith
    set pt : ℕ → ℝ := fun i => (i : ℝ) * (t / n)
    have hpt_mem : ∀ i ≤ n, pt i ∈ Icc 0 T := by
      intro i hi
      refine ⟨by positivity, ?_⟩
      have hi' : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
      have hle_t : (i : ℝ) * (t / n) ≤ t := by
        calc (i : ℝ) * (t / n) ≤ n * (t / n) := mul_le_mul_of_nonneg_right hi' (by positivity)
          _ = t := mul_div_cancel₀ t (ne_of_gt hn_pos)
      exact le_trans hle_t ht.2
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptn : pt n = t := by simp [pt, mul_div_cancel₀ t (ne_of_gt hn_pos)]
    have hsum_s : s t = ∑ i ∈ Finset.range n, (s (pt (i + 1)) - s (pt i)) := by
      rw [Finset.sum_range_sub (fun i => s (pt i)), hpt0, hptn, hs0, sub_zero]
    have hsum_f : (∫ u in (0 : ℝ)..t, f u) =
        ∑ i ∈ Finset.range n, ∫ u in pt i..pt (i + 1), f u := by
      rw [intervalIntegral.sum_integral_adjacent_intervals]
      · rw [hpt0, hptn]
      · intro i hi
        exact hf_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hT]; exact hpt_mem i (le_of_lt hi))
          (by rw [uIcc_of_le hT]; exact hpt_mem (i + 1) hi))
    have hterm : ∀ i ∈ Finset.range n,
        (1 - ε) * (s (pt (i + 1)) - s (pt i)) ≤ (∫ u in pt i..pt (i + 1), f u) ∧
        (1 - ε) * (∫ u in pt i..pt (i + 1), f u) ≤ s (pt (i + 1)) - s (pt i) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hti := hpt_mem i (le_of_lt hi_lt)
      have hti1 := hpt_mem (i + 1) hi_lt
      have hle_pt : pt i ≤ pt (i + 1) := by
        dsimp [pt]
        have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by norm_cast; omega
        exact mul_le_mul_of_nonneg_right this (by positivity)
      apply hstep_rel hti hti1 hle_pt hε
      intro x hx
      have hdist_pt : dist (pt (i + 1)) (pt i) < δ := by
        rw [Real.dist_eq, show pt (i + 1) - pt i = t / n by dsimp [pt]; push_cast; ring,
          abs_of_pos (div_pos ht_pos hn_pos)]
        exact hstep_lt
      have hs_dist : dist (s (pt (i + 1))) (s (pt i)) < η := hδ _ hti1 _ hti hdist_pt
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hs_mono hti hti1 hle_pt))] at hs_dist
      have hx_mem : x ∈ Icc 0 γ.totalLen :=
        ⟨le_trans (hs_mem _ hti).1 hx.1, le_trans hx.2 (hs_mem _ hti1).2⟩
      have hx_dist : dist x (s (pt i)) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2]
      exact le_of_lt (by simpa [dist_eq_norm] using hη x hx_mem (s (pt i)) (hs_mem _ hti) hx_dist)
    constructor
    · rw [hsum_s, hsum_f, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (hterm i hi).1
    · rw [hsum_s, hsum_f, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => (hterm i hi).2
  have hs_nn : 0 ≤ s t := (hs_mem t ht).1
  have hf_int_nn : 0 ≤ ∫ u in (0 : ℝ)..t, f u :=
    intervalIntegral.integral_nonneg (le_of_lt ht_pos) fun u hu =>
      hf_nn u ⟨hu.1, le_trans hu.2 ht.2⟩
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hs_pos : 0 < s t := by linarith
    set ε := (s t - ∫ u in (0 : ℝ)..t, f u) / (2 * s t)
    have hε_pos : 0 < ε := by positivity
    have h1 := (heps ε hε_pos).1
    have hmul : ε * s t = (s t - ∫ u in (0 : ℝ)..t, f u) / 2 := by
      dsimp [ε]; field_simp [ne_of_gt hs_pos]
    linarith
  · by_contra hgt
    push Not at hgt
    have hi_pos : 0 < ∫ u in (0 : ℝ)..t, f u := by linarith
    set ε := ((∫ u in (0 : ℝ)..t, f u) - s t) / (2 * ∫ u in (0 : ℝ)..t, f u)
    have hε_pos : 0 < ε := by positivity
    have h2 := (heps ε hε_pos).2
    have hmul : ε * (∫ u in (0 : ℝ)..t, f u) = ((∫ u in (0 : ℝ)..t, f u) - s t) / 2 := by
      dsimp [ε]; field_simp [ne_of_gt hi_pos]
    linarith

/-- Helper: pointwise velocity determination from equality in Lemma 1 and alignment with `eVec`. -/
private lemma pointwise_vel_determined
    {γ : RefPath} {p u v : Vec2} {s₀ a : ℝ}
    (hp_lt : ‖p‖ < 1) (ha_nn : 0 ≤ a)
    (h1 : @inner ℝ Vec2 _ p u + fp p v = 1)
    (h2 : jointSpeed u v = 1)
    (hv_eq : v = a • γ.eVec s₀) :
    v = fp p (γ.eVec s₀) • γ.eVec s₀ ∧
    u = (@inner ℝ Vec2 _ p (γ.nVec s₀)) • γ.nVec s₀ := by
  have hp : ‖p‖ ≤ 1 := le_of_lt hp_lt
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_nn with rfl | hpos
    · exfalso
      rw [zero_smul] at hv_eq
      rw [hv_eq] at h1 h2
      have hu0 := pointwise_support_eq_zero hp_lt (h1.trans h2.symm)
      rw [hu0] at h2
      unfold jointSpeed at h2
      simp at h2
    · exact hpos
  have hv_norm : ‖v‖ = a := by
    rw [hv_eq, norm_smul, γ.norm_eVec s₀, mul_one, Real.norm_eq_abs, abs_of_pos ha_pos]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ ne_of_gt ha_pos)
  have hv_unit : (‖v‖)⁻¹ • v = γ.eVec s₀ := by
    rw [hv_norm, hv_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt ha_pos), one_smul]
  have horth_v : @inner ℝ Vec2 _ v (γ.nVec s₀) = 0 := by
    rw [hv_eq, inner_smul_left, real_inner_comm, γ.inner_nVec_eVec s₀, mul_zero]
  have hu_eq := pointwise_support_eq_nonzero hp_lt hv_ne (γ.norm_nVec s₀) horth_v
    (h1.trans h2.symm)
  rw [hv_unit, hv_norm] at hu_eq
  set f := fp p (γ.eVec s₀)
  set b := @inner ℝ Vec2 _ p (γ.nVec s₀)
  have hf_pos : 0 < f := fp_pos_of_norm_lt_one hp_lt (by
    intro h0; have := γ.norm_eVec s₀; rw [h0, norm_zero] at this; norm_num at this)
  have hf_ne : f ≠ 0 := ne_of_gt hf_pos
  have hbf_sq : f ^ 2 + b ^ 2 = 1 := fp_eVec_sq_add_inner_sq γ hp s₀
  have horth' : @inner ℝ Vec2 _ (γ.eVec s₀) (γ.nVec s₀) = 0 := by
    rw [real_inner_comm]; exact γ.inner_nVec_eVec s₀
  have hnorm_sum_sq : ∀ (c₁ c₂ : ℝ),
      ‖c₁ • γ.nVec s₀ + c₂ • γ.eVec s₀‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    intro c₁ c₂
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, γ.norm_nVec, γ.norm_eVec, γ.inner_nVec_eVec, horth']
    ring
  have hsq_val : (a * b / f) ^ 2 + a ^ 2 = (a / f) ^ 2 := by
    have : (a * b / f) ^ 2 + a ^ 2 = (a / f) ^ 2 * (b ^ 2 + f ^ 2) := by
      field_simp [hf_ne]
    rw [this, show b ^ 2 + f ^ 2 = 1 by linarith, mul_one]
  have hplus : ‖u + v‖ = a / f := by
    have hsq : ‖u + v‖ ^ 2 = (a / f) ^ 2 := by
      rw [hu_eq, hv_eq, hnorm_sum_sq, hsq_val]
    nlinarith [norm_nonneg (u + v), div_pos ha_pos hf_pos]
  have hminus : ‖u - v‖ = a / f := by
    have hsq : ‖u - v‖ ^ 2 = (a / f) ^ 2 := by
      have hrew : u - v = (a * b / f) • γ.nVec s₀ + (-a) • γ.eVec s₀ := by
        rw [hu_eq, hv_eq, neg_smul, sub_eq_add_neg]
      rw [hrew, hnorm_sum_sq, neg_sq, hsq_val]
    nlinarith [norm_nonneg (u - v), div_pos ha_pos hf_pos]
  have ha_eq : a = f := by
    have hjs : jointSpeed u v = a / f := by unfold jointSpeed; rw [hplus, hminus, max_self]
    have : a / f = 1 := hjs.symm.trans h2
    exact (div_eq_one_iff_eq hf_ne).mp this
  rw [ha_eq] at hv_eq hu_eq
  have hcoef : f * b / f = b := mul_div_cancel_left₀ b hf_ne
  rw [hcoef] at hu_eq
  exact ⟨hv_eq, hu_eq⟩

/-- Helper: when `‖classMaximizer M γ‖ < 1`, every optimal motion in class `γ` coincides with
the canonical lifted trajectory everywhere on `[0, classOptTime M γ]`. -/
private theorem optimal_motion_eq_canonical
    {A₀ A₁ B₀ B₁ : Vec2} (γ : RefPath)
    (hr₀ : γ.r₀ = relVec A₀ B₀) (_hr₁ : γ.r₁ = relVec A₁ B₁)
    (hp_lt : ‖classMaximizer (netM A₀ A₁ B₀ B₁) γ‖ < 1)
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ (classOptTime (netM A₀ A₁ B₀ B₁) γ))
    (hcls : InWindingClass μ γ) :
    let M := netM A₀ A₁ B₀ B₁
    let p := classMaximizer M γ
    let sStar := arcOfTime γ p (classMaximizer_norm_le M γ) (classMaximizer_fp_pos M γ)
    ∀ t ∈ Set.Icc 0 (classOptTime M γ),
      μ.r t = γ.pos (sStar t) ∧
      μ.m t = midpoint A₀ B₀ +
        ∫ u in (0 : ℝ)..t, (@inner ℝ Vec2 _ p (γ.nVec (sStar u))) • γ.nVec (sStar u) := by
  intro M p sStar
  have hp : ‖p‖ ≤ 1 := le_of_lt hp_lt
  have hf := classMaximizer_fp_pos M γ
  -- Both lower bounds are equalities
  have hmob := motion_lower_bound μ hp
  have hcal := calibration_lower_bound μ γ hcls hp
  have hT_def : classOptTime M γ =
      @inner ℝ Vec2 _ p M + ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s) := rfl
  have heq_mot : @inner ℝ Vec2 _ p M + ∫ t in (0 : ℝ)..(classOptTime M γ), fp p (μ.vr t) =
      classOptTime M γ := by linarith
  have heq_cal : (∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) =
      ∫ t in (0 : ℝ)..(classOptTime M γ), fp p (μ.vr t) := by linarith
  have hae_mot := motion_lower_bound_eq_ae μ hp heq_mot
  rcases calibration_eq_rigidity μ γ hcls hp_lt heq_cal with
    ⟨s, hs_mono, hs_cont, hs0, hsT, hr_eq, hae_vr⟩
  -- Pointwise velocity determination a.e. on [0, classOptTime M γ]
  have hae_vel : ∀ᵐ t ∂(volume.restrict (Icc 0 (classOptTime M γ))),
      μ.vr t = fp p (γ.eVec (s t)) • γ.eVec (s t) ∧
      μ.vm t = (@inner ℝ Vec2 _ p (γ.nVec (s t))) • γ.nVec (s t) := by
    filter_upwards [hae_mot, hae_vr] with t ⟨h1, h2⟩ ⟨a, ha_nn, hvr_eq⟩
    exact pointwise_vel_determined hp_lt ha_nn h1 h2 hvr_eq
  -- Deduce s t = ∫ u in 0..t, fp p (γ.eVec (s u))
  have hf_cont : ContinuousOn (fun u => fp p (γ.eVec (s u))) (Icc 0 (classOptTime M γ)) :=
    ((continuous_fp_right p).comp γ.continuous_eVec).comp_continuousOn hs_cont
  have hpos_int : ∀ t ∈ Icc 0 (classOptTime M γ),
      γ.pos (s t) = γ.r₀ + ∫ u in (0 : ℝ)..t, fp p (γ.eVec (s u)) • γ.eVec (s u) := by
    intro t ht
    rw [← hr_eq t ht, μ.r_eq ht, ← hr₀]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hae_vel
    filter_upwards [h'] with u hu hmem
    rw [uIoc_of_le ht.1] at hmem
    exact (hu ⟨le_of_lt hmem.1, le_trans hmem.2 ht.2⟩).1
  have hs_int : ∀ t ∈ Icc 0 (classOptTime M γ), s t = ∫ u in (0 : ℝ)..t, fp p (γ.eVec (s u)) :=
    arc_eq_integral_of_pos_eq_integral γ μ.hT hs_mono hs_cont hs0 hsT hf_cont
      (fun u _ => fp_nonneg _ _) hpos_int
  -- Strict monotonicity of s and ODE timeOfArc γ p (s t) = t
  have hs_mem : ∀ t ∈ Icc 0 (classOptTime M γ), s t ∈ Icc 0 γ.totalLen := fun t ht =>
    ⟨hs0 ▸ hs_mono ⟨le_refl 0, μ.hT⟩ ht ht.1, hsT ▸ hs_mono ht ⟨μ.hT, le_refl _⟩ ht.2⟩
  have hs_strictMono : StrictMonoOn s (Icc 0 (classOptTime M γ)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have h1 : IntervalIntegrable (fun u => fp p (γ.eVec (s u))) volume 0 (classOptTime M γ) :=
      hf_cont.intervalIntegrable_of_Icc μ.hT
    have hdiff : s t₂ - s t₁ = ∫ u in t₁..t₂, fp p (γ.eVec (s u)) := by
      rw [hs_int t₂ ht₂, hs_int t₁ ht₁]
      have ha := h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁))
      have hb := h1.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁)
        (by rw [uIcc_of_le μ.hT]; exact ht₂))
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals ha hb)).symm
    obtain ⟨c, hc_pos, hc_le⟩ := maximizer_fp_pos_uniform (classMaximizer_mem M γ)
      (fun _ hq => classMaximizer_isMax M γ hq)
    have hb := h1.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le μ.hT]; exact ht₁)
      (by rw [uIcc_of_le μ.hT]; exact ht₂))
    have hmono := intervalIntegral.integral_mono_on (le_of_lt hlt) intervalIntegrable_const hb
      (fun u hu => hc_le (s u) (hs_mem u ⟨le_trans ht₁.1 hu.1, le_trans hu.2 ht₂.2⟩))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith
  have hs_deriv : ∀ t ∈ Ioo 0 (classOptTime M γ), HasDerivAt s (fp p (γ.eVec (s t))) t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 (classOptTime M γ) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have h1 : IntervalIntegrable (fun u => fp p (γ.eVec (s u))) volume 0 (classOptTime M γ) :=
      hf_cont.intervalIntegrable_of_Icc μ.hT
    have hint_t := h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht_icc))
    have hmem : Icc 0 (classOptTime M γ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hmeas : StronglyMeasurableAtFilter (fun u => fp p (γ.eVec (s u))) (𝓝 t) volume := by
      rw [← nhdsWithin_eq_nhds.mpr hmem]
      exact hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hcont_at : ContinuousAt (fun u => fp p (γ.eVec (s u))) t := hf_cont.continuousAt hmem
    have hd := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with u hu
    exact hs_int u hu
  have hcomp_deriv : ∀ t ∈ Ioo 0 (classOptTime M γ), HasDerivAt (fun u => timeOfArc γ p (s u) - u) 0 t := by
    intro t ht
    have hs_ioo : s t ∈ Ioo 0 γ.totalLen := by
      constructor
      · rw [← hs0]; exact hs_strictMono ⟨le_refl 0, μ.hT⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
      · rw [← hsT]; exact hs_strictMono ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨μ.hT, le_refl _⟩ ht.2
    have hd1 := hasDerivAt_timeOfArc γ hf hs_ioo
    have hd2 := hs_deriv t ht
    have hcomp := (hd1.comp t hd2).sub (hasDerivAt_id t)
    have hne : fp p (γ.eVec (s t)) ≠ 0 := ne_of_gt (hf (s t) ⟨le_of_lt hs_ioo.1, le_of_lt hs_ioo.2⟩)
    have hval : (fp p (γ.eVec (s t)))⁻¹ * fp p (γ.eVec (s t)) - 1 = 0 := by
      rw [inv_mul_cancel₀ hne, sub_self]
    rwa [hval] at hcomp
  have hcomp_cont : ContinuousOn (fun u => timeOfArc γ p (s u) - u) (Icc 0 (classOptTime M γ)) :=
    ((continuousOn_timeOfArc γ hf).comp hs_cont hs_mem).sub continuousOn_id
  have htime_eq : ∀ t ∈ Icc 0 (classOptTime M γ), timeOfArc γ p (s t) = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hs0, timeOfArc_zero]
    · have hmvt := exists_hasDerivAt_eq_slope (fun u => timeOfArc γ p (s u) - u)
        (fun _ => (0 : ℝ)) ht_pos
        (hcomp_cont.mono (Icc_subset_Icc_right ht.2))
        (fun u hu => hcomp_deriv u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩)
      rcases hmvt with ⟨c, _, hc⟩
      rw [hs0, timeOfArc_zero, sub_zero, sub_zero, sub_zero] at hc
      have hnum0 : timeOfArc γ p (s t) - t = 0 := by
        have := (div_eq_iff (ne_of_gt ht_pos)).mp hc.symm
        linarith
      linarith
  have hs_eq : ∀ t ∈ Icc 0 (classOptTime M γ), s t = sStar t := by
    intro t ht
    have h1 := arcOfTime_timeOfArc γ p hp hf (hs_mem t ht)
    rw [htime_eq t ht] at h1
    exact h1.symm
  intro t ht
  constructor
  · rw [hr_eq t ht, hs_eq t ht]
  · rw [μ.m_eq ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hae_vel
    filter_upwards [h'] with u hu hmem
    rw [uIoc_of_le ht.1] at hmem
    have hu_icc : u ∈ Icc 0 (classOptTime M γ) := ⟨le_of_lt hmem.1, le_trans hmem.2 ht.2⟩
    rw [(hu hu_icc).2, hs_eq u hu_icc]

/-- **Uniqueness within each minimizing class when `T_γ > d`**:
any two optimal motions in class `γ` coincide at every instant `t ∈ [0, T_γ]`. -/
theorem class_uniqueness_of_gt_endpointDist
    {A₀ A₁ B₀ B₁ : Vec2} (γ : RefPath)
    (hr₀ : γ.r₀ = relVec A₀ B₀) (hr₁ : γ.r₁ = relVec A₁ B₁)
    (hgt : endpointDist A₀ A₁ B₀ B₁ < classOptTime (netM A₀ A₁ B₀ B₁) γ)
    (μ₁ μ₂ : AdmissibleMotion A₀ A₁ B₀ B₁ (classOptTime (netM A₀ A₁ B₀ B₁) γ))
    (h1 : InWindingClass μ₁ γ) (h2 : InWindingClass μ₂ γ) :
    ∀ t ∈ Set.Icc 0 (classOptTime (netM A₀ A₁ B₀ B₁) γ),
      μ₁.A t = μ₂.A t ∧ μ₁.B t = μ₂.B t := by
  have hp_lt : ‖classMaximizer (netM A₀ A₁ B₀ B₁) γ‖ < 1 := by
    rcases lt_or_eq_of_le (classMaximizer_norm_le (netM A₀ A₁ B₀ B₁) γ) with hlt | heq
    · exact hlt
    · exfalso
      have := boundary_maximizer_eq_endpointDist γ hr₀ hr₁ heq
      linarith
  have hc1 := optimal_motion_eq_canonical γ hr₀ hr₁ hp_lt μ₁ h1
  have hc2 := optimal_motion_eq_canonical γ hr₀ hr₁ hp_lt μ₂ h2
  intro t ht
  have hr : μ₁.r t = μ₂.r t := (hc1 t ht).1.trans (hc2 t ht).1.symm
  have hm : μ₁.m t = μ₂.m t := (hc1 t ht).2.trans (hc2 t ht).2.symm
  constructor
  · calc μ₁.A t = μ₁.m t + μ₁.r t := (midpoint_add_relVec (μ₁.A t) (μ₁.B t)).symm
      _ = μ₂.m t + μ₂.r t := by rw [hm, hr]
      _ = μ₂.A t := midpoint_add_relVec (μ₂.A t) (μ₂.B t)
  · calc μ₁.B t = μ₁.m t - μ₁.r t := (midpoint_sub_relVec (μ₁.A t) (μ₁.B t)).symm
      _ = μ₂.m t - μ₂.r t := by rw [hm, hr]
      _ = μ₂.B t := midpoint_sub_relVec (μ₂.A t) (μ₂.B t)

/-! ## 5. End-to-End Main Theorems -/

/-- Helper: two `RefPath`s with identical `(r₀, r₁, η, D)` are equal. -/
private lemma refPath_ext {γ₁ γ₂ : RefPath}
    (hr₀ : γ₁.r₀ = γ₂.r₀) (hr₁ : γ₁.r₁ = γ₂.r₁) (hη : γ₁.η = γ₂.η) (hD : γ₁.D = γ₂.D) :
    γ₁ = γ₂ := by
  cases γ₁; cases γ₂
  simp only at hr₀ hr₁ hη hD
  subst hr₀; subst hr₁; subst hη; subst hD
  rfl

/-- Helper: if `Real.cos x = 1`, then `x = m * (2 * Real.pi)` for some `m : ℤ`. -/
private lemma cos_eq_one_int_mul {x : ℝ} (h : Real.cos x = 1) :
    ∃ m : ℤ, x = (m : ℝ) * (2 * Real.pi) := by
  set m : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hy_nn : 0 ≤ y := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
    linarith
  have hy_lt : y < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
    linarith
  have hcos_y : Real.cos y = 1 := by
    have hrew : x = y + (m : ℝ) * (2 * Real.pi) := by ring
    rw [hrew, Real.cos_add_int_mul_two_pi] at h
    exact h
  have hy0 : y = 0 := by
    by_contra hne
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nn (Ne.symm hne)
    rcases le_or_gt y Real.pi with hle | hgt
    · have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨hy_nn, hle⟩ hy_pos
      rw [Real.cos_zero, hcos_y] at hlt
      exact lt_irrefl 1 hlt
    · have hy'_pos : 0 < 2 * Real.pi - y := by linarith
      have hy'_le : 2 * Real.pi - y ≤ Real.pi := by linarith
      have hlt := Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨le_of_lt hy'_pos, hy'_le⟩ hy'_pos
      rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_y] at hlt
      exact lt_irrefl 1 hlt
  exact ⟨m, by linarith⟩

/-- Helper: any `RefPath` `γ` with the same `(r₀, r₁, η)` as a zero-winding path `γ₀`
(`γ₀.D ∈ (0, 2π)`) has `γ.D = γ₀.D + 2πk` for some `k : ℕ`. -/
private lemma refPath_D_eq_add_nat_two_pi {γ₀ γ : RefPath}
    (hr₀ : γ.r₀ = γ₀.r₀) (hr₁ : γ.r₁ = γ₀.r₁) (hη : γ.η = γ₀.η)
    (hD₀ : γ₀.D ∈ Set.Ioo 0 (2 * Real.pi)) :
    ∃ k : ℕ, γ.D = γ₀.D + 2 * Real.pi * (k : ℝ) := by
  have hcos : Real.cos (γ.D - γ₀.D) = 1 := by
    rw [← inner_frameN_frameN γ₀.r0_ne_zero γ₀.hη γ.D γ₀.D]
    have h1 : frameN γ₀.r₀ γ₀.η γ.D = (‖γ₀.r₁‖)⁻¹ • γ₀.r₁ := by
      rw [← hr₀, ← hr₁, ← hη]; exact γ.hD
    rw [h1, γ₀.hD, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr γ₀.r1_ne_zero), one_pow]
  rcases cos_eq_one_int_mul hcos with ⟨m, hm⟩
  have hγD_pos : 0 < γ.D := by
    have := γ.harc
    linarith [alpha_nonneg γ.r₀, alpha_nonneg γ.r₁]
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    nlinarith [hD₀.2]
  lift m to ℕ using hm_nonneg
  push_cast at hm
  exact ⟨m, by linarith⟩

/-- Helper: construct the zero-winding reference path for a given orientation `η ∈ {1, -1}`
when `(r₀, r₁)` is obstructed. -/
private lemma exists_zero_winding_refPath {A₀ A₁ B₀ B₁ : Vec2}
    (h0 : 2 ≤ ‖A₀ - B₀‖) (h1 : 2 ≤ ‖A₁ - B₁‖)
    (hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁))
    {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ γ : RefPath,
      γ.r₀ = relVec A₀ B₀ ∧ γ.r₁ = relVec A₁ B₁ ∧ γ.η = η ∧
      γ.D ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hr0 : 1 ≤ ‖relVec A₀ B₀‖ := (sep_iff_relVec_ge_one A₀ B₀).mp h0
  have hr1 : 1 ≤ ‖relVec A₁ B₁‖ := (sep_iff_relVec_ge_one A₁ B₁).mp h1
  rcases exists_orientedTurn_obstructed hr0 hr1 hobs hη with ⟨Δ, hΔ_mem, hΔ_eq, harc⟩
  exact ⟨{
    r₀ := relVec A₀ B₀
    r₁ := relVec A₁ B₁
    η := η
    D := Δ
    hη := hη
    h0 := hr0
    h1 := hr1
    hD := hΔ_eq
    harc := by linarith
  }, rfl, rfl, rfl, hΔ_mem⟩

/-- **End-to-End Obstructed Main Theorem**:
For any valid obstructed configuration with its two zero-winding reference paths `γ_pos, γ_neg`
(`η = 1, -1`, `D ∈ (0, 2π)`), `T_opt = min (classOptTime M γ_pos) (classOptTime M γ_neg)` is the
exact global minimum makespan (lower bound over all relaxed motions, attained at unit speed),
every extra-winding class is strictly worse, and whenever `d < T_opt` every optimal motion lies
in `{γ_pos, γ_neg}` and is unique within each minimizing class. -/
theorem theorem_main_makespan_obstructed
    {A₀ A₁ B₀ B₁ : Vec2}
    (_h0 : 2 ≤ ‖A₀ - B₀‖) (_h1 : 2 ≤ ‖A₁ - B₁‖)
    (hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁))
    (γ_pos γ_neg : RefPath)
    (hr₀_pos : γ_pos.r₀ = relVec A₀ B₀) (hr₁_pos : γ_pos.r₁ = relVec A₁ B₁)
    (hη_pos : γ_pos.η = 1) (hD_pos : γ_pos.D ∈ Set.Ioo 0 (2 * Real.pi))
    (hr₀_neg : γ_neg.r₀ = relVec A₀ B₀) (hr₁_neg : γ_neg.r₁ = relVec A₁ B₁)
    (hη_neg : γ_neg.η = -1) (hD_neg : γ_neg.D ∈ Set.Ioo 0 (2 * Real.pi)) :
    let M := netM A₀ A₁ B₀ B₁
    let T_opt := min (classOptTime M γ_pos) (classOptTime M γ_neg)
    (∀ (T : ℝ), AdmissibleMotion A₀ A₁ B₀ B₁ T → T_opt ≤ T) ∧
    (∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt,
      μ.IsUnitSpeed ∧ (InWindingClass μ γ_pos ∨ InWindingClass μ γ_neg)) ∧
    (∀ γ : RefPath, γ.r₀ = relVec A₀ B₀ → γ.r₁ = relVec A₁ B₁ → 2 * Real.pi ≤ γ.D →
      T_opt < classOptTime M γ) ∧
    (endpointDist A₀ A₁ B₀ B₁ < T_opt →
      (∀ μ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt,
        InWindingClass μ γ_pos ∨ InWindingClass μ γ_neg) ∧
      (∀ γ : RefPath, (γ = γ_pos ∨ γ = γ_neg) → classOptTime M γ = T_opt →
        ∀ (μ₁ μ₂ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt),
          InWindingClass μ₁ γ → InWindingClass μ₂ γ →
          ∀ t ∈ Set.Icc 0 T_opt, μ₁.A t = μ₂.A t ∧ μ₁.B t = μ₂.B t)) := by
  intro M T_opt
  -- Auxiliary: no extra winding is optimal
  have hextra : ∀ γ : RefPath, γ.r₀ = relVec A₀ B₀ → γ.r₁ = relVec A₁ B₁ →
      2 * Real.pi ≤ γ.D → T_opt < classOptTime M γ := by
    intro γ hr₀ hr₁ hD_ge
    rcases γ.hη with hη1 | hηm1
    · rcases refPath_D_eq_add_nat_two_pi (hr₀.trans hr₀_pos.symm) (hr₁.trans hr₁_pos.symm)
        (hη1.trans hη_pos.symm) hD_pos with ⟨k, hk_eq⟩
      have hk1 : 1 ≤ k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        subst hk0; simp at hk_eq; linarith [hD_pos.2]
      have hw := extra_winding_strictly_worse M γ_pos γ k hk1
        (hr₀.trans hr₀_pos.symm) (hr₁.trans hr₁_pos.symm) (hη1.trans hη_pos.symm) hk_eq
      have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rcases refPath_D_eq_add_nat_two_pi (hr₀.trans hr₀_neg.symm) (hr₁.trans hr₁_neg.symm)
        (hηm1.trans hη_neg.symm) hD_neg with ⟨k, hk_eq⟩
      have hk1 : 1 ≤ k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        subst hk0; simp at hk_eq; linarith [hD_neg.2]
      have hw := extra_winding_strictly_worse M γ_neg γ k hk1
        (hr₀.trans hr₀_neg.symm) (hr₁.trans hr₁_neg.symm) (hηm1.trans hη_neg.symm) hk_eq
      have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Auxiliary: any RefPath with endpoints (r₀, r₁) satisfies T_opt ≤ classOptTime M γ
  have hclass_ge : ∀ γ : RefPath, γ.r₀ = relVec A₀ B₀ → γ.r₁ = relVec A₁ B₁ →
      T_opt ≤ classOptTime M γ := by
    intro γ hr₀ hr₁
    by_cases hD : 2 * Real.pi ≤ γ.D
    · exact le_of_lt (hextra γ hr₀ hr₁ hD)
    · push Not at hD
      rcases γ.hη with hη1 | hηm1
      · rcases refPath_D_eq_add_nat_two_pi (hr₀.trans hr₀_pos.symm) (hr₁.trans hr₁_pos.symm)
          (hη1.trans hη_pos.symm) hD_pos with ⟨k, hk_eq⟩
        have hk0 : k = 0 := by
          by_contra hne
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith [hD_pos.1, Real.pi_pos]
        subst hk0; simp at hk_eq
        have hγ_eq : γ = γ_pos := refPath_ext (hr₀.trans hr₀_pos.symm) (hr₁.trans hr₁_pos.symm)
          (hη1.trans hη_pos.symm) hk_eq
        rw [hγ_eq]
        exact min_le_left _ _
      · rcases refPath_D_eq_add_nat_two_pi (hr₀.trans hr₀_neg.symm) (hr₁.trans hr₁_neg.symm)
          (hηm1.trans hη_neg.symm) hD_neg with ⟨k, hk_eq⟩
        have hk0 : k = 0 := by
          by_contra hne
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith [hD_neg.1, Real.pi_pos]
        subst hk0; simp at hk_eq
        have hγ_eq : γ = γ_neg := refPath_ext (hr₀.trans hr₀_neg.symm) (hr₁.trans hr₁_neg.symm)
          (hηm1.trans hη_neg.symm) hk_eq
        rw [hγ_eq]
        exact min_le_right _ _
  refine ⟨?_, ?_, hextra, ?_⟩
  · -- 1. Global lower bound
    intro T μ
    rcases exists_refPath_of_motion μ hobs with ⟨γ, _, _, _, _, hcls⟩
    have h1 := (class_optimal_makespan γ hcls.1 hcls.2.1).1 T μ hcls
    exact le_trans (hclass_ge γ hcls.1 hcls.2.1) h1
  · -- 2. Global attainment at unit speed
    rcases le_total (classOptTime M γ_pos) (classOptTime M γ_neg) with hle | hle
    · have hmin : T_opt = classOptTime M γ_pos := min_eq_left hle
      rcases (class_optimal_makespan γ_pos hr₀_pos hr₁_pos).2 with ⟨μ, hunit, hcls⟩
      rw [hmin]
      exact ⟨μ, hunit, Or.inl hcls⟩
    · have hmin : T_opt = classOptTime M γ_neg := min_eq_right hle
      rcases (class_optimal_makespan γ_neg hr₀_neg hr₁_neg).2 with ⟨μ, hunit, hcls⟩
      rw [hmin]
      exact ⟨μ, hunit, Or.inr hcls⟩
  · -- 4. Uniqueness when d < T_opt
    intro hgt
    constructor
    · intro μ
      rcases exists_refPath_of_motion μ hobs with ⟨γ, k, Δ, hΔ_mem, hD_eq, hcls⟩
      have hT_ge : classOptTime M γ ≤ T_opt :=
        (class_optimal_makespan γ hcls.1 hcls.2.1).1 T_opt μ hcls
      have hD_lt : γ.D < 2 * Real.pi := by
        by_contra hge
        push Not at hge
        exact not_lt.mpr hT_ge (hextra γ hcls.1 hcls.2.1 hge)
      rcases γ.hη with hη1 | hηm1
      · rcases refPath_D_eq_add_nat_two_pi (hcls.1.trans hr₀_pos.symm) (hcls.2.1.trans hr₁_pos.symm)
          (hη1.trans hη_pos.symm) hD_pos with ⟨k', hk'_eq⟩
        have hk'0 : k' = 0 := by
          by_contra hne
          have hk1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith [hD_pos.1, Real.pi_pos]
        subst hk'0; simp at hk'_eq
        have hγ_eq : γ = γ_pos := refPath_ext (hcls.1.trans hr₀_pos.symm) (hcls.2.1.trans hr₁_pos.symm)
          (hη1.trans hη_pos.symm) hk'_eq
        exact Or.inl (hγ_eq ▸ hcls)
      · rcases refPath_D_eq_add_nat_two_pi (hcls.1.trans hr₀_neg.symm) (hcls.2.1.trans hr₁_neg.symm)
          (hηm1.trans hη_neg.symm) hD_neg with ⟨k', hk'_eq⟩
        have hk'0 : k' = 0 := by
          by_contra hne
          have hk1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith [hD_neg.1, Real.pi_pos]
        subst hk'0; simp at hk'_eq
        have hγ_eq : γ = γ_neg := refPath_ext (hcls.1.trans hr₀_neg.symm) (hcls.2.1.trans hr₁_neg.symm)
          (hηm1.trans hη_neg.symm) hk'_eq
        exact Or.inr (hγ_eq ▸ hcls)
    · intro γ hγ hTγ μ₁ μ₂ h1 h2 t ht
      have hr₀γ : γ.r₀ = relVec A₀ B₀ := by rcases hγ with rfl | rfl <;> assumption
      have hr₁γ : γ.r₁ = relVec A₁ B₁ := by rcases hγ with rfl | rfl <;> assumption
      have hgtγ : endpointDist A₀ A₁ B₀ B₁ < classOptTime M γ := hTγ.symm ▸ hgt
      revert μ₁ μ₂ h1 h2 ht
      rw [← hTγ]
      intro μ₁ μ₂ h1 h2 ht
      exact class_uniqueness_of_gt_endpointDist γ hr₀γ hr₁γ hgtγ μ₁ μ₂ h1 h2 t ht

/-- **Unified End-to-End Main Theorem**:
For ALL valid start/target configurations (`‖A₀ - B₀‖ ≥ 2`, `‖A₁ - B₁‖ ≥ 2`), either:
- the relative segment `[r₀, r₁]` is visible and the exact minimum makespan is `d = endpointDist`,
  attained at unit speed; or
- the relative segment is obstructed, the two zero-winding reference paths `γ_pos, γ_neg` exist,
  the exact minimum makespan is `T_opt = min (classOptTime M γ_pos) (classOptTime M γ_neg)`
  (attained at unit speed), every extra-winding class is strictly worse, and when `d < T_opt`
  every optimal motion lies in `{γ_pos, γ_neg}` and is unique within each minimizing class. -/
theorem theorem_main_makespan
    {A₀ A₁ B₀ B₁ : Vec2}
    (h0 : 2 ≤ ‖A₀ - B₀‖) (h1 : 2 ≤ ‖A₁ - B₁‖) :
    (IsVisibleSegment (relVec A₀ B₀) (relVec A₁ B₁) ∧
      (∀ (T : ℝ), AdmissibleMotion A₀ A₁ B₀ B₁ T → endpointDist A₀ A₁ B₀ B₁ ≤ T) ∧
      (∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ (endpointDist A₀ A₁ B₀ B₁), μ.IsUnitSpeed)) ∨
    (IsObstructed (relVec A₀ B₀) (relVec A₁ B₁) ∧
      ∃ γ_pos γ_neg : RefPath,
        γ_pos.r₀ = relVec A₀ B₀ ∧ γ_pos.r₁ = relVec A₁ B₁ ∧ γ_pos.η = 1 ∧
        γ_pos.D ∈ Set.Ioo 0 (2 * Real.pi) ∧
        γ_neg.r₀ = relVec A₀ B₀ ∧ γ_neg.r₁ = relVec A₁ B₁ ∧ γ_neg.η = -1 ∧
        γ_neg.D ∈ Set.Ioo 0 (2 * Real.pi) ∧
        let M := netM A₀ A₁ B₀ B₁
        let T_opt := min (classOptTime M γ_pos) (classOptTime M γ_neg)
        (∀ (T : ℝ), AdmissibleMotion A₀ A₁ B₀ B₁ T → T_opt ≤ T) ∧
        (∃ μ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt,
          μ.IsUnitSpeed ∧ (InWindingClass μ γ_pos ∨ InWindingClass μ γ_neg)) ∧
        (∀ γ : RefPath, γ.r₀ = relVec A₀ B₀ → γ.r₁ = relVec A₁ B₁ → 2 * Real.pi ≤ γ.D →
          T_opt < classOptTime M γ) ∧
        (endpointDist A₀ A₁ B₀ B₁ < T_opt →
          (∀ μ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt,
            InWindingClass μ γ_pos ∨ InWindingClass μ γ_neg) ∧
          (∀ γ : RefPath, (γ = γ_pos ∨ γ = γ_neg) → classOptTime M γ = T_opt →
            ∀ (μ₁ μ₂ : AdmissibleMotion A₀ A₁ B₀ B₁ T_opt),
              InWindingClass μ₁ γ → InWindingClass μ₂ γ →
              ∀ t ∈ Set.Icc 0 T_opt, μ₁.A t = μ₂.A t ∧ μ₁.B t = μ₂.B t))) := by
  by_cases hvis : IsVisibleSegment (relVec A₀ B₀) (relVec A₁ B₁)
  · left
    exact ⟨hvis, fun _ μ => μ.endpointDist_le_T, visible_optimal_motion h0 h1 hvis⟩
  · right
    have hobs : IsObstructed (relVec A₀ B₀) (relVec A₁ B₁) := by
      unfold IsVisibleSegment at hvis
      push Not at hvis
      exact hvis
    rcases exists_zero_winding_refPath h0 h1 hobs (Or.inl rfl) with
      ⟨γ_pos, hr₀_pos, hr₁_pos, hη_pos, hD_pos⟩
    rcases exists_zero_winding_refPath h0 h1 hobs (Or.inr rfl) with
      ⟨γ_neg, hr₀_neg, hr₁_neg, hη_neg, hD_neg⟩
    have hmain := theorem_main_makespan_obstructed h0 h1 hobs γ_pos γ_neg
      hr₀_pos hr₁_pos hη_pos hD_pos hr₀_neg hr₁_neg hη_neg hD_neg
    exact ⟨hobs, γ_pos, γ_neg, hr₀_pos, hr₁_pos, hη_pos, hD_pos, hr₀_neg, hr₁_neg, hη_neg, hD_neg, hmain⟩

end F7A
