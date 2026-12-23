import F7A.MotionModel

/-!
# Elliptic Norm `fp`, Pointwise Support Inequality (Lemma 1), and Integrated Lower Bound

Formalizes the elliptic norm `fp p v = √((1 - ‖p‖²) ‖v‖² + ⟪p, v⟫²)`, its basic analytic
properties, Lemma 1 (`lem:support`: `⟪p, u⟫ + fp p v ≤ F(u, v)` with exact equality
characterization for `‖p‖ < 1`), and the integrated lower bound for any `AdmissibleMotion`.
-/

open MeasureTheory Set

namespace F7A

/-- Elliptic norm `f_p(v) = √((1 - ‖p‖²) ‖v‖² + ⟪p, v⟫²)`. -/
noncomputable def fp (p v : Vec2) : ℝ :=
  Real.sqrt ((1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2)

/-! ### Basic properties of `fp` -/

lemma fp_sq_arg_nonneg {p : Vec2} (hp : ‖p‖ ≤ 1) (v : Vec2) :
    0 ≤ (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2 := by
  have hp2 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  positivity

lemma fp_nonneg (p v : Vec2) : 0 ≤ fp p v :=
  Real.sqrt_nonneg _

lemma fp_sq {p : Vec2} (hp : ‖p‖ ≤ 1) (v : Vec2) :
    fp p v ^ 2 = (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2 :=
  Real.sq_sqrt (fp_sq_arg_nonneg hp v)

@[simp] lemma fp_zero_right (p : Vec2) : fp p 0 = 0 := by
  simp [fp]

lemma fp_smul {p : Vec2} (c : ℝ) (hc : 0 ≤ c) (v : Vec2) :
    fp p (c • v) = c * fp p v := by
  unfold fp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, inner_smul_right]
  have h : (1 - ‖p‖ ^ 2) * (c * ‖v‖) ^ 2 + (c * @inner ℝ Vec2 _ p v) ^ 2 =
      c ^ 2 * ((1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma fp_le_norm {p : Vec2} (hp : ‖p‖ ≤ 1) (v : Vec2) : fp p v ≤ ‖v‖ := by
  have _ := hp
  unfold fp
  have hcs : (@inner ℝ Vec2 _ p v) ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm p v
    have hsq : |@inner ℝ Vec2 _ p v| ^ 2 ≤ (‖p‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hle : (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  calc Real.sqrt ((1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 + (@inner ℝ Vec2 _ p v) ^ 2)
      ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

lemma fp_pos_of_norm_lt_one {p : Vec2} (hp : ‖p‖ < 1) {v : Vec2} (hv : v ≠ 0) :
    0 < fp p v := by
  unfold fp
  apply Real.sqrt_pos.mpr
  have hp2 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [sq_nonneg (@inner ℝ Vec2 _ p v)]

lemma fp_unit_eq_sqrt_one_sub_sq {p e n : Vec2} (hp : ‖p‖ ≤ 1) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (horth : @inner ℝ Vec2 _ e n = 0) :
    fp p e = Real.sqrt (1 - (@inner ℝ Vec2 _ p n) ^ 2) := by
  have _ := hp
  unfold fp
  have hp_sq := norm_sq_orthonormal_decomp he hn horth p
  congr 1
  rw [he]
  linarith

lemma abs_inner_le_fp_unit {p e : Vec2} (hp : ‖p‖ ≤ 1) (he : ‖e‖ = 1) :
    |@inner ℝ Vec2 _ p e| ≤ fp p e := by
  unfold fp
  have hp2 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  rw [he, one_pow, mul_one, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

lemma abs_inner_lt_fp_unit {p e : Vec2} (hp : ‖p‖ < 1) (he : ‖e‖ = 1) :
    |@inner ℝ Vec2 _ p e| < fp p e := by
  unfold fp
  have hp2 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  rw [he, one_pow, mul_one, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

lemma continuous_fp : Continuous (fun pv : Vec2 × Vec2 => fp pv.1 pv.2) := by
  unfold fp
  apply Continuous.sqrt
  apply Continuous.add
  · apply Continuous.mul
    · exact continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)
    · exact (continuous_norm.comp continuous_snd).pow 2
  · exact (continuous_fst.inner continuous_snd).pow 2

lemma continuous_fp_left (v : Vec2) : Continuous (fun p : Vec2 => fp p v) := by
  unfold fp
  apply Continuous.sqrt
  apply Continuous.add
  · exact (continuous_const.sub (continuous_norm.pow 2)).mul continuous_const
  · exact (continuous_id.inner continuous_const).pow 2

lemma continuous_fp_right (p : Vec2) : Continuous (fun v : Vec2 => fp p v) := by
  unfold fp
  apply Continuous.sqrt
  apply Continuous.add
  · exact continuous_const.mul (continuous_norm.pow 2)
  · exact (continuous_const.inner continuous_id).pow 2

/-! ### Lemma 1: Pointwise support inequality and equality cases -/

/-- Helper: inner product expansion in an orthonormal basis `(e, n)`. -/
private lemma inner_orthonormal_decomp {e n : Vec2} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (horth : @inner ℝ Vec2 _ e n = 0) (p u : Vec2) :
    @inner ℝ Vec2 _ p u =
      @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e + @inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n := by
  conv_lhs => rw [orthonormal_decomp he hn horth u]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- Helper: in an orthonormal basis `(e, n)` with `v = r • e` (`r ≥ 0`),
`jointSpeed u v = √((|⟪u, e⟫| + r)² + ⟪u, n⟫²)`. -/
private lemma jointSpeed_orthonormal {e n u : Vec2} {r : ℝ} (hr : 0 ≤ r)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (horth : @inner ℝ Vec2 _ e n = 0) :
    jointSpeed u (r • e) = Real.sqrt ((|@inner ℝ Vec2 _ u e| + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := by
  have he_self : @inner ℝ Vec2 _ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hplus : ‖u + r • e‖ ^ 2 = (@inner ℝ Vec2 _ u e + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2 := by
    rw [norm_sq_orthonormal_decomp he hn horth (u + r • e)]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, he_self, horth, mul_one, mul_zero, add_zero]
  have hminus : ‖u - r • e‖ ^ 2 = (@inner ℝ Vec2 _ u e - r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2 := by
    rw [norm_sq_orthonormal_decomp he hn horth (u - r • e)]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, he_self, horth, mul_one, mul_zero, sub_zero]
  have hnorm_plus : ‖u + r • e‖ = Real.sqrt ((@inner ℝ Vec2 _ u e + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := by
    rw [← hplus, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_minus : ‖u - r • e‖ = Real.sqrt ((@inner ℝ Vec2 _ u e - r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := by
    rw [← hminus, Real.sqrt_sq (norm_nonneg _)]
  unfold jointSpeed
  rw [hnorm_plus, hnorm_minus]
  rcases le_total 0 (@inner ℝ Vec2 _ u e) with ha | ha
  · rw [abs_of_nonneg ha, max_eq_left]
    apply Real.sqrt_le_sqrt
    nlinarith
  · rw [abs_of_nonpos ha, max_eq_right]
    · congr 1; ring
    · apply Real.sqrt_le_sqrt
      nlinarith

/-- Helper: 2D Cauchy-Schwarz for unit vector `(q, pn)` with `q² + pn² = 1`. -/
private lemma cs_2d_unit {q pn x y : ℝ} (hunit : q ^ 2 + pn ^ 2 = 1) :
    q * x + pn * y ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  rcases le_or_gt (q * x + pn * y) 0 with hneg | hpos
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · have hsq : (q * x + pn * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      have hid : (q ^ 2 + pn ^ 2) * (x ^ 2 + y ^ 2) - (q * x + pn * y) ^ 2 =
          (q * y - pn * x) ^ 2 := by ring
      rw [hunit, one_mul] at hid
      nlinarith [sq_nonneg (q * y - pn * x)]
    calc q * x + pn * y = Real.sqrt ((q * x + pn * y) ^ 2) := (Real.sqrt_sq (le_of_lt hpos)).symm
      _ ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq

/-- **Lemma 1 (Pointwise support, `lem:support`)**:
For any `‖p‖ ≤ 1` and `u, v ∈ ℝ²`, `⟪p, u⟫ + fp p v ≤ F(u, v)`. -/
theorem pointwise_support {p : Vec2} (hp : ‖p‖ ≤ 1) (u v : Vec2) :
    @inner ℝ Vec2 _ p u + fp p v ≤ jointSpeed u v := by
  by_cases hv : v = 0
  · subst hv
    rw [fp_zero_right, add_zero]
    unfold jointSpeed
    simp only [add_zero, sub_zero, max_self]
    calc @inner ℝ Vec2 _ p u ≤ |@inner ℝ Vec2 _ p u| := le_abs_self _
      _ ≤ ‖p‖ * ‖u‖ := abs_real_inner_le_norm p u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  · set r := ‖v‖ with hr_def
    have hr_pos : 0 < r := norm_pos_iff.mpr hv
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    set e := r⁻¹ • v with he_def
    have he : ‖e‖ = 1 := by
      rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_ne]
    set n := J e with hn_def
    have hn : ‖n‖ = 1 := by rw [hn_def, norm_J, he]
    have horth : @inner ℝ Vec2 _ e n = 0 := inner_self_J e
    have hv_eq : v = r • e := by
      rw [he_def, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
    have hpu := inner_orthonormal_decomp he hn horth p u
    have hfpv : fp p v = r * fp p e := by
      conv_lhs => rw [hv_eq]
      exact fp_smul r (le_of_lt hr_pos) e
    have hq_eq : fp p e = Real.sqrt (1 - (@inner ℝ Vec2 _ p n) ^ 2) :=
      fp_unit_eq_sqrt_one_sub_sq hp he hn horth
    set q := fp p e
    have hpn_le : (@inner ℝ Vec2 _ p n) ^ 2 ≤ 1 := by
      have hp_sq := norm_sq_orthonormal_decomp he hn horth p
      nlinarith [norm_nonneg p, sq_nonneg (@inner ℝ Vec2 _ p e)]
    have hunit : q ^ 2 + (@inner ℝ Vec2 _ p n) ^ 2 = 1 := by
      rw [hq_eq, Real.sq_sqrt (by linarith)]
      ring
    have hpe_le_q : |@inner ℝ Vec2 _ p e| ≤ q := abs_inner_le_fp_unit hp he
    have hpe_a : @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e ≤ q * |@inner ℝ Vec2 _ u e| := by
      calc @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e
          ≤ |@inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e| := le_abs_self _
        _ = |@inner ℝ Vec2 _ p e| * |@inner ℝ Vec2 _ u e| := abs_mul _ _
        _ ≤ q * |@inner ℝ Vec2 _ u e| := mul_le_mul_of_nonneg_right hpe_le_q (abs_nonneg _)
    calc @inner ℝ Vec2 _ p u + fp p v
        = @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e + @inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n + r * q := by
            rw [hpu, hfpv]
      _ ≤ q * |@inner ℝ Vec2 _ u e| + @inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n + r * q := by linarith
      _ = q * (|@inner ℝ Vec2 _ u e| + r) + @inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n := by ring
      _ ≤ Real.sqrt ((|@inner ℝ Vec2 _ u e| + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := cs_2d_unit hunit
      _ = jointSpeed u (r • e) := (jointSpeed_orthonormal (le_of_lt hr_pos) he hn horth).symm
      _ = jointSpeed u v := by rw [← hv_eq]

/-- Equality case of Lemma 1 when `v = 0` and `‖p‖ < 1`: necessarily `u = 0`. -/
theorem pointwise_support_eq_zero {p : Vec2} (hp : ‖p‖ < 1) {u : Vec2}
    (heq : @inner ℝ Vec2 _ p u + fp p 0 = jointSpeed u 0) : u = 0 := by
  rw [fp_zero_right, add_zero] at heq
  unfold jointSpeed at heq
  simp only [add_zero, sub_zero, max_self] at heq
  have hcs : ‖u‖ ≤ ‖p‖ * ‖u‖ := by
    calc ‖u‖ = @inner ℝ Vec2 _ p u := heq.symm
      _ ≤ |@inner ℝ Vec2 _ p u| := le_abs_self _
      _ ≤ ‖p‖ * ‖u‖ := abs_real_inner_le_norm p u
  have hu0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hu0

/-- Equality case of Lemma 1 when `v ≠ 0` and `‖p‖ < 1`:
`u` is uniquely determined along the unit normal `n ⊥ v`. -/
theorem pointwise_support_eq_nonzero {p : Vec2} (hp : ‖p‖ < 1) {u v n : Vec2}
    (hv : v ≠ 0) (hn : ‖n‖ = 1) (horth : @inner ℝ Vec2 _ v n = 0)
    (heq : @inner ℝ Vec2 _ p u + fp p v = jointSpeed u v) :
    u = (‖v‖ * (@inner ℝ Vec2 _ p n) / fp p ((‖v‖)⁻¹ • v)) • n := by
  set r := ‖v‖ with hr_def
  have hr_pos : 0 < r := norm_pos_iff.mpr hv
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  set e := r⁻¹ • v with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_ne]
  have horth_e : @inner ℝ Vec2 _ e n = 0 := by
    rw [he_def, inner_smul_left, horth, mul_zero]
  have hv_eq : v = r • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hpu := inner_orthonormal_decomp he hn horth_e p u
  have hfpv : fp p v = r * fp p e := by
    conv_lhs => rw [hv_eq]
    exact fp_smul r (le_of_lt hr_pos) e
  set q := fp p e
  have hq_pos : 0 < q := fp_pos_of_norm_lt_one hp (by intro h0; rw [h0, norm_zero] at he; norm_num at he)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hq_eq : q = Real.sqrt (1 - (@inner ℝ Vec2 _ p n) ^ 2) :=
    fp_unit_eq_sqrt_one_sub_sq (le_of_lt hp) he hn horth_e
  have hpn_le : (@inner ℝ Vec2 _ p n) ^ 2 ≤ 1 := by
    have hp_sq := norm_sq_orthonormal_decomp he hn horth_e p
    nlinarith [norm_nonneg p, sq_nonneg (@inner ℝ Vec2 _ p e)]
  have hunit : q ^ 2 + (@inner ℝ Vec2 _ p n) ^ 2 = 1 := by
    rw [hq_eq, Real.sq_sqrt (by linarith)]
    ring
  have hjs : jointSpeed u v =
      Real.sqrt ((|@inner ℝ Vec2 _ u e| + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := by
    rw [hv_eq, jointSpeed_orthonormal (le_of_lt hr_pos) he hn horth_e]
  have heq' : @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e + @inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n + r * q =
      Real.sqrt ((|@inner ℝ Vec2 _ u e| + r) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) := by
    rw [← hpu, ← hfpv, ← hjs]; exact heq
  have hcs := cs_2d_unit (x := |@inner ℝ Vec2 _ u e| + r) (y := @inner ℝ Vec2 _ u n) hunit
  have hpe_lt_q : |@inner ℝ Vec2 _ p e| < q := abs_inner_lt_fp_unit hp he
  have ha_zero : @inner ℝ Vec2 _ u e = 0 := by
    by_contra ha_ne
    have habs_pos : 0 < |@inner ℝ Vec2 _ u e| := abs_pos.mpr ha_ne
    have hstrict : @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e < q * |@inner ℝ Vec2 _ u e| := by
      calc @inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e
          ≤ |@inner ℝ Vec2 _ p e * @inner ℝ Vec2 _ u e| := le_abs_self _
        _ = |@inner ℝ Vec2 _ p e| * |@inner ℝ Vec2 _ u e| := abs_mul _ _
        _ < q * |@inner ℝ Vec2 _ u e| := mul_lt_mul_of_pos_right hpe_lt_q habs_pos
    linarith
  rw [ha_zero, mul_zero, zero_add, abs_zero, zero_add] at heq'
  have hsq : (@inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n + r * q) ^ 2 =
      r ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2 := by
    rw [heq', Real.sq_sqrt (by positivity)]
  have hdiff : (q * @inner ℝ Vec2 _ u n - @inner ℝ Vec2 _ p n * r) ^ 2 = 0 := by
    have hid : (q ^ 2 + (@inner ℝ Vec2 _ p n) ^ 2) * (r ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2) -
        (@inner ℝ Vec2 _ p n * @inner ℝ Vec2 _ u n + r * q) ^ 2 =
        (q * @inner ℝ Vec2 _ u n - @inner ℝ Vec2 _ p n * r) ^ 2 := by ring
    rw [hunit, one_mul, hsq] at hid
    linarith
  have hb_eq : @inner ℝ Vec2 _ u n = r * @inner ℝ Vec2 _ p n / q := by
    have h0 : q * @inner ℝ Vec2 _ u n - @inner ℝ Vec2 _ p n * r = 0 := sq_eq_zero_iff.mp hdiff
    field_simp [hq_ne]
    linarith
  calc u = @inner ℝ Vec2 _ u e • e + @inner ℝ Vec2 _ u n • n := orthonormal_decomp he hn horth_e u
    _ = (r * @inner ℝ Vec2 _ p n / q) • n := by rw [ha_zero, zero_smul, zero_add, hb_eq]

/-! ### Integrated lower bound and equality characterization -/

lemma intervalIntegrable_fp_vr {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {p : Vec2} (hp : ‖p‖ ≤ 1) :
    IntervalIntegrable (fun t => fp p (μ.vr t)) volume 0 T := by
  have hint := μ.int_vr
  constructor
  · have hm : AEStronglyMeasurable (fun t => fp p (μ.vr t)) (volume.restrict (Ioc 0 T)) :=
      (continuous_fp_right p).comp_aestronglyMeasurable hint.1.aestronglyMeasurable
    refine Integrable.mono hint.1 hm ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg p (μ.vr t))]
    exact fp_le_norm hp (μ.vr t)
  · have hm : AEStronglyMeasurable (fun t => fp p (μ.vr t)) (volume.restrict (Ioc T 0)) :=
      (continuous_fp_right p).comp_aestronglyMeasurable hint.2.aestronglyMeasurable
    refine Integrable.mono hint.2 hm ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg p (μ.vr t))]
    exact fp_le_norm hp (μ.vr t)

/-- Helper: `⟪p, netM A₀ A₁ B₀ B₁⟫ = ∫ t in 0..T, ⟪p, μ.vm t⟫`. -/
private lemma inner_netM_eq_integral {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (p : Vec2) :
    @inner ℝ Vec2 _ p (netM A₀ A₁ B₀ B₁) = ∫ t in (0 : ℝ)..T, @inner ℝ Vec2 _ p (μ.vm t) := by
  have hnetM : netM A₀ A₁ B₀ B₁ = ∫ t in (0 : ℝ)..T, μ.vm t := by
    have hmT := μ.m_eq ⟨μ.hT, le_refl T⟩
    rw [μ.m_end] at hmT
    unfold netM
    rw [hmT, add_sub_cancel_left]
  rw [hnetM]
  have hcomm := (innerSL ℝ p).intervalIntegral_comp_comm μ.int_vm
  simpa [innerSL_apply_apply] using hcomm.symm

/-- Helper: `t ↦ ⟪p, μ.vm t⟫` is interval integrable on `[0, T]`. -/
private lemma intervalIntegrable_inner_vm {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (p : Vec2) :
    IntervalIntegrable (fun t => @inner ℝ Vec2 _ p (μ.vm t)) volume 0 T := by
  have h : IntervalIntegrable (fun t => (innerSL ℝ p) (μ.vm t)) volume 0 T :=
    ⟨(innerSL ℝ p).integrable_comp μ.int_vm.1, (innerSL ℝ p).integrable_comp μ.int_vm.2⟩
  simpa [innerSL_apply_apply] using h

/-- **Integrated lower bound**: for any admissible motion `μ` and any `‖p‖ ≤ 1`,
`⟪p, M⟫ + ∫₀ᵀ f_p(v_r(t)) dt ≤ T`. -/
theorem motion_lower_bound {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {p : Vec2} (hp : ‖p‖ ≤ 1) :
    @inner ℝ Vec2 _ p (netM A₀ A₁ B₀ B₁) + ∫ t in (0 : ℝ)..T, fp p (μ.vr t) ≤ T := by
  have hint_vm := intervalIntegrable_inner_vm μ p
  have hint_fp := intervalIntegrable_fp_vr μ hp
  rw [inner_netM_eq_integral μ p, ← intervalIntegral.integral_add hint_vm hint_fp]
  have hae : (fun t => @inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t)) ≤ᵐ[volume.restrict (Icc 0 T)]
      fun _ => (1 : ℝ) := by
    filter_upwards [μ.jointSpeed_le_one] with t ht
    exact le_trans (pointwise_support hp (μ.vm t) (μ.vr t)) ht
  have hle := intervalIntegral.integral_mono_ae_restrict μ.hT (hint_vm.add hint_fp)
    intervalIntegrable_const hae
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
  exact hle

/-- **Equality characterization for the integrated lower bound**:
if `⟪p, M⟫ + ∫₀ᵀ f_p(v_r(t)) dt = T`, then for a.e. `t ∈ [0, T]`,
`⟪p, v_m(t)⟫ + f_p(v_r(t)) = 1` and `F(v_m(t), v_r(t)) = 1`. -/
theorem motion_lower_bound_eq_ae {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {p : Vec2} (hp : ‖p‖ ≤ 1)
    (heq : @inner ℝ Vec2 _ p (netM A₀ A₁ B₀ B₁) + ∫ t in (0 : ℝ)..T, fp p (μ.vr t) = T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      @inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t) = 1 ∧ jointSpeed (μ.vm t) (μ.vr t) = 1 := by
  have hint_vm := intervalIntegrable_inner_vm μ p
  have hint_fp := intervalIntegrable_fp_vr μ hp
  set g : ℝ → ℝ := fun t => 1 - (@inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t))
  have hint_g_int : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_const.sub (hint_vm.add hint_fp)
  have hg_int_Icc : IntegrableOn g (Icc 0 T) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hint_g_int.1
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Icc 0 T)] g := by
    filter_upwards [μ.jointSpeed_le_one] with t ht
    have hsupp := pointwise_support hp (μ.vm t) (μ.vr t)
    dsimp [g]
    linarith
  have hg_integral_zero : ∫ t in Icc 0 T, g t = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le μ.hT]
    change ∫ t in (0 : ℝ)..T, ((1 : ℝ) - (@inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t))) = 0
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_vm.add hint_fp),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_add hint_vm hint_fp,
      ← inner_netM_eq_integral μ p, heq, sub_self]
  have hg_ae_zero : g =ᵐ[volume.restrict (Icc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int_Icc).mp hg_integral_zero
  filter_upwards [hg_ae_zero, μ.jointSpeed_le_one] with t hgt hjs
  have h1 : @inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t) = 1 := by
    change 1 - (@inner ℝ Vec2 _ p (μ.vm t) + fp p (μ.vr t)) = 0 at hgt
    linarith
  have hsupp := pointwise_support hp (μ.vm t) (μ.vr t)
  exact ⟨h1, le_antisymm hjs (h1 ▸ hsupp)⟩

end F7A
