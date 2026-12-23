import F7A.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Original Motion Model, Collision Constraints, and Midpoint/Relative Coordinates

Formalizes Section 1 of F7A:
- Two labelled open unit discs in `ℝ²` with collision constraint `‖A(t) - B(t)‖ ≥ 2`.
- Relaxed speed model (`‖A'‖, ‖B'‖ ≤ 1` a.e., absolutely continuous via FTC integral representation)
  and strict WAFR 2026 stationary-or-unit-speed model (`‖A'‖, ‖B'‖ ∈ {0, 1}` a.e.).
- Midpoint `m = (A + B)/2`, relative vector `r = (A - B)/2`, net displacements `M, V`,
  `D_σ = M + σ V`, `d = max(‖D₊‖, ‖D₋‖)`, joint speed `F(u, v) = max(‖u + v‖, ‖u - v‖)`.
- Endpoint lower bound `T ≥ d`.
-/

open MeasureTheory Set

namespace F7A

/-- Midpoint `m = (1/2) (A + B)`. -/
noncomputable def midpoint (A B : Vec2) : Vec2 := (1 / 2 : ℝ) • (A + B)

/-- Relative half-separation vector `r = (1/2) (A - B)`. -/
noncomputable def relVec (A B : Vec2) : Vec2 := (1 / 2 : ℝ) • (A - B)

lemma midpoint_add_relVec (A B : Vec2) : midpoint A B + relVec A B = A := by
  simp only [midpoint, relVec]
  rw [← smul_add]
  have : (A + B) + (A - B) = (2 : ℝ) • A := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma midpoint_sub_relVec (A B : Vec2) : midpoint A B - relVec A B = B := by
  simp only [midpoint, relVec]
  rw [← smul_sub]
  have : (A + B) - (A - B) = (2 : ℝ) • B := by
    rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma relVec_norm_eq (A B : Vec2) : ‖relVec A B‖ = (1 / 2 : ℝ) * ‖A - B‖ := by
  simp [relVec, norm_smul]

lemma sep_iff_relVec_ge_one (A B : Vec2) : 2 ≤ ‖A - B‖ ↔ 1 ≤ ‖relVec A B‖ := by
  rw [relVec_norm_eq]
  constructor <;> intro h <;> linarith

/-- Joint speed `F(u, v) = max(‖u + v‖, ‖u - v‖)`. -/
noncomputable def jointSpeed (u v : Vec2) : ℝ := max ‖u + v‖ ‖u - v‖

lemma jointSpeed_nonneg (u v : Vec2) : 0 ≤ jointSpeed u v :=
  le_trans (norm_nonneg _) (le_max_left _ _)

lemma jointSpeed_midpoint_relVec (vA vB : Vec2) :
    jointSpeed (midpoint vA vB) (relVec vA vB) = max ‖vA‖ ‖vB‖ := by
  rw [jointSpeed, midpoint_add_relVec, midpoint_sub_relVec]

/-- Endpoint lower bound `d = max(‖A₁ - A₀‖, ‖B₁ - B₀‖)`. -/
noncomputable def endpointDist (A₀ A₁ B₀ B₁ : Vec2) : ℝ :=
  max ‖A₁ - A₀‖ ‖B₁ - B₀‖

lemma endpointDist_nonneg (A₀ A₁ B₀ B₁ : Vec2) : 0 ≤ endpointDist A₀ A₁ B₀ B₁ :=
  le_trans (norm_nonneg _) (le_max_left _ _)

/-- Net midpoint displacement `M = m₁ - m₀`. -/
noncomputable def netM (A₀ A₁ B₀ B₁ : Vec2) : Vec2 :=
  midpoint A₁ B₁ - midpoint A₀ B₀

/-- Net relative displacement `V = r₁ - r₀`. -/
noncomputable def netV (A₀ A₁ B₀ B₁ : Vec2) : Vec2 :=
  relVec A₁ B₁ - relVec A₀ B₀

/-- `D_σ = M + σ V`. -/
noncomputable def D_sigma (A₀ A₁ B₀ B₁ : Vec2) (σ : ℝ) : Vec2 :=
  netM A₀ A₁ B₀ B₁ + σ • netV A₀ A₁ B₀ B₁

lemma D_sigma_pos (A₀ A₁ B₀ B₁ : Vec2) :
    D_sigma A₀ A₁ B₀ B₁ 1 = A₁ - A₀ := by
  simp only [D_sigma, netM, netV, one_smul]
  have h1 := midpoint_add_relVec A₁ B₁
  have h0 := midpoint_add_relVec A₀ B₀
  calc (midpoint A₁ B₁ - midpoint A₀ B₀) + (relVec A₁ B₁ - relVec A₀ B₀)
      = (midpoint A₁ B₁ + relVec A₁ B₁) - (midpoint A₀ B₀ + relVec A₀ B₀) := by abel
    _ = A₁ - A₀ := by rw [h1, h0]

lemma D_sigma_neg (A₀ A₁ B₀ B₁ : Vec2) :
    D_sigma A₀ A₁ B₀ B₁ (-1) = B₁ - B₀ := by
  simp only [D_sigma, netM, netV, neg_one_smul]
  have h1 := midpoint_sub_relVec A₁ B₁
  have h0 := midpoint_sub_relVec A₀ B₀
  calc (midpoint A₁ B₁ - midpoint A₀ B₀) + -(relVec A₁ B₁ - relVec A₀ B₀)
      = (midpoint A₁ B₁ - relVec A₁ B₁) - (midpoint A₀ B₀ - relVec A₀ B₀) := by abel
    _ = B₁ - B₀ := by rw [h1, h0]

lemma endpointDist_eq_max_D (A₀ A₁ B₀ B₁ : Vec2) :
    endpointDist A₀ A₁ B₀ B₁ = max ‖D_sigma A₀ A₁ B₀ B₁ 1‖ ‖D_sigma A₀ A₁ B₀ B₁ (-1)‖ := by
  rw [D_sigma_pos, D_sigma_neg, endpointDist]

/-- An admissible collision-free motion of two unit discs in the empty plane over `[0, T]`
in the relaxed speed model (`‖A'‖ ≤ 1`, `‖B'‖ ≤ 1` a.e., absolutely continuous via FTC). -/
structure AdmissibleMotion (A₀ A₁ B₀ B₁ : Vec2) (T : ℝ) where
  hT : 0 ≤ T
  A : ℝ → Vec2
  B : ℝ → Vec2
  vA : ℝ → Vec2
  vB : ℝ → Vec2
  int_vA : IntervalIntegrable vA volume 0 T
  int_vB : IntervalIntegrable vB volume 0 T
  A_eq : ∀ t ∈ Icc 0 T, A t = A₀ + ∫ u in (0 : ℝ)..t, vA u
  B_eq : ∀ t ∈ Icc 0 T, B t = B₀ + ∫ u in (0 : ℝ)..t, vB u
  A_end : A T = A₁
  B_end : B T = B₁
  sep : ∀ t ∈ Icc 0 T, 2 ≤ ‖A t - B t‖
  spdA : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖vA t‖ ≤ 1
  spdB : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖vB t‖ ≤ 1

/-- Strict WAFR 2026 speed constraint: each disc is stationary or moves at unit speed a.e. -/
def AdmissibleMotion.IsUnitSpeed {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}
    (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖μ.vA t‖ = 0 ∨ ‖μ.vA t‖ = 1) ∧
  (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖μ.vB t‖ = 0 ∨ ‖μ.vB t‖ = 1)

namespace AdmissibleMotion

variable {A₀ A₁ B₀ B₁ : Vec2} {T : ℝ}

lemma A_zero (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.A 0 = A₀ := by
  have h := μ.A_eq 0 ⟨le_refl 0, μ.hT⟩
  simpa using h

lemma B_zero (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.B 0 = B₀ := by
  have h := μ.B_eq 0 ⟨le_refl 0, μ.hT⟩
  simpa using h

/-- Midpoint path `m(t) = (A(t) + B(t)) / 2`. -/
noncomputable def m (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (t : ℝ) : Vec2 :=
  midpoint (μ.A t) (μ.B t)

/-- Relative path `r(t) = (A(t) - B(t)) / 2`. -/
noncomputable def r (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (t : ℝ) : Vec2 :=
  relVec (μ.A t) (μ.B t)

/-- Midpoint velocity `vm(t) = (vA(t) + vB(t)) / 2`. -/
noncomputable def vm (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (t : ℝ) : Vec2 :=
  midpoint (μ.vA t) (μ.vB t)

/-- Relative velocity `vr(t) = (vA(t) - vB(t)) / 2`. -/
noncomputable def vr (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) (t : ℝ) : Vec2 :=
  relVec (μ.vA t) (μ.vB t)

lemma int_vm (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : IntervalIntegrable μ.vm volume 0 T :=
  (μ.int_vA.add μ.int_vB).smul (1 / 2 : ℝ)

lemma int_vr (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : IntervalIntegrable μ.vr volume 0 T :=
  (μ.int_vA.sub μ.int_vB).smul (1 / 2 : ℝ)

lemma m_eq (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ.m t = midpoint A₀ B₀ + ∫ u in (0 : ℝ)..t, μ.vm u := by
  have hA := μ.A_eq t ht
  have hB := μ.B_eq t ht
  have hiA : IntervalIntegrable μ.vA volume 0 t :=
    μ.int_vA.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht))
  have hiB : IntervalIntegrable μ.vB volume 0 t :=
    μ.int_vB.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht))
  simp only [m, vm, midpoint]
  rw [hA, hB, intervalIntegral.integral_smul, intervalIntegral.integral_add hiA hiB]
  rw [← smul_add]
  congr 1
  abel

lemma r_eq (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ.r t = relVec A₀ B₀ + ∫ u in (0 : ℝ)..t, μ.vr u := by
  have hA := μ.A_eq t ht
  have hB := μ.B_eq t ht
  have hiA : IntervalIntegrable μ.vA volume 0 t :=
    μ.int_vA.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht))
  have hiB : IntervalIntegrable μ.vB volume 0 t :=
    μ.int_vB.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le μ.hT]; exact ht))
  simp only [r, vr, relVec]
  rw [hA, hB, intervalIntegral.integral_smul, intervalIntegral.integral_sub hiA hiB]
  rw [← smul_add]
  congr 1
  abel

lemma m_zero (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.m 0 = midpoint A₀ B₀ := by
  simp [m, μ.A_zero, μ.B_zero]

lemma m_end (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.m T = midpoint A₁ B₁ := by
  simp [m, μ.A_end, μ.B_end]

lemma r_zero (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.r 0 = relVec A₀ B₀ := by
  simp [r, μ.A_zero, μ.B_zero]

lemma r_end (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : μ.r T = relVec A₁ B₁ := by
  simp [r, μ.A_end, μ.B_end]

lemma r_sep (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) {t : ℝ} (ht : t ∈ Icc 0 T) : 1 ≤ ‖μ.r t‖ :=
  (sep_iff_relVec_ge_one (μ.A t) (μ.B t)).mp (μ.sep t ht)

lemma jointSpeed_le_one (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), jointSpeed (μ.vm t) (μ.vr t) ≤ 1 := by
  filter_upwards [μ.spdA, μ.spdB] with t hA hB
  rw [vm, vr, jointSpeed_midpoint_relVec]
  exact max_le hA hB

lemma norm_vm_le_one (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖μ.vm t‖ ≤ 1 := by
  filter_upwards [μ.spdA, μ.spdB] with t hA hB
  have h1 : ‖μ.vm t‖ = (1 / 2 : ℝ) * ‖μ.vA t + μ.vB t‖ := by
    rw [vm, midpoint, norm_smul]
    norm_num
  rw [h1]
  have h2 := norm_add_le (μ.vA t) (μ.vB t)
  linarith

lemma norm_vr_le_one (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖μ.vr t‖ ≤ 1 := by
  filter_upwards [μ.spdA, μ.spdB] with t hA hB
  have h1 : ‖μ.vr t‖ = (1 / 2 : ℝ) * ‖μ.vA t - μ.vB t‖ := by
    rw [vr, relVec, norm_smul]
    norm_num
  rw [h1]
  have h2 := norm_sub_le (μ.vA t) (μ.vB t)
  linarith

/-- Helper: if `f t = f₀ + ∫ u in 0..t, v u` with `‖v u‖ ≤ 1` a.e. on `[0, T]`,
then `‖f t₂ - f t₁‖ ≤ |t₂ - t₁|` for `t₁, t₂ ∈ [0, T]`. -/
lemma norm_sub_le_of_integral {f v : ℝ → Vec2} {f₀ : Vec2}
    (hT : 0 ≤ T)
    (hint : IntervalIntegrable v volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, f t = f₀ + ∫ u in (0 : ℝ)..t, v u)
    (hspd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖v t‖ ≤ 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖f t₂ - f t₁‖ ≤ |t₂ - t₁| := by
  have hsub : f t₂ - f t₁ = ∫ u in t₁..t₂, v u := by
    rw [heq t₂ ht₂, heq t₁ ht₁, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable v volume 0 t₁ :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT]; exact ht₁))
    have h2 : IntervalIntegrable v volume t₁ t₂ :=
      hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
        (by rw [uIcc_of_le hT]; exact ht₂))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    exact (eq_sub_of_add_eq' hadd).symm
  rw [hsub]
  have hsub_icc : uIoc t₁ t₂ ⊆ Icc 0 T := by
    intro u hu
    rcases le_total t₁ t₂ with hle | hle
    · rw [uIoc_of_le hle] at hu
      exact ⟨le_trans ht₁.1 (le_of_lt hu.1), le_trans hu.2 ht₂.2⟩
    · rw [uIoc_of_ge hle] at hu
      exact ⟨le_trans ht₂.1 (le_of_lt hu.1), le_trans hu.2 ht₁.2⟩
  have h2 : IntervalIntegrable v volume t₁ t₂ :=
    hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht₁)
      (by rw [uIcc_of_le hT]; exact ht₂))
  have hae : ∀ᵐ u ∂volume, u ∈ uIoc t₁ t₂ → ‖v u‖ ≤ (1 : ℝ) := by
    have h' := (ae_restrict_iff' measurableSet_Icc).mp hspd
    filter_upwards [h'] with u hu hmem
    exact hu (hsub_icc hmem)
  rcases le_total t₁ t₂ with hle | hle
  · have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₁ t₂ → ‖v u‖ ≤ (1 : ℝ) := by
      filter_upwards [hae] with u hu hmem
      exact hu (by rw [uIoc_of_le hle]; exact hmem)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hbound
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hae' : ∀ᵐ u ∂volume, u ∈ Ioc t₂ t₁ → ‖v u‖ ≤ (1 : ℝ) := by
      filter_upwards [hae] with u hu hmem
      exact hu (by rw [uIoc_of_ge hle]; exact hmem)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hle hae' intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hbound
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbound

lemma A_lipschitz (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖μ.A t₂ - μ.A t₁‖ ≤ |t₂ - t₁| :=
  norm_sub_le_of_integral μ.hT μ.int_vA μ.A_eq μ.spdA ht₁ ht₂

lemma B_lipschitz (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖μ.B t₂ - μ.B t₁‖ ≤ |t₂ - t₁| :=
  norm_sub_le_of_integral μ.hT μ.int_vB μ.B_eq μ.spdB ht₁ ht₂

lemma r_lipschitz (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖μ.r t₂ - μ.r t₁‖ ≤ |t₂ - t₁| :=
  norm_sub_le_of_integral μ.hT μ.int_vr (fun _ ht => μ.r_eq ht) μ.norm_vr_le_one ht₁ ht₂

lemma m_lipschitz (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖μ.m t₂ - μ.m t₁‖ ≤ |t₂ - t₁| :=
  norm_sub_le_of_integral μ.hT μ.int_vm (fun _ ht => μ.m_eq ht) μ.norm_vm_le_one ht₁ ht₂

lemma A_continuousOn (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : ContinuousOn μ.A (Icc 0 T) := by
  have hL : LipschitzOnWith 1 μ.A (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev, abs_sub_comm]; exact μ.A_lipschitz ht₁ ht₂)
  exact hL.continuousOn

lemma B_continuousOn (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : ContinuousOn μ.B (Icc 0 T) := by
  have hL : LipschitzOnWith 1 μ.B (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev, abs_sub_comm]; exact μ.B_lipschitz ht₁ ht₂)
  exact hL.continuousOn

lemma r_continuousOn (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : ContinuousOn μ.r (Icc 0 T) := by
  have hL : LipschitzOnWith 1 μ.r (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev, abs_sub_comm]; exact μ.r_lipschitz ht₁ ht₂)
  exact hL.continuousOn

lemma m_continuousOn (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) : ContinuousOn μ.m (Icc 0 T) := by
  have hL : LipschitzOnWith 1 μ.m (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simp only [ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev, abs_sub_comm]; exact μ.m_lipschitz ht₁ ht₂)
  exact hL.continuousOn

/-- Endpoint lower bound: every admissible motion takes time `T ≥ d = max(‖A₁ - A₀‖, ‖B₁ - B₀‖)`. -/
theorem endpointDist_le_T (μ : AdmissibleMotion A₀ A₁ B₀ B₁ T) :
    endpointDist A₀ A₁ B₀ B₁ ≤ T := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, μ.hT⟩
  have hT : T ∈ Icc 0 T := ⟨μ.hT, le_refl T⟩
  have hA : ‖A₁ - A₀‖ ≤ T := by
    have := μ.A_lipschitz h0 hT
    rw [μ.A_end, μ.A_zero, sub_zero, abs_of_nonneg μ.hT] at this
    exact this
  have hB : ‖B₁ - B₀‖ ≤ T := by
    have := μ.B_lipschitz h0 hT
    rw [μ.B_end, μ.B_zero, sub_zero, abs_of_nonneg μ.hT] at this
    exact this
  exact max_le hA hB

end AdmissibleMotion

end F7A
