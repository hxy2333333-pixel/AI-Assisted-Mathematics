import F7A.MotionModel

/-!
# Reference Path Geometry and Arclength Parametrization

Formalizes Section 2 of F7A:
- Tangent angle `alpha r = arccos(1 / ‖r‖)` and tangent arm length `armLen r = √(‖r‖² - 1)`.
- Rotating orthonormal frame `(frameN, frameE)` with orientation `η ∈ {1, -1}` and its
  derivative and endpoint tangent identities.
- Obstructed segment predicate `IsObstructed` and existence of an oriented turn `Δ ∈ (0, 2π)`
  satisfying `alpha r₀ + alpha r₁ < Δ` (strictly positive circular arc length).
- The piecewise `C¹` arclength-parametrized reference path `RefPath` (initial tangent arm,
  unit-circle arc, final tangent arm), its derivative, integral representation, collision
  avoidance `‖γ.pos s‖ ≥ 1`, and spanning of `frameN` along the arc.
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## 1. Tangent Angle and Arm Length -/

/-- Tangent angle `α(r) = arccos(1 / ‖r‖)` for `r ∈ ℝ²` with `‖r‖ ≥ 1`. -/
noncomputable def alpha (r : Vec2) : ℝ :=
  Real.arccos (1 / ‖r‖)

/-- Tangent arm length `ℓ(r) = √(‖r‖² - 1)` for `r ∈ ℝ²` with `‖r‖ ≥ 1`. -/
noncomputable def armLen (r : Vec2) : ℝ :=
  Real.sqrt (‖r‖ ^ 2 - 1)

lemma alpha_nonneg (r : Vec2) : 0 ≤ alpha r :=
  Real.arccos_nonneg _

lemma alpha_lt_pi_div_two {r : Vec2} (hr : 1 ≤ ‖r‖) : alpha r < Real.pi / 2 := by
  unfold alpha
  have hpos : 0 < 1 / ‖r‖ := div_pos one_pos (lt_of_lt_of_le one_pos hr)
  exact Real.arccos_lt_pi_div_two.mpr hpos

lemma cos_alpha {r : Vec2} (hr : 1 ≤ ‖r‖) : Real.cos (alpha r) = 1 / ‖r‖ := by
  unfold alpha
  have hpos : 0 < ‖r‖ := lt_of_lt_of_le one_pos hr
  have hle : 1 / ‖r‖ ≤ 1 := (div_le_one hpos).mpr hr
  have hge : -1 ≤ 1 / ‖r‖ := by
    have : 0 ≤ 1 / ‖r‖ := div_nonneg zero_le_one (le_of_lt hpos)
    linarith
  exact Real.cos_arccos hge hle

lemma armLen_nonneg (r : Vec2) : 0 ≤ armLen r :=
  Real.sqrt_nonneg _

lemma armLen_sq_add_one {r : Vec2} (hr : 1 ≤ ‖r‖) : armLen r ^ 2 + 1 = ‖r‖ ^ 2 := by
  unfold armLen
  have hsub : 0 ≤ ‖r‖ ^ 2 - 1 := by nlinarith
  rw [Real.sq_sqrt hsub]
  ring

lemma sin_alpha {r : Vec2} (hr : 1 ≤ ‖r‖) : Real.sin (alpha r) = armLen r / ‖r‖ := by
  unfold alpha armLen
  rw [Real.sin_arccos]
  have hpos : 0 < ‖r‖ := lt_of_lt_of_le one_pos hr
  have hne : ‖r‖ ≠ 0 := ne_of_gt hpos
  have hsub : 0 ≤ ‖r‖ ^ 2 - 1 := by nlinarith
  have hrew : 1 - (1 / ‖r‖) ^ 2 = (‖r‖ ^ 2 - 1) / ‖r‖ ^ 2 := by
    field_simp
  rw [hrew, Real.sqrt_div hsub, Real.sqrt_sq (le_of_lt hpos)]

/-! ## 2. Rotating Orthonormal Frame -/

/-- Rotating outward unit normal `N(w) = rot(η w) (r₀ / ‖r₀‖)`. -/
noncomputable def frameN (r₀ : Vec2) (η w : ℝ) : Vec2 :=
  rot (η * w) ((‖r₀‖)⁻¹ • r₀)

/-- Rotating unit tangent `E(w) = η • J(N(w))`. -/
noncomputable def frameE (r₀ : Vec2) (η w : ℝ) : Vec2 :=
  η • J (frameN r₀ η w)

lemma frameN_zero (r₀ : Vec2) (η : ℝ) : frameN r₀ η 0 = (‖r₀‖)⁻¹ • r₀ := by
  simp [frameN, rot_zero]

lemma frameN_add (r₀ : Vec2) (η w₁ w₂ : ℝ) :
    frameN r₀ η (w₁ + w₂) = rot (η * w₁) (frameN r₀ η w₂) := by
  simp only [frameN, mul_add, rot_add]

lemma rot_two_pi (v : Vec2) : rot (2 * Real.pi) v = v := by
  simp [rot, Real.cos_two_pi, Real.sin_two_pi]

lemma rot_neg_two_pi (v : Vec2) : rot (-(2 * Real.pi)) v = v := by
  simp [rot, Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi]

lemma frameN_add_two_pi (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    frameN r₀ η (w + 2 * Real.pi) = frameN r₀ η w := by
  rw [add_comm, frameN_add]
  rcases hη with rfl | rfl
  · simp [rot_two_pi]
  · simp [rot_neg_two_pi]

lemma frameN_add_nat_two_pi (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) (k : ℕ) :
    frameN r₀ η (w + 2 * Real.pi * k) = frameN r₀ η w := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have : w + 2 * Real.pi * ((k : ℝ) + 1) = (w + 2 * Real.pi * k) + 2 * Real.pi := by ring
    rw [this, frameN_add_two_pi r₀ hη, ih]

lemma norm_frameN {r₀ : Vec2} (hr₀ : r₀ ≠ 0) (η w : ℝ) : ‖frameN r₀ η w‖ = 1 := by
  unfold frameN
  rw [norm_rot, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀)

lemma norm_frameE {r₀ : Vec2} (hr₀ : r₀ ≠ 0) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    ‖frameE r₀ η w‖ = 1 := by
  unfold frameE
  rw [norm_signed_J η hη, norm_frameN hr₀]

lemma inner_frameN_frameE (r₀ : Vec2) (η w : ℝ) :
    @inner ℝ Vec2 _ (frameN r₀ η w) (frameE r₀ η w) = 0 :=
  inner_self_signed_J η (frameN r₀ η w)

lemma frameN_eq_neg_signed_J_frameE (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    frameN r₀ η w = (-η) • J (frameE r₀ η w) := by
  rcases hη with rfl | rfl <;> simp [frameE]

lemma inner_frameN_frameN {r₀ : Vec2} (hr₀ : r₀ ≠ 0) {η : ℝ} (hη : η = 1 ∨ η = -1)
    (w₁ w₂ : ℝ) :
    @inner ℝ Vec2 _ (frameN r₀ η w₁) (frameN r₀ η w₂) = Real.cos (w₁ - w₂) := by
  set u₀ : Vec2 := (‖r₀‖)⁻¹ • r₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀)
  have h1 : frameN r₀ η w₁ = rot (η * w₂) (rot (η * (w₁ - w₂)) u₀) := by
    unfold frameN
    rw [← rot_add]
    congr 1
    ring
  have h2 : frameN r₀ η w₂ = rot (η * w₂) u₀ := rfl
  rw [h1, h2, inner_rot_rot]
  simp only [rot, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, inner_J_self, hu₀]
  rcases hη with rfl | rfl
  · simp
  · simp only [neg_one_mul, Real.cos_neg, one_pow, mul_one, mul_zero, add_zero]

lemma hasDerivAt_frameN (r₀ : Vec2) {η : ℝ} (_hη : η = 1 ∨ η = -1) (w : ℝ) :
    HasDerivAt (frameN r₀ η) (frameE r₀ η w) w := by
  have hmul : HasDerivAt (fun t : ℝ => η * t) η w := by
    simpa using (hasDerivAt_id w).const_mul η
  exact (hasDerivAt_rot (η * w) ((‖r₀‖)⁻¹ • r₀)).scomp w hmul

lemma hasDerivAt_frameE (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    HasDerivAt (frameE r₀ η) (-frameN r₀ η w) w := by
  have hN := hasDerivAt_frameN r₀ hη w
  have hJ : HasDerivAt (fun t => JCLM (frameN r₀ η t)) (JCLM (frameE r₀ η w)) w :=
    JCLM.hasFDerivAt.comp_hasDerivAt w hN
  have hsmul : HasDerivAt (fun t => η • JCLM (frameN r₀ η t)) (η • JCLM (frameE r₀ η w)) w :=
    hJ.const_smul η
  have heq : η • JCLM (frameE r₀ η w) = -frameN r₀ η w := by
    rcases hη with rfl | rfl <;> simp [frameE]
  rw [heq] at hsmul
  exact hsmul

lemma frameN_eq_cos_sin (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    frameN r₀ η w =
      Real.cos w • ((‖r₀‖)⁻¹ • r₀) + Real.sin w • (η • J ((‖r₀‖)⁻¹ • r₀)) := by
  unfold frameN rot
  rcases hη with rfl | rfl
  · simp
  · simp [Real.cos_neg, Real.sin_neg]

lemma frameE_eq_sin_cos (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) (w : ℝ) :
    frameE r₀ η w =
      (-Real.sin w) • ((‖r₀‖)⁻¹ • r₀) + Real.cos w • (η • J ((‖r₀‖)⁻¹ • r₀)) := by
  unfold frameE
  rw [frameN_eq_cos_sin r₀ hη w]
  rcases hη with rfl | rfl
  · simp [smul_add, smul_smul]; abel
  · simp [smul_add, smul_smul]; abel

/-- Key geometry identity at the start: `r₀ + ℓ(r₀) • E(α(r₀)) = N(α(r₀))`. -/
lemma r0_add_armLen_frameE {r₀ : Vec2} (h0 : 1 ≤ ‖r₀‖) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    r₀ + armLen r₀ • frameE r₀ η (alpha r₀) = frameN r₀ η (alpha r₀) := by
  have hpos : 0 < ‖r₀‖ := lt_of_lt_of_le one_pos h0
  have hne : ‖r₀‖ ≠ 0 := ne_of_gt hpos
  set u₀ : Vec2 := (‖r₀‖)⁻¹ • r₀
  have hr₀_eq : r₀ = ‖r₀‖ • u₀ := by
    simp [u₀, smul_smul, mul_inv_cancel₀ hne]
  have hcoef1 : ‖r₀‖ + armLen r₀ * -(armLen r₀ / ‖r₀‖) = 1 / ‖r₀‖ := by
    have hsq := armLen_sq_add_one h0
    field_simp
    linarith
  have hcoef2 : armLen r₀ * (1 / ‖r₀‖) = armLen r₀ / ‖r₀‖ := by ring
  rw [frameE_eq_sin_cos r₀ hη, frameN_eq_cos_sin r₀ hη, cos_alpha h0, sin_alpha h0]
  calc
    r₀ + armLen r₀ • (-(armLen r₀ / ‖r₀‖) • u₀ + (1 / ‖r₀‖) • (η • J u₀))
      = ‖r₀‖ • u₀ + armLen r₀ • (-(armLen r₀ / ‖r₀‖) • u₀ + (1 / ‖r₀‖) • (η • J u₀)) := by
          nth_rw 1 [hr₀_eq]
    _ = (‖r₀‖ + armLen r₀ * -(armLen r₀ / ‖r₀‖)) • u₀ +
          (armLen r₀ * (1 / ‖r₀‖)) • (η • J u₀) := by
          module
    _ = (1 / ‖r₀‖) • u₀ + (armLen r₀ / ‖r₀‖) • (η • J u₀) := by
          rw [hcoef1, hcoef2]

/-- Symmetric endpoint identity: if `N(D) = r₁ / ‖r₁‖`, then
`N(D - α(r₁)) + ℓ(r₁) • E(D - α(r₁)) = r₁`. -/
lemma frameN_add_armLen_frameE_end {r₀ r₁ : Vec2} {η D : ℝ}
    (h1 : 1 ≤ ‖r₁‖) (hη : η = 1 ∨ η = -1)
    (hD : frameN r₀ η D = (‖r₁‖)⁻¹ • r₁) :
    frameN r₀ η (D - alpha r₁) + armLen r₁ • frameE r₀ η (D - alpha r₁) = r₁ := by
  have hpos : 0 < ‖r₁‖ := lt_of_lt_of_le one_pos h1
  have hne : ‖r₁‖ ≠ 0 := ne_of_gt hpos
  set u₁ : Vec2 := (‖r₁‖)⁻¹ • r₁
  have hr₁_eq : ‖r₁‖ • u₁ = r₁ := by
    simp [u₁, smul_smul, mul_inv_cancel₀ hne]
  have hN_sub : frameN r₀ η (D - alpha r₁) =
      Real.cos (alpha r₁) • u₁ + (-Real.sin (alpha r₁)) • (η • J u₁) := by
    have h1' : D - alpha r₁ = (-alpha r₁) + D := by ring
    rw [h1', frameN_add, hD]
    unfold rot
    rcases hη with rfl | rfl
    · simp [Real.cos_neg, Real.sin_neg]
    · simp
  have hE_sub : frameE r₀ η (D - alpha r₁) =
      Real.sin (alpha r₁) • u₁ + Real.cos (alpha r₁) • (η • J u₁) := by
    unfold frameE
    rw [hN_sub]
    rcases hη with rfl | rfl
    · simp [smul_add, smul_smul]; abel
    · simp [smul_add, smul_smul]; abel
  have hcoef1 : 1 / ‖r₁‖ + armLen r₁ * (armLen r₁ / ‖r₁‖) = ‖r₁‖ := by
    have hsq := armLen_sq_add_one h1
    field_simp
    linarith
  have hcoef2 : -(armLen r₁ / ‖r₁‖) + armLen r₁ * (1 / ‖r₁‖) = 0 := by ring
  rw [hN_sub, hE_sub, cos_alpha h1, sin_alpha h1]
  calc
    ((1 / ‖r₁‖) • u₁ + (-(armLen r₁ / ‖r₁‖)) • (η • J u₁)) +
        armLen r₁ • ((armLen r₁ / ‖r₁‖) • u₁ + (1 / ‖r₁‖) • (η • J u₁))
      = (1 / ‖r₁‖ + armLen r₁ * (armLen r₁ / ‖r₁‖)) • u₁ +
        (-(armLen r₁ / ‖r₁‖) + armLen r₁ * (1 / ‖r₁‖)) • (η • J u₁) := by
          module
    _ = ‖r₁‖ • u₁ := by rw [hcoef1, hcoef2, zero_smul, add_zero]
    _ = r₁ := hr₁_eq

/-! ## 3. Obstructed Segments and Oriented Turns -/

/-- The straight line segment between `r₀` and `r₁` enters the open unit disk `‖p‖ < 1`. -/
def IsObstructed (r₀ r₁ : Vec2) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) • r₀ + t • r₁‖ < 1

lemma ne_zero_of_one_le_norm {r : Vec2} (hr : 1 ≤ ‖r‖) : r ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le one_pos hr))

lemma unit_ne_of_isObstructed {r₀ r₁ : Vec2} (h0 : 1 ≤ ‖r₀‖) (h1 : 1 ≤ ‖r₁‖)
    (hobs : IsObstructed r₀ r₁) :
    (‖r₀‖)⁻¹ • r₀ ≠ (‖r₁‖)⁻¹ • r₁ := by
  intro heq
  rcases hobs with ⟨t, ⟨ht0, ht1⟩, hlt⟩
  have hne0 : ‖r₀‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h0)
  have hne1 : ‖r₁‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h1)
  set u := (‖r₀‖)⁻¹ • r₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀))]
    exact inv_mul_cancel₀ hne0
  have hr₀ : r₀ = ‖r₀‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hne0]
  have hr₁ : r₁ = ‖r₁‖ • u := by
    rw [heq]; simp [smul_smul, mul_inv_cancel₀ hne1]
  have hcomb : (1 - t) • r₀ + t • r₁ = ((1 - t) * ‖r₀‖ + t * ‖r₁‖) • u := by
    calc (1 - t) • r₀ + t • r₁
        = (1 - t) • (‖r₀‖ • u) + t • (‖r₁‖ • u) := by
          conv_lhs => rw [hr₀, hr₁]
      _ = ((1 - t) * ‖r₀‖ + t * ‖r₁‖) • u := by module
  have hcoef : 1 ≤ (1 - t) * ‖r₀‖ + t * ‖r₁‖ := by nlinarith
  rw [hcomb, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hlt
  linarith

/-- For any obstructed pair `(r₀, r₁)` with `‖r₀‖, ‖r₁‖ ≥ 1` and orientation `η ∈ {1, -1}`,
there exists an oriented turn `Δ ∈ (0, 2π)` such that `frameN r₀ η Δ = r₁ / ‖r₁‖` and
`α(r₀) + α(r₁) < Δ`. -/
theorem exists_orientedTurn_obstructed {r₀ r₁ : Vec2}
    (h0 : 1 ≤ ‖r₀‖) (h1 : 1 ≤ ‖r₁‖) (hobs : IsObstructed r₀ r₁)
    {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ Δ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      frameN r₀ η Δ = (‖r₁‖)⁻¹ • r₁ ∧ alpha r₀ + alpha r₁ < Δ := by
  have hr₀ : r₀ ≠ 0 := ne_zero_of_one_le_norm h0
  have hr₁ : r₁ ≠ 0 := ne_zero_of_one_le_norm h1
  set u₀ : Vec2 := (‖r₀‖)⁻¹ • r₀
  set u₁ : Vec2 := (‖r₁‖)⁻¹ • r₁
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r₁))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₁)
  have hne_u : u₀ ≠ u₁ := unit_ne_of_isObstructed h0 h1 hobs
  set v₀ : Vec2 := η • J u₀
  have hv₀ : ‖v₀‖ = 1 := by rw [norm_signed_J η hη, hu₀]
  have horth : @inner ℝ Vec2 _ u₀ v₀ = 0 := inner_self_signed_J η u₀
  set c : ℝ := @inner ℝ Vec2 _ u₁ u₀
  set s : ℝ := @inner ℝ Vec2 _ u₁ v₀
  have hdecomp : u₁ = c • u₀ + s • v₀ := orthonormal_decomp hu₀ hv₀ horth u₁
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have := norm_sq_orthonormal_decomp hu₀ hv₀ horth u₁
    rw [hu₁] at this
    linarith
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  -- Construct Δ ∈ (0, 2π) with frameN r₀ η Δ = u₁
  have hex : ∃ Δ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), frameN r₀ η Δ = u₁ := by
    by_cases hs : 0 ≤ s
    · refine ⟨Real.arccos c, ?_, ?_⟩
      · have hc_lt : c < 1 := by
          rcases lt_or_eq_of_le hc_le with hlt | heq
          · exact hlt
          · exfalso
            have hs0 : s = 0 := by nlinarith
            rw [heq, hs0, one_smul, zero_smul, add_zero] at hdecomp
            exact hne_u hdecomp.symm
        constructor
        · exact Real.arccos_pos.mpr hc_lt
        · linarith [Real.arccos_le_pi c, Real.pi_pos]
      · rw [frameN_eq_cos_sin r₀ hη, Real.cos_arccos hc_ge hc_le, Real.sin_arccos]
        have hsqrt : Real.sqrt (1 - c ^ 2) = s := by
          have : 1 - c ^ 2 = s ^ 2 := by linarith
          rw [this, Real.sqrt_sq hs]
        rw [hsqrt]
        exact hdecomp.symm
    · push Not at hs
      refine ⟨2 * Real.pi - Real.arccos c, ?_, ?_⟩
      · have hc_lt : c < 1 := by nlinarith
        have hc_gt : -1 < c := by nlinarith
        have ha_pos : 0 < Real.arccos c := Real.arccos_pos.mpr hc_lt
        have ha_lt_pi : Real.arccos c < Real.pi := Real.arccos_lt_pi.mpr hc_gt
        constructor <;> linarith [Real.pi_pos]
      · rw [frameN_eq_cos_sin r₀ hη]
        have hcos : Real.cos (2 * Real.pi - Real.arccos c) = c := by
          rw [Real.cos_two_pi_sub, Real.cos_arccos hc_ge hc_le]
        have hsin : Real.sin (2 * Real.pi - Real.arccos c) = s := by
          rw [Real.sin_two_pi_sub, Real.sin_arccos]
          have : 1 - c ^ 2 = (-s) ^ 2 := by linarith
          rw [this, Real.sqrt_sq (by linarith)]
          ring
        rw [hcos, hsin]
        exact hdecomp.symm
  rcases hex with ⟨Δ, hΔ_mem, hΔ_eq⟩
  refine ⟨Δ, hΔ_mem, hΔ_eq, ?_⟩
  -- Show alpha r₀ + alpha r₁ < Δ by contradiction using Cauchy-Schwarz
  by_contra hle
  push Not at hle
  set w : ℝ := max 0 (Δ - alpha r₁)
  have hw_nonneg : 0 ≤ w := le_max_left _ _
  have hw_le_a0 : w ≤ alpha r₀ := max_le (alpha_nonneg r₀) (by linarith)
  have ha0_le_pi : alpha r₀ ≤ Real.pi := by linarith [alpha_lt_pi_div_two h0, Real.pi_pos]
  have ha1_le_pi : alpha r₁ ≤ Real.pi := by linarith [alpha_lt_pi_div_two h1, Real.pi_pos]
  have hcos_w : Real.cos (alpha r₀) ≤ Real.cos w :=
    Real.strictAntiOn_cos.antitoneOn ⟨hw_nonneg, le_trans hw_le_a0 ha0_le_pi⟩
      ⟨alpha_nonneg r₀, ha0_le_pi⟩ hw_le_a0
  have hDw_nonneg : 0 ≤ Δ - w := by
    by_cases h : 0 ≤ Δ - alpha r₁
    · have hw : w = Δ - alpha r₁ := max_eq_right h
      rw [hw]; linarith [alpha_nonneg r₁]
    · push Not at h
      have hw : w = 0 := max_eq_left (le_of_lt h)
      rw [hw]; linarith [hΔ_mem.1]
  have hDw_le_a1 : Δ - w ≤ alpha r₁ := by
    have : Δ - alpha r₁ ≤ w := le_max_right _ _
    linarith
  have hcos_Dw : Real.cos (alpha r₁) ≤ Real.cos (Δ - w) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hDw_nonneg, le_trans hDw_le_a1 ha1_le_pi⟩
      ⟨alpha_nonneg r₁, ha1_le_pi⟩ hDw_le_a1
  set n : Vec2 := frameN r₀ η w
  have hn : ‖n‖ = 1 := norm_frameN hr₀ η w
  have hinner0 : 1 ≤ @inner ℝ Vec2 _ n r₀ := by
    have hr₀_eq : r₀ = ‖r₀‖ • frameN r₀ η 0 := by
      rw [frameN_zero, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr₀), one_smul]
    conv_rhs => rw [hr₀_eq]
    rw [inner_smul_right, inner_frameN_frameN hr₀ hη, sub_zero]
    have h1' : ‖r₀‖ * Real.cos (alpha r₀) = 1 := by
      rw [cos_alpha h0]; field_simp [norm_ne_zero_iff.mpr hr₀]
    nlinarith [norm_nonneg r₀]
  have hinner1 : 1 ≤ @inner ℝ Vec2 _ n r₁ := by
    have hr₁_eq : r₁ = ‖r₁‖ • frameN r₀ η Δ := by
      rw [hΔ_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr₁), one_smul]
    conv_rhs => rw [hr₁_eq]
    rw [inner_smul_right, inner_frameN_frameN hr₀ hη]
    have hcos_eq : Real.cos (w - Δ) = Real.cos (Δ - w) := by
      rw [← Real.cos_neg]; ring_nf
    rw [hcos_eq]
    have h1' : ‖r₁‖ * Real.cos (alpha r₁) = 1 := by
      rw [cos_alpha h1]; field_simp [norm_ne_zero_iff.mpr hr₁]
    nlinarith [norm_nonneg r₁]
  rcases hobs with ⟨t, ⟨ht0, ht1⟩, hlt⟩
  have hcomb_ge : 1 ≤ @inner ℝ Vec2 _ n ((1 - t) • r₀ + t • r₁) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  have hcs : @inner ℝ Vec2 _ n ((1 - t) • r₀ + t • r₁) ≤ ‖n‖ * ‖(1 - t) • r₀ + t • r₁‖ :=
    real_inner_le_norm n _
  rw [hn, one_mul] at hcs
  linarith

/-- Adding any nonnegative integer multiple `2πk` to an obstructed turn `Δ` preserves the
endpoint direction and strictly positive circular arc length. -/
lemma orientedTurn_add_winding {r₀ r₁ : Vec2} {η Δ : ℝ}
    (hη : η = 1 ∨ η = -1)
    (hΔ : frameN r₀ η Δ = (‖r₁‖)⁻¹ • r₁)
    (harc : alpha r₀ + alpha r₁ < Δ) (k : ℕ) :
    frameN r₀ η (Δ + 2 * Real.pi * k) = (‖r₁‖)⁻¹ • r₁ ∧
      alpha r₀ < (Δ + 2 * Real.pi * k) - alpha r₁ := by
  constructor
  · rw [frameN_add_nat_two_pi r₀ hη, hΔ]
  · have hk : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
    linarith

/-! ## 4. Reference Path Structure and Arclength Parametrization -/

/-- A bitangent-arc reference path `γ` from `r₀` to `r₁` around the unit disk with
orientation `η ∈ {1, -1}` and total turn `D` satisfying `α(r₀) < D - α(r₁)`. -/
structure RefPath where
  r₀ : Vec2
  r₁ : Vec2
  η : ℝ
  D : ℝ
  hη : η = 1 ∨ η = -1
  h0 : 1 ≤ ‖r₀‖
  h1 : 1 ≤ ‖r₁‖
  hD : frameN r₀ η D = (‖r₁‖)⁻¹ • r₁
  harc : alpha r₀ < D - alpha r₁

namespace RefPath

variable (γ : RefPath)

/-- Initial tangent arm length `ℓ₀ = armLen r₀`. -/
noncomputable def l0 : ℝ := armLen γ.r₀

/-- Circular arc length `L_arc = (D - α(r₁)) - α(r₀)`. -/
noncomputable def arcLen : ℝ := (γ.D - alpha γ.r₁) - alpha γ.r₀

/-- Final tangent arm length `ℓ₁ = armLen r₁`. -/
noncomputable def l1 : ℝ := armLen γ.r₁

/-- Total arclength `L = ℓ₀ + L_arc + ℓ₁`. -/
noncomputable def totalLen : ℝ := γ.l0 + γ.arcLen + γ.l1

lemma l0_nonneg : 0 ≤ γ.l0 := armLen_nonneg γ.r₀

lemma l1_nonneg : 0 ≤ γ.l1 := armLen_nonneg γ.r₁

lemma arcLen_pos : 0 < γ.arcLen := sub_pos.mpr γ.harc

lemma totalLen_pos : 0 < γ.totalLen := by
  unfold totalLen
  linarith [γ.l0_nonneg, γ.arcLen_pos, γ.l1_nonneg]

lemma r0_ne_zero : γ.r₀ ≠ 0 := ne_zero_of_one_le_norm γ.h0

lemma r1_ne_zero : γ.r₁ ≠ 0 := ne_zero_of_one_le_norm γ.h1

/-- Clamped frame angle along `γ`, constant on the two straight arms and linear on the arc. -/
noncomputable def angle (s : ℝ) : ℝ :=
  min (γ.D - alpha γ.r₁) (max (alpha γ.r₀) (alpha γ.r₀ + (s - γ.l0)))

/-- Unit tangent vector `e(s) = frameE r₀ η (angle s)`. -/
noncomputable def eVec (s : ℝ) : Vec2 :=
  frameE γ.r₀ γ.η (γ.angle s)

/-- Outward unit normal vector `n(s) = frameN r₀ η (angle s)`. -/
noncomputable def nVec (s : ℝ) : Vec2 :=
  frameN γ.r₀ γ.η (γ.angle s)

/-- Piecewise `C¹` arclength parametrization `γ(s)` of the reference path. -/
noncomputable def pos (s : ℝ) : Vec2 :=
  if s ≤ γ.l0 then
    γ.r₀ + s • frameE γ.r₀ γ.η (alpha γ.r₀)
  else if s ≤ γ.l0 + γ.arcLen then
    frameN γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0))
  else
    frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
      (s - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)

lemma angle_of_le_l0 {s : ℝ} (hs : s ≤ γ.l0) : γ.angle s = alpha γ.r₀ := by
  unfold angle
  have h1 : max (alpha γ.r₀) (alpha γ.r₀ + (s - γ.l0)) = alpha γ.r₀ :=
    max_eq_left (by linarith)
  rw [h1]
  exact min_eq_right (le_of_lt γ.harc)

lemma angle_of_mem_arc {s : ℝ} (hs1 : γ.l0 ≤ s) (hs2 : s ≤ γ.l0 + γ.arcLen) :
    γ.angle s = alpha γ.r₀ + (s - γ.l0) := by
  unfold angle
  have h1 : max (alpha γ.r₀) (alpha γ.r₀ + (s - γ.l0)) = alpha γ.r₀ + (s - γ.l0) :=
    max_eq_right (by linarith)
  rw [h1]
  have h2 : alpha γ.r₀ + (s - γ.l0) ≤ γ.D - alpha γ.r₁ := by
    unfold arcLen at hs2; linarith
  exact min_eq_right h2

lemma angle_of_ge_arc_end {s : ℝ} (hs : γ.l0 + γ.arcLen ≤ s) :
    γ.angle s = γ.D - alpha γ.r₁ := by
  unfold angle
  have h1 : alpha γ.r₀ ≤ alpha γ.r₀ + (s - γ.l0) := by linarith [γ.arcLen_pos]
  rw [max_eq_right h1]
  have h2 : γ.D - alpha γ.r₁ ≤ alpha γ.r₀ + (s - γ.l0) := by
    unfold arcLen at hs; linarith
  exact min_eq_left h2

lemma pos_zero : γ.pos 0 = γ.r₀ := by
  simp [pos, γ.l0_nonneg]

lemma pos_l0 : γ.pos γ.l0 = frameN γ.r₀ γ.η (alpha γ.r₀) := by
  simp only [pos, le_refl, ↓reduceIte]
  exact r0_add_armLen_frameE γ.h0 γ.hη

lemma pos_arc_end : γ.pos (γ.l0 + γ.arcLen) = frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
  have hnot : ¬ (γ.l0 + γ.arcLen ≤ γ.l0) := by linarith [γ.arcLen_pos]
  simp only [pos, hnot, le_refl, ↓reduceIte]
  congr 1
  unfold arcLen; ring

lemma pos_totalLen : γ.pos γ.totalLen = γ.r₁ := by
  by_cases hl1 : γ.l1 = 0
  · have htot : γ.totalLen = γ.l0 + γ.arcLen := by unfold totalLen; linarith
    rw [htot, γ.pos_arc_end]
    have hend := frameN_add_armLen_frameE_end γ.h1 γ.hη γ.hD
    have : armLen γ.r₁ = 0 := hl1
    rw [this, zero_smul, add_zero] at hend
    exact hend
  · have hl1_pos : 0 < γ.l1 := lt_of_le_of_ne γ.l1_nonneg (Ne.symm hl1)
    have hnot1 : ¬ (γ.totalLen ≤ γ.l0) := by unfold totalLen; linarith [γ.arcLen_pos]
    have hnot2 : ¬ (γ.totalLen ≤ γ.l0 + γ.arcLen) := by unfold totalLen; linarith
    simp only [pos, hnot1, hnot2, ↓reduceIte]
    have hdiff : γ.totalLen - (γ.l0 + γ.arcLen) = armLen γ.r₁ := by
      unfold totalLen l1; ring
    rw [hdiff]
    exact frameN_add_armLen_frameE_end γ.h1 γ.hη γ.hD

lemma norm_eVec (s : ℝ) : ‖γ.eVec s‖ = 1 :=
  norm_frameE γ.r0_ne_zero γ.hη (γ.angle s)

lemma norm_nVec (s : ℝ) : ‖γ.nVec s‖ = 1 :=
  norm_frameN γ.r0_ne_zero γ.η (γ.angle s)

lemma inner_nVec_eVec (s : ℝ) : @inner ℝ Vec2 _ (γ.nVec s) (γ.eVec s) = 0 :=
  inner_frameN_frameE γ.r₀ γ.η (γ.angle s)

lemma continuous_angle : Continuous γ.angle := by
  unfold angle
  exact continuous_const.min (continuous_const.max (continuous_const.add (continuous_id.sub continuous_const)))

lemma continuous_frameN (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    Continuous (frameN r₀ η) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_frameN r₀ hη w).continuousAt

lemma continuous_frameE (r₀ : Vec2) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    Continuous (frameE r₀ η) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_frameE r₀ hη w).continuousAt

lemma continuous_nVec : Continuous γ.nVec :=
  (continuous_frameN γ.r₀ γ.hη).comp γ.continuous_angle

lemma continuous_eVec : Continuous γ.eVec :=
  (continuous_frameE γ.r₀ γ.hη).comp γ.continuous_angle

private lemma hasDerivAt_arm0 (s : ℝ) :
    HasDerivAt (fun t => γ.r₀ + t • frameE γ.r₀ γ.η (alpha γ.r₀))
      (frameE γ.r₀ γ.η (alpha γ.r₀)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t • frameE γ.r₀ γ.η (alpha γ.r₀))
      ((1 : ℝ) • frameE γ.r₀ γ.η (alpha γ.r₀)) s :=
    (hasDerivAt_id s).smul_const _
  simpa using h1.const_add γ.r₀

private lemma hasDerivAt_arc (s : ℝ) :
    HasDerivAt (fun t => frameN γ.r₀ γ.η (alpha γ.r₀ + (t - γ.l0)))
      (frameE γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0))) s := by
  have hlin : HasDerivAt (fun t : ℝ => alpha γ.r₀ + (t - γ.l0)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const γ.l0).const_add (alpha γ.r₀)
  have hcomp := (hasDerivAt_frameN γ.r₀ γ.hη (alpha γ.r₀ + (s - γ.l0))).scomp s hlin
  simpa only [Function.comp_def, one_smul] using hcomp

private lemma hasDerivAt_arm1 (s : ℝ) :
    HasDerivAt
      (fun t => frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
        (t - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
      (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) s := by
  have h1 : HasDerivAt
      (fun t : ℝ => (t - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
      ((1 : ℝ) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)) s :=
    ((hasDerivAt_id s).sub_const (γ.l0 + γ.arcLen)).smul_const _
  simpa using h1.const_add (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁))

lemma hasDerivAt_pos (s : ℝ) : HasDerivAt γ.pos (γ.eVec s) s := by
  by_cases h1 : s < γ.l0
  · have hev : γ.pos =ᶠ[𝓝 s] fun t => γ.r₀ + t • frameE γ.r₀ γ.η (alpha γ.r₀) := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      have hle : t ≤ γ.l0 := le_of_lt (mem_Iio.mp ht)
      simp [pos, hle]
    have he : γ.eVec s = frameE γ.r₀ γ.η (alpha γ.r₀) := by
      unfold eVec; rw [γ.angle_of_le_l0 (le_of_lt h1)]
    rw [he]
    exact (γ.hasDerivAt_arm0 s).congr_of_eventuallyEq hev
  · by_cases h2 : s = γ.l0
    · subst h2
      have he : γ.eVec γ.l0 = frameE γ.r₀ γ.η (alpha γ.r₀) := by
        unfold eVec; rw [γ.angle_of_le_l0 (le_refl _)]
      rw [he]
      have hleft : HasDerivWithinAt γ.pos (frameE γ.r₀ γ.η (alpha γ.r₀)) (Iic γ.l0) γ.l0 := by
        have hEq : EqOn γ.pos (fun t => γ.r₀ + t • frameE γ.r₀ γ.η (alpha γ.r₀)) (Iic γ.l0) := by
          intro t ht
          have hle : t ≤ γ.l0 := mem_Iic.mp ht
          simp [pos, hle]
        exact (γ.hasDerivAt_arm0 γ.l0).hasDerivWithinAt.congr hEq (hEq self_mem_Iic)
      have hright : HasDerivWithinAt γ.pos (frameE γ.r₀ γ.η (alpha γ.r₀)) (Ici γ.l0) γ.l0 := by
        have hnhds : Icc γ.l0 (γ.l0 + γ.arcLen) ∈ 𝓝[≥] γ.l0 :=
          Icc_mem_nhdsGE (by linarith [γ.arcLen_pos])
        have hev : γ.pos =ᶠ[𝓝[≥] γ.l0] fun t => frameN γ.r₀ γ.η (alpha γ.r₀ + (t - γ.l0)) := by
          filter_upwards [hnhds] with t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · simp [γ.pos_l0]
          · have hnot : ¬ (t ≤ γ.l0) := not_le.mpr hlt
            simp [pos, hnot, ht.2]
        have hval : γ.pos γ.l0 = frameN γ.r₀ γ.η (alpha γ.r₀ + (γ.l0 - γ.l0)) := by
          simp [γ.pos_l0]
        have hd := (γ.hasDerivAt_arc γ.l0).hasDerivWithinAt (s := Ici γ.l0)
        have hd' : HasDerivWithinAt (fun t => frameN γ.r₀ γ.η (alpha γ.r₀ + (t - γ.l0)))
            (frameE γ.r₀ γ.η (alpha γ.r₀)) (Ici γ.l0) γ.l0 := by
          simpa using hd
        exact hd'.congr_of_eventuallyEq hev hval
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := γ.l0)]
      exact hleft.union hright
    · have hs_gt : γ.l0 < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : s < γ.l0 + γ.arcLen
      · have hev : γ.pos =ᶠ[𝓝 s] fun t => frameN γ.r₀ γ.η (alpha γ.r₀ + (t - γ.l0)) := by
          filter_upwards [Ioo_mem_nhds hs_gt h3] with t ht
          have hnot : ¬ (t ≤ γ.l0) := not_le.mpr ht.1
          have hle : t ≤ γ.l0 + γ.arcLen := le_of_lt ht.2
          simp [pos, hnot, hle]
        have he : γ.eVec s = frameE γ.r₀ γ.η (alpha γ.r₀ + (s - γ.l0)) := by
          unfold eVec; rw [γ.angle_of_mem_arc (le_of_lt hs_gt) (le_of_lt h3)]
        rw [he]
        exact (γ.hasDerivAt_arc s).congr_of_eventuallyEq hev
      · by_cases h4 : s = γ.l0 + γ.arcLen
        · subst h4
          have he : γ.eVec (γ.l0 + γ.arcLen) = frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
            unfold eVec; rw [γ.angle_of_ge_arc_end (le_refl _)]
          rw [he]
          have hleft : HasDerivWithinAt γ.pos (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
              (Iic (γ.l0 + γ.arcLen)) (γ.l0 + γ.arcLen) := by
            have hnhds : Icc γ.l0 (γ.l0 + γ.arcLen) ∈ 𝓝[≤] (γ.l0 + γ.arcLen) :=
              Icc_mem_nhdsLE (by linarith [γ.arcLen_pos])
            have hev : γ.pos =ᶠ[𝓝[≤] (γ.l0 + γ.arcLen)]
                fun t => frameN γ.r₀ γ.η (alpha γ.r₀ + (t - γ.l0)) := by
              filter_upwards [hnhds] with t ht
              rcases eq_or_lt_of_le ht.1 with rfl | hlt
              · simp [γ.pos_l0]
              · have hnot : ¬ (t ≤ γ.l0) := not_le.mpr hlt
                simp [pos, hnot, ht.2]
            have hval : γ.pos (γ.l0 + γ.arcLen) =
                frameN γ.r₀ γ.η (alpha γ.r₀ + ((γ.l0 + γ.arcLen) - γ.l0)) := by
              rw [γ.pos_arc_end]; congr 1; unfold arcLen; ring
            have hd := (γ.hasDerivAt_arc (γ.l0 + γ.arcLen)).hasDerivWithinAt
              (s := Iic (γ.l0 + γ.arcLen))
            have harg : alpha γ.r₀ + ((γ.l0 + γ.arcLen) - γ.l0) = γ.D - alpha γ.r₁ := by
              unfold arcLen; ring
            rw [harg] at hd
            exact hd.congr_of_eventuallyEq hev hval
          have hright : HasDerivWithinAt γ.pos (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
              (Ici (γ.l0 + γ.arcLen)) (γ.l0 + γ.arcLen) := by
            have hEq : EqOn γ.pos
                (fun t => frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
                  (t - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
                (Ici (γ.l0 + γ.arcLen)) := by
              intro t ht
              have hge : γ.l0 + γ.arcLen ≤ t := mem_Ici.mp ht
              rcases eq_or_lt_of_le hge with rfl | hlt
              · simp [γ.pos_arc_end]
              · have hnot1 : ¬ (t ≤ γ.l0) := by linarith [γ.arcLen_pos]
                have hnot2 : ¬ (t ≤ γ.l0 + γ.arcLen) := not_le.mpr hlt
                simp [pos, hnot1, hnot2]
            exact (γ.hasDerivAt_arm1 (γ.l0 + γ.arcLen)).hasDerivWithinAt.congr hEq
              (hEq self_mem_Ici)
          rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := γ.l0 + γ.arcLen)]
          exact hleft.union hright
        · have hs_gt2 : γ.l0 + γ.arcLen < s := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hev : γ.pos =ᶠ[𝓝 s]
              fun t => frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
                (t - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
            filter_upwards [Ioi_mem_nhds hs_gt2] with t ht
            have hgt : γ.l0 + γ.arcLen < t := mem_Ioi.mp ht
            have hnot1 : ¬ (t ≤ γ.l0) := by linarith [γ.arcLen_pos]
            have hnot2 : ¬ (t ≤ γ.l0 + γ.arcLen) := not_le.mpr hgt
            simp [pos, hnot1, hnot2]
          have he : γ.eVec s = frameE γ.r₀ γ.η (γ.D - alpha γ.r₁) := by
            unfold eVec; rw [γ.angle_of_ge_arc_end (le_of_lt hs_gt2)]
          rw [he]
          exact (γ.hasDerivAt_arm1 s).congr_of_eventuallyEq hev

lemma continuous_pos : Continuous γ.pos :=
  continuous_iff_continuousAt.mpr fun s => (γ.hasDerivAt_pos s).continuousAt

lemma norm_pos_ge_one (s : ℝ) (_hs : s ∈ Set.Icc 0 γ.totalLen) : 1 ≤ ‖γ.pos s‖ := by
  unfold pos
  split_ifs with h1 h2
  · have hrew : γ.r₀ + s • frameE γ.r₀ γ.η (alpha γ.r₀) =
        frameN γ.r₀ γ.η (alpha γ.r₀) + (s - γ.l0) • frameE γ.r₀ γ.η (alpha γ.r₀) := by
      have hid := r0_add_armLen_frameE γ.h0 γ.hη
      rw [← hid, l0, add_assoc, ← add_smul]
      congr 2; ring
    rw [hrew]
    have hsq : ‖frameN γ.r₀ γ.η (alpha γ.r₀) + (s - γ.l0) • frameE γ.r₀ γ.η (alpha γ.r₀)‖ ^ 2 =
        1 + (s - γ.l0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hn := norm_frameN γ.r0_ne_zero γ.η (alpha γ.r₀)
      have he := norm_frameE γ.r0_ne_zero γ.hη (alpha γ.r₀)
      have horth := inner_frameN_frameE γ.r₀ γ.η (alpha γ.r₀)
      have horth' : @inner ℝ Vec2 _ (frameE γ.r₀ γ.η (alpha γ.r₀))
          (frameN γ.r₀ γ.η (alpha γ.r₀)) = 0 := by rw [real_inner_comm]; exact horth
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, he, horth, horth']
      ring
    nlinarith [norm_nonneg (frameN γ.r₀ γ.η (alpha γ.r₀) +
      (s - γ.l0) • frameE γ.r₀ γ.η (alpha γ.r₀)), sq_nonneg (s - γ.l0)]
  · rw [norm_frameN γ.r0_ne_zero]
  · have hsq : ‖frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
        (s - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)‖ ^ 2 =
        1 + (s - (γ.l0 + γ.arcLen)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hn := norm_frameN γ.r0_ne_zero γ.η (γ.D - alpha γ.r₁)
      have he := norm_frameE γ.r0_ne_zero γ.hη (γ.D - alpha γ.r₁)
      have horth := inner_frameN_frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)
      have horth' : @inner ℝ Vec2 _ (frameE γ.r₀ γ.η (γ.D - alpha γ.r₁))
          (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁)) = 0 := by rw [real_inner_comm]; exact horth
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, he, horth, horth']
      ring
    nlinarith [norm_nonneg (frameN γ.r₀ γ.η (γ.D - alpha γ.r₁) +
      (s - (γ.l0 + γ.arcLen)) • frameE γ.r₀ γ.η (γ.D - alpha γ.r₁)),
      sq_nonneg (s - (γ.l0 + γ.arcLen))]

lemma pos_eq_integral (s : ℝ) : γ.pos s = γ.r₀ + ∫ u in (0 : ℝ)..s, γ.eVec u := by
  have hint : IntervalIntegrable γ.eVec volume 0 s := γ.continuous_eVec.intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => γ.hasDerivAt_pos u) hint
  rw [γ.pos_zero] at hftc
  rw [hftc]
  abel

/-- The unit normals `frameN r₀ η w` for `w ∈ [α(r₀), D - α(r₁)]` span `ℝ²`. -/
lemma nVec_spans :
    ∀ v : Vec2,
      (∀ w ∈ Set.Icc (alpha γ.r₀) (γ.D - alpha γ.r₁),
        @inner ℝ Vec2 _ v (frameN γ.r₀ γ.η w) = 0) →
      v = 0 := by
  intro v hv
  set a := alpha γ.r₀
  set b := γ.D - alpha γ.r₁
  have hab : a < b := γ.harc
  let w₀ := (a + b) / 2
  have hw₀_mem : w₀ ∈ Ioo a b := ⟨by change a < (a + b) / 2; linarith,
    by change (a + b) / 2 < b; linarith⟩
  have hN0 : @inner ℝ Vec2 _ v (frameN γ.r₀ γ.η w₀) = 0 :=
    hv w₀ ⟨le_of_lt hw₀_mem.1, le_of_lt hw₀_mem.2⟩
  -- Differentiate w ↦ ⟪v, frameN r₀ η w⟫ at w₀
  let L : Vec2 →L[ℝ] ℝ := innerSL ℝ v
  have hd1 : HasDerivAt (fun w => @inner ℝ Vec2 _ v (frameN γ.r₀ γ.η w))
      (@inner ℝ Vec2 _ v (frameE γ.r₀ γ.η w₀)) w₀ :=
    L.hasFDerivAt.comp_hasDerivAt w₀ (hasDerivAt_frameN γ.r₀ γ.hη w₀)
  have hev : (fun w => @inner ℝ Vec2 _ v (frameN γ.r₀ γ.η w)) =ᶠ[𝓝 w₀] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hw₀_mem.1 hw₀_mem.2] with w hw
    exact hv w ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hd0 : HasDerivAt (fun w => @inner ℝ Vec2 _ v (frameN γ.r₀ γ.η w)) 0 w₀ :=
    (hasDerivAt_const w₀ (0 : ℝ)).congr_of_eventuallyEq hev
  have hE0 : @inner ℝ Vec2 _ v (frameE γ.r₀ γ.η w₀) = 0 := hd1.unique hd0
  have hdecomp := orthonormal_decomp
    (norm_frameN γ.r0_ne_zero γ.η w₀)
    (norm_frameE γ.r0_ne_zero γ.hη w₀)
    (inner_frameN_frameE γ.r₀ γ.η w₀) v
  rw [hN0, hE0, zero_smul, zero_smul, add_zero] at hdecomp
  exact hdecomp

end RefPath

end F7A
