import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Basic 2D Euclidean Geometry for F7A

Defines the 2D Euclidean plane `Vec2 := EuclideanSpace ℝ (Fin 2)`, coordinate constructors,
the quarter-turn operator `J`, planar rotations `rot`, the 2D determinant `det2`,
and fundamental algebraic, metric, and derivative identities.
-/

namespace F7A

/-- The Euclidean plane `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a 2D Euclidean vector from coordinates `(x, y)`. -/
noncomputable def vec2 (x y : ℝ) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] lemma vec2_zero_coord (x y : ℝ) : (vec2 x y) 0 = x := rfl
@[simp] lemma vec2_one_coord (x y : ℝ) : (vec2 x y) 1 = y := rfl

lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma vec2_eta (v : Vec2) : vec2 (v 0) (v 1) = v :=
  vec2_ext rfl rfl

@[simp] lemma vec2_zero : vec2 0 0 = (0 : Vec2) :=
  vec2_ext rfl rfl

@[simp] lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) :=
  vec2_ext rfl rfl

@[simp] lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) :=
  vec2_ext rfl rfl

@[simp] lemma vec2_neg (x y : ℝ) :
    -vec2 x y = vec2 (-x) (-y) :=
  vec2_ext rfl rfl

@[simp] lemma vec2_smul (c x y : ℝ) :
    c • vec2 x y = vec2 (c * x) (c * y) :=
  vec2_ext rfl rfl

lemma inner_vec2 (u v : Vec2) :
    @inner ℝ Vec2 _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_sq_vec2 (u : Vec2) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]
  ring

lemma norm_vec2 (u : Vec2) :
    ‖u‖ = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [← norm_sq_vec2, Real.sqrt_sq (norm_nonneg u)]

/-- Counterclockwise 90-degree rotation `J(x, y) = (-y, x)`. -/
noncomputable def J (v : Vec2) : Vec2 :=
  vec2 (-v 1) (v 0)

@[simp] lemma J_zero_coord (v : Vec2) : (J v) 0 = -v 1 := rfl
@[simp] lemma J_one_coord (v : Vec2) : (J v) 1 = v 0 := rfl

@[simp] lemma J_zero : J 0 = 0 := vec2_ext (by simp) (by simp)
@[simp] lemma J_add (u v : Vec2) : J (u + v) = J u + J v :=
  vec2_ext (by simp [J]; ring) (by simp [J])
@[simp] lemma J_sub (u v : Vec2) : J (u - v) = J u - J v :=
  vec2_ext (by simp [J]; ring) (by simp [J])
@[simp] lemma J_neg (v : Vec2) : J (-v) = -J v :=
  vec2_ext (by simp [J]) (by simp [J])
@[simp] lemma J_smul (c : ℝ) (v : Vec2) : J (c • v) = c • J v :=
  vec2_ext (by simp [J]) (by simp [J])
@[simp] lemma J_J (v : Vec2) : J (J v) = -v :=
  vec2_ext (by simp [J]) (by simp [J])

lemma inner_J_self (v : Vec2) : @inner ℝ Vec2 _ (J v) v = 0 := by
  rw [inner_vec2]; simp [J]; ring

lemma inner_self_J (v : Vec2) : @inner ℝ Vec2 _ v (J v) = 0 := by
  rw [real_inner_comm, inner_J_self]

lemma inner_J_J (u v : Vec2) : @inner ℝ Vec2 _ (J u) (J v) = @inner ℝ Vec2 _ u v := by
  rw [inner_vec2, inner_vec2]; simp [J]; ring

lemma norm_J (v : Vec2) : ‖J v‖ = ‖v‖ := by
  rw [norm_vec2, norm_vec2]; simp [J]; ring_nf

/-- `J` as a continuous linear map. -/
noncomputable def JCLM : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := J
      map_add' := J_add
      map_smul' := fun c v => J_smul c v }

@[simp] lemma JCLM_apply (v : Vec2) : JCLM v = J v := rfl

/-- 2D determinant `det2 u v = u₀ v₁ - u₁ v₀ = ⟪J u, v⟫`. -/
noncomputable def det2 (u v : Vec2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

lemma det2_eq_inner_J (u v : Vec2) : det2 u v = @inner ℝ Vec2 _ (J u) v := by
  rw [det2, inner_vec2]; simp [J]; ring

lemma det2_antisymm (u v : Vec2) : det2 u v = -det2 v u := by
  unfold det2; ring

lemma det2_self (u : Vec2) : det2 u u = 0 := by
  unfold det2; ring

/-- Counterclockwise rotation by angle `θ`. -/
noncomputable def rot (θ : ℝ) (v : Vec2) : Vec2 :=
  Real.cos θ • v + Real.sin θ • J v

lemma rot_zero (v : Vec2) : rot 0 v = v := by
  simp [rot]

lemma rot_add (θ₁ θ₂ : ℝ) (v : Vec2) : rot (θ₁ + θ₂) v = rot θ₁ (rot θ₂ v) := by
  apply vec2_ext <;> simp [rot, J, Real.cos_add, Real.sin_add] <;> ring

lemma rot_neg (θ : ℝ) (v : Vec2) : rot (-θ) (rot θ v) = v := by
  rw [← rot_add, neg_add_cancel, rot_zero]

lemma rot_smul (θ c : ℝ) (v : Vec2) : rot θ (c • v) = c • rot θ v := by
  apply vec2_ext <;> simp [rot, J] <;> ring

lemma rot_add_vec (θ : ℝ) (u v : Vec2) : rot θ (u + v) = rot θ u + rot θ v := by
  apply vec2_ext <;> simp [rot, J] <;> ring

lemma rot_J (θ : ℝ) (v : Vec2) : rot θ (J v) = J (rot θ v) := by
  apply vec2_ext <;> simp [rot, J] <;> ring

lemma norm_rot (θ : ℝ) (v : Vec2) : ‖rot θ v‖ = ‖v‖ := by
  have hsq : ‖rot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec2, norm_sq_vec2]
    simp [rot, J]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (rot θ v), norm_nonneg v]

lemma inner_rot_rot (θ : ℝ) (u v : Vec2) :
    @inner ℝ Vec2 _ (rot θ u) (rot θ v) = @inner ℝ Vec2 _ u v := by
  rw [inner_vec2, inner_vec2]
  simp [rot, J]
  have hcs := Real.sin_sq_add_cos_sq θ
  have h : (Real.cos θ * u 0 + -(Real.sin θ * u 1)) * (Real.cos θ * v 0 + -(Real.sin θ * v 1)) +
      (Real.cos θ * u 1 + Real.sin θ * u 0) * (Real.cos θ * v 1 + Real.sin θ * v 0) =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (u 0 * v 0 + u 1 * v 1) := by ring
  rw [h, hcs, one_mul]

lemma hasDerivAt_rot (θ : ℝ) (v : Vec2) :
    HasDerivAt (fun t => rot t v) (J (rot θ v)) θ := by
  have h1 : HasDerivAt (fun t => Real.cos t • v) ((-Real.sin θ) • v) θ :=
    (Real.hasDerivAt_cos θ).smul_const v
  have h2 : HasDerivAt (fun t => Real.sin t • J v) (Real.cos θ • J v) θ :=
    (Real.hasDerivAt_sin θ).smul_const (J v)
  have h3 : HasDerivAt (fun t => Real.cos t • v + Real.sin t • J v)
      ((-Real.sin θ) • v + Real.cos θ • J v) θ := h1.add h2
  have hJ : J (rot θ v) = (-Real.sin θ) • v + Real.cos θ • J v := by
    apply vec2_ext <;> simp [rot, J] <;> ring
  rw [hJ]
  exact h3

/-- Orthonormal expansion in 2D: if `‖e‖ = 1`, `‖n‖ = 1`, `⟪e, n⟫ = 0`,
then any `u : Vec2` equals `⟪u, e⟫ • e + ⟪u, n⟫ • n`. -/
lemma orthonormal_decomp {e n : Vec2} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (horth : @inner ℝ Vec2 _ e n = 0) (u : Vec2) :
    u = @inner ℝ Vec2 _ u e • e + @inner ℝ Vec2 _ u n • n := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := norm_sq_vec2 e; rw [he] at this; linarith
  have hn2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have := norm_sq_vec2 n; rw [hn] at this; linarith
  have h0 : e 0 * n 0 + e 1 * n 1 = 0 := by
    rw [← inner_vec2]; exact horth
  -- Notice n = ± J e
  have hdet_sq : (e 0 * n 1 - e 1 * n 0) ^ 2 = 1 := by
    have : (e 0 * n 1 - e 1 * n 0) ^ 2 + (e 0 * n 0 + e 1 * n 1) ^ 2 =
        (e 0 ^ 2 + e 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by ring
    rw [h0, he2, hn2] at this; linarith
  have hdet : e 0 * n 1 - e 1 * n 0 = 1 ∨ e 0 * n 1 - e 1 * n 0 = -1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> [left; right] <;> exact h
  rcases hdet with hd | hd
  · have hn0 : n 0 = -e 1 := by
      have : n 0 = n 0 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
      have : n 0 * e 0 ^ 2 + n 0 * e 1 ^ 2 = e 0 * (e 0 * n 0 + e 1 * n 1) - e 1 * (e 0 * n 1 - e 1 * n 0) := by ring
      rw [h0, hd] at this; linarith
    have hn1 : n 1 = e 0 := by
      have : n 1 = n 1 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
      have : n 1 * e 0 ^ 2 + n 1 * e 1 ^ 2 = e 1 * (e 0 * n 0 + e 1 * n 1) + e 0 * (e 0 * n 1 - e 1 * n 0) := by ring
      rw [h0, hd] at this; linarith
    apply vec2_ext <;> simp [inner_vec2, hn0, hn1]
    · calc u 0 = u 0 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
        _ = _ := by ring
    · calc u 1 = u 1 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
        _ = _ := by ring
  · have hn0 : n 0 = e 1 := by
      have : n 0 = n 0 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
      have : n 0 * e 0 ^ 2 + n 0 * e 1 ^ 2 = e 0 * (e 0 * n 0 + e 1 * n 1) - e 1 * (e 0 * n 1 - e 1 * n 0) := by ring
      rw [h0, hd] at this; linarith
    have hn1 : n 1 = -e 0 := by
      have : n 1 = n 1 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
      have : n 1 * e 0 ^ 2 + n 1 * e 1 ^ 2 = e 1 * (e 0 * n 0 + e 1 * n 1) + e 0 * (e 0 * n 1 - e 1 * n 0) := by ring
      rw [h0, hd] at this; linarith
    apply vec2_ext <;> simp [inner_vec2, hn0, hn1]
    · calc u 0 = u 0 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
        _ = _ := by ring
    · calc u 1 = u 1 * (e 0 ^ 2 + e 1 ^ 2) := by rw [he2, mul_one]
        _ = _ := by ring

lemma norm_sq_orthonormal_decomp {e n : Vec2} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (horth : @inner ℝ Vec2 _ e n = 0) (u : Vec2) :
    ‖u‖ ^ 2 = (@inner ℝ Vec2 _ u e) ^ 2 + (@inner ℝ Vec2 _ u n) ^ 2 := by
  conv_lhs => rw [orthonormal_decomp he hn horth u]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have horth' : @inner ℝ Vec2 _ n e = 0 := by rw [real_inner_comm]; exact horth
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he, hn, horth, horth']
  ring

/-- Unit vector `e` and its signed normal `n = η • J e` satisfy `‖n‖ = 1` and `⟪e, n⟫ = 0`. -/
lemma norm_signed_J (η : ℝ) (hη : η = 1 ∨ η = -1) (v : Vec2) :
    ‖η • J v‖ = ‖v‖ := by
  rw [norm_smul, norm_J]
  rcases hη with rfl | rfl <;> simp

lemma inner_self_signed_J (η : ℝ) (v : Vec2) :
    @inner ℝ Vec2 _ v (η • J v) = 0 := by
  rw [inner_smul_right, inner_self_J, mul_zero]

/-- Closed unit disk `D̄ = {p ∈ ℝ² : ‖p‖ ≤ 1}`. -/
noncomputable def closedUnitDisk : Set Vec2 := Metric.closedBall 0 1

lemma mem_closedUnitDisk_iff {p : Vec2} : p ∈ closedUnitDisk ↔ ‖p‖ ≤ 1 := by
  simp [closedUnitDisk, Metric.mem_closedBall, dist_zero_right]

lemma compact_closedUnitDisk : IsCompact closedUnitDisk :=
  isCompact_closedBall 0 1

lemma convex_closedUnitDisk : Convex ℝ closedUnitDisk :=
  convex_closedBall 0 1

end F7A
