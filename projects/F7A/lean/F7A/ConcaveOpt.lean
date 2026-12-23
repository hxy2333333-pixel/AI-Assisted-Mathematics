import F7A.PointwiseSupport
import F7A.ReferencePath
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Concave Dual Optimization on the Closed Unit Disk

Formalizes Section 3 of F7A:
- Dual objective `H_obj M γ p = ⟪p, M⟫ + ∫₀^L f_p(e(s)) ds` and gradient integral
  `U_vec γ p = ∫₀^L (⟪p, n(s)⟫ / f_p(e(s))) n(s) ds`.
- Continuity and strict concavity of `H_obj M γ` on `closedUnitDisk`, yielding a unique
  maximizer `existsUnique_maximizer_H_obj`.
- Boundary singularity exclusion (`maximizer_fp_pos`, `maximizer_fp_pos_uniform`): at the
  maximizer `p`, `f_p(e(s)) > 0` uniformly along `γ`.
- Directional derivatives (`hasDerivAt_H_alt`) and first-order optimality conditions in the
  interior (`maximizer_interior_first_order`) and on the boundary
  (`maximizer_boundary_first_order`).
-/

open MeasureTheory Set Filter Topology

namespace F7A

/-! ## 1. Dual Objective and Gradient Integral -/

/-- Dual objective `H(p) = ⟪p, M⟫ + ∫₀^L f_p(e(s)) ds`. -/
noncomputable def H_obj (M : Vec2) (γ : RefPath) (p : Vec2) : ℝ :=
  @inner ℝ Vec2 _ p M + ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)

/-- Gradient integral `U(p) = ∫₀^L (⟪p, n(s)⟫ / f_p(e(s))) • n(s) ds`. -/
noncomputable def U_vec (γ : RefPath) (p : Vec2) : Vec2 :=
  ∫ s in (0 : ℝ)..γ.totalLen,
    ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s

lemma fp_eVec_eq_sqrt (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    fp p (γ.eVec s) = Real.sqrt (1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2) :=
  fp_unit_eq_sqrt_one_sub_sq hp (γ.norm_eVec s) (γ.norm_nVec s)
    (by rw [real_inner_comm]; exact γ.inner_nVec_eVec s)

lemma abs_inner_nVec_le_one (γ : RefPath) {p : Vec2} (hp : ‖p‖ ≤ 1) (s : ℝ) :
    |@inner ℝ Vec2 _ p (γ.nVec s)| ≤ 1 := by
  calc |@inner ℝ Vec2 _ p (γ.nVec s)| ≤ ‖p‖ * ‖γ.nVec s‖ := abs_real_inner_le_norm p (γ.nVec s)
    _ ≤ 1 * 1 := by rw [γ.norm_nVec s]; linarith
    _ = 1 := one_mul 1

/-! ## 2. Continuity, Strict Concavity, and Unique Maximizer -/

/-- The dual objective `H_obj M γ` is continuous on `ℝ²`. -/
theorem continuous_H_obj (M : Vec2) (γ : RefPath) : Continuous (H_obj M γ) := by
  have h1 : Continuous (fun p : Vec2 => @inner ℝ Vec2 _ p M) :=
    continuous_id.inner continuous_const
  have h2 : Continuous (fun p : Vec2 => ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) := by
    have hle : (0 : ℝ) ≤ γ.totalLen := le_of_lt γ.totalLen_pos
    have h_eq : (fun p : Vec2 => ∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) =
        (fun p : Vec2 => ∫ s in Ioc (0 : ℝ) γ.totalLen, fp p (γ.eVec s)) := by
      ext p
      exact intervalIntegral.integral_of_le hle
    rw [h_eq, continuous_iff_continuousAt]
    intro p₀
    set C : ℝ := Real.sqrt (1 + (‖p₀‖ + 1) ^ 2)
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ => C) ?_ ?_ ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p _
      exact ((continuous_fp_right p).comp γ.continuous_eVec).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (fp_nonneg p (γ.eVec s))]
      have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by
        have hdist : ‖p - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
        have htri := norm_add_le (p - p₀) p₀
        have hsub : (p - p₀) + p₀ = p := sub_add_cancel p p₀
        rw [hsub] at htri
        linarith
      have hcs : (@inner ℝ Vec2 _ p (γ.eVec s)) ^ 2 ≤ ‖p‖ ^ 2 := by
        have h1' := abs_real_inner_le_norm p (γ.eVec s)
        rw [γ.norm_eVec s, mul_one] at h1'
        have h2' := pow_le_pow_left₀ (abs_nonneg _) h1' 2
        rwa [sq_abs] at h2'
      unfold fp
      rw [γ.norm_eVec s, one_pow, mul_one]
      apply Real.sqrt_le_sqrt
      nlinarith [norm_nonneg p, norm_nonneg p₀]
    · exact integrableOn_const (by simp)
    · filter_upwards with s
      exact (continuous_fp_left (γ.eVec s)).continuousAt
  exact h1.add h2

/-- Elementary 1D concavity of `x ↦ √(1 - x²)` on `[-1, 1]`. -/
private lemma sqrt_one_sub_sq_concave {x y a b : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2) ≤
      Real.sqrt (1 - (a * x + b * y) ^ 2) := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
  set sx := Real.sqrt (1 - x ^ 2)
  set sy := Real.sqrt (1 - y ^ 2)
  have hsx_sq : sx ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hsy_sq : sy ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hlhs_nonneg : 0 ≤ a * sx + b * sy := by positivity
  have hcs : x * y + sx * sy ≤ 1 := by
    have hid : (x * y + sx * sy) ^ 2 + (x * sy - y * sx) ^ 2 =
        (x ^ 2 + sx ^ 2) * (y ^ 2 + sy ^ 2) := by ring
    rw [hsx_sq, hsy_sq] at hid
    have h1 : (x * y + sx * sy) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x * sy - y * sx)]
    nlinarith
  have hdiff : (1 - (a * x + b * y) ^ 2) - (a * sx + b * sy) ^ 2 =
      2 * a * b * (1 - (x * y + sx * sy)) := by
    have h1 : (1 : ℝ) = (a + b) ^ 2 := by rw [hab]; ring
    calc (1 - (a * x + b * y) ^ 2) - (a * sx + b * sy) ^ 2
        = ((a + b) ^ 2 - (a * x + b * y) ^ 2) - (a ^ 2 * sx ^ 2 + 2 * a * b * sx * sy + b ^ 2 * sy ^ 2) := by
            rw [← h1]; ring
      _ = ((a + b) ^ 2 - (a * x + b * y) ^ 2) - (a ^ 2 * (1 - x ^ 2) + 2 * a * b * sx * sy + b ^ 2 * (1 - y ^ 2)) := by
            rw [hsx_sq, hsy_sq]
      _ = 2 * a * b * (1 - (x * y + sx * sy)) := by ring
  have hsq_le : (a * sx + b * sy) ^ 2 ≤ 1 - (a * x + b * y) ^ 2 := by
    have h2 : 0 ≤ 2 * a * b * (1 - (x * y + sx * sy)) := by
      have : 0 ≤ 2 * a * b := by positivity
      nlinarith
    linarith
  calc a * sx + b * sy = Real.sqrt ((a * sx + b * sy) ^ 2) := (Real.sqrt_sq hlhs_nonneg).symm
    _ ≤ Real.sqrt (1 - (a * x + b * y) ^ 2) := Real.sqrt_le_sqrt hsq_le

/-- Elementary 1D strict concavity of `x ↦ √(1 - x²)` on `[-1, 1]`. -/
private lemma sqrt_one_sub_sq_strict_concave {x y a b : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2) <
      Real.sqrt (1 - (a * x + b * y) ^ 2) := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
  set sx := Real.sqrt (1 - x ^ 2)
  set sy := Real.sqrt (1 - y ^ 2)
  have hsx_sq : sx ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hsy_sq : sy ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hlhs_nonneg : 0 ≤ a * sx + b * sy := by positivity
  have hcs_lt : x * y + sx * sy < 1 := by
    have hid : (x * y + sx * sy) ^ 2 + (x * sy - y * sx) ^ 2 =
        (x ^ 2 + sx ^ 2) * (y ^ 2 + sy ^ 2) := by ring
    rw [hsx_sq, hsy_sq] at hid
    have hle : x * y + sx * sy ≤ 1 := by
      have h1 : (x * y + sx * sy) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x * sy - y * sx)]
      nlinarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hdet0 : x * sy - y * sx = 0 := by
        have : (x * sy - y * sx) ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp this
      have hsq_eq : x ^ 2 = y ^ 2 := by
        have h1 : (x * sy) ^ 2 = (y * sx) ^ 2 := by rw [sub_eq_zero.mp hdet0]
        rw [mul_pow, mul_pow, hsx_sq, hsy_sq] at h1
        linarith
      have hneg : y = -x := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
        · exact absurd h hxy
        · linarith
      have hx_ne : x ≠ 0 := by
        intro hx0; apply hxy; rw [hneg, hx0, neg_zero]
      have hsy_eq : sy = sx := by
        have : 1 - y ^ 2 = 1 - x ^ 2 := by rw [hsq_eq]
        simp only [sx, sy, this]
      rw [hneg, hsy_eq] at heq
      have : x * (-x) + sx * sx = 1 - 2 * x ^ 2 := by nlinarith [hsx_sq]
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
      linarith
  have hdiff : (1 - (a * x + b * y) ^ 2) - (a * sx + b * sy) ^ 2 =
      2 * a * b * (1 - (x * y + sx * sy)) := by
    have h1 : (1 : ℝ) = (a + b) ^ 2 := by rw [hab]; ring
    calc (1 - (a * x + b * y) ^ 2) - (a * sx + b * sy) ^ 2
        = ((a + b) ^ 2 - (a * x + b * y) ^ 2) - (a ^ 2 * sx ^ 2 + 2 * a * b * sx * sy + b ^ 2 * sy ^ 2) := by
            rw [← h1]; ring
      _ = ((a + b) ^ 2 - (a * x + b * y) ^ 2) - (a ^ 2 * (1 - x ^ 2) + 2 * a * b * sx * sy + b ^ 2 * (1 - y ^ 2)) := by
            rw [hsx_sq, hsy_sq]
      _ = 2 * a * b * (1 - (x * y + sx * sy)) := by ring
  have hsq_lt : (a * sx + b * sy) ^ 2 < 1 - (a * x + b * y) ^ 2 := by
    have hpos : 0 < 2 * a * b * (1 - (x * y + sx * sy)) := by
      have : 0 < 2 * a * b := by positivity
      nlinarith
    linarith
  calc a * sx + b * sy = Real.sqrt ((a * sx + b * sy) ^ 2) := (Real.sqrt_sq hlhs_nonneg).symm
    _ < Real.sqrt (1 - (a * x + b * y) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Helper: a continuous nonnegative function on `[a, b]` (`a < b`) that is strictly positive
at some point `s₀ ∈ [a, b]` has strictly positive integral. -/
private lemma intervalIntegral_pos_of_continuous_nonneg_pos {g : ℝ → ℝ} {a b s₀ : ℝ}
    (hab : a < b) (hcont : Continuous g) (hnn : ∀ s ∈ Icc a b, 0 ≤ g s)
    (hs₀ : s₀ ∈ Icc a b) (hpos : 0 < g s₀) :
    0 < ∫ s in a..b, g s := by
  have hnhds : {s | g s₀ / 2 < g s} ∈ 𝓝 s₀ :=
    hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr_pos, hr_sub⟩
  set u := max a (s₀ - r / 2)
  set v := min b (s₀ + r / 2)
  have huv : u < v := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hs₀.2]⟩, ⟨by linarith [hs₀.1], by linarith⟩⟩
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have hint_au : IntervalIntegrable g volume a u := hcont.intervalIntegrable a u
  have hint_uv : IntervalIntegrable g volume u v := hcont.intervalIntegrable u v
  have hint_vb : IntervalIntegrable g volume v b := hcont.intervalIntegrable v b
  have hsplit : ∫ s in a..b, g s =
      (∫ s in a..u, g s) + (∫ s in u..v, g s) + (∫ s in v..b, g s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a v) hint_vb]
  have h1 : 0 ≤ ∫ s in a..u, g s :=
    intervalIntegral.integral_nonneg hau fun s hs => hnn s ⟨hs.1, le_trans hs.2 (le_trans (le_of_lt huv) hvb)⟩
  have h3 : 0 ≤ ∫ s in v..b, g s :=
    intervalIntegral.integral_nonneg hvb fun s hs => hnn s ⟨le_trans (le_trans hau (le_of_lt huv)) hs.1, hs.2⟩
  have h2 : (v - u) * (g s₀ / 2) ≤ ∫ s in u..v, g s := by
    have hconst := intervalIntegral.integral_mono_on (le_of_lt huv) intervalIntegrable_const hint_uv
      (fun s hs => by
        have hdist : dist s s₀ < r := by
          rw [Real.dist_eq, abs_lt]
          have hsu : s₀ - r / 2 ≤ s := le_trans (le_max_right _ _) hs.1
          have hsv : s ≤ s₀ + r / 2 := le_trans hs.2 (min_le_right _ _)
          constructor <;> linarith
        exact le_of_lt (hr_sub hdist))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    exact hconst
  have h2_pos : 0 < (v - u) * (g s₀ / 2) := by positivity
  linarith

/-- The dual objective `H_obj M γ` is strictly concave on `closedUnitDisk`. -/
theorem strictConcaveOn_H_obj (M : Vec2) (γ : RefPath) :
    StrictConcaveOn ℝ closedUnitDisk (H_obj M γ) := by
  refine ⟨convex_closedUnitDisk, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have hp_norm : ‖p‖ ≤ 1 := mem_closedUnitDisk_iff.mp hp
  have hq_norm : ‖q‖ ≤ 1 := mem_closedUnitDisk_iff.mp hq
  set r := a • p + b • q
  have hr_mem : r ∈ closedUnitDisk := convex_closedUnitDisk hp hq (le_of_lt ha) (le_of_lt hb) hab
  have hr_norm : ‖r‖ ≤ 1 := mem_closedUnitDisk_iff.mp hr_mem
  have hlin : @inner ℝ Vec2 _ r M = a * @inner ℝ Vec2 _ p M + b * @inner ℝ Vec2 _ q M := by
    simp only [r, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  set g : ℝ → ℝ := fun s => fp r (γ.eVec s) - (a * fp p (γ.eVec s) + b * fp q (γ.eVec s))
  have hg_cont : Continuous g := by
    unfold g
    exact ((continuous_fp_right r).comp γ.continuous_eVec).sub
      ((continuous_const.mul ((continuous_fp_right p).comp γ.continuous_eVec)).add
       (continuous_const.mul ((continuous_fp_right q).comp γ.continuous_eVec)))
  have hg_nn : ∀ s ∈ Icc 0 γ.totalLen, 0 ≤ g s := by
    intro s _
    dsimp [g]
    rw [fp_eVec_eq_sqrt γ hr_norm s, fp_eVec_eq_sqrt γ hp_norm s, fp_eVec_eq_sqrt γ hq_norm s]
    have hinner : @inner ℝ Vec2 _ r (γ.nVec s) =
        a * @inner ℝ Vec2 _ p (γ.nVec s) + b * @inner ℝ Vec2 _ q (γ.nVec s) := by
      simp only [r, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hinner]
    linarith [sqrt_one_sub_sq_concave (abs_inner_nVec_le_one γ hp_norm s)
      (abs_inner_nVec_le_one γ hq_norm s) (le_of_lt ha) (le_of_lt hb) hab]
  -- Find s₀ ∈ [0, γ.totalLen] where ⟪p, n(s₀)⟫ ≠ ⟪q, n(s₀)⟫
  have hne_sub : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hex_w : ∃ w ∈ Icc (alpha γ.r₀) (γ.D - alpha γ.r₁),
      @inner ℝ Vec2 _ (p - q) (frameN γ.r₀ γ.η w) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_sub (γ.nVec_spans (p - q) hall)
  rcases hex_w with ⟨w, hw, hw_ne⟩
  set s₀ := γ.l0 + (w - alpha γ.r₀)
  have hs₀_arc1 : γ.l0 ≤ s₀ := by dsimp [s₀]; linarith [hw.1]
  have hs₀_arc2 : s₀ ≤ γ.l0 + γ.arcLen := by dsimp [s₀, RefPath.arcLen]; linarith [hw.2]
  have hs₀_mem : s₀ ∈ Icc 0 γ.totalLen := by
    constructor
    · linarith [γ.l0_nonneg]
    · unfold RefPath.totalLen; linarith [γ.l1_nonneg]
  have hangle_s₀ : γ.angle s₀ = w := by
    rw [γ.angle_of_mem_arc hs₀_arc1 hs₀_arc2]
    dsimp [s₀]; ring
  have hinner_ne : @inner ℝ Vec2 _ p (γ.nVec s₀) ≠ @inner ℝ Vec2 _ q (γ.nVec s₀) := by
    intro heq
    apply hw_ne
    have : γ.nVec s₀ = frameN γ.r₀ γ.η w := by unfold RefPath.nVec; rw [hangle_s₀]
    rw [← this, inner_sub_left, heq, sub_self]
  have hg_pos : 0 < g s₀ := by
    dsimp [g]
    rw [fp_eVec_eq_sqrt γ hr_norm s₀, fp_eVec_eq_sqrt γ hp_norm s₀, fp_eVec_eq_sqrt γ hq_norm s₀]
    have hinner : @inner ℝ Vec2 _ r (γ.nVec s₀) =
        a * @inner ℝ Vec2 _ p (γ.nVec s₀) + b * @inner ℝ Vec2 _ q (γ.nVec s₀) := by
      simp only [r, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hinner]
    linarith [sqrt_one_sub_sq_strict_concave (abs_inner_nVec_le_one γ hp_norm s₀)
      (abs_inner_nVec_le_one γ hq_norm s₀) hinner_ne ha hb hab]
  have hint_pos : 0 < ∫ s in (0 : ℝ)..γ.totalLen, g s :=
    intervalIntegral_pos_of_continuous_nonneg_pos γ.totalLen_pos hg_cont hg_nn hs₀_mem hg_pos
  have hint_r : IntervalIntegrable (fun s => fp r (γ.eVec s)) volume 0 γ.totalLen :=
    ((continuous_fp_right r).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
  have hint_p : IntervalIntegrable (fun s => fp p (γ.eVec s)) volume 0 γ.totalLen :=
    ((continuous_fp_right p).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
  have hint_q : IntervalIntegrable (fun s => fp q (γ.eVec s)) volume 0 γ.totalLen :=
    ((continuous_fp_right q).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
  have hint_eq : ∫ s in (0 : ℝ)..γ.totalLen, g s =
      (∫ s in (0 : ℝ)..γ.totalLen, fp r (γ.eVec s)) -
      (a * (∫ s in (0 : ℝ)..γ.totalLen, fp p (γ.eVec s)) +
       b * (∫ s in (0 : ℝ)..γ.totalLen, fp q (γ.eVec s))) := by
    dsimp [g]
    rw [intervalIntegral.integral_sub hint_r ((hint_p.const_mul a).add (hint_q.const_mul b)),
      intervalIntegral.integral_add (hint_p.const_mul a) (hint_q.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold H_obj
  change a * _ + b * _ < _
  rw [hlin]
  linarith

/-- Existence and uniqueness of the maximizer of `H_obj M γ` on `closedUnitDisk`. -/
theorem existsUnique_maximizer_H_obj (M : Vec2) (γ : RefPath) :
    ∃! p ∈ closedUnitDisk, ∀ q ∈ closedUnitDisk, H_obj M γ q ≤ H_obj M γ p := by
  have hne : closedUnitDisk.Nonempty := ⟨0, by simp [mem_closedUnitDisk_iff]⟩
  rcases compact_closedUnitDisk.exists_isMaxOn hne (continuous_H_obj M γ).continuousOn with
    ⟨p, hp, hmax⟩
  refine ⟨p, ⟨hp, fun q hq => hmax hq⟩, ?_⟩
  rintro q ⟨hq, hmaxq⟩
  by_contra hqp
  have hsc := strictConcaveOn_H_obj M γ
  have hlt := hsc.2 hq hp hqp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hm_mem : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p ∈ closedUnitDisk :=
    convex_closedUnitDisk hq hp (by norm_num) (by norm_num) (by norm_num)
  have hle1 : H_obj M γ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) ≤ H_obj M γ p := hmax hm_mem
  have hle2 : H_obj M γ p ≤ H_obj M γ q := hmaxq p hp
  have hle3 : H_obj M γ q ≤ H_obj M γ p := hmax hq
  simp only [smul_eq_mul] at hlt
  linarith

/-! ## 3. Boundary Singularity Exclusion -/

/-- Helper: `γ.angle s ∈ [α(r₀), D - α(r₁)]` for every `s : ℝ`. -/
private lemma angle_mem_Icc (γ : RefPath) (s : ℝ) :
    γ.angle s ∈ Icc (alpha γ.r₀) (γ.D - alpha γ.r₁) := by
  unfold RefPath.angle
  constructor
  · exact le_min (le_of_lt γ.harc) (le_max_left _ _)
  · exact min_le_left _ _

/-- Helper: elementary pointwise lower bound on `√(1 - t² cos² u) - √(1 - cos² u)`
for `u ∈ [c, δ]` with `0 < c < δ ≤ π / 4`, `t = √(1 - c²)`. -/
private lemma sqrt_diff_lower_bound {c u t : ℝ}
    (hc : 0 < c) (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 1) (ht_sq : 1 - t ^ 2 = c ^ 2)
    (hu_ge : c ≤ u) (hu_le : u ≤ Real.pi / 4) :
    ((1 - t) / 6) * u⁻¹ ≤ Real.sqrt (1 - t ^ 2 * Real.cos u ^ 2) - Real.sqrt (1 - Real.cos u ^ 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hc hu_ge
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hu_pos) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin u ≤ u := Real.sin_le (le_of_lt hu_pos)
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos u := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt hu_pos, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hu_le
  have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos u ^ 2 := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos u ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_ge 2
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have h1_sub_cos : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by
    have := Real.sin_sq_add_cos_sq u; linarith
  have h1_sub_tcos : 1 - t ^ 2 * Real.cos u ^ 2 = c ^ 2 + t ^ 2 * Real.sin u ^ 2 := by
    have := Real.sin_sq_add_cos_sq u
    nlinarith [ht_sq]
  set A := Real.sqrt (1 - t ^ 2 * Real.cos u ^ 2)
  set B := Real.sqrt (1 - Real.cos u ^ 2)
  have hA_sq : A ^ 2 = 1 - t ^ 2 * Real.cos u ^ 2 := Real.sq_sqrt (by rw [h1_sub_tcos]; positivity)
  have hB_eq : B = Real.sin u := by rw [show B = Real.sqrt (Real.sin u ^ 2) by rw [← h1_sub_cos], Real.sqrt_sq hsin_nn]
  have hB_le : B ≤ u := by rw [hB_eq]; exact hsin_le
  have hA_le : A ≤ 2 * u := by
    have hle : 1 - t ^ 2 * Real.cos u ^ 2 ≤ (2 * u) ^ 2 := by
      rw [h1_sub_tcos]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have hc2 : c ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (le_of_lt hc) hu_ge 2
      have hsin2 : Real.sin u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      nlinarith [sq_nonneg (Real.sin u)]
    calc A ≤ Real.sqrt ((2 * u) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * u := Real.sqrt_sq (by linarith)
  have hAB_pos : 0 < A + B := by
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by rw [h1_sub_tcos]; positivity)
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    linarith
  have hAB_le : A + B ≤ 3 * u := by linarith
  have hdiff_mul : (A - B) * (A + B) = (1 - t ^ 2) * Real.cos u ^ 2 := by
    have hB_sq : B ^ 2 = 1 - Real.cos u ^ 2 := Real.sq_sqrt (by rw [h1_sub_cos]; positivity)
    nlinarith [hA_sq, hB_sq]
  have hnum : (1 - t) / 2 ≤ (1 - t ^ 2) * Real.cos u ^ 2 := by
    have h1t : 1 - t ≤ 1 - t ^ 2 := by nlinarith
    have h1t_nn : 0 ≤ 1 - t := by linarith
    nlinarith
  have hAB_mul : ((1 - t) / 6) * u⁻¹ * (A + B) ≤ (A - B) * (A + B) := by
    rw [hdiff_mul]
    have h3 : ((1 - t) / 6) * u⁻¹ * (A + B) ≤ ((1 - t) / 6) * u⁻¹ * (3 * u) := by
      apply mul_le_mul_of_nonneg_left hAB_le
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hsimp : ((1 - t) / 6) * u⁻¹ * (3 * u) = (1 - t) / 2 := by
      field_simp [ne_of_gt hu_pos]
      ring
    linarith
  exact le_of_mul_le_mul_right hAB_mul hAB_pos

/-- **Boundary singularity exclusion**: at the maximizer `p` of `H_obj M γ` on `closedUnitDisk`,
`f_p(e(s)) > 0` for every `s ∈ [0, γ.totalLen]`. -/
theorem maximizer_fp_pos {M : Vec2} {γ : RefPath} {p : Vec2}
    (hp : p ∈ closedUnitDisk)
    (hmax : ∀ q ∈ closedUnitDisk, H_obj M γ q ≤ H_obj M γ p) :
    ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s) := by
  intro s₀ hs₀
  by_contra hnot
  have hfp0 : fp p (γ.eVec s₀) = 0 := le_antisymm (not_lt.mp hnot) (fp_nonneg _ _)
  have hp_norm : ‖p‖ ≤ 1 := mem_closedUnitDisk_iff.mp hp
  rw [fp_eVec_eq_sqrt γ hp_norm s₀] at hfp0
  have hpn_sq : (@inner ℝ Vec2 _ p (γ.nVec s₀)) ^ 2 = 1 := by
    have h1 : 1 - (@inner ℝ Vec2 _ p (γ.nVec s₀)) ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hfp0
    have h2 : (@inner ℝ Vec2 _ p (γ.nVec s₀)) ^ 2 ≤ 1 := by
      have := abs_inner_nVec_le_one γ hp_norm s₀
      nlinarith [abs_le.mp this]
    linarith
  set σ : ℝ := @inner ℝ Vec2 _ p (γ.nVec s₀)
  have hσ_comm : @inner ℝ Vec2 _ (γ.nVec s₀) p = σ := real_inner_comm _ _
  -- Hence p = σ • γ.nVec s₀
  have hp_eq : p = σ • γ.nVec s₀ := by
    have hsub_sq : ‖p - σ • γ.nVec s₀‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, γ.norm_nVec s₀, hσ_comm]
      have hσ_def : @inner ℝ Vec2 _ p (γ.nVec s₀) = σ := rfl
      rw [hσ_def]
      nlinarith [norm_nonneg p, hpn_sq]
    have hzero : ‖p - σ • γ.nVec s₀‖ = 0 := by nlinarith [norm_nonneg (p - σ • γ.nVec s₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  set w₀ := γ.angle s₀
  have hw₀_mem : w₀ ∈ Icc (alpha γ.r₀) (γ.D - alpha γ.r₁) := angle_mem_Icc γ s₀
  set s_w0 := γ.l0 + (w₀ - alpha γ.r₀)
  have hsw0_ge : γ.l0 ≤ s_w0 := by dsimp [s_w0]; linarith [hw₀_mem.1]
  have hsw0_le : s_w0 ≤ γ.l0 + γ.arcLen := by dsimp [s_w0, RefPath.arcLen]; linarith [hw₀_mem.2]
  -- On the arc s ∈ [γ.l0, γ.l0 + γ.arcLen], ⟪p, n(s)⟫² = cos²(s - s_w0)
  have hinner_arc : ∀ s ∈ Icc γ.l0 (γ.l0 + γ.arcLen),
      (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 = Real.cos (s - s_w0) ^ 2 := by
    intro s hs
    have hang : γ.angle s = alpha γ.r₀ + (s - γ.l0) := γ.angle_of_mem_arc hs.1 hs.2
    have hdiff : w₀ - γ.angle s = -(s - s_w0) := by rw [hang]; dsimp [s_w0]; ring
    rw [hp_eq, inner_smul_left, RCLike.conj_to_real]
    unfold RefPath.nVec
    rw [inner_frameN_frameN γ.r0_ne_zero γ.hη w₀ (γ.angle s), hdiff, Real.cos_neg]
    rw [mul_pow, hpn_sq, one_mul]
  -- Choose δ ∈ (0, π/4] and explicit c, t
  set δ := min (γ.arcLen / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith [γ.arcLen_pos]) (by positivity)
  have hδ_le_arc : δ ≤ γ.arcLen / 2 := min_le_left _ _
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
  set K : ℝ := 6 * @inner ℝ Vec2 _ p M + 1
  set c := min (min (δ / 2) (1 / 2)) (δ / Real.exp K)
  have hc_pos : 0 < c := by
    apply lt_min
    · apply lt_min (by linarith) (by norm_num)
    · exact div_pos hδ_pos (Real.exp_pos K)
  have hc_le_half : c ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_lt_δ : c < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hc_le_exp : c ≤ δ / Real.exp K := min_le_right _ _
  set t := Real.sqrt (1 - c ^ 2)
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have ht_pos : 0 < t := Real.sqrt_pos.mpr h1mc2_pos
  have ht_lt_one : t < 1 := by
    calc t = Real.sqrt (1 - c ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1mc2_pos) (by nlinarith)
      _ = 1 := Real.sqrt_one
  have ht_sq : 1 - t ^ 2 = c ^ 2 := by
    have : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (le_of_lt h1mc2_pos)
    linarith
  -- t • p ∈ closedUnitDisk
  have htp_mem : t • p ∈ closedUnitDisk := by
    rw [mem_closedUnitDisk_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    nlinarith [norm_nonneg p]
  have htp_norm : ‖t • p‖ ≤ 1 := mem_closedUnitDisk_iff.mp htp_mem
  -- From maximality: ∫_0^L (fp(t•p, e) - fp(p, e)) ≤ (1 - t) ⟪p, M⟫
  set diff_fn : ℝ → ℝ := fun s => fp (t • p) (γ.eVec s) - fp p (γ.eVec s)
  have hdiff_cont : Continuous diff_fn :=
    ((continuous_fp_right (t • p)).comp γ.continuous_eVec).sub
      ((continuous_fp_right p).comp γ.continuous_eVec)
  have hdiff_nn : ∀ s : ℝ, 0 ≤ diff_fn s := by
    intro s
    dsimp [diff_fn]
    rw [fp_eVec_eq_sqrt γ htp_norm s, fp_eVec_eq_sqrt γ hp_norm s, inner_smul_left,
      RCLike.conj_to_real, mul_pow]
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith
    have hle : 1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 ≤ 1 - t ^ 2 * (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 := by
      nlinarith [sq_nonneg (@inner ℝ Vec2 _ p (γ.nVec s))]
    linarith [Real.sqrt_le_sqrt hle]
  have hmax_tp : H_obj M γ (t • p) ≤ H_obj M γ p := hmax (t • p) htp_mem
  have hint_upper : ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s ≤ (1 - t) * @inner ℝ Vec2 _ p M := by
    have hint1 : IntervalIntegrable (fun s => fp (t • p) (γ.eVec s)) volume 0 γ.totalLen :=
      ((continuous_fp_right (t • p)).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
    have hint2 : IntervalIntegrable (fun s => fp p (γ.eVec s)) volume 0 γ.totalLen :=
      ((continuous_fp_right p).comp γ.continuous_eVec).intervalIntegrable 0 γ.totalLen
    have hsub := intervalIntegral.integral_sub hint1 hint2
    unfold H_obj at hmax_tp
    rw [inner_smul_left, RCLike.conj_to_real] at hmax_tp
    dsimp [diff_fn]
    rw [hsub]
    linarith
  -- Helper: integral of diff_fn over any subinterval [a, b] ⊆ [0, γ.totalLen] is ≤ integral over [0, γ.totalLen]
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ γ.totalLen →
      ∫ s in a..b, diff_fn s ≤ ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s := by
    intro a b ha hab hb
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..a, diff_fn s :=
      intervalIntegral.integral_nonneg ha (fun s _ => hdiff_nn s)
    have h3 : 0 ≤ ∫ s in b..γ.totalLen, diff_fn s :=
      intervalIntegral.integral_nonneg hb (fun s _ => hdiff_nn s)
    have hsplit : ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s =
        (∫ s in (0 : ℝ)..a, diff_fn s) + (∫ s in a..b, diff_fn s) + (∫ s in b..γ.totalLen, diff_fn s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hdiff_cont.intervalIntegrable 0 a)
            (hdiff_cont.intervalIntegrable a b),
          intervalIntegral.integral_add_adjacent_intervals (hdiff_cont.intervalIntegrable 0 b)
            (hdiff_cont.intervalIntegrable b γ.totalLen)]
    linarith
  -- Lower bound on ∫_c^δ ((1 - t)/6) * u⁻¹ du = ((1 - t)/6) * log(δ / c)
  have hlog_int : ((1 - t) / 6) * Real.log (δ / c) = ∫ u in c..δ, ((1 - t) / 6) * u⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hc_pos hδ_pos]
  -- Now show ((1 - t)/6) * log(δ / c) ≤ ∫_0^L diff_fn s by splitting on whether s_w0 + δ fits in the arc
  have hint_lower : ((1 - t) / 6) * Real.log (δ / c) ≤ ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s := by
    by_cases hright : s_w0 ≤ γ.l0 + γ.arcLen / 2
    · -- [s_w0 + c, s_w0 + δ] ⊆ [γ.l0, γ.l0 + γ.arcLen] ⊆ [0, γ.totalLen]
      have ha_nn : 0 ≤ s_w0 + c := by linarith [γ.l0_nonneg]
      have hab : s_w0 + c ≤ s_w0 + δ := by linarith
      have hb_le : s_w0 + δ ≤ γ.totalLen := by unfold RefPath.totalLen; linarith [γ.l1_nonneg]
      have hcomp : ∫ u in c..δ, diff_fn (u + s_w0) = ∫ s in (s_w0 + c)..(s_w0 + δ), diff_fn s := by
        rw [add_comm s_w0 c, add_comm s_w0 δ]
        exact intervalIntegral.integral_comp_add_right diff_fn s_w0 (a := c) (b := δ)
      have hmono : ∫ u in c..δ, ((1 - t) / 6) * u⁻¹ ≤ ∫ u in c..δ, diff_fn (u + s_w0) := by
        apply intervalIntegral.integral_mono_on (le_of_lt hc_lt_δ)
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le (le_of_lt hc_lt_δ)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => ne_of_gt (lt_of_lt_of_le hc_pos hu.1))
        · exact (hdiff_cont.comp (continuous_id.add continuous_const)).intervalIntegrable c δ
        · intro u hu
          have hs_arc : u + s_w0 ∈ Icc γ.l0 (γ.l0 + γ.arcLen) :=
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
          dsimp [diff_fn]
          rw [fp_eVec_eq_sqrt γ htp_norm (u + s_w0), fp_eVec_eq_sqrt γ hp_norm (u + s_w0),
            inner_smul_left, RCLike.conj_to_real, mul_pow, hinner_arc (u + s_w0) hs_arc]
          have hsub_eq : u + s_w0 - s_w0 = u := by ring
          rw [hsub_eq]
          exact sqrt_diff_lower_bound hc_pos (le_of_lt ht_pos) (le_of_lt ht_lt_one) ht_sq
            hu.1 (le_trans hu.2 hδ_le_pi4)
      calc ((1 - t) / 6) * Real.log (δ / c)
          = ∫ u in c..δ, ((1 - t) / 6) * u⁻¹ := hlog_int
        _ ≤ ∫ u in c..δ, diff_fn (u + s_w0) := hmono
        _ = ∫ s in (s_w0 + c)..(s_w0 + δ), diff_fn s := hcomp
        _ ≤ ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s := hint_sub _ _ ha_nn hab hb_le
    · -- [s_w0 - δ, s_w0 - c] ⊆ [γ.l0, γ.l0 + γ.arcLen] ⊆ [0, γ.totalLen]
      push Not at hright
      have ha_nn : 0 ≤ s_w0 - δ := by linarith [γ.l0_nonneg]
      have hab : s_w0 - δ ≤ s_w0 - c := by linarith
      have hb_le : s_w0 - c ≤ γ.totalLen := by unfold RefPath.totalLen; linarith [γ.l1_nonneg]
      have hcomp : ∫ u in c..δ, diff_fn (s_w0 - u) = ∫ s in (s_w0 - δ)..(s_w0 - c), diff_fn s := by
        exact intervalIntegral.integral_comp_sub_left diff_fn s_w0 (a := c) (b := δ)
      have hmono : ∫ u in c..δ, ((1 - t) / 6) * u⁻¹ ≤ ∫ u in c..δ, diff_fn (s_w0 - u) := by
        apply intervalIntegral.integral_mono_on (le_of_lt hc_lt_δ)
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le (le_of_lt hc_lt_δ)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => ne_of_gt (lt_of_lt_of_le hc_pos hu.1))
        · exact (hdiff_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable c δ
        · intro u hu
          have hs_arc : s_w0 - u ∈ Icc γ.l0 (γ.l0 + γ.arcLen) :=
            ⟨by linarith [hu.2], by linarith [hu.1]⟩
          dsimp [diff_fn]
          rw [fp_eVec_eq_sqrt γ htp_norm (s_w0 - u), fp_eVec_eq_sqrt γ hp_norm (s_w0 - u),
            inner_smul_left, RCLike.conj_to_real, mul_pow, hinner_arc (s_w0 - u) hs_arc]
          have hsub_eq : s_w0 - u - s_w0 = -u := by ring
          rw [hsub_eq, Real.cos_neg]
          exact sqrt_diff_lower_bound hc_pos (le_of_lt ht_pos) (le_of_lt ht_lt_one) ht_sq
            hu.1 (le_trans hu.2 hδ_le_pi4)
      calc ((1 - t) / 6) * Real.log (δ / c)
          = ∫ u in c..δ, ((1 - t) / 6) * u⁻¹ := hlog_int
        _ ≤ ∫ u in c..δ, diff_fn (s_w0 - u) := hmono
        _ = ∫ s in (s_w0 - δ)..(s_w0 - c), diff_fn s := hcomp
        _ ≤ ∫ s in (0 : ℝ)..γ.totalLen, diff_fn s := hint_sub _ _ ha_nn hab hb_le
  -- Combine lower and upper bounds to get contradiction
  have hlog_le : Real.log (δ / c) ≤ 6 * @inner ℝ Vec2 _ p M := by
    have h1mt : 0 < 1 - t := by linarith
    nlinarith
  have hlog_ge : K ≤ Real.log (δ / c) := by
    have hexp_le : Real.exp K ≤ δ / c := by
      rw [le_div_iff₀ hc_pos]
      have := (le_div_iff₀ (Real.exp_pos K)).mp hc_le_exp
      linarith
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log (δ / c) := Real.log_le_log (Real.exp_pos K) hexp_le
  dsimp [K] at hlog_ge
  linarith

/-- Uniform positive lower bound on `f_p(e(s))` at the maximizer `p`. -/
theorem maximizer_fp_pos_uniform {M : Vec2} {γ : RefPath} {p : Vec2}
    (hp : p ∈ closedUnitDisk)
    (hmax : ∀ q ∈ closedUnitDisk, H_obj M γ q ≤ H_obj M γ p) :
    ∃ c > 0, ∀ s ∈ Set.Icc 0 γ.totalLen, c ≤ fp p (γ.eVec s) := by
  have hne : (Icc (0 : ℝ) γ.totalLen).Nonempty := ⟨0, ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩⟩
  have hcont : ContinuousOn (fun s => fp p (γ.eVec s)) (Icc 0 γ.totalLen) :=
    ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
  rcases isCompact_Icc.exists_isMinOn hne hcont with ⟨s_min, hs_min, hmin⟩
  exact ⟨fp p (γ.eVec s_min), maximizer_fp_pos hp hmax s_min hs_min, fun s hs => hmin hs⟩

/-! ## 4. Directional Derivatives and First-Order Optimality Conditions -/

/-- Helper: integrability of the `U_vec` integrand when `fp p (γ.eVec s) > 0` on `[0, L]`. -/
private lemma intervalIntegrable_U_vec {γ : RefPath} {p : Vec2}
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s)) :
    IntervalIntegrable
      (fun s => ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s)
      volume 0 γ.totalLen := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (le_of_lt γ.totalLen_pos)]
  have hnum : ContinuousOn (fun s => @inner ℝ Vec2 _ p (γ.nVec s)) (Icc 0 γ.totalLen) :=
    (continuous_const.inner γ.continuous_nVec).continuousOn
  have hden : ContinuousOn (fun s => fp p (γ.eVec s)) (Icc 0 γ.totalLen) :=
    ((continuous_fp_right p).comp γ.continuous_eVec).continuousOn
  exact (hnum.div hden fun s hs => ne_of_gt (hf s hs)).smul γ.continuous_nVec.continuousOn

/-- General differentiation under the integral sign along any `C¹` curve `c : ℝ → Vec2`
passing through a non-singular point `p ∈ closedUnitDisk` with `c 0 = p` and `c' 0 = v`. -/
private theorem hasDerivAt_H_alt_curve {M : Vec2} {γ : RefPath} {p v : Vec2}
    {c c' : ℝ → Vec2}
    (hp : p ∈ closedUnitDisk)
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    (hc0 : c 0 = p) (hc'0 : c' 0 = v)
    (hcd : ∀ t : ℝ, HasDerivAt c (c' t) t)
    (hc'_cont : Continuous c') :
    HasDerivAt
      (fun t : ℝ => @inner ℝ Vec2 _ (c t) M +
        ∫ s in (0 : ℝ)..γ.totalLen, Real.sqrt (1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2))
      (@inner ℝ Vec2 _ (M - U_vec γ p) v) (0 : ℝ) := by
  have hp_norm : ‖p‖ ≤ 1 := mem_closedUnitDisk_iff.mp hp
  -- First term: t ↦ ⟪c t, M⟫ has derivative ⟪v, M⟫ = ⟪M, v⟫ at 0
  have hd_lin : HasDerivAt (fun t : ℝ => @inner ℝ Vec2 _ (c t) M) (@inner ℝ Vec2 _ M v) (0 : ℝ) := by
    have h1 := ((innerSL ℝ M).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hcd 0))
    simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm, hc'0] using h1
  -- Uniform lower bound on fp p (γ.eVec s) over [0, γ.totalLen]
  have hne_Icc : (Icc (0 : ℝ) γ.totalLen).Nonempty := ⟨0, ⟨le_refl 0, le_of_lt γ.totalLen_pos⟩⟩
  rcases isCompact_Icc.exists_isMinOn hne_Icc
      (((continuous_fp_right p).comp γ.continuous_eVec).continuousOn) with
    ⟨s_min, hs_min, hmin⟩
  set c0 := fp p (γ.eVec s_min)
  have hc0_pos : 0 < c0 := hf s_min hs_min
  have hrad_ge : ∀ s ∈ Icc 0 γ.totalLen, c0 ^ 2 ≤ 1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 := by
    intro s hs
    have hle : c0 ≤ fp p (γ.eVec s) := hmin hs
    rw [fp_eVec_eq_sqrt γ hp_norm s] at hle
    have h1 : c0 ^ 2 ≤ (Real.sqrt (1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hc0_pos) hle 2
    have hnn : 0 ≤ 1 - (@inner ℝ Vec2 _ p (γ.nVec s)) ^ 2 := by
      have := abs_inner_nVec_le_one γ hp_norm s
      nlinarith [abs_le.mp this]
    rwa [Real.sq_sqrt hnn] at h1
  -- Choose ε > 0 so that on Metric.ball 0 ε: ‖c t - p‖ < δ_p and ‖c' t‖ < ‖v‖ + 1
  have hc_cont : Continuous c := continuous_iff_continuousAt.mpr fun t => (hcd t).continuousAt
  set δp := min 1 (c0 ^ 2 / 6)
  have hδp_pos : 0 < δp := lt_min one_pos (by positivity)
  have hδp_le_one : δp ≤ 1 := min_le_left _ _
  have hδp_le_c0 : δp ≤ c0 ^ 2 / 6 := min_le_right _ _
  have hnhds1 : {t : ℝ | ‖c t - p‖ < δp} ∈ 𝓝 (0 : ℝ) := by
    have h : ContinuousAt (fun t : ℝ => ‖c t - p‖) (0 : ℝ) :=
      (hc_cont.sub continuous_const).norm.continuousAt
    have h0 : ‖c 0 - p‖ < δp := by rw [hc0, sub_self, norm_zero]; exact hδp_pos
    exact h.preimage_mem_nhds (Iio_mem_nhds h0)
  have hnhds2 : {t : ℝ | ‖c' t‖ < ‖v‖ + 1} ∈ 𝓝 (0 : ℝ) := by
    have h : ContinuousAt (fun t : ℝ => ‖c' t‖) (0 : ℝ) := hc'_cont.norm.continuousAt
    have h0 : ‖c' 0‖ < ‖v‖ + 1 := by rw [hc'0]; linarith
    exact h.preimage_mem_nhds (Iio_mem_nhds h0)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2) with ⟨ε, hε_pos, hε_sub⟩
  -- For t ∈ ball 0 ε and s ∈ Icc 0 γ.totalLen, radicand ≥ c0^2 / 2 > 0
  have hrad_ball : ∀ t ∈ Metric.ball (0 : ℝ) ε, ∀ s ∈ Icc 0 γ.totalLen,
      c0 ^ 2 / 2 ≤ 1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2 := by
    intro t ht s hs
    have hcp : ‖c t - p‖ < δp := (hε_sub ht).1
    have hcp1 : ‖c t - p‖ < 1 := lt_of_lt_of_le hcp hδp_le_one
    have hcp2 : ‖c t - p‖ < c0 ^ 2 / 6 := lt_of_lt_of_le hcp hδp_le_c0
    have hdiff_in : |@inner ℝ Vec2 _ (c t) (γ.nVec s) - @inner ℝ Vec2 _ p (γ.nVec s)| ≤ ‖c t - p‖ := by
      rw [← inner_sub_left]
      have := abs_real_inner_le_norm (c t - p) (γ.nVec s)
      rwa [γ.norm_nVec s, mul_one] at this
    have hp_in : |@inner ℝ Vec2 _ p (γ.nVec s)| ≤ 1 := abs_inner_nVec_le_one γ hp_norm s
    set a := @inner ℝ Vec2 _ p (γ.nVec s)
    set d := @inner ℝ Vec2 _ (c t) (γ.nVec s) - a
    have hct_eq : @inner ℝ Vec2 _ (c t) (γ.nVec s) = a + d := by ring
    have hd_abs : |d| ≤ ‖c t - p‖ := hdiff_in
    have hsq_diff : (a + d) ^ 2 - a ^ 2 ≤ c0 ^ 2 / 2 := by
      have h1 : (a + d) ^ 2 - a ^ 2 = 2 * a * d + d ^ 2 := by ring
      have h2 : |2 * a * d| ≤ 2 * |d| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg d]
      have h3 : 2 * a * d ≤ 2 * |d| := le_trans (le_abs_self _) h2
      have h4 : d ^ 2 ≤ |d| := by
        have : |d| ≤ 1 := le_trans hd_abs (le_of_lt hcp1)
        nlinarith [sq_abs d, abs_nonneg d]
      linarith
    have hrad0 := hrad_ge s hs
    rw [hct_eq]
    linarith
  -- Define F and F'
  let F : ℝ → ℝ → ℝ := fun t s => Real.sqrt (1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun t s =>
    -(@inner ℝ Vec2 _ (c t) (γ.nVec s) * @inner ℝ Vec2 _ (c' t) (γ.nVec s)) /
      Real.sqrt (1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2)
  let B : ℝ := (2 * (‖v‖ + 1)) / Real.sqrt (c0 ^ 2 / 2)
  have hle_tot : (0 : ℝ) ≤ γ.totalLen := le_of_lt γ.totalLen_pos
  have huIoc_sub : ∀ s ∈ uIoc (0 : ℝ) γ.totalLen, s ∈ Icc 0 γ.totalLen := by
    intro s hs
    rw [uIoc_of_le hle_tot] at hs
    exact ⟨le_of_lt hs.1, hs.2⟩
  -- Apply parametric differentiation under the interval integral
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Metric.ball 0 ε)
    (a := (0 : ℝ)) (b := γ.totalLen) (bound := fun _ => B)
    (Metric.ball_mem_nhds 0 hε_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds 0 hε_pos] with t _
      exact (Continuous.sqrt (continuous_const.sub
        ((continuous_const.inner γ.continuous_nVec).pow 2))).aestronglyMeasurable)
    (by
      exact (Continuous.sqrt (continuous_const.sub
        ((continuous_const.inner γ.continuous_nVec).pow 2))).intervalIntegrable 0 γ.totalLen)
    (by
      have hF'_cont : ContinuousOn (F' 0) (Icc 0 γ.totalLen) := by
        apply ContinuousOn.div
        · exact (((continuous_const.inner γ.continuous_nVec).mul
            (continuous_const.inner γ.continuous_nVec)).neg).continuousOn
        · exact (Continuous.sqrt (continuous_const.sub
            ((continuous_const.inner γ.continuous_nVec).pow 2))).continuousOn
        · intro s hs
          have hpos : 0 < c0 ^ 2 / 2 := by positivity
          have hge := hrad_ball 0 (Metric.mem_ball_self hε_pos) s hs
          exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hpos hge))
      have hm : AEStronglyMeasurable (F' 0) (volume.restrict (Icc 0 γ.totalLen)) :=
        hF'_cont.aestronglyMeasurable measurableSet_Icc
      exact hm.mono_set (by rw [uIoc_of_le hle_tot]; exact Ioc_subset_Icc_self))
    (by
      filter_upwards with s hs t ht
      have hs_icc := huIoc_sub s hs
      have hcp : ‖c t - p‖ < 1 := lt_of_lt_of_le (hε_sub ht).1 hδp_le_one
      have hct_norm : ‖c t‖ ≤ 2 := by
        have htri := norm_add_le (c t - p) p
        rw [sub_add_cancel] at htri
        linarith
      have hct_in : |@inner ℝ Vec2 _ (c t) (γ.nVec s)| ≤ 2 := by
        have := abs_real_inner_le_norm (c t) (γ.nVec s)
        rw [γ.norm_nVec s, mul_one] at this
        linarith
      have hc't_norm : ‖c' t‖ ≤ ‖v‖ + 1 := le_of_lt (hε_sub ht).2
      have hc't_in : |@inner ℝ Vec2 _ (c' t) (γ.nVec s)| ≤ ‖v‖ + 1 := by
        have := abs_real_inner_le_norm (c' t) (γ.nVec s)
        rw [γ.norm_nVec s, mul_one] at this
        linarith
      have hrad_ge' : c0 ^ 2 / 2 ≤ 1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2 :=
        hrad_ball t ht s hs_icc
      have hsqrt_pos : 0 < Real.sqrt (c0 ^ 2 / 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_ge : Real.sqrt (c0 ^ 2 / 2) ≤ Real.sqrt (1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2) :=
        Real.sqrt_le_sqrt hrad_ge'
      rw [Real.norm_eq_abs]
      dsimp [F', B]
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (lt_of_lt_of_le hsqrt_pos hsqrt_ge)]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hct_in hc't_in (abs_nonneg _) (by norm_num)) hsqrt_pos hsqrt_ge)
    intervalIntegrable_const
    (by
      filter_upwards with s hs t ht
      have hs_icc := huIoc_sub s hs
      have hrad_pos : 0 < 1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2 :=
        lt_of_lt_of_le (by positivity) (hrad_ball t ht s hs_icc)
      have hd_in : HasDerivAt (fun u => @inner ℝ Vec2 _ (c u) (γ.nVec s))
          (@inner ℝ Vec2 _ (c' t) (γ.nVec s)) t := by
        have h1 := ((innerSL ℝ (γ.nVec s)).hasFDerivAt.comp_hasDerivAt t (hcd t))
        simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
      have hd_sq : HasDerivAt (fun u => 1 - (@inner ℝ Vec2 _ (c u) (γ.nVec s)) ^ 2)
          (-(2 * @inner ℝ Vec2 _ (c t) (γ.nVec s) * @inner ℝ Vec2 _ (c' t) (γ.nVec s))) t := by
        have hsq := hd_in.pow 2
        have hsub := hsq.const_sub 1
        convert hsub using 1
        ring
      have hd_sqrt := hd_sq.sqrt (ne_of_gt hrad_pos)
      convert hd_sqrt using 1
      dsimp [F']
      have hsq_ne : Real.sqrt (1 - (@inner ℝ Vec2 _ (c t) (γ.nVec s)) ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
      field_simp [hsq_ne])
  -- Evaluate ∫_0^L F' 0 s ds = - ⟪U_vec γ p, v⟫
  have hU_int := intervalIntegrable_U_vec hf
  have hF'_eq : ∫ s in (0 : ℝ)..γ.totalLen, F' 0 s = -@inner ℝ Vec2 _ (U_vec γ p) v := by
    have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hU_int
    have hcomm' : @inner ℝ Vec2 _ (U_vec γ p) v =
        ∫ s in (0 : ℝ)..γ.totalLen,
          ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) * @inner ℝ Vec2 _ v (γ.nVec s) := by
      unfold U_vec
      rw [real_inner_comm]
      have : (innerSL ℝ v) (∫ s in (0 : ℝ)..γ.totalLen,
          ((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s) =
          ∫ s in (0 : ℝ)..γ.totalLen,
            (innerSL ℝ v) (((@inner ℝ Vec2 _ p (γ.nVec s)) / fp p (γ.eVec s)) • γ.nVec s) :=
        hcomm.symm
      simpa [innerSL_apply_apply, inner_smul_right] using this
    rw [hcomm', ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [F']
    rw [hc0, hc'0, ← fp_eVec_eq_sqrt γ hp_norm s]
    ring
  have hd_tot := hd_lin.add hparam.2
  rw [hF'_eq] at hd_tot
  have hsub_in : @inner ℝ Vec2 _ M v + -@inner ℝ Vec2 _ (U_vec γ p) v =
      @inner ℝ Vec2 _ (M - U_vec γ p) v := by
    rw [inner_sub_left]; ring
  rw [hsub_in] at hd_tot
  exact hd_tot

/-- Directional derivative of `H_alt M γ` at any non-singular `p ∈ closedUnitDisk`. -/
theorem hasDerivAt_H_alt {M : Vec2} {γ : RefPath} {p : Vec2}
    (hp : p ∈ closedUnitDisk)
    (hf : ∀ s ∈ Set.Icc 0 γ.totalLen, 0 < fp p (γ.eVec s))
    (v : Vec2) :
    HasDerivAt (fun t : ℝ => @inner ℝ Vec2 _ (p + t • v) M +
      ∫ s in (0 : ℝ)..γ.totalLen, Real.sqrt (1 - (@inner ℝ Vec2 _ (p + t • v) (γ.nVec s)) ^ 2))
      (@inner ℝ Vec2 _ (M - U_vec γ p) v) (0 : ℝ) := by
  refine hasDerivAt_H_alt_curve (c := fun t : ℝ => p + t • v) (c' := fun _ => v)
    hp hf (by simp) rfl (fun t => ?_) continuous_const
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

/-- First-order optimality in the interior `‖p‖ < 1`: `M = U_vec γ p`. -/
theorem maximizer_interior_first_order {M : Vec2} {γ : RefPath} {p : Vec2}
    (hp : ‖p‖ < 1)
    (hmax : ∀ q ∈ closedUnitDisk, H_obj M γ q ≤ H_obj M γ p) :
    M = U_vec γ p := by
  have hp_mem : p ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (le_of_lt hp)
  have hf := maximizer_fp_pos hp_mem hmax
  have horth : ∀ v : Vec2, @inner ℝ Vec2 _ (M - U_vec γ p) v = 0 := by
    intro v
    let f : ℝ → ℝ := fun t => @inner ℝ Vec2 _ (p + t • v) M +
      ∫ s in (0 : ℝ)..γ.totalLen, Real.sqrt (1 - (@inner ℝ Vec2 _ (p + t • v) (γ.nVec s)) ^ 2)
    have hd : HasDerivAt f (@inner ℝ Vec2 _ (M - U_vec γ p) v) (0 : ℝ) :=
      hasDerivAt_H_alt hp_mem hf v
    have hloc : IsLocalMax f 0 := by
      have hnhds : {t : ℝ | ‖p + t • v‖ < 1} ∈ 𝓝 (0 : ℝ) := by
        have hcont : Continuous (fun t : ℝ => ‖p + t • v‖) :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        have h0 : ‖p + (0 : ℝ) • v‖ < 1 := by simpa using hp
        exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
      filter_upwards [hnhds] with t ht
      have hq_mem : p + t • v ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (le_of_lt ht)
      have hq_eq : f t = H_obj M γ (p + t • v) := by
        dsimp [f, H_obj]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ (le_of_lt ht) s).symm
      have hp_eq : f 0 = H_obj M γ p := by
        dsimp [f, H_obj]
        simp only [zero_smul, add_zero]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ (le_of_lt hp) s).symm
      rw [hq_eq, hp_eq]
      exact hmax (p + t • v) hq_mem
    exact hloc.hasDerivAt_eq_zero hd
  have hnorm_sq : ‖M - U_vec γ p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact horth (M - U_vec γ p)
  have hnorm0 : ‖M - U_vec γ p‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- First-order optimality on the boundary `‖p‖ = 1`: `M - U_vec γ p = λ • p` for some `λ ≥ 0`. -/
theorem maximizer_boundary_first_order {M : Vec2} {γ : RefPath} {p : Vec2}
    (hp : ‖p‖ = 1)
    (hmax : ∀ q ∈ closedUnitDisk, H_obj M γ q ≤ H_obj M γ p) :
    ∃ lam ≥ (0 : ℝ), M - U_vec γ p = lam • p := by
  have hp_mem : p ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (le_of_eq hp)
  have hf := maximizer_fp_pos hp_mem hmax
  -- 1. Tangent direction v = J p via rotation curve t ↦ rot t p
  have htan : @inner ℝ Vec2 _ (M - U_vec γ p) (J p) = 0 := by
    let g : ℝ → ℝ := fun t => @inner ℝ Vec2 _ (rot t p) M +
      ∫ s in (0 : ℝ)..γ.totalLen, Real.sqrt (1 - (@inner ℝ Vec2 _ (rot t p) (γ.nVec s)) ^ 2)
    have hd : HasDerivAt g (@inner ℝ Vec2 _ (M - U_vec γ p) (J p)) (0 : ℝ) := by
      refine hasDerivAt_H_alt_curve (c := fun t : ℝ => rot t p) (c' := fun t : ℝ => J (rot t p))
        hp_mem hf (rot_zero p) (by rw [rot_zero]) (fun t => hasDerivAt_rot t p) ?_
      exact JCLM.continuous.comp
        ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))
    have hloc : IsLocalMax g 0 := by
      filter_upwards with t
      have hrot_norm : ‖rot t p‖ = 1 := by rw [norm_rot, hp]
      have hrot_mem : rot t p ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (le_of_eq hrot_norm)
      have hgt : g t = H_obj M γ (rot t p) := by
        dsimp [g, H_obj]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ (le_of_eq hrot_norm) s).symm
      have hg0 : g 0 = H_obj M γ p := by
        dsimp [g, H_obj]
        rw [rot_zero]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ (le_of_eq hp) s).symm
      rw [hgt, hg0]
      exact hmax (rot t p) hrot_mem
    exact hloc.hasDerivAt_eq_zero hd
  -- 2. Inward direction v = -p: right derivative ≤ 0, so ⟪M - U_vec γ p, p⟫ ≥ 0
  have hrad : 0 ≤ @inner ℝ Vec2 _ (M - U_vec γ p) p := by
    let f : ℝ → ℝ := fun t => @inner ℝ Vec2 _ (p + t • (-p)) M +
      ∫ s in (0 : ℝ)..γ.totalLen, Real.sqrt (1 - (@inner ℝ Vec2 _ (p + t • (-p)) (γ.nVec s)) ^ 2)
    have hd : HasDerivAt f (@inner ℝ Vec2 _ (M - U_vec γ p) (-p)) (0 : ℝ) :=
      hasDerivAt_H_alt hp_mem hf (-p)
    have hle_zero : @inner ℝ Vec2 _ (M - U_vec γ p) (-p) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have htend := hd.tendsto_slope_zero_right
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (0 + t) - f 0) :=
        htend.eventually (Ioi_mem_nhds hpos)
      have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT one_pos
      rcases (hev.and hev2).exists with ⟨t, hslope_pos, ht0, ht1⟩
      rw [zero_add] at hslope_pos
      have hpt_eq : p + t • (-p) = (1 - t) • p := by module
      have hpt_norm : ‖p + t • (-p)‖ ≤ 1 := by
        rw [hpt_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hp, mul_one]
        linarith
      have hft : f t = H_obj M γ (p + t • (-p)) := by
        dsimp [f, H_obj]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ hpt_norm s).symm
      have hf0 : f 0 = H_obj M γ p := by
        dsimp [f, H_obj]
        simp only [zero_smul, add_zero]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        exact (fp_eVec_eq_sqrt γ (le_of_eq hp) s).symm
      have hle : f t ≤ f 0 := by
        rw [hft, hf0]
        exact hmax (p + t • (-p)) (mem_closedUnitDisk_iff.mpr hpt_norm)
      simp only [smul_eq_mul] at hslope_pos
      have hneg : t⁻¹ * (f t - f 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht0)) (sub_nonpos.mpr hle)
      exact not_lt.mpr hneg hslope_pos
    rw [inner_neg_right] at hle_zero
    linarith
  -- 3. Decompose M - U_vec γ p in orthonormal basis (p, J p)
  refine ⟨@inner ℝ Vec2 _ (M - U_vec γ p) p, hrad, ?_⟩
  have hJp : ‖J p‖ = 1 := by rw [norm_J, hp]
  have hdecomp := orthonormal_decomp hp hJp (inner_self_J p) (M - U_vec γ p)
  rw [htan, zero_smul, add_zero] at hdecomp
  exact hdecomp

end F7A
