import F7A

/-!
# Axiom and Dependency Audit for F7A Lean 4 Formalization

Verifies that all core theorems of F7A depend exclusively on the three standard
Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
`sorryAx`, custom axioms, or `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- Section 1: Motion model & endpoint bound
#print axioms F7A.AdmissibleMotion.endpointDist_le_T

-- Section 1: Visible case & separating normal characterization
#print axioms F7A.isVisibleSegment_iff_exists_unit_normal
#print axioms F7A.visible_optimal_motion

-- Section 2: Lemma 1 (Pointwise support & integrated lower bound)
#print axioms F7A.pointwise_support
#print axioms F7A.pointwise_support_eq_zero
#print axioms F7A.pointwise_support_eq_nonzero
#print axioms F7A.motion_lower_bound
#print axioms F7A.motion_lower_bound_eq_ae

-- Section 1 & 2: Obstructed geometry & reference path
#print axioms F7A.exists_orientedTurn_obstructed
#print axioms F7A.RefPath.hasDerivAt_pos
#print axioms F7A.RefPath.norm_pos_ge_one
#print axioms F7A.RefPath.nVec_spans

-- Section 2: Lemma 2 (Polar lift, calibration lower bound, rigidity, extra windings)
#print axioms F7A.rel_eq_norm_smul_frameN
#print axioms F7A.exists_refPath_of_motion
#print axioms F7A.calibration_lower_bound
#print axioms F7A.calibration_eq_rigidity
#print axioms F7A.extra_winding_period_ge_four
#print axioms F7A.refPath_extra_winding_ge

-- Section 3: Strictly concave optimization & boundary singularity exclusion
#print axioms F7A.strictConcaveOn_H_obj
#print axioms F7A.existsUnique_maximizer_H_obj
#print axioms F7A.maximizer_fp_pos
#print axioms F7A.maximizer_interior_first_order
#print axioms F7A.maximizer_boundary_first_order

-- Section 3 & 5: Optimal lift, time reparameterization, gap identity & curvatures
#print axioms F7A.exists_lifted_motion_general
#print axioms F7A.lift_gap_identity
#print axioms F7A.lift_duration_eq_of_optimal
#print axioms F7A.hasDerivAt_lifted_vA_arc
#print axioms F7A.hasDerivAt_lifted_vB_arc
#print axioms F7A.curvature_product_arc

-- Section 1 & 3: Main Theorem 1 (End-to-end makespan, construction, uniqueness)
#print axioms F7A.class_optimal_makespan
#print axioms F7A.boundary_maximizer_eq_endpointDist
#print axioms F7A.extra_winding_strictly_worse
#print axioms F7A.class_uniqueness_of_gt_endpointDist
#print axioms F7A.theorem_main_makespan_obstructed
#print axioms F7A.theorem_main_makespan

-- Section 3: Corollary 4 (When a robot can go straight) & T = d optimizer characterization
#print axioms F7A.straight_line_forcing_A
#print axioms F7A.straight_line_forcing_B
#print axioms F7A.corollary_straight_line_iff
#print axioms F7A.straight_line_optimizer_char
