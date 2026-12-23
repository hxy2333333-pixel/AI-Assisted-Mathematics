import N37.PhaseCount

open scoped BigOperators

namespace N37

theorem sum_of_blocks (f g : Nat → ℚ) (D : Nat)
    (hg : ∀ u, intervalSum f (D*u) D=g u) (u k : Nat) :
    intervalSum f (D*u) (D*k)=intervalSum g u k := by
  induction k with
  | zero => simp [intervalSum]
  | succ k ih =>
    conv_lhs => rw [Nat.mul_succ, sumInterval_add, ih, ← Nat.mul_add, hg]
    rw [sumInterval_add]
    congr 1
    simp [intervalSum]

theorem periodic_mul_shift (g : Nat → ℚ) (m : Nat)
    (hg : ∀ u, g (u+m)=g u) (u v : Nat) : g (u+m*v)=g u := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.mul_succ,←Nat.add_assoc,hg,ih]

theorem phaseHits_pointwise (j a : Nat) (w : Fin t → Letter) (u : Nat) :
    phaseHits j a w u = 0 ∨ phaseHits j a w u = 1 := by
  unfold phaseHits atom
  split <;> simp

theorem phaseHits_nonnegative (j a : Nat) (w : Fin t → Letter) (u : Nat) :
    0≤phaseHits j a w u := (phaseHits_pointwise j a w u).elim
      (fun h => by rw [h]) (fun h => by rw [h]; decide)

theorem phaseHits_le_one (j a : Nat) (w : Fin t → Letter) (u : Nat) :
    phaseHits j a w u ≤1 := (phaseHits_pointwise j a w u).elim
      (fun h => by rw [h]; decide) (fun h => by rw [h])

/-- An explicit, potentially scale-dependent discrepancy bound for the
actual fixed-phase indicator. It is not the paper's uniform bound. -/
theorem phaseHits_disc_scale (j a : Nat) (w : Fin t → Letter)
    (ha : a<q j) (ht : t≤2*q j+1) :
    ∃ μ : ℚ, 0≤μ ∧ μ≤1 ∧ Disc (phaseHits j a w) μ (2*(q (j+1):ℚ)) := by
  let f := phaseHits j a w
  let g := fun u => intervalSum f (B*u) B
  let D := q (j+1)
  have hD : 0<D := q_pos _
  have hgper := phase_group_periodic j a w ha ht
  let mass := intervalSum f 0 D
  have hmass0 : 0≤mass := interval_nonnegative (phaseHits_nonnegative _ _ _) _ _
  have hmass1 : mass ≤ (D:ℚ) := interval_le (phaseHits_le_one _ _ _) _ _
  let μ := mass/(D:ℚ)
  have hDq : 0<(D:ℚ) := by exact_mod_cast hD
  have hμ0 : 0≤μ := div_nonneg hmass0 hDq.le
  have hμ1 : μ≤1 := (div_le_iff₀ hDq).mpr (by simpa using hmass1)
  have he : (D:ℚ)*μ=mass := by unfold μ; rw [mul_comm,div_mul_cancel₀ _ hDq.ne']
  have hg (v : Nat) : intervalSum f (D*v) D=mass := by
    change intervalSum f ((B*m (j+1))*v) (B*m (j+1)) =
      intervalSum f 0 (B*m (j+1))
    rw [Nat.mul_assoc, sum_of_blocks f g B (fun _ => rfl)]
    conv_rhs => rw [show 0 = B*0 by simp, sum_of_blocks f g B (fun _ => rfl)]
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm (m (j+1)*v) i, periodic_mul_shift g _ hgper i v, Nat.zero_add]
  refine ⟨μ,hμ0,hμ1,?_⟩
  have hh : Disc f μ (0+2*(D:ℚ)) := by
    apply discrepancy_group_lift f (fun _ => mass) D μ 0 (D:ℚ) hg
    · rw [he]; exact discrepancy_const mass
    · intro u r hr
      apply partial_bounded f D u μ _
        (phaseHits_nonnegative _ _ _) ((hg u).trans_le hmass1) hμ0 (he.trans_le hmass1) _ hr
    · exact hD
  simpa [D] using hh

end N37

