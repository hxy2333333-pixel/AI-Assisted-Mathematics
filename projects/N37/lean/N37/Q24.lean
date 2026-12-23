import N37.SmallGroups
import Mathlib.Algebra.Order.Archimedean.Basic

namespace N37

theorem group_mean_range (g : Nat→ℚ) (D : Nat) (ν C : ℚ)
    (hg : ∀ u, 0≤g u ∧ g u≤D) (h : Disc g ν C) :
    0≤ν ∧ ν≤D := by
  have h0 (n : Nat) : 0≤intervalSum g 0 n := interval_nonnegative (fun u => (hg u).1) 0 n
  have h1 (n : Nat) : intervalSum g 0 n≤(n:ℚ)*D := by
    unfold intervalSum
    calc
      _ ≤ ∑ i ∈ Finset.range n, (D:ℚ) := Finset.sum_le_sum (fun i _ => (hg _).2)
      _ = _ := by simp [nsmul_eq_mul]
  constructor
  · by_contra hn
    have hp : 0< -ν := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (C/(-ν))
    have he := (div_lt_iff₀ hp).mp hn
    have hD := (abs_le.mp (h 0 n)).2
    linarith [h0 n]
  · by_contra hn
    have hp : 0<ν-D := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (C/(ν-D))
    have he := (div_lt_iff₀ hp).mp hn
    have hD := (abs_le.mp (h 0 n)).1
    linarith [h1 n]

/-- Uniform in the scale, the tested pattern, and both interval endpoints. -/
theorem fixed_phase_discrepancy : FixedPhaseDiscrepancy (60*(B:ℚ)) := by
  intro j a t w ha ht
  let g := fun u => intervalSum (phaseHits j a w) (B*u) B
  have hBounds (u : Nat) : 0≤g u ∧ g u≤B := phase_group_bounded j a w u
  have hd := parentsMet_bound j a t ha ht
  have hdd : parentsMet j a t=1 ∨ parentsMet j a t=2 ∨ parentsMet j a t=3 := by
    have h0 : parentsMet j a t≥1 := Nat.succ_le_succ (Nat.zero_le _)
    omega
  have hG : ∃ ν : ℚ, Disc g ν (58*B) := by
    rcases hdd with h1|h2|h3
    · obtain ⟨ν,hν⟩ := phase_one_group_disc j a w ha ht h1
      exact ⟨ν,disc_enlarge _ _ _ _ hν (by norm_num [B])⟩
    · obtain ⟨ν,hν⟩ := phase_two_group_disc j a w ha ht h2
      exact ⟨ν,disc_enlarge _ _ _ _ hν (by norm_num [B])⟩
    · obtain ⟨ν,hν⟩ := phase_three_group_disc j a w ha ht h3
      exact ⟨ν,disc_enlarge _ _ _ _ hν (by norm_num [B])⟩
  obtain ⟨ν,hν⟩ := hG
  obtain ⟨hν0,hν1⟩ := group_mean_range g B ν _ hBounds hν
  let μ := ν/(B:ℚ)
  have hb : 0<(B:ℚ) := by norm_num [B]
  have hμ0 : 0≤μ := div_nonneg hν0 hb.le
  have hμ1 : μ≤1 := (div_le_iff₀ hb).mpr (by simpa using hν1)
  have he : (B:ℚ)*μ=ν := by unfold μ; rw [mul_comm,div_mul_cancel₀ _ hb.ne']
  refine ⟨μ,hμ0,hμ1,?_⟩
  have hL : Disc (phaseHits j a w) μ (58*(B:ℚ)+2*B) := by
    apply discrepancy_group_lift _ g B μ _ B (fun _ => rfl)
    · rwa [he]
    · intro u r hr
      exact partial_bounded _ B u μ B (phaseHits_nonnegative _ _ _) (hBounds u).2 hμ0
        (he.trans_le hν1) r hr
    · decide
  norm_num [B] at hL ⊢
  exact hL

/-- Complete affirmative witness to Q2.4 for the hierarchy of the paper. -/
theorem q24_unconditional :
    UniformFactorBalanced x (512*(B:ℚ)^2) ∧ Superlinear p ∧ UniformRecurrence8 x :=
  q24_remaining_obligation fixed_phase_discrepancy

end N37
