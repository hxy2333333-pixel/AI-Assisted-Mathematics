import N37
open scoped BigOperators
open N37

-- Expand the actual finite word count and alphabet without assuming a bound.
#check N37.q24_unconditional
#print axioms N37.q24_unconditional

theorem root_actual_uniform :
    ∀ (k N a b : Nat) (w : Fin k → Fin 4 × Bool),
    |(∑ i ∈ Finset.range (N+1-k), N37.atom (fun s => ∀ j : Fin k, N37.x (s+j.val)=w j) (a+i)) -
      (∑ i ∈ Finset.range (N+1-k), N37.atom (fun s => ∀ j : Fin k, N37.x (s+j.val)=w j) (b+i))| ≤ (8388608:ℚ) := by
  have h := N37.q24_unconditional.1
  intro k N a b w
  have hh := h k N a b w
  norm_num [N37.B] at hh
  simpa [N37.occurrences, N37.intervalSum] using hh

theorem root_true_all_length_complexity :
    ∀ K : Nat, ∃ N : Nat, 0 < N ∧ ∀ n ≥ N,
      K*n ≤ Fintype.card (N37.Factors n) := by
  exact N37.q24_unconditional.2.1

theorem root_alphabet_and_recurrence :
    Fintype.card (Fin 4 × Bool) = 8 ∧
    ∀ n s : Nat, ∃ D : Nat, ∀ t : Nat, ∃ u,
      t ≤ u ∧ u < t+D ∧ ∀ k < n, N37.x (u+k)=N37.x (s+k) := by
  exact ⟨N37.alphabet_card, N37.q24_unconditional.2.2⟩

#print axioms root_actual_uniform
#print axioms root_true_all_length_complexity
#print axioms root_alphabet_and_recurrence
