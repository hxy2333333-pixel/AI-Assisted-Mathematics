import N37.Hierarchy

namespace N37

def H : Nat → Nat
  | 0 => 1
  | j+1 => H j * q j

theorem H_pos (j : Nat) : 0 < H j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos ih (q_pos j)

theorem H_step (j : Nat) : H (j+1) = H j * q j := rfl

theorem H_succ_gt (j : Nat) : H j < H (j+1) := by
  rw [H_step]
  have h := Nat.mul_le_mul_left (H j) (q_gt_one j)
  simp only [Nat.mul_succ] at h
  have := H_pos j
  omega

theorem H_le_at (i j : Nat) (hij : i ≤ j) : H i ≤ H j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j+1
    · exact h.symm ▸ Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (H_succ_gt j))

theorem index_lt_H (j : Nat) : j < H j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := H_succ_gt j
    omega

theorem mul_add_lt_mul {d a l b : Nat} (hl : l < d) (ha : a < b) :
    d*a+l < d*b := by
  have h : d*a+d ≤ d*b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem divmod_mul (d a l : Nat) (hd : 0 < d) (hl : l < d) :
    (d*a+l)/d = a ∧ (d*a+l)%d = l := by
  constructor
  · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hl, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

/-- Expansion of a level-j letter to the level-zero alphabet, coordinate by coordinate. -/
def block : Nat → Letter → Nat → Letter
  | 0, p, _ => p
  | j+1, p, d => block j (image j p (d/H j)) (d%H j)

theorem block_at (j : Nat) (p : Letter) (i d : Nat) (hd : d < H j) :
    block (j+1) p (H j*i+d) = block j (image j p i) d := by
  have he := divmod_mul (H j) i d (H_pos j) hd
  simp only [block, he.1, he.2]

theorem word_block (j a d : Nat) (hd : d < H j) :
    word 0 (H j*a+d) = block j (word j a) d := by
  induction j generalizing a d with
  | zero =>
    have : d = 0 := by unfold H at hd; omega
    subst d; simp [H, block]
  | succ j ih =>
    have hi : d / H j < q j := by
      rw [Nat.div_lt_iff_lt_mul (H_pos j), Nat.mul_comm]
      exact hd
    have hx : H (j+1)*a+d = H j*(q j*a+d/H j)+d%H j := by
      simp only [H_step, Nat.mul_add, ← Nat.mul_assoc]
      rw [Nat.add_assoc, Nat.div_add_mod]
    rw [hx, ih _ _ (Nat.mod_lt _ (H_pos j)), word_at _ _ _ hi]
    rfl

theorem block_injective (j : Nat) (p p' : Letter)
    (hp : p.1 < m j) (hp' : p'.1 < m j)
    (eq : ∀ d < H j, block j p d = block j p' d) : p = p' := by
  induction j generalizing p p' with
  | zero => exact eq 0 (by decide)
  | succ j ih =>
    apply image_injective j _ _ hp hp'
    intro i hi
    have hm : i / B < m j := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B), Nat.mul_comm]
      exact hi
    apply ih _ _ hm hm
    intro d hd
    have h := eq (H j*i+d) (mul_add_lt_mul hd hi)
    simpa only [block_at _ _ _ _ hd] using h

def OccursAt (x : Nat → Letter) (w : Fin n → Letter) (s : Nat) : Prop :=
  ∀ k : Fin n, x (s+k.val) = w k

/-- A word is uniformly recurrent if every factor has a bounded gap among starts. -/
def UniformlyRecurrent (x : Nat → Letter) : Prop :=
  ∀ (n s : Nat), ∃ D : Nat, ∀ t : Nat, ∃ u,
    t ≤ u ∧ u < t+D ∧ ∀ k < n, x (u+k) = x (s+k)

/-- Positive substitutions give uniform recurrence of the exact infinite word. -/
theorem word_uniformly_recurrent : UniformlyRecurrent (word 0) := by
  intro n s
  let j := s+n
  have hj : s+n < H j := index_lt_H j
  let p := word j 0
  refine ⟨2*H (j+1), ?_⟩
  intro t
  let a := t/H (j+1)+1
  obtain ⟨i, hi, hei⟩ := image_all j (word (j+1) a) p (word_valid _ _)
  let u := H (j+1)*a+H j*i+s
  have hsa : t < H (j+1)*a := by
    unfold a
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (H_pos _)).mp (Nat.lt_succ_self _)
  have hta : H (j+1)*a ≤ t + H (j+1) := by
    unfold a
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mod_add_div t (H (j+1))
    omega
  have hsi : H j*i+s < H (j+1) := mul_add_lt_mul (by omega) hi
  refine ⟨u, ?_, ?_, ?_⟩
  · unfold u; omega
  · unfold u; omega
  · intro k hk
    have he : u+k = H j*(q j*a+i)+(s+k) := by
      unfold u
      simp [H_step, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hsk : s+k < H j := by omega
    rw [he, word_block j _ _ hsk, word_at j _ _ hi, hei]
    have eq := word_block j 0 (s+k) hsk
    simpa only [Nat.mul_zero, Nat.zero_add, p] using eq.symm

end N37

