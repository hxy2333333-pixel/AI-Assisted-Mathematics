import N37.Code

namespace N37

def m (j : Nat) := 2 ^ (j+2)
def q (j : Nat) := B * m j
abbrev Letter := Nat × Bool

theorem m_step (j : Nat) : m (j+1) = 2*m j := by
  unfold m
  rw [show j+1+2 = j+2+1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem four_le_m (j : Nat) : 4 ≤ m j := by
  exact Nat.pow_le_pow_right (n := 2) (i := 2) (j := j+2) (by decide) (by omega)

theorem q_pos (j : Nat) : 0 < q j := by
  unfold q B
  have := four_le_m j
  omega

theorem q_gt_one (j : Nat) : 1 < q j := by
  unfold q B
  have := four_le_m j
  omega

def dot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | r+1, v, h => Bool.xor (dot r v h) (v.testBit r && h.testBit r)

@[simp] theorem dot_zero (r v : Nat) : dot r v 0 = false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [dot, ih]

theorem dot_pow {r i : Nat} (v : Nat) (hi : i < r) :
    dot r v (2^i) = v.testBit i := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : i = r
    · subst i
      have aux (r v : Nat) : dot r v (2^r) = false := by
        have gen (R : Nat) : ∀ k ≥ R, dot R v (2^k) = false := by
          induction R with
          | zero => simp [dot]
          | succ s hs =>
            intro k hk
            simp [dot, hs k (by omega), show k ≠ s by omega]
        exact gen r r (Nat.le_refl _)
      simp [dot, aux]
    · simp [dot, ih (by omega), h]

def probe (j b h : Nat) : Bool :=
  Bool.xor ((b.testBit 0) && (h.testBit 0) && (h.testBit 1)) (dot (j+2) (b/2) h)

@[simp] theorem probe_zero (j b : Nat) : probe j b 0 = false := by simp [probe]

theorem probe_pow (j b i : Nat) (hi : i < j+2) :
    probe j b (2^i) = (b/2).testBit i := by
  rw [probe, dot_pow _ hi, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases h : i = 0
  · subst i; simp
  · simp [h]

/-- A letter of the j-th image, at a single zero-indexed position. -/
def image (j : Nat) (p : Letter) (i : Nat) : Letter :=
  let h := i / B
  (h, code (Bool.xor p.2 (probe j p.1 h)) (i % B))

@[simp] theorem image_zero (j : Nat) (p : Letter) : image j p 0 = (0,false) := by
  simp [image, B]

theorem code_location (h s : Nat) (hs : s < B) :
    (B*h+s)/B = h ∧ (B*h+s)%B = s := by
  have hp : 0 < B := by decide
  constructor
  · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hs, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem image_at (j : Nat) (p : Letter) (h s : Nat) (hs : s < B) :
    image j p (B*h+s) = (h, code (Bool.xor p.2 (probe j p.1 h)) s) := by
  simp only [image, (code_location _ _ hs).1, (code_location _ _ hs).2]

theorem image_all (j : Nat) (p l : Letter) (hl : l.1 < m j) :
    ∃ i < q j, image j p i = l := by
  obtain ⟨s, hs, he⟩ := code_bit_occurs (Bool.xor p.2 (probe j p.1 l.1)) l.2
  refine ⟨B*l.1+s, ?_, ?_⟩
  · have hmul : B*l.1 + B ≤ B*m j := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    unfold q
    omega
  · rw [image_at _ _ _ _ hs, he]

/-- The frozen infinite hierarchy, not a sequence of finite certificates.
The recursion index decreases because each tile length is more than one. -/
def word (j n : Nat) : Letter :=
  if _h : n = 0 then (0,false)
  else image j (word (j+1) (n/q j)) (n % q j)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (q_gt_one j)

theorem word_unfold (j n : Nat) :
    word j n = image j (word (j+1) (n/q j)) (n % q j) := by
  rw [word]
  split
  · subst n; simp
  · rfl

theorem word_at (j a i : Nat) (hi : i < q j) :
    word j (q j*a+i) = image j (word (j+1) a) i := by
  rw [word_unfold j, Nat.mul_add_div (q_pos j), Nat.div_eq_of_lt hi,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp

theorem word_first (j n : Nat) : (word j n).1 = n / B % m j := by
  rw [word_unfold]
  exact Nat.mod_mul_right_div_self _ _ _

theorem word_valid (j n : Nat) : (word j n).1 < m j := by
  rw [word_first]
  exact Nat.mod_lt _ (by have := four_le_m j; omega)

theorem image_injective (j : Nat) (p p' : Letter)
    (hp : p.1 < m (j+1)) (hp' : p'.1 < m (j+1))
    (he : ∀ i < q j, image j p i = image j p' i) : p = p' := by
  have hprobe : ∀ h < m j, Bool.xor p.2 (probe j p.1 h) =
      Bool.xor p'.2 (probe j p'.1 h) := by
    intro h hh
    have h3 : 3 < B := by decide
    have hlt : B*h+3 < q j := by
      have hmul : B*h+B ≤ B*m j := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      unfold q
      omega
    have hcode := congrArg Prod.snd (he (B*h+3) hlt)
    simpa only [image_at _ _ _ _ h3, code_separate] using hcode
  have hs : p.2 = p'.2 := by
    have := hprobe 0 (by have := four_le_m j; omega)
    simpa using this
  have ho (h : Nat) (hh : h < m j) : probe j p.1 h = probe j p'.1 h := by
    have hi := hprobe h hh
    rw [← hs] at hi
    cases hq : p.2 <;> simp_all
  have hv : p.1/2 = p'.1/2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < j+2
    · have hm : 2^i < m j := Nat.pow_lt_pow_right (by decide) hi
      simpa only [probe_pow _ _ _ hi] using ho _ hm
    · have h1 : p.1/2 < 2^i := by
        have a : p.1/2 < m j := by rw [m_step] at hp; omega
        exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : p'.1/2 < 2^i := by
        have a : p'.1/2 < m j := by rw [m_step] at hp'; omega
        exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hbit : p.1.testBit 0 = p'.1.testBit 0 := by
    have hh : 3 < m j := by have := four_le_m j; omega
    have he3 := ho 3 hh
    simp only [probe, hv, show (3 : Nat).testBit 0 = true by decide,
      show (3 : Nat).testBit 1 = true by decide, Bool.and_true] at he3
    cases (dot (j+2) (p'.1/2) 3) <;> simp_all
  have hb : p.1 = p'.1 := by
    rw [Nat.testBit_zero, Nat.testBit_zero] at hbit
    have hb1 : p.1%2 = 1 ↔ p'.1%2 = 1 := by simpa only [decide_eq_decide] using hbit
    omega
  exact Prod.ext hb hs

end N37

