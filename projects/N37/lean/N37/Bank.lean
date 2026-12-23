import N37.Recognition

namespace N37

theorem dot_shrink {s r v h : Nat} (hs : s ≤ r) (hv : v < 2^s) :
    dot r v h = dot s v h := by
  induction r with
  | zero =>
    have h0 : s = 0 := by omega
    subst s
    rfl
  | succ r ih =>
    by_cases he : s = r+1
    · subst s; rfl
    · have hsr : s ≤ r := by omega
      have ht : v.testBit r = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hsr))
      simp [dot, ih hsr, ht]

theorem dot_mod_right (s v h : Nat) : dot s v (h%2^s) = dot s v h := by
  have gen (r : Nat) : ∀ S ≥ r, dot r v (h%2^S) = dot r v h := by
    induction r with
    | zero => simp [dot]
    | succ r ih =>
      intro S hs
      simp [dot, ih S (by omega), Nat.testBit_mod_two_pow, show r < S by omega]
  exact gen s s (Nat.le_refl _)

theorem probe_even (j v h : Nat) : probe j (2*v) h = dot (j+2) v h := by
  have he : (2*v).testBit 0 = false := by
    simp [Nat.testBit_zero]
  have hd : 2*v/2 = v := by omega
  simp [probe, he, hd]

theorem exists_mod_in_consecutive (d z target : Nat) (ht : target < d) :
    ∃ i < d, (z+i)%d = target := by
  have h0 : 0 < d := by omega
  have hz := Nat.mod_lt z h0
  by_cases hb : z%d ≤ target
  · refine ⟨target-z%d, by omega, ?_⟩
    rw [← Nat.mod_add_mod]
    have eq : z%d+(target-z%d) = target := by omega
    rw [eq, Nat.mod_eq_of_lt ht]
  · refine ⟨d+target-z%d, by omega, ?_⟩
    rw [← Nat.mod_add_mod]
    have eq : z%d + (d+target-z%d) = d+target := by omega
    rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Every letter occurs at some positive index of its own hierarchy level. -/
theorem word_occurs_positive (j : Nat) (p : Letter) (hp : p.1 < m j) :
    ∃ a > 0, word j a = p := by
  obtain ⟨i,hi,he⟩ := image_all j (word (j+1) 1) p hp
  refine ⟨q j+i, by have := q_pos j; omega, ?_⟩
  simpa only [Nat.mul_one] using (word_at j 1 i hi).trans he

/-- Turn an occurrence of a tile into a starting position with a specified
number of preceding letters, strictly smaller than the tile length. -/
theorem start_with_lead (j T r : Nat) (hT : 0 < T) (hr : r < H j) :
    ∃ a, a+r = H j*T := by
  have h : H j ≤ H j*T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (H j) (show 1 ≤ T by omega)
  exact ⟨H j*T-r, by omega⟩

theorem lead_unique (j a a' r r' T T' : Nat)
    (hr : r < H j) (hr' : r' < H j)
    (hs : a%H j = a'%H j)
    (ha : a+r = H j*T) (ha' : a'+r' = H j*T') : r = r' := by
  have h1 : (a%H j+r)%H j = 0 := by rw [Nat.mod_add_mod, ha, Nat.mul_mod_right]
  have h2 : (a%H j+r')%H j = 0 := by rw [hs, Nat.mod_add_mod, ha', Nat.mul_mod_right]
  have hz := Nat.mod_lt a (H_pos j)
  have hm (z : Nat) (hz : z < H j + H j) (hm : z % H j = 0) : z = 0 ∨ z = H j := by
    by_cases h : z < H j
    · left
      rwa [Nat.mod_eq_of_lt h] at hm
    · right
      have hie : z = H j+(z-H j) := by omega
      rw [hie, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm
      omega
  have a1 := hm _ (by omega) h1
  have a2 := hm _ (by omega) h2
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> omega

theorem equal_complete_tiles (j n a a' r T T' i : Nat)
    (ha : a+r = H j*T) (ha' : a'+r = H j*T')
    (hn : r + H j*(i+1) ≤ n)
    (he : WindowEq (word 0) n a a') :
    word j (T+i) = word j (T'+i) := by
  apply block_injective j _ _ (word_valid _ _) (word_valid _ _)
  intro z hz
  have hl : r+H j*i+z < n := by rw [Nat.mul_succ] at hn; omega
  have eq := he (r+H j*i+z) hl
  have ha0 : a+(r+H j*i+z) = H j*(T+i)+z := by
    simpa only [Nat.mul_add, ← Nat.add_assoc] using
      congrArg (fun x => x+H j*i+z) ha
  have ha1 : a'+(r+H j*i+z) = H j*(T'+i)+z := by
    simpa only [Nat.mul_add, ← Nat.add_assoc] using
      congrArg (fun x => x+H j*i+z) ha'
  rw [ha0, ha1, word_block _ _ _ hz, word_block _ _ _ hz] at eq
  exact eq

theorem low_bits_observed (j s v v' z ell : Nat)
    (hs : s ≤ j+2) (hℓ : 2^s ≤ ell) (hv : v < 2^s) (hv' : v' < 2^s)
    (he : ∀ h < ell, probe j (2*v) (z+h) = probe j (2*v') (z+h)) :
    v = v' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<s
  · obtain ⟨h,hh,hmod⟩ := exists_mod_in_consecutive (2^s) z (2^i)
      (Nat.pow_lt_pow_right (by decide) hi)
    have hpr := he h (by omega)
    have hd (v : Nat) (hv : v < 2^s) :
        probe j (2*v) (z+h) = v.testBit i := by
      rw [probe_even, dot_shrink hs hv, ← dot_mod_right s v (z+h), hmod, dot_pow _ hi]
    simpa only [hd v hv, hd v' hv'] using hpr
  · have hi' : 2^s ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hi'),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv' hi')]


/-- Witness data for a start with r letters preceding a known level-j tile. -/
structure Placement (j r z : Nat) (p : Letter) where
  parent : Nat
  start : Nat
  label : word (j+1) parent = p
  position : start+r = H j*(q j*parent+B*z)

theorem placement_exists (j r z : Nat) (p : Letter)
    (hr : r < H j) (hp : p.1 < m (j+1)) : Nonempty (Placement j r z p) := by
  obtain ⟨parent,hpar,he⟩ := word_occurs_positive _ p hp
  have hq : 0 < q j*parent+B*z :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (q_pos _) hpar) (Nat.le_add_right _ _)
  obtain ⟨start,hstart⟩ := start_with_lead j _ r hq hr
  exact ⟨⟨parent, start, he, hstart⟩⟩

noncomputable def placement (j r z : Nat) (p : Letter)
    (hr : r < H j) (hp : p.1 < m (j+1)) : Placement j r z p :=
  Classical.choice (placement_exists _ _ _ _ hr hp)

theorem placement_group (j r z : Nat) (p : Letter)
    (w : Placement j r z p) (i s : Nat) (hi : z+i < m j) (hs : s < B) :
    word j ((q j*w.parent+B*z)+(B*i+s)) =
      (z+i, code (Bool.xor p.2 (probe j p.1 (z+i))) s) := by
  have he : q j*w.parent+B*z+(B*i+s) = q j*w.parent+(B*(z+i)+s) := by
    simp only [Nat.mul_add]; omega
  have hq : B*(z+i)+s < q j := mul_add_lt_mul hs hi
  rw [he, word_at _ _ _ hq, w.label, image_at _ _ _ _ hs]

theorem width_lt_pow_succ (j v : Nat) (hv : v < m j) : (2*v,false).1 < m (j+1) := by
  rw [m_step]; simp; omega

/-- Families of snapshots that can be separated by the first complete tile
and its phase. For short windows no address bit bank is needed. -/
theorem short_placements_distinct (j n r r' z z' : Nat)
    (hn : 2*H j ≤ n) (hr : r < H j) (hr' : r' < H j)
    (hz : z < m j) (hz' : z' < m j)
    (A : Placement j r z (0,false)) (A' : Placement j r' z' (0,false))
    (he : WindowEq (word 0) n A.start A'.start) :
    r = r' ∧ z = z' := by
  have hphase := phase_recognition _ _ _ _ hn he
  have hrr := lead_unique _ _ _ _ _ _ _ hr hr' hphase A.position A'.position
  subst r'
  have eq := equal_complete_tiles j n _ _ r _ _ 0 A.position A'.position
    (by simp only [Nat.zero_add, Nat.mul_one]; omega) he
  have g := placement_group _ _ _ _ A 0 0 (by simpa using hz) (by decide)
  have g' := placement_group _ _ _ _ A' 0 0 (by simpa using hz') (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at g g' eq
  rw [g,g'] at eq
  exact ⟨rfl, congrArg Prod.fst eq⟩

/-- Separating a bank of arbitrary lower-address bits, over every phase. -/
theorem long_placements_distinct (j n r r' z z' s ell v v' : Nat)
    (hn : 2*H j ≤ n) (hn' : H j * (B*ell+1) ≤ n)
    (hr : r < H j) (hr' : r' < H j)
    (hz : z < m j/2) (hz' : z' < m j/2) (heℓ : ell ≤ m j/2)
    (hs : s≤j+2) (hℓ : 2^s ≤ ell) (hv : v<2^s) (hv' : v'<2^s)
    (A : Placement j r z (2*v,false)) (A' : Placement j r' z' (2*v',false))
    (he : WindowEq (word 0) n A.start A'.start) :
    r = r' ∧ z = z' ∧ v = v' := by
  have hphase := phase_recognition _ _ _ _ hn he
  have hrr := lead_unique _ _ _ _ _ _ _ hr hr' hphase A.position A'.position
  subst r'
  have eq := equal_complete_tiles j n _ _ r _ _ 0 A.position A'.position
    (by simp only [Nat.zero_add, Nat.mul_one]; omega) he
  have g := placement_group _ _ _ _ A 0 0 (by simp; omega) (by decide)
  have g' := placement_group _ _ _ _ A' 0 0 (by simp; omega) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at g g' eq
  rw [g,g'] at eq
  have ez : z = z' := congrArg Prod.fst eq
  subst z'
  refine ⟨rfl,rfl, low_bits_observed j s v v' z ell hs hℓ hv hv' ?_⟩
  intro h hh
  have h3 : 3 < B := by decide
  have hbn := mul_add_lt_mul h3 hh
  have hmul : H j*(B*h+4) ≤ H j*(B*ell) := Nat.mul_le_mul_left _ (by omega)
  have hlen : r + H j*((B*h+3)+1) ≤ n := by
    rw [Nat.mul_succ] at hn'
    have heq : B*h+3+1 = B*h+4 := by omega
    rw [heq]
    omega
  have eq := equal_complete_tiles j n _ _ r _ _ (B*h+3)
    A.position A'.position hlen he
  rw [placement_group _ _ _ _ A h 3 (by omega) h3,
    placement_group _ _ _ _ A' h 3 (by omega) h3] at eq
  simpa only [Bool.false_xor, code_separate] using congrArg Prod.snd eq

/-- A dyadic integer immediately below a positive integer. -/
theorem power_sandwich (l : Nat) (hl : 0<l) :
    ∃ s, 2^s ≤ l ∧ l < 2*2^s := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l=1
    · subst l; exact ⟨0, by decide, by decide⟩
    · obtain ⟨s,hs,ht⟩ := ih (l/2) (by omega) (by omega)
      refine ⟨s+1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

end N37

