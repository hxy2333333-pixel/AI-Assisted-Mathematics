import N37.InternalDiscrepancy

namespace N37

/-- The sign is unobserved in the circular main term, but prescribed in
each of the at most four seam corrections. -/
def SignedProbeFits (j a b : Nat) (y : Nat → Bool) (w : Nat) (e : Bool) (tag : Option Bool) : Prop :=
  ∃ η : Bool, (∀ η', tag=some η' → η=η') ∧
    ∀ h, a≤h → h≤b → Bool.xor η (probe j (2*w+e.toNat) h)=y h

theorem signed_probe_relative (j a b : Nat) (y : Nat→Bool) (v w : Nat) (e : Bool)
    (tag : Option Bool) (hab : a≤b) (hw : SignedProbeFits j a b y w e tag) :
    SignedProbeFits j a b y v e tag ↔
      FlatDot (j+2) (v^^^w) a b ∧
      (∀ η, tag=some η → dot (j+2) (v^^^w) a=false) := by
  obtain ⟨ηw,htagw,hw⟩ := hw
  constructor
  · rintro ⟨ηv,htagv,hv⟩
    have he (h : Nat) (hh : a≤h) (hh' : h≤b) :
        dot (j+2) (v^^^w) h=Bool.xor ηv ηw := by
      rw [← probe_even_compare j v w h e]
      exact (xor_cancellation_pair _ _ _ _).mp ((hv h hh hh').trans (hw h hh hh').symm)
    refine ⟨fun h hl hu => (he h hl hu).trans (he a (Nat.le_refl _) hab).symm,?_⟩
    intro eta heq
    rw [he _ (Nat.le_refl _) hab, htagv _ heq,htagw _ heq]
    simp
  · rintro ⟨hf,hz⟩
    let ηv := Bool.xor (dot (j+2) (v^^^w) a) ηw
    refine ⟨ηv,?_,?_⟩
    · intro η he
      have hm := hz _ he
      simp [ηv,hm,htagw _ he]
    · intro h hh hh'
      rw [← hw h hh hh', xor_cancellation_pair, probe_even_compare,hf _ hh hh']
      dsimp only [ηv]
      cases ηw <;> cases dot (j+2) (v^^^w) a <;> decide

theorem prefix_flat_exact (r b : Nat) (hb : b<2^r) :
    ∃ k≤r, ∀ v, FlatDot r v 0 b ↔ v%2^k=0 := by
  have he : ∃ k, b<2^k := ⟨r,hb⟩
  let k := Nat.find he
  have hk : k≤r := Nat.find_min' he hb
  have h0 : b<2^k := Nat.find_spec he
  refine ⟨k,hk,?_⟩
  intro v
  constructor
  · intro hf
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<k
    · have hi' : 2^i≤b := by
        have hno := Nat.find_min he hi
        omega
      have he := hf (2^i) (Nat.zero_le _) hi'
      rw [dot_pow _ (by omega),dot_zero] at he
      simp [hi,he]
    · simp [hi]
  · intro hv h _ hh
    have hd : h%2^k=h := Nat.mod_eq_of_lt (by omega)
    have hH : h < 2^k := by omega
    have hV : v%2^k=0 := hv
    have h0' : dot r v h = dot r v 0 := by
      have eq : k+(r-k)=r := by omega
      rw [← eq,dot_shift_div _ _ _ _ hV,dot_shift_div _ _ _ _ hV,Nat.div_eq_of_lt hH,Nat.zero_div]
    exact h0'

theorem dot_complement (r v h : Nat) (hh : h<2^r) :
    dot r v (2^r-1-h) = Bool.xor (lowParity r v) (dot r v h) := by
  rw [← dot_all_low_bits,← dot_xor_right]
  rw [dot_comm r v _,dot_comm r v _]
  apply dot_bit_congr
  intro i hi
  have he : 2^r-1-h=2^r-(h+1) := by omega
  rw [he,Nat.testBit_two_pow_sub_succ hh,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem complement_xor_cancel (a b c _d : Bool) :
    Bool.xor a b = Bool.xor a c ↔ b=c := by
  cases a <;> cases b <;> cases c <;> decide

theorem suffix_flat_exact (r b : Nat) (hb : b<2^r) :
    ∃ k≤r, ∀ v, FlatDot r v (2^r-1-b) (2^r-1) ↔ v%2^k=0 := by
  obtain ⟨k,hk,hprefix⟩ := prefix_flat_exact r b hb
  refine ⟨k,hk,?_⟩
  intro v
  rw [← hprefix]
  have hp := Nat.two_pow_pos r
  constructor
  · intro hf h _ hh
    have h1 := hf (2^r-1-h) (by omega) (by omega)
    have h2 := hf (2^r-1-0) (by omega) (by omega)
    have eq := h1.trans h2.symm
    rw [dot_complement _ _ _ (by omega),dot_complement _ _ _ (by omega)] at eq
    exact (complement_xor_cancel _ _ _ false).mp eq
  · intro hf h hh hU
    have h1 := hf (2^r-1-h) (by omega) (by omega)
    have h2 := hf b (Nat.zero_le _) (Nat.le_refl _)
    have hco : 2^r-1-(2^r-1-h)=h := by omega
    rw [← hco, dot_complement _ _ _ (by omega), dot_complement _ _ _ hb, h1, h2]

theorem prefix_probe_cylinder (j b : Nat) (y : Nat→Bool) (hb : b<2^(j+2)) :
    ∃ k≤j+2, ∀ v w e tag, SignedProbeFits j 0 b y w e tag →
      (SignedProbeFits j 0 b y v e tag ↔ v%2^k=w%2^k) := by
  obtain ⟨k,hk,h⟩ := prefix_flat_exact (j+2) b hb
  refine ⟨k,hk,?_⟩
  intro v w e tag h0
  rw [signed_probe_relative _ _ _ _ _ _ _ _ (Nat.zero_le _) h0,h,mod_xor_zero_iff]
  simp [dot_zero]

theorem suffix_probe_cylinder (j b : Nat) (y : Nat→Bool) (hb : b<2^(j+2)) :
    ∃ k≤j+2, ∀ v w e tag,
      SignedProbeFits j (2^(j+2)-1-b) (2^(j+2)-1) y w e tag →
      (SignedProbeFits j (2^(j+2)-1-b) (2^(j+2)-1) y v e tag ↔
        v%2^k=w%2^k ∧ (∀ η, tag=some η → lowParity (j+2) v=lowParity (j+2) w)) := by
  have hp := Nat.two_pow_pos (j+2)
  obtain ⟨k,hk,h⟩ := suffix_flat_exact (j+2) b hb
  refine ⟨k,hk,?_⟩
  intro v w e tag h0
  rw [signed_probe_relative _ _ _ _ _ _ _ _ (Nat.sub_le _ _) h0]
  have step (hf : FlatDot (j+2) (v^^^w) (2^(j+2)-1-b) (2^(j+2)-1)) :
      dot (j+2) (v^^^w) (2^(j+2)-1-b) = Bool.xor (lowParity (j+2) v) (lowParity (j+2) w) := by
    rw [← hf (2^(j+2)-1) (Nat.sub_le _ _) (Nat.le_refl _),dot_all_low_bits,lowParity_xor]
  constructor
  · rintro ⟨hf,hpiv⟩
    refine ⟨(mod_xor_zero_iff _ _ _).mp ((h _).mp hf),?_⟩
    intro _ he
    exact (xor_eq_false_iff _ _).mp ((step hf).symm.trans (hpiv _ he))
  · rintro ⟨he,hpar⟩
    have hf := (h _).mpr ((mod_xor_zero_iff _ _ _).mpr he)
    refine ⟨hf,?_⟩
    intro eta he
    rw [step hf,hpar eta he]
    simp

end N37

