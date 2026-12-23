import N37.Address

namespace N37

def FlatDot (r v a b : Nat) : Prop :=
  ∀ h, a ≤ h → h ≤ b → dot r v h = dot r v a

theorem dot_zero_left (r h : Nat) : dot r 0 h = false := by
  rw [dot_comm,dot_zero]

theorem low_mod_vanish (k v h : Nat) (hv : v%2^k=0) : dot k v h=false := by
  rw [dot_comm,← dot_mod_right k h v,hv,dot_zero]

theorem dot_shift_div (k R v h : Nat) (hv : v%2^k=0) :
    dot (k+R) v h = dot R (v/2^k) (h/2^k) := by
  rw [dot_split,low_mod_vanish _ _ _ hv]; simp

theorem flat_push_low (k R v a b : Nat) (hab : a≤b) (hspan : 2*2^k≤b+1-a)
    (hflat : FlatDot (k+R) v a b) : v%2^k=0 := by
  let D := 2^k
  have hD : 0<D := Nat.two_pow_pos _
  let T := a/D+1
  let h0 := D*T
  have hlo : a≤h0 := by
    have h := Nat.div_add_mod a D
    have hmod := Nat.mod_lt a hD
    unfold h0 T
    rw [Nat.mul_succ]
    omega
  have hhi : h0 ≤ a+D := by
    have h := Nat.div_add_mod a D
    unfold h0 T
    rw [Nat.mul_succ]
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
  by_cases hi : i<k
  · have hd : 2^i<D := Nat.pow_lt_pow_right (by decide) hi
    have hs0 := hflat h0 hlo (by omega)
    have hhi' : h0 ≤ a+2^k := hhi
    have hd' : 2^i < 2^k := hd
    have hs1 := hflat (h0+2^i) (Nat.le_trans hlo (Nat.le_add_right _ _)) (by omega)
    have rel : dot (k+R) v (h0+2^i)=dot (k+R) v h0 := hs1.trans hs0.symm
    have he0 := divmod_mul D T 0 hD hD
    have he1 := divmod_mul D T (2^i) hD hd
    have he : h0/D=T := by simpa only [h0,Nat.add_zero] using he0.1
    have hm : h0%D=0 := by simpa only [h0,Nat.add_zero] using he0.2
    have h1 : (h0+2^i)/D=T := he1.1
    have h2 : (h0+2^i)%D=2^i := he1.2
    rw [dot_split,dot_split] at rel
    conv at rel =>
      lhs; rw [← dot_mod_right k v (h0+2^i), h2, dot_pow _ hi, h1]
    conv at rel =>
      rhs; rw [← dot_mod_right k v h0,hm,dot_zero,he]
    have hv : v.testBit i=false := by
      cases hd0 : dot R (v/2^k) T <;> simp [hd0] at rel <;> simpa using rel
    simp [hi,hv]
  · simp [hi]

theorem quotient_representative (D a b c : Nat) (hD : 0<D) (ha : a/D≤c) (hb : c≤b/D)
    (hab : a≤b) :
    ∃ h, a≤h ∧ h≤b ∧ h/D=c := by
  by_cases he : c=a/D
  · exact ⟨a,Nat.le_refl _,hab,he.symm⟩
  · refine ⟨D*c, ?_, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hD).mp (by omega))
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hD).mp hb
    · simpa only [Nat.add_zero] using (divmod_mul D c 0 hD hD).1

theorem flat_quotient (k R v a b : Nat) (hab : a≤b) (hv : v%2^k=0) :
    FlatDot (k+R) v a b ↔ FlatDot R (v/2^k) (a/2^k) (b/2^k) := by
  constructor
  · intro h c ha hc
    obtain ⟨d,hd,hd',hdiv⟩ := quotient_representative (2^k) a b c (Nat.two_pow_pos _) ha hc hab
    have eq := h d hd hd'
    rw [dot_shift_div _ _ _ _ hv,dot_shift_div _ _ _ _ hv,hdiv] at eq
    exact eq
  · intro h d hd hd'
    rw [dot_shift_div _ _ _ _ hv,dot_shift_div _ _ _ _ hv]
    exact h _ (Nat.div_le_div_right hd) (Nat.div_le_div_right hd')

theorem quotient_span_four (D a b : Nat) (hD : 0<D)
    (hspan : b+1-a < 4*D) : b/D-a/D ≤ 4 := by
  let v := a/D+5
  have hv : b < D*v := by
    unfold v
    rw [Nat.mul_add]
    have h0 := Nat.div_add_mod a D
    have h1 := Nat.mod_lt a hD
    have hex : D*5= D+4*D := by ring
    rw [hex]
    omega
  have hh : b/D<v := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [Nat.mul_comm] using hv)
  omega

theorem flat_eq_consecutive (r v a b : Nat) (hab : a≤b) :
    FlatDot r v a b ↔ ∀ i ≤ b-a, dot r v (a+i)=dot r v a := by
  constructor
  · intro h i hi; exact h _ (by omega) (by omega)
  · intro h i hi hj
    have he : i=a+(i-a) := by omega
    exact he ▸ h (i-a) (by omega)

/-- The quantitative-address trace reduction underlying the internal
piece: a contiguous interval of probes fixes the low bits and, on
each choice of the next three bits, at most one quotient parity.
For this homogeneous form the fixed next-three bits are zero. -/
theorem flat_interval_classification (r a b : Nat) (hab : a≤b) (hb : b<2^r) :
    ∃ k≤r, ∃ c≤r-k, ∀ v, (v/2^k)%8=0 →
      (FlatDot r v a b ↔ v%2^k=0 ∧ lowParity c (v/2^k)=false) := by
  by_cases he : a=b
  · subst b
    refine ⟨0,Nat.zero_le _,0,Nat.zero_le _,?_⟩
    intro v _
    constructor
    · intro _; simp [lowParity,Nat.mod_one]
    · intro _ h h1 h2
      have he : h=a := by omega
      rw [he]
  · let L := b+1-a
    have hL : 0<L/2 := by unfold L; omega
    obtain ⟨k,hlo,hhi⟩ := power_sandwich (L/2) hL
    have hD : 0<2^k := Nat.two_pow_pos _
    have hspan1 : 2*2^k≤L := by omega
    have hspan2 : L<4*2^k := by omega
    have hk : k≤r := by
      by_cases hc : k≤r
      · exact hc
      · have hbad : 2^r < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
        unfold L at *
        omega
    let R := r-k
    have hr : k+R=r := by unfold R; omega
    let u := a/2^k
    let l := b/2^k-u
    have hx : l≤4 := quotient_span_four _ _ _ hD hspan2
    obtain ⟨c,hc,hs⟩ := quotient_trace_at_most_one_parity R u l hx
    refine ⟨k,hk,c,hc,?_⟩
    intro v hv
    constructor
    · intro heq
      have hf : FlatDot (k+R) v a b := by rw [hr]; exact heq
      have hm := flat_push_low k R v a b hab hspan1 hf
      refine ⟨hm,(hs _ hv).mp ?_⟩
      have hshort := (flat_quotient k R v a b hab hm).mp hf
      exact (flat_eq_consecutive _ _ _ _ (Nat.div_le_div_right hab)).mp hshort
    · rintro ⟨hm,hpar⟩
      have hspan := (hs _ hv).mpr hpar
      have hh : FlatDot R (v/2^k) (a/2^k) (b/2^k) :=
        (flat_eq_consecutive _ _ _ _ (Nat.div_le_div_right hab)).mpr hspan
      have hs := (flat_quotient k R v a b hab hm).mpr hh
      rwa [hr] at hs

end N37

