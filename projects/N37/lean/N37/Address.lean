import N37.Discrepancy

namespace N37

theorem xor_reorder (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
    Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem and_xor (a b c : Bool) :
    (a && Bool.xor b c) = Bool.xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem dot_xor_right (r v a b : Nat) :
    dot r v (a ^^^ b) = Bool.xor (dot r v a) (dot r v b) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dot, Nat.testBit_xor, and_xor, ih, xor_reorder]

theorem dot_split (k r v h : Nat) :
    dot (k+r) v h = Bool.xor (dot k v h) (dot r (v/2^k) (h/2^k)) := by
  induction r with
  | zero => simp [dot]
  | succ r ih =>
    change Bool.xor (dot (k+r) v h) (v.testBit (k+r) && h.testBit (k+r)) =
      Bool.xor (dot k v h) (Bool.xor (dot r (v/2^k) (h/2^k))
        ((v/2^k).testBit r && (h/2^k).testBit r))
    simp only [Nat.testBit_div_two_pow]
    rw [ih, Nat.add_comm r k, Bool.xor_assoc]

theorem dot_split_low (r v h : Nat) :
    dot (r+1) v h =
    Bool.xor (v.testBit 0 && h.testBit 0) (dot r (v/2) (h/2)) := by
  rw [Nat.add_comm, dot_split]
  simp [dot]

theorem dot_all_low_bits (k v : Nat) : dot k v (2^k-1) = lowParity k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [dot_split_low, lowParity, Nat.testBit_two_pow_sub_one]
    have eq : (2^(k+1)-1)/2 = 2^k-1 := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    simp [eq, ih]

/-- Binary carrying: the xor between two successive nonnegative integers
has ones precisely in one nonempty initial segment of the bit string. -/
theorem consecutive_xor_low_ones (t : Nat) (ht : 0<t) :
    ∃ c > 0, (t-1) ^^^ t = 2^c-1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hodd : t%2=1
    · refine ⟨1, by decide, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      cases i with
      | zero =>
        have h : (t-1)%2=0 := by omega
        simp [Nat.testBit_zero,h,hodd]
      | succ i =>
        rw [Nat.testBit_add_one, Nat.testBit_add_one,
          show (t-1)/2=t/2 by omega]
        simp
    · have h0 : t%2=0 := by omega
      have ht2 : 0<t/2 := by omega
      obtain ⟨c,hc,he⟩ := ih (t/2) (by omega) ht2
      refine ⟨c+1, by omega, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      cases i with
      | zero =>
        have h : (t-1)%2=1 := by omega
        simp [Nat.testBit_zero,h,h0]
      | succ i =>
        rw [Nat.testBit_add_one, Nat.testBit_add_one,
          show (t-1)/2=t/2-1 by omega]
        have h := congrArg (fun z : Nat => z.testBit i) he
        simpa only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.succ_lt_succ_iff] using h

theorem consecutive_carry_short (t c : Nat) (ht : 0<t)
    (h : (t-1) ^^^ t = 2^c-1) (hn : t%8≠0) : c≤3 := by
  by_cases hc : c≤3
  · exact hc
  exfalso
  have h3 := congrArg (fun z : Nat => z.testBit 3) h
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at h3
  have hh3 : 3<c := by omega
  rw [show decide (3<c)=true by simp [hh3]] at h3
  have hs : (t-1)/8=t/8 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h3
  change (decide ((t-1)/8%2=1) ^^ decide (t/8%2=1))=true at h3
  rw [hs] at h3
  simp at h3

/-- Four consecutive transitions have at most one long carry. -/
theorem at_most_one_long_carry (a u v : Nat)
    (hu : a<u) (hu' : u≤a+4) (hv : a<v) (hv' : v≤a+4)
    (h1 : u%8=0) (h2 : v%8=0) : u=v := by omega


theorem dot_comm (r v h : Nat) : dot r v h = dot r h v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dot, ih, Bool.and_comm]

theorem dot_xor_left (r a b h : Nat) :
    dot r (a^^^b) h = Bool.xor (dot r a h) (dot r b h) := by
  rw [dot_comm r (a^^^b) h,dot_xor_right,dot_comm r h a,dot_comm r h b]

theorem dot_bit_congr (r : Nat) {v w : Nat} (h : ∀ i<r, v.testBit i=w.testBit i)
    (x : Nat) : dot r v x = dot r w x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dot,h _ (Nat.lt_succ_self _),ih (fun i hi => h i (by omega))]

theorem lowParity_mod (r v : Nat) : lowParity r (v%2^r) = lowParity r v := by
  rw [← dot_all_low_bits, ← dot_all_low_bits, dot_comm _ (v%2^r) _, dot_comm _ v _,dot_mod_right]

theorem lowParity_zero (k : Nat) : lowParity k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lowParity,ih]

theorem dot_ones_min (r c v : Nat) : dot r v (2^c-1) = lowParity (min r c) v := by
  by_cases h : r ≤ c
  · rw [Nat.min_eq_left h, ← dot_all_low_bits]
    rw [dot_comm r v _,dot_comm r v _]
    exact dot_bit_congr r (fun i hi => by simp [show i<c by omega, hi]) v
  · have hcr : c ≤ r := by omega
    rw [Nat.min_eq_right hcr, ← dot_all_low_bits]
    rw [dot_comm r v _, dot_comm c v _]
    exact dot_shrink hcr (by have := Nat.two_pow_pos c; omega)

theorem parity_low_zero (c v : Nat) (hc : c≤3) (hv : v%8=0) :
    lowParity c v = false := by
  have hd : 2^c ∣ 8 := Nat.pow_dvd_pow 2 hc
  have hm : v%2^c=0 := by
    rw [← Nat.mod_mod_of_dvd v hd,hv,Nat.zero_mod]
  rw [← lowParity_mod,hm,lowParity_zero]

theorem xor_eq_false_iff (a b : Bool) : Bool.xor a b = false ↔ a=b := by
  cases a <;> cases b <;> decide

theorem consecutive_dot_parity (r c v t : Nat)
    (h : (t-1)^^^t=2^c-1) :
    dot r v (t-1) = dot r v t ↔ lowParity (min r c) v = false := by
  rw [← xor_eq_false_iff, ← dot_xor_right,h,dot_ones_min]

theorem consecutive_const (f : Nat → Bool) (a l : Nat) :
    (∀ i ≤ l, f (a+i)=f a) ↔ (∀ i < l, f (a+i)=f (a+i+1)) := by
  constructor
  · intro h i hi
    exact (h i (by omega)).trans (by rw [Nat.add_assoc,h (i+1) (by omega)])
  · intro h i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 := h i (by omega)
      simpa only [Nat.add_assoc] using h0.symm.trans (ih (by omega))

/-- Once the first three bits of the varying quotient have been fixed,
an interval of at most five consecutive quotient addresses needs only
one further parity test. The selected parity length is independent of v. -/
theorem quotient_trace_at_most_one_parity (r a l : Nat) (hl : l≤4) :
    ∃ c≤r, ∀ v : Nat, v%8=0 →
      ((∀ i≤l, dot r v (a+i)=dot r v a) ↔ lowParity c v=false) := by
  by_cases h : ∃ i < l, (a+i+1)%8=0
  · obtain ⟨k,hk,hkl⟩ := h
    obtain ⟨c,hc,hbit⟩ := consecutive_xor_low_ones (a+k+1) (by omega)
    refine ⟨min r c,Nat.min_le_left _ _,?_⟩
    intro v hv
    rw [consecutive_const]
    constructor
    · intro h
      have hx := h k hk
      have hh := (consecutive_dot_parity r c v (a+k+1) hbit)
      have he : a+k+1-1=a+k := by omega
      exact hh.mp (by rwa [he])
    · intro hv0 i hi
      by_cases hcase : (a+i+1)%8=0
      · have he := at_most_one_long_carry a (a+i+1) (a+k+1)
          (by omega) (by omega) (by omega) (by omega) hcase hkl
        have hik : i=k := by omega
        have hb := (consecutive_dot_parity r c v (a+k+1) hbit).mpr hv0
        simpa only [hik, Nat.add_sub_cancel] using hb
      · obtain ⟨c',_,hbit'⟩ := consecutive_xor_low_ones (a+i+1) (by omega)
        have hc' := consecutive_carry_short (a+i+1) c' (by omega) hbit' hcase
        have hmin : min r c'≤3 := Nat.le_trans (Nat.min_le_right _ _) hc'
        have hb := (consecutive_dot_parity r c' v (a+i+1) hbit').mpr (parity_low_zero _ _ hmin hv)
        simpa only [Nat.add_sub_cancel] using hb
  · refine ⟨0,Nat.zero_le _,?_⟩
    intro v hv
    rw [consecutive_const]
    constructor
    · intro _; rfl
    · intro _ i hi
      have hcase : (a+i+1)%8≠0 := fun hi' => h ⟨i,hi,hi'⟩
      obtain ⟨c,_,hbit⟩ := consecutive_xor_low_ones (a+i+1) (by omega)
      have hc := consecutive_carry_short (a+i+1) c (by omega) hbit hcase
      have hmin : min r c ≤ 3 := Nat.le_trans (Nat.min_le_right _ _) hc
      have hb := (consecutive_dot_parity r c v (a+i+1) hbit).mpr (parity_low_zero _ _ hmin hv)
      simpa only [Nat.add_sub_cancel] using hb

end N37

