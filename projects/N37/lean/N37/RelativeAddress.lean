import N37.FlatAddress

namespace N37

theorem xor_div_pow (k a b : Nat) :
    (a^^^b)/2^k = (a/2^k)^^^(b/2^k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two_pow]

theorem mod_xor_zero_iff (k a b : Nat) :
    (a^^^b)%2^k=0 ↔ a%2^k=b%2^k := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i<k
    · have he := congrArg (fun z : Nat => z.testBit i) h
      simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
        Nat.testBit_xor, Nat.zero_testBit] at he
      simpa [hi] using (xor_eq_false_iff _ _).mp he
    · simp [hi]
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i<k
    · have he := congrArg (fun z : Nat => z.testBit i) h
      simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at he
      simp [hi,he]
    · simp [hi]

theorem lowParity_xor (k a b : Nat) :
    lowParity k (a^^^b) = Bool.xor (lowParity k a) (lowParity k b) := by
  rw [← dot_all_low_bits,← dot_all_low_bits,← dot_all_low_bits,dot_xor_left]

theorem lowParity_split (k h v : Nat) :
    lowParity (k+h) v = Bool.xor (lowParity k v) (lowParity h (v/2^k)) := by
  induction k generalizing v with
  | zero => simp [lowParity]
  | succ k ih =>
    rw [Nat.succ_add,lowParity,ih,lowParity]
    have hdiv : (v/2)/2^k=v/2^(k+1) := by
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
    rw [hdiv,Bool.xor_assoc]

theorem probe_even_offset (j v h : Nat) (e : Bool) :
    probe j (2*v+e.toNat) h =
      Bool.xor (e && h.testBit 0 && h.testBit 1) (dot (j+2) v h) := by
  unfold probe
  cases e <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  · have hd : (2*v)/2=v := by omega
    simp [Nat.testBit_zero,hd]
  · have hd : (2*v+1)/2=v := by omega
    have hm : (2*v+1)%2=1 := by omega
    simp [Nat.testBit_zero,hd,hm]

theorem probe_even_compare (j v w h : Nat) (e : Bool) :
    Bool.xor (probe j (2*v+e.toNat) h) (probe j (2*w+e.toNat) h) =
      dot (j+2) (v^^^w) h := by
  rw [probe_even_offset,probe_even_offset,xor_reorder,dot_xor_left]
  simp

def ProbeFits (j a b : Nat) (y : Nat → Bool) (v : Nat) (e : Bool) : Prop :=
  ∃ η : Bool, ∀ h, a≤h → h≤b →
    Bool.xor η (probe j (2*v+e.toNat) h)=y h

theorem xor_cancellation_pair (s s' p p' : Bool) :
    Bool.xor s p = Bool.xor s' p' ↔ Bool.xor p p' = Bool.xor s s' := by
  cases s <;> cases s' <;> cases p <;> cases p' <;> decide

theorem interval_probe_relative (j a b : Nat) (y : Nat → Bool) (v w : Nat) (e : Bool)
    (hab : a≤b) (hw : ProbeFits j a b y w e) :
    ProbeFits j a b y v e ↔ FlatDot (j+2) (v^^^w) a b := by
  obtain ⟨ηw,hw⟩ := hw
  constructor
  · rintro ⟨ηv,hv⟩ h hh hh'
    have h0 := (xor_cancellation_pair _ _ _ _).mp ((hv h hh hh').trans (hw h hh hh').symm)
    have h1 := (xor_cancellation_pair _ _ _ _).mp ((hv a (Nat.le_refl _) hab).trans (hw a (Nat.le_refl _) hab).symm)
    rw [probe_even_compare] at h0 h1
    exact h0.trans h1.symm
  · intro hf
    let ηv := Bool.xor (dot (j+2) (v^^^w) a) ηw
    refine ⟨ηv, ?_⟩
    intro h hh hh'
    rw [← hw h hh hh', xor_cancellation_pair, probe_even_compare,hf _ hh hh']
    dsimp only [ηv]
    cases ηw <;> cases dot (j+2) (v^^^w) a <;> decide

theorem div_mod_refine (k t v : Nat) :
    v%2^(k+t) = 2^k*((v/2^k)%2^t)+v%2^k := by
  rw [Nat.pow_add]
  have he := Nat.div_add_mod (v%(2^k*2^t)) (2^k)
  rw [Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 2^k∣2^k*2^t from ⟨_,rfl⟩)] at he
  exact he.symm

theorem div_mod_refine_iff (k t v w : Nat) :
    v%2^(k+t)=w%2^(k+t) ↔
      v%2^k=w%2^k ∧ v/2^k%2^t=w/2^k%2^t := by
  constructor
  · intro he
    have h1 := congrArg (· % 2^k) he
    have h2 := congrArg (· / 2^k) he
    simp only [Nat.pow_add,Nat.mod_mod_of_dvd _ (show 2^k∣2^k*2^t from ⟨_,rfl⟩)] at h1
    simp only [Nat.pow_add,Nat.mod_mul_right_div_self] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    rw [div_mod_refine,div_mod_refine,h1,h2]

theorem parity_after_three (c z : Nat) (hz : z%8=0) :
    lowParity c z = lowParity (c-3) (z/8) := by
  by_cases he : c≤3
  · rw [parity_low_zero _ _ he hz, show c-3=0 by omega]
    rfl
  · conv_lhs => rw [show c=3+(c-3) by omega,lowParity_split]
    rw [parity_low_zero _ _ (Nat.le_refl _) hz, Bool.false_xor]
    rfl

/-- For fixed quadratic bit and fixed next-three quotient bits,
the exact set of compatible parent parameters is a low residue
and one quotient-parity prescription. -/
theorem relative_interval_cylinder (j a b : Nat) (y : Nat→Bool)
    (hab : a≤b) (hb : b<2^(j+2)) :
    ∃ k c, ∀ (v w : Nat) (e : Bool), ProbeFits j a b y w e →
      v/2^k%8=w/2^k%8 →
      (ProbeFits j a b y v e ↔
        v%2^(k+3)=w%2^(k+3) ∧
        lowParity c (v/2^(k+3))=lowParity c (w/2^(k+3))) := by
  obtain ⟨k,_,c,_,hc⟩ := flat_interval_classification (j+2) a b hab hb
  refine ⟨k,c-3,?_⟩
  intro v w e hw h3
  have q0 : (v^^^w)/2^k%8=0 := by
    rw [xor_div_pow]
    exact (mod_xor_zero_iff 3 _ _).mpr h3
  rw [interval_probe_relative _ _ _ _ _ _ _ hab hw, hc _ q0, mod_xor_zero_iff,
    parity_after_three _ _ q0]
  have hdiv : (v^^^w)/2^k/8=(v^^^w)/2^(k+3) := by rw [Nat.div_div_eq_div_mul,Nat.pow_add]
  rw [hdiv,xor_div_pow,lowParity_xor,xor_eq_false_iff,div_mod_refine_iff]
  exact ⟨fun ⟨h1,h2⟩ => ⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,_⟩,h2⟩ => ⟨h1,h2⟩⟩

end N37

