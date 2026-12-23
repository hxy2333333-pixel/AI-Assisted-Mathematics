import N37.EndpointJoin

namespace N37

def observed (j a t i h s : Nat) : Prop :=
  a ≤ q j*i+B*h+s ∧ q j*i+B*h+s < a+t

def readAt (w : Fin t → Letter) (p : Nat) : Letter :=
  if h : p<t then w ⟨p,h⟩ else (0,false)

def RowAllowed (j a : Nat) (w : Fin t → Letter) (i h : Nat) (e : Bool) : Prop :=
  ∀ s<B, observed j a t i h s →
    (h,code e s)=readAt w (q j*i+B*h+s-a)

theorem pieceAllowed_rows (j a : Nat) (w : Fin t → Letter) (i b : Nat) (e : Bool) :
    PieceAllowed j a w i b e ↔
      ∀ h<m j, RowAllowed j a w i h (e ^^ probe j b h) := by
  constructor
  · intro hp h hh s hs ho
    have hb : B*h+s<q j := mul_add_lt_mul hs hh
    have hk : q j*i+B*h+s-a < t := by unfold observed at ho; omega
    let k : Fin t := ⟨q j*i+B*h+s-a,hk⟩
    have he : a+k.val=q j*i+(B*h+s) := by change a+(q j*i+B*h+s-a)=q j*i+(B*h+s); unfold observed at ho; omega
    have hdiv : (a+k.val)/q j=i := by
      rw [he,Nat.mul_add_div (q_pos _),Nat.div_eq_of_lt hb,Nat.add_zero]
    have hmod : (a+k.val)%q j=B*h+s := by
      rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    have hc := hp k hdiv
    rw [hmod,image_at _ _ _ _ hs] at hc
    simp only [readAt,dif_pos hk]
    exact hc
  · intro hr k hk
    let p := (a+k.val)%q j
    let h := p/B
    let s := p%B
    have hp : B*h+s=p := Nat.div_add_mod p B
    have hpos : B>0 := by decide
    have hs : s<B := Nat.mod_lt _ hpos
    have hpm : p<q j := Nat.mod_lt _ (q_pos _)
    have hh : h<m j := by
      unfold h
      rw [Nat.div_lt_iff_lt_mul hpos]
      simpa [q,Nat.mul_comm] using hpm
    have he : q j*i+B*h+s=a+k.val := by
      rw [Nat.add_assoc,hp,← hk]
      exact Nat.div_add_mod _ _
    have ho : observed j a t i h s := by unfold observed; rw [he]; have := k.isLt; omega
    have hc := hr h hh s hs ho
    rw [he,Nat.add_sub_cancel_left,readAt,dif_pos k.isLt] at hc
    change image j (b,e) p=w k
    rw [← hp,image_at _ _ _ _ hs]
    exact hc

def forcedRow (j a : Nat) (w : Fin t → Letter) (i h : Nat) : Prop :=
  ¬ (RowAllowed j a w i h false ∧ RowAllowed j a w i h true)

theorem observed_mid_forced (j a : Nat) (w : Fin t → Letter) (i h : Nat)
    (ho : observed j a t i h 3) : forcedRow j a w i h := by
  have hs : 3<B := by decide
  rintro ⟨h0,h1⟩
  have hz := (h0 3 hs ho).trans (h1 3 hs ho).symm
  have hq := congrArg Prod.snd hz
  simpa using hq

theorem forced_has_read (j a : Nat) (w : Fin t → Letter) (i h : Nat)
    (hf : forcedRow j a w i h) : ∃ s<B, observed j a t i h s := by
  classical
  by_contra hn
  apply hf
  exact ⟨fun s hs ho => (hn ⟨s,hs,ho⟩).elim,fun s hs ho => (hn ⟨s,hs,ho⟩).elim⟩

theorem forced_between (j a : Nat) (w : Fin t → Letter) (i l h r : Nat)
    (hl : forcedRow j a w i l) (hr : forcedRow j a w i r)
    (hlo : l≤h) (hhi : h≤r) : forcedRow j a w i h := by
  rcases hlo.eq_or_lt with he|he
  · rwa [← he]
  rcases hhi.eq_or_lt with he'|he'
  · rwa [he']
  obtain ⟨u,hu,hu'⟩ := forced_has_read _ _ _ _ _ hl
  obtain ⟨v,hv,hv'⟩ := forced_has_read _ _ _ _ _ hr
  apply observed_mid_forced
  unfold observed at *
  have hb : B=128 := rfl
  simp only [hb] at *
  omega

theorem forced_zero (j a : Nat) (w : Fin t → Letter) (i h : Nat)
    (ha : a≤q j*i) (hf : forcedRow j a w i h) : forcedRow j a w i 0 := by
  by_cases h0 : h=0
  · rwa [← h0]
  obtain ⟨s,hs,ho⟩ := forced_has_read _ _ _ _ _ hf
  apply observed_mid_forced
  unfold observed at *
  have hb : B=128 := rfl
  simp only [hb] at *
  omega

theorem forced_last (j a : Nat) (w : Fin t → Letter) (i h : Nat)
    (hh : h<m j) (ha : q j*(i+1)≤a+t) (hf : forcedRow j a w i h) :
    forcedRow j a w i (m j-1) := by
  by_cases h0 : h=m j-1
  · rwa [← h0]
  obtain ⟨s,hs,ho⟩ := forced_has_read _ _ _ _ _ hf
  apply observed_mid_forced
  unfold observed at *
  rw [Nat.mul_succ] at ha
  have hm : q j=B*m j := rfl
  have hb : B=128 := rfl
  simp only [hb] at *
  omega

inductive Reading where
  | empty
  | free
  | interval (lo hi : Nat) (y : Nat→Bool)

def Reading.matchSign (R : Reading) (j b : Nat) (e : Bool) : Prop :=
  match R with
  | .empty => False
  | .free => True
  | .interval lo hi y => ∀ h, lo≤h → h≤hi → (e ^^ probe j b h)=y h

structure Reading.Valid (R : Reading) (m : Nat) (left right : Prop) : Prop where
  range : ∀ lo hi y, R=.interval lo hi y → lo≤hi ∧ hi<m
  left : left → ∀ lo hi y, R=.interval lo hi y → lo=0
  right : right → ∀ lo hi y, R=.interval lo hi y → hi=m-1

theorem normalize_reading (j a : Nat) (w : Fin t → Letter) (i : Nat) :
    ∃ R : Reading, R.Valid (m j) (a≤q j*i) (q j*(i+1)≤a+t) ∧
      ∀ b e, PieceAllowed j a w i b e ↔ R.matchSign j b e := by
  classical
  by_cases hb : ∃ h<m j, ¬ RowAllowed j a w i h false ∧ ¬ RowAllowed j a w i h true
  · obtain ⟨h,hh,hf,ht⟩ := hb
    refine ⟨.empty,⟨by simp,by simp,by simp⟩,?_⟩
    intro b e
    rw [pieceAllowed_rows]
    refine ⟨fun he => ?_,False.elim⟩
    have he' := he h hh
    cases heq : (e ^^ probe j b h) <;> rw [heq] at he' <;> exact (by contradiction : False)
  · let S := (Finset.range (m j)).filter (forcedRow j a w i)
    have hm (h : Nat) : h∈S ↔ h<m j ∧ forcedRow j a w i h := by simp [S]
    by_cases hS : S.Nonempty
    · let lo := S.min' hS
      let hi := S.max' hS
      let y := fun h => decide (RowAllowed j a w i h true)
      have hl := (hm lo).mp (Finset.min'_mem _ _)
      have hh := (hm hi).mp (Finset.max'_mem _ _)
      have hlo : lo≤hi := Finset.min'_le _ _ (Finset.max'_mem _ _)
      have hc (h : Nat) (hr : h<m j) : forcedRow j a w i h ↔ lo≤h ∧ h≤hi :=
        ⟨fun hf => ⟨Finset.min'_le _ _ ((hm h).mpr ⟨hr,hf⟩),Finset.le_max' _ _ ((hm h).mpr ⟨hr,hf⟩)⟩,
          fun he => forced_between _ _ _ _ _ _ _ hl.2 hh.2 he.1 he.2⟩
      refine ⟨.interval lo hi y,⟨?_,?_,?_⟩,?_⟩
      · intro l r z he
        injection he with h1 h2 h3
        exact ⟨h1 ▸ h2 ▸ hlo,h2 ▸ hh.1⟩
      · intro ha l r z he
        injection he with h1 h2 h3
        have hf := forced_zero _ _ _ _ _ ha hl.2
        have h0 : 0<m j := by have := four_le_m j; omega
        have hz : lo≤0 := ((hc 0 h0).mp hf).1
        omega
      · intro ha l r z he
        injection he with h1 h2 h3
        have hf := forced_last _ _ _ _ _ hh.1 ha hh.2
        have h0 : m j-1<m j := by have := four_le_m j; omega
        have hz : m j-1≤hi := ((hc _ h0).mp hf).2
        omega
      have heq (h : Nat) (hr : h<m j) (hf : forcedRow j a w i h) (e : Bool) :
          RowAllowed j a w i h e ↔ e=y h := by
        have hn : RowAllowed j a w i h false ∨ RowAllowed j a w i h true := by
          by_contra hn
          exact hb ⟨h,hr,fun h0 => hn (Or.inl h0),fun h1 => hn (Or.inr h1)⟩
        rcases hn with h0|h1
        · have h1 : ¬ RowAllowed j a w i h true := fun h1 => hf ⟨h0,h1⟩
          cases e <;> simp [y,h0,h1]
        · have h0 : ¬ RowAllowed j a w i h false := fun h0 => hf ⟨h0,h1⟩
          cases e <;> simp [y,h0,h1]
      intro b e
      rw [pieceAllowed_rows]
      constructor
      · intro hs h h1 h2
        have h0 : h<m j := by omega
        exact (heq h h0 ((hc h h0).mpr ⟨h1,h2⟩) _).mp (hs h h0)
      · intro hs h hh'
        by_cases hf : forcedRow j a w i h
        · have h' := (hc h hh').mp hf
          exact (heq h hh' hf _).mpr (hs h h'.1 h'.2)
        · have h' : RowAllowed j a w i h false ∧ RowAllowed j a w i h true := by
            simpa only [forcedRow,not_not] using hf
          cases (e ^^ probe j b h)
          · exact h'.1
          · exact h'.2
    · refine ⟨.free,⟨by simp,by simp,by simp⟩,?_⟩
      intro b e
      rw [pieceAllowed_rows]
      refine ⟨fun _ => trivial,fun _ h hh => ?_⟩
      have hf : ¬ forcedRow j a w i h := fun hc => hS ⟨h,(hm _).mpr ⟨hh,hc⟩⟩
      have h' : RowAllowed j a w i h false ∧ RowAllowed j a w i h true := by
        simpa only [forcedRow,not_not] using hf
      cases (e ^^ probe j b h)
      · exact h'.1
      · exact h'.2

theorem probe_mod_parent (j b h : Nat) :
    probe j (b%m (j+1)) h=probe j b h := by
  have hr : m (j+1)=2*2^(j+2) := by unfold m; rw [show j+1+2=(j+2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have he : (b%m (j+1)).testBit 0=b.testBit 0 := by
    unfold m
    rw [Nat.testBit_mod_two_pow]
    simp
  unfold probe
  rw [he,hr,Nat.mod_mul_right_div_self]
  congr 1
  apply dot_bit_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem image_mod_parent (j b : Nat) (e : Bool) (s : Nat) :
    image j (b%m (j+1),e) s=image j (b,e) s := by simp [image,probe_mod_parent]

theorem pieceAllowed_mod (j a : Nat) (w : Fin t→Letter) (i b : Nat) (e : Bool) :
    PieceAllowed j a w i (b%m (j+1)) e ↔ PieceAllowed j a w i b e := by
  unfold PieceAllowed
  simp only [image_mod_parent]

theorem sign_read_address (j lo hi b : Nat) (y : Nat→Bool) (T : Option Bool) :
    SignedAddress j lo hi y T b ↔
      ∃ e : Bool, (∀ z, T=some z → e=z) ∧
        (Reading.interval lo hi y).matchSign j b e := by
  unfold SignedAddress SignedProbeFits Reading.matchSign
  rw [← address_partition b]

end N37
