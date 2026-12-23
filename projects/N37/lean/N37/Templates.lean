import N37.PhaseCount

open scoped BigOperators

namespace N37

abbrev LevelAlphabet (j : Nat) := Fin (m j) × Bool

def raw (l : LevelAlphabet j) : Letter := (l.1.val,l.2)

def levelWord (j k : Nat) : LevelAlphabet j :=
  (⟨(word j k).1,word_valid _ _⟩,(word j k).2)

@[simp] theorem raw_levelWord (j k : Nat) : raw (levelWord j k) = word j k := rfl

theorem raw_injective {j : Nat} : Function.Injective (@raw j) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (by exact congrArg (Prod.snd : Letter → Bool) h)

def tilesMet (j r n : Nat) := (r+n-1)/H j+1

theorem tile_of_pos (j r n : Nat) (k : Fin n) : (r+k.val)/H j < tilesMet j r n := by
  unfold tilesMet
  have h : r+k.val ≤ r+n-1 := by have := k.isLt; omega
  have := Nat.div_le_div_right (c := H j) h
  omega

def Compatible (j r : Nat) (w : Fin n → Letter)
    (a : Fin (q j)) (v : Fin (tilesMet j r n) → LevelAlphabet j) : Prop :=
  (∀ i, (v i).1.val = ((a.val+i.val)/B)%m j) ∧
  (∀ k : Fin n, block j (raw (v ⟨(r+k.val)/H j,tile_of_pos j r n k⟩)) ((r+k.val)%H j) = w k)

def Templates (j r : Nat) (w : Fin n → Letter) :=
  {av : Fin (q j) × (Fin (tilesMet j r n) → LevelAlphabet j) //
    Compatible j r w av.1 av.2}

noncomputable instance (j r : Nat) (w : Fin n → Letter) : Fintype (Templates j r w) := by
  classical
  unfold Templates
  infer_instance

theorem first_complete_index (j r n : Nat) (hr : r < H j)
    (hn : 2*H j ≤ n ∨ (H j=1 ∧ n=1)) :
    ∃ c : Fin (tilesMet j r n), c.val≤1 ∧ r≤H j*c.val ∧ H j*(c.val+1)≤r+n := by
  let c : Nat := if r=0 then 0 else 1
  have h0 : c≤1 := by unfold c; split <;> omega
  have h1 : r ≤ H j*c := by unfold c; split <;> simp_all; omega
  have h2 : H j*(c+1) ≤ r+n := by
    unfold c
    rcases hn with hn| ⟨hj,hn⟩
    · split <;> simp [Nat.mul_succ] <;> omega
    · have he : r=0 := by omega
      simp [he,hj,hn]
  have hc : c < tilesMet j r n := by
    unfold tilesMet
    have hp : 0<H j := H_pos _
    have hm : c*H j ≤ r+n-1 := by
      rw [Nat.mul_succ] at h2
      rw [Nat.mul_comm]
      omega
    have hd := (Nat.le_div_iff_mul_le hp).mpr hm
    omega
  exact ⟨⟨c,hc⟩,h0,h1,h2⟩

theorem compatible_full_equal (j r : Nat) (w : Fin n → Letter)
    (a a' : Templates j r w) (i : Fin (tilesMet j r n))
    (h₁ : r≤H j*i.val) (h₂ : H j*(i.val+1) ≤ r+n) :
    a.val.2 i = a'.val.2 i := by
  apply raw_injective
  apply block_injective j _ _ (a.val.2 i).1.isLt (a'.val.2 i).1.isLt
  intro z hz
  let u := H j*i.val+z-r
  have hu : u<n := by unfold u; rw [Nat.mul_succ] at h₂; omega
  let k : Fin n := ⟨u,hu⟩
  have hq : r+k.val=H j*i.val+z := by change r+u=_; unfold u; omega
  have he := divmod_mul (H j) i.val z (H_pos j) hz
  obtain ⟨ha1,ha2⟩ := a.property
  obtain ⟨hb1,hb2⟩ := a'.property
  have hi : (⟨(r+k.val)/H j,tile_of_pos j r n k⟩ : Fin (tilesMet j r n)) = i :=
    Fin.ext (by change (r+k.val)/H j = i.val; rw [hq,he.1])
  have hmod : (r+k.val)%H j=z := by rw [hq,he.2]
  have hA := ha2 k
  have hB := hb2 k
  rw [hi,hmod] at hA hB
  exact hA.trans hB.symm

theorem template_interior_full (j r n : Nat) (hr : r<H j)
    (i : Fin (tilesMet j r n)) (hi : i.val≠0) (hd : i.val+1<tilesMet j r n) :
    r≤H j*i.val ∧ H j*(i.val+1)≤r+n := by
  constructor
  · have hl := Nat.mul_le_mul_left (H j) (show 1 ≤ i.val by omega)
    rw [Nat.mul_one] at hl
    omega
  · unfold tilesMet at hd
    have hx : i.val+1 ≤ (r+n-1)/H j := by omega
    have hh := (Nat.le_div_iff_mul_le (H_pos j)).mp hx
    rw [Nat.mul_comm]
    omega

theorem residue_from_coordinate (j u v : Nat)
    (h1 : u/B % m j = v/B % m j) (h2 : u%B=v%B) :
    u%q j = v%q j := by
  have he (t : Nat) : t%q j = B*(t/B%m j)+t%B := by
    have h := Nat.div_add_mod (t%q j) B
    have hdiv : (t%q j)/B=t/B%m j := Nat.mod_mul_right_div_self _ _ _
    rw [hdiv,Nat.mod_mod_of_dvd _ (show B ∣ q j from ⟨m j,rfl⟩)] at h
    exact h.symm
  rw [he,he,h1,h2]

theorem templates_card (j r : Nat) (w : Fin n → Letter)
    (hr : r<H j) (hn : 2*H j≤n ∨ (H j=1 ∧ n=1)) :
    Fintype.card (Templates j r w) ≤ 4*B := by
  obtain ⟨c,hc0,hc1,hc2⟩ := first_complete_index j r n hr hn
  let last : Fin (tilesMet j r n) := ⟨tilesMet j r n-1,by unfold tilesMet; exact Nat.sub_lt (Nat.succ_pos _) (by decide)⟩
  let first : Fin (tilesMet j r n) := ⟨0,by unfold tilesMet; exact Nat.succ_pos _⟩
  let f (a : Templates j r w) : Fin B × Bool × Bool :=
    (⟨(a.val.1.val+c.val)%B,Nat.mod_lt _ B_pos⟩, (a.val.2 first).2, (a.val.2 last).2)
  have hf : Function.Injective f := by
    intro a b h
    have hmod := congrArg (fun z : Fin B × Bool × Bool => z.1.val) h
    have hfirst := congrArg (fun z : Fin B × Bool × Bool => z.2.1) h
    have hlast := congrArg (fun z : Fin B × Bool × Bool => z.2.2) h
    have hfull := congrArg (fun z : LevelAlphabet j => z.1.val)
        (compatible_full_equal j r w a b c hc1 hc2)
    rw [a.property.1 c,b.property.1 c] at hfull
    have he := residue_from_coordinate j _ _ hfull hmod
    have ha : a.val.1.val = b.val.1.val := by
      have hcc : c.val=0 ∨ c.val=1 := by omega
      rcases hcc with h0|h0
      · simpa [h0,Nat.mod_eq_of_lt a.val.1.isLt,Nat.mod_eq_of_lt b.val.1.isLt] using he
      · apply mod_succ_injective a.val.1.isLt b.val.1.isLt
        simpa only [h0] using he
    apply Subtype.ext
    apply Prod.ext (Fin.ext ha)
    funext i
    have hec : (a.val.2 i).1 = (b.val.2 i).1 := by
      apply Fin.ext
      rw [a.property.1 i,b.property.1 i,ha]
    by_cases h0 : i.val=0
    · have heq : i=first := Fin.ext h0
      exact Prod.ext hec (by simpa only [heq] using hfirst)
    · by_cases hl : i.val+1<tilesMet j r n
      · obtain ⟨h1,h2⟩ := template_interior_full j r n hr i h0 hl
        exact compatible_full_equal j r w a b i h1 h2
      · have hq : i.val=tilesMet j r n-1 := by have := i.isLt; omega
        have heq : i=last := Fin.ext hq
        exact Prod.ext hec (by simpa only [heq] using hlast)
  have he := Fintype.card_le_of_injective f hf
  simpa [Nat.mul_comm] using he

theorem word_block_offset (j u t : Nat) :
    word 0 (H j*u+t) = block j (word j (u+t/H j)) (t%H j) := by
  have he : H j*u+t = H j*(u+t/H j)+t%H j := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]
  conv_lhs => rw [he]
  exact word_block _ _ _ (Nat.mod_lt _ (H_pos _))

theorem word_first_shift (j M a i : Nat) :
    (word j (q j*M+a+i)).1 = ((a+i)/B)%m j := by
  rw [word_first, Nat.add_assoc]
  have hd : (q j*M+(a+i))/B = m j*M+(a+i)/B := by
    change (B*m j*M+(a+i))/B=_
    rw [Nat.mul_assoc, Nat.mul_add_div B_pos]
  rw [hd,Nat.mul_add_mod]

/-- A matching window gives a compatible template on its uniquely determined phase. -/
theorem matching_template (j r s : Nat) (w : Fin n → Letter)
    (hr : s%H j=r) (hw : OccursAt (word 0) w s) :
    Compatible j r w ⟨s/H j%q j,Nat.mod_lt _ (q_pos _)⟩
      (fun i => levelWord j (s/H j+i.val)) := by
  have he : s = H j*(s/H j)+r := by rw [← hr,Nat.div_add_mod]
  constructor
  · intro i
    change (word j (s/H j+i.val)).1 = _
    conv_lhs => rw [← Nat.div_add_mod (s/H j) (q j)]
    exact word_first_shift _ _ _ _
  · intro k
    have hw0 := hw k
    rw [he,Nat.add_assoc,word_block_offset] at hw0
    exact hw0

theorem template_reverse (j r M : Nat) (w : Fin n → Letter)
    (A : Templates j r w)
    (h : OccursAt (word j) (fun i => raw (A.val.2 i)) (q j*M+A.val.1.val)) :
    OccursAt (word 0) w (H j*(q j*M+A.val.1.val)+r) := by
  intro k
  rw [Nat.add_assoc,word_block_offset,h ⟨(r+k.val)/H j,tile_of_pos j r n k⟩]
  exact A.property.2 k

end N37

