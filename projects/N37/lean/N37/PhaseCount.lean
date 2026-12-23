import N37.Seam

open scoped BigOperators

namespace N37

def maskOf (u v : Bool) : Mask :=
  ⟨u.toNat+2*v.toNat, by cases u <;> cases v <;> decide⟩

theorem maskOf_accepts (u v e : Bool) :
    accepts (maskOf u v) e = (if e then v else u) := by
  cases u <;> cases v <;> cases e <;> decide

def PieceAllowed (j a : Nat) (w : Fin t → Letter) (i b : Nat) (e : Bool) : Prop :=
  ∀ k : Fin t, (a+k.val)/q j=i → image j (b,e) ((a+k.val)%q j)=w k

noncomputable def pieceMask (j a : Nat) (w : Fin t → Letter) (b i : Nat) : Mask := by
  classical
  exact maskOf (decide (PieceAllowed j a w i b false)) (decide (PieceAllowed j a w i b true))

theorem pieceMask_iff (j a : Nat) (w : Fin t → Letter) (b i : Nat) (e : Bool) :
    accepts (pieceMask j a w b i) e = true ↔ PieceAllowed j a w i b e := by
  classical
  unfold pieceMask
  rw [maskOf_accepts]
  cases e <;> simp

def parentsMet (j a t : Nat) := (a+t-1)/q j+1

theorem parentsMet_bound (j a t : Nat) (ha : a < q j) (ht : t ≤ 2*q j+1) :
    parentsMet j a t ≤ 3 := by
  unfold parentsMet
  have h : a+t-1 < 3*q j := by have := q_pos j; omega
  have := (Nat.div_lt_iff_lt_mul (q_pos j)).mpr h
  omega

theorem parent_of_position (j a t : Nat) (k : Fin t) :
    (a+k.val)/q j < parentsMet j a t := by
  unfold parentsMet
  have h : a+k.val ≤ a+t-1 := by have := k.isLt; omega
  have := Nat.div_le_div_right (c := q j) h
  omega

theorem letter_at_offset (j p l : Nat) :
    word j (q j*p+l) =
      image j (word (j+1) (p+l/q j)) (l%q j) := by
  have he : q j*p+l = q j*(p+l/q j)+l%q j := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]
  conv_lhs => rw [he]
  exact word_at _ _ _ (Nat.mod_lt _ (q_pos _))

theorem piece_decomposition (j a : Nat) (w : Fin t → Letter) (M : Nat) :
    OccursAt (word j) w (q j*M+a) ↔ ∀ i < parentsMet j a t,
      let P := word (j+1) (M+i)
      PieceAllowed j a w i P.1 P.2 := by
  constructor
  · intro h i hi
    dsimp only
    intro k hk
    have h1 := h k
    rw [Nat.add_assoc, letter_at_offset, hk] at h1
    simpa only [Prod.mk.eta] using h1
  · intro h k
    have h1 := h ((a+k.val)/q j) (parent_of_position j a t k) k rfl
    rw [Nat.add_assoc, letter_at_offset]
    simpa only [Prod.mk.eta] using h1

def codePhase (j u : Nat) : Bool :=
  let parent := word (j+1) (u/m j)
  Bool.xor parent.2 (probe j parent.1 (u%m j))

theorem word_at_code (j u s : Nat) (hs : s<B) :
    word j (B*u+s) = (u%m j, code (codePhase j u) s) := by
  let a := u/m j
  let h := u%m j
  have he : B*u+s = q j*a+(B*h+s) := by
    unfold a h q
    have hu := congrArg (B*·) (Nat.div_add_mod u (m j))
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hu
    omega
  have hh : h < m j := Nat.mod_lt _ (by have := four_le_m j; omega)
  rw [he, word_at _ _ _ (mul_add_lt_mul hs hh), image_at _ _ _ _ hs]
  rfl

theorem mask_at_piece (j a : Nat) (w : Fin t → Letter) (u s i : Nat)
    (hs : s<B) (hi : i<3) :
    let P := word (j+1) (B*u+s+i)
    PieceAllowed j a w i P.1 P.2 ↔
      (if s+i<B then
        accepts (pieceMask j a w (u%m (j+1)) i) (code (codePhase (j+1) u) (s+i))
      else
        accepts (pieceMask j a w ((u+1)%m (j+1)) i) (code (codePhase (j+1) (u+1)) (s+i-B))) = true := by
  dsimp only
  by_cases he : s+i<B
  · rw [ite_eq_left he, Nat.add_assoc, word_at_code _ _ _ he, pieceMask_iff]
  · have hB : B=128 := rfl
    have hl : s+i-B < B := by omega
    have eq : B*u+s+i = B*(u+1)+(s+i-B) := by rw [Nat.mul_succ]; omega
    rw [ite_eq_right he, eq, word_at_code _ _ _ hl, pieceMask_iff]

theorem actualOK_iff_occurs (j a : Nat) (w : Fin t → Letter) (u s : Nat)
    (hd : parentsMet j a t ≤ 3) (hs : s<B) :
    actualOK (pieceMask j a w (u%m (j+1))) (pieceMask j a w ((u+1)%m (j+1)))
      (parentsMet j a t) (codePhase (j+1) u) (codePhase (j+1) (u+1)) s = true ↔
    OccursAt (word j) w (q j*(B*u+s)+a) := by
  unfold actualOK
  rw [piece_decomposition, List.all_eq_true]
  constructor
  · intro h i hi
    have h0 := h i (List.mem_range.mpr hi)
    exact (mask_at_piece _ _ _ _ _ i hs (by omega)).mpr h0
  · intro h i hi
    have hi' := List.mem_range.mp hi
    exact (mask_at_piece _ _ _ _ _ i hs (by omega)).mp (h i hi')

/-- Actual occurrence count at fixed phase in any group of B parent starts. -/
noncomputable def phaseHits (j a : Nat) (w : Fin t → Letter) : Nat → ℚ :=
  atom (fun M => OccursAt (word j) w (q j*M+a))

noncomputable def phaseGroupFormula (j a : Nat) (w : Fin t → Letter) (u : Nat) : ℚ :=
  let d := parentsMet j a t
  let M := pieceMask j a w (u%m (j+1))
  let N := pieceMask j a w ((u+1)%m (j+1))
  (((B/2^d)*maskedProduct M d : Nat):ℚ) + intervalSum (fun s => if B<s+d then
        bitWeight (actualOK M N d false false s) - bitWeight (circOK M d false s)
        else 0) 0 B

theorem exact_phase_group_formula (j a : Nat) (w : Fin t → Letter)
    (ha : a<q j) (ht : t≤2*q j+1) (u : Nat) :
    intervalSum (phaseHits j a w) (B*u) B = phaseGroupFormula j a w u := by
  let f := fun s => bitWeight (actualOK (pieceMask j a w (u%m (j+1)))
    (pieceMask j a w ((u+1)%m (j+1))) (parentsMet j a t)
    (codePhase (j+1) u) (codePhase (j+1) (u+1)) s)
  have hd := parentsMet_bound _ _ _ ha ht
  have he : intervalSum (phaseHits j a w) (B*u) B = intervalSum f 0 B := by
    unfold intervalSum
    apply Finset.sum_congr rfl
    intro s hs
    have h := actualOK_iff_occurs j a w u s hd (Finset.mem_range.mp hs)
    have h0 : f s = atom (fun M => OccursAt (word j) w (q j*M+a)) (B*u+s) := by
      by_cases hn : OccursAt (word j) w (q j*(B*u+s)+a)
      · simp [f,bitWeight,atom,h.mpr hn,hn]
      · have hf := Bool.eq_false_iff.mpr (fun htru => hn (h.mp htru))
        simp [f,bitWeight,atom,hf,hn]
    simpa only [Nat.zero_add,phaseHits] using h0.symm
  rw [he]
  exact seam_count_identity _ _ _ hd _ _

theorem phase_group_periodic (j a : Nat) (w : Fin t → Letter)
    (ha : a<q j) (ht : t≤2*q j+1) :
    ∀ u : Nat, intervalSum (phaseHits j a w) (B*(u+m (j+1))) B =
      intervalSum (phaseHits j a w) (B*u) B := by
  intro u
  rw [exact_phase_group_formula _ _ _ ha ht, exact_phase_group_formula _ _ _ ha ht]
  unfold phaseGroupFormula
  simp only [Nat.add_mod_right]
  have he : (u+m (j+1)+1)%m (j+1) = (u+1)%m (j+1) := by
    rw [Nat.add_right_comm, Nat.add_mod_right]
  rw [he]

end N37

