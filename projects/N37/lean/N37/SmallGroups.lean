import N37.ThreeGroups

open scoped BigOperators

namespace N37

theorem atom_and (p q : Nat→Prop) (u : Nat) :
    atom p u*atom q u=atom (fun u => p u ∧ q u) u := by
  classical
  by_cases hp : p u <;> by_cases hq : q u <;> simp [atom,hp,hq]

theorem bitWeight_atom (p : Nat→Bool) (q : Nat→Prop) (u : Nat)
    (h : p u=true ↔ q u) : bitWeight (p u)=atom q u := by
  classical
  cases hp : p u with
  | false =>
    have hn : ¬ q u := by intro hq; have := h.mpr hq; simp [hp] at this
    simp [bitWeight,atom,hn]
  | true =>
    have hy := h.mp hp
    simp [bitWeight,atom,hy]

theorem one_group_formula (j a : Nat) (w : Fin t→Letter) (u : Nat)
    (hd : parentsMet j a t=1) :
    phaseGroupFormula j a w u = (64:ℚ)*maskSize (pieceMask j a w (u%m (j+1)) 0) := by
  simp only [phaseGroupFormula,hd]
  have he : intervalSum (fun s =>
      if B<s+1 then
        bitWeight (actualOK (pieceMask j a w (u%m (j+1)))
          (pieceMask j a w ((u+1)%m (j+1))) 1 false false s) -
        bitWeight (circOK (pieceMask j a w (u%m (j+1))) 1 false s)
      else 0) 0 B = 0 := by
    unfold intervalSum
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hf : ¬ B<0+i+1 := by omega
    simp only [hf,ite_false]
  rw [he,add_zero]
  norm_num [maskedProduct,B]

theorem phase_one_group_disc (j a : Nat) (w : Fin t→Letter)
    (ha : a<q j) (ht : t≤2*q j+1) (hd : parentsMet j a t=1) :
    ∃ ν : ℚ, Disc (fun u => intervalSum (phaseHits j a w) (B*u) B) ν (32*B) := by
  obtain ⟨R,hR,hr⟩ := normalize_reading j a w 0
  obtain ⟨μ,hμ⟩ := reading_disc j R _ _ hR
  let c := (64:ℚ)*R.weight
  have hc : 0≤c := by positivity
  have hcl : c≤B := by
    have h := reading_weight_le R
    have hh : (R.weight:ℚ)≤2 := by exact_mod_cast h
    norm_num [c,B]
    linarith
  have he : (fun u => intervalSum (phaseHits j a w) (B*u) B) =
    (fun u => c*atom (R.fits j none) u) := by
    funext u
    rw [exact_phase_group_formula j a w ha ht, one_group_formula _ _ _ _ hd,
      reading_maskSize _ _ _ _ _ _ hr (fun l r y he => (hR.range l r y he).1)]
    unfold c
    ring
  rw [he]
  refine ⟨c*μ,disc_enlarge _ _ _ _ (disc_smul _ _ _ _ hc hμ) ?_⟩
  linarith

theorem seam_two_circular (M : Nat→Mask) :
    circOK M 2 false (B-1)=
      (accepts (M 0) (code false 127) && accepts (M 1) (code false 128)) := by
  unfold circOK
  rw [show List.range 2=[0,1] by rfl]
  simp [B]

theorem seam_two_actual (M N : Nat→Mask) :
    actualOK M N 2 false false (B-1)=
      (accepts (M 0) (code false 127) && accepts (N 1) (code false 0)) := by
  unfold actualOK
  rw [show List.range 2=[0,1] by rfl]
  simp [B]

theorem two_group_formula (j a : Nat) (w : Fin t→Letter) (u : Nat)
    (hd : parentsMet j a t=2) :
    phaseGroupFormula j a w u =
      ((32:ℚ)*maskSize (pieceMask j a w (u%m (j+1)) 0)*
        maskSize (pieceMask j a w (u%m (j+1)) 1)) +
      (bitWeight (actualOK (pieceMask j a w (u%m (j+1))) (pieceMask j a w ((u+1)%m (j+1))) 2 false false (B-1)) -
       bitWeight (circOK (pieceMask j a w (u%m (j+1))) 2 false (B-1))) := by
  simp only [phaseGroupFormula,hd]
  have he : intervalSum (fun s =>
      if B<s+2 then
        bitWeight (actualOK (pieceMask j a w (u%m (j+1)))
          (pieceMask j a w ((u+1)%m (j+1))) 2 false false s) -
        bitWeight (circOK (pieceMask j a w (u%m (j+1))) 2 false s)
      else 0) 0 B =
       bitWeight (actualOK (pieceMask j a w (u%m (j+1))) (pieceMask j a w ((u+1)%m (j+1))) 2 false false (B-1)) -
       bitWeight (circOK (pieceMask j a w (u%m (j+1))) 2 false (B-1)) := by
    unfold intervalSum
    simp only [Nat.zero_add]
    rw [Finset.sum_eq_single_of_mem (B-1) (show B-1∈Finset.range B by decide)]
    · rw [ite_eq_left (show B<B-1+2 by decide)]
    · intro i hi hne
      have hlt := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega : ¬ B<i+2)]
  rw [he]
  norm_num [maskedProduct,B]
  ring

theorem phase_two_group_disc (j a : Nat) (w : Fin t→Letter)
    (ha : a<q j) (ht : t≤2*q j+1) (hd : parentsMet j a t=2) :
    ∃ ν : ℚ, Disc (fun u => intervalSum (phaseHits j a w) (B*u) B) ν (8*B+16) := by
  obtain ⟨R,hR,hr⟩ := normalize_reading j a w 0
  obtain ⟨S,hS,hs⟩ := normalize_reading j a w 1
  have hq : q j≤a+t := by
    have hdiv : (a+t-1)/q j=1 := by unfold parentsMet at hd; omega
    have hmod := Nat.div_add_mod (a+t-1) (q j)
    rw [hdiv,Nat.mul_one] at hmod
    omega
  have hR' : R.Valid (m j) (a≤q j*0) True :=
    hR.relax id (fun _ => by simpa using hq)
  have hS' : S.Valid (m j) True (q j*(1+1)≤a+t) :=
    hS.relax (fun _ => by simpa using ha.le) id
  let p := fun b => R.fits j none b ∧ S.fits j none (b+0)
  let f := fun b => R.fits j (some (code false 127)) b ∧ S.fits j (some (code false 0)) (b+1)
  let g := fun b => R.fits j (some (code false 127)) b ∧ S.fits j (some (code false 128)) (b+0)
  obtain ⟨μ0,h0⟩ : ∃ μ : ℚ, Disc (atom p) μ 8 :=
    reading_pair_disc j 0 R S _ _ hR' hS' none none
  obtain ⟨μ1,h1⟩ : ∃ μ : ℚ, Disc (atom f) μ 8 :=
    reading_pair_disc j 1 R S _ _ hR' hS' _ _
  obtain ⟨μ2,h2⟩ : ∃ μ : ℚ, Disc (atom g) μ 8 :=
    reading_pair_disc j 0 R S _ _ hR' hS' _ _
  let c := (32:ℚ)*R.weight*S.weight
  have hc : 0≤c := by positivity
  have hcl : c≤B := by
    have h' (A : Reading) : (A.weight:ℚ)≤2 := by exact_mod_cast reading_weight_le A
    have h := mul_le_mul (h' R) (h' S) (Nat.cast_nonneg _) (by norm_num)
    norm_num [c,B]
    linarith
  have he : (fun u => intervalSum (phaseHits j a w) (B*u) B) =
    (fun u => c*atom p u + atom f u + -atom g u) := by
    funext u
    rw [exact_phase_group_formula j a w ha ht,two_group_formula _ _ _ _ hd,seam_two_actual,seam_two_circular,
      reading_maskSize _ _ _ _ _ _ hr (fun l r y he => (hR.range l r y he).1),
      reading_maskSize _ _ _ _ _ _ hs (fun l r y he => (hS.range l r y he).1)]
    have ha (b : Nat) (e : Bool) :
        accepts (pieceMask j a w (b%m (j+1)) 0) e=true ↔ R.fits j (some e) b := by
      rw [pieceMask_iff,pieceAllowed_mod,hr,fits_some]
    have hb (b : Nat) (e : Bool) :
        accepts (pieceMask j a w (b%m (j+1)) 1) e=true ↔ S.fits j (some e) b := by
      rw [pieceMask_iff,pieceAllowed_mod,hs,fits_some]
    let aBool := fun b => accepts (pieceMask j a w (b%m (j+1)) 0) (code false 127)
      && accepts (pieceMask j a w ((b+1)%m (j+1)) 1) (code false 0)
    let cBool := fun b => accepts (pieceMask j a w (b%m (j+1)) 0) (code false 127)
      && accepts (pieceMask j a w (b%m (j+1)) 1) (code false 128)
    change _ +(bitWeight (aBool u)-bitWeight (cBool u)) = _
    rw [bitWeight_atom aBool f u (by simp only [aBool,f,Bool.and_eq_true,ha,hb]),
      bitWeight_atom cBool g u (by simp only [cBool,g,Nat.add_zero,Bool.and_eq_true,ha,hb])]
    have hx : atom (R.fits j none) u*atom (S.fits j none) u=atom p u := atom_and _ _ _
    unfold c
    rw [←hx]
    ring
  rw [he]
  have h := disc_add _ _ _ _ _ _ (disc_add _ _ _ _ _ _ (disc_smul _ _ _ _ hc h0) h1)
      (disc_neg _ _ _ h2)
  refine ⟨c*μ0+μ1 + -μ2,disc_enlarge _ _ _ _ h ?_⟩
  linarith

end N37
