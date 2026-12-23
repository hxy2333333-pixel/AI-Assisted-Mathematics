import N37.Discrepancy

open scoped BigOperators

namespace N37

abbrev Mask := Fin 4

private theorem all_congr_on {α : Type} (l : List α) (p q : α → Bool)
    (he : ∀ i ∈ l, p i=q i) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, he a (by simp), ih (fun i hi => he i (by simp [hi]))]

def accepts (a : Mask) (e : Bool) : Bool := a.val.testBit e.toNat

def masks (a b c : Mask) (i : Nat) : Mask :=
  if i=0 then a else if i=1 then b else c

def circOK (M : Nat → Mask) (d : Nat) (e : Bool) (s : Nat) : Bool :=
  (List.range d).all (fun i => accepts (M i) (code e (s+i)))

def actualOK (M N : Nat → Mask) (d : Nat) (e e' : Bool) (s : Nat) : Bool :=
  (List.range d).all (fun i =>
    if s+i < B then accepts (M i) (code e (s+i))
    else accepts (N i) (code e' (s+i-B)))

def maskSize (a : Mask) : Nat := (accepts a false).toNat+(accepts a true).toNat

def maskedProduct (M : Nat → Mask) : Nat → Nat
  | 0 => 1
  | k+1 => maskedProduct M k * maskSize (M k)

def maskedCount (M : Nat → Mask) (d : Nat) (e : Bool) : Nat :=
  (List.range B).countP (circOK M d e)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem mask_certificate :
    ∀ (a b c : Mask) (d : Fin 4) (e : Bool),
    maskedCount (masks a b c) d.val e =
      (B/2^d.val) * maskedProduct (masks a b c) d.val := by decide

theorem circOK_congr {M N : Nat → Mask} {d : Nat}
    (he : ∀ i < d, M i = N i) (e : Bool) (s : Nat) :
    circOK M d e s = circOK N d e s := by
  unfold circOK
  apply all_congr_on
  intro i hi
  rw [he _ (List.mem_range.mp hi)]

theorem maskedCount_congr {M N : Nat → Mask} {d : Nat}
    (he : ∀ i < d, M i = N i) (e : Bool) :
    maskedCount M d e = maskedCount N d e := by
  unfold maskedCount
  have eq : circOK M d e = circOK N d e := funext (circOK_congr he e)
  rw [eq]

theorem maskedProduct_congr {M N : Nat → Mask} {d : Nat}
    (he : ∀ i < d, M i = N i) : maskedProduct M d = maskedProduct N d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [maskedProduct, ih (fun i hi => he i (by omega)), he d (by omega)]

theorem circular_mask_formula (M : Nat → Mask) (d : Nat) (hd : d ≤ 3) (e : Bool) :
    maskedCount M d e = (B/2^d) * maskedProduct M d := by
  let N := masks (M 0) (M 1) (M 2)
  have hm : ∀ i < d, M i = N i := by
    intro i hi
    have hcases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hcases with h|h|h <;> simp [h,N,masks]
  rw [maskedCount_congr hm e, maskedProduct_congr hm]
  exact mask_certificate _ _ _ (⟨d,by omega⟩ : Fin 4) e

theorem code_first_common (e : Bool) (i : Nat) (hi : i<3) : code e i = code false i := by
  cases e
  · rfl
  · exact (code_seam ⟨i,hi⟩).1.symm

theorem code_last_common (e : Bool) (i : Nat) (h0 : 125≤i) (hi : i<B) :
    code e i = code false i := by
  cases e
  · rfl
  · have h : i-125 < 3 := by unfold B at hi; omega
    have eq : 125 + (i-125) = i := by omega
    simpa only [eq] using (code_seam ⟨i-125,h⟩).2.symm

theorem physical_interior (M N : Nat → Mask) (d : Nat) (e e' : Bool) (s : Nat)
    (h : s+d≤B) : actualOK M N d e e' s = circOK M d e s := by
  unfold actualOK circOK
  apply all_congr_on
  intro i hi
  have hi' := List.mem_range.mp hi
  simp [show s+i<B by omega]

theorem physical_seam (M N : Nat → Mask) (d : Nat) (e e' : Bool) (s : Nat)
    (hd : d≤3) (hs : s<B) (h : B<s+d) :
    actualOK M N d e e' s = actualOK M N d false false s := by
  unfold actualOK
  apply all_congr_on
  intro i hi
  have hi' := List.mem_range.mp hi
  have hB : B=128 := rfl
  by_cases h0 : s+i<B
  · simp only [ite_eq_left h0, code_last_common e (s+i) (by omega) h0]
  · simp only [ite_eq_right h0, code_first_common e' (s+i-B) (by omega)]

theorem code_period (e : Bool) (v : Nat) : code e (B+v) = code e v := by
  simp [code, Nat.add_mod_left]

theorem circular_seam (M : Nat → Mask) (d : Nat) (e : Bool) (s : Nat)
    (hd : d≤3) (hs : s<B) (h : B<s+d) :
    circOK M d e s = circOK M d false s := by
  unfold circOK
  apply all_congr_on
  intro i hi
  have hi' := List.mem_range.mp hi
  have hB : B=128 := rfl
  by_cases h0 : s+i<B
  · rw [code_last_common _ _ (by omega) h0]
  · have he : s+i = B+(s+i-B) := by omega
    rw [he, code_period, code_period, code_first_common _ _ (by omega)]

def bitWeight (b : Bool) : ℚ := if b then 1 else 0

theorem interval_weight_eq_count (f : Nat → Bool) (l : Nat) :
    intervalSum (fun i => bitWeight (f i)) 0 l = ((List.range l).countP f : ℚ) := by
  induction l with
  | zero => simp [intervalSum]
  | succ l ih =>
    simp only [intervalSum, Nat.zero_add] at ih ⊢
    rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append]
    cases h : f l <;> simp [h, bitWeight]

/-- Exact local seam cancellation for all masks (arbitrary constraints on
the observed signs) and all neighboring higher-level short-code choices. -/
theorem seam_count_identity (M N : Nat → Mask) (d : Nat) (hd : d ≤ 3)
    (e e' : Bool) :
    intervalSum (fun s => bitWeight (actualOK M N d e e' s)) 0 B =
      (((B/2^d)*maskedProduct M d : Nat):ℚ) +
      intervalSum (fun s => if B<s+d then
        bitWeight (actualOK M N d false false s) - bitWeight (circOK M d false s)
        else 0) 0 B := by
  have hrewrite (s : Nat) (hs : s<B) :
      bitWeight (actualOK M N d e e' s) =
      bitWeight (circOK M d e s) + (if B<s+d then
        bitWeight (actualOK M N d false false s) - bitWeight (circOK M d false s)
        else 0) := by
    by_cases h : B<s+d
    · rw [physical_seam _ _ _ _ _ _ hd hs h, circular_seam _ _ _ _ hd hs h, ite_eq_left h]
      ring
    · rw [physical_interior _ _ _ _ _ _ (by omega), ite_eq_right h, add_zero]
  let corr (s : Nat) := if B<s+d then
    bitWeight (actualOK M N d false false s) - bitWeight (circOK M d false s)
    else 0
  calc
    _ = intervalSum (fun s => bitWeight (circOK M d e s)+corr s) 0 B := by
      unfold intervalSum
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [Nat.zero_add] using hrewrite i (Finset.mem_range.mp hi)
    _ = intervalSum (fun s => bitWeight (circOK M d e s)) 0 B + intervalSum corr 0 B := by
      simp only [intervalSum, Finset.sum_add_distrib]
    _ = _ := by
      rw [interval_weight_eq_count]
      change (maskedCount M d e : ℚ) + _ = _
      rw [circular_mask_formula M d hd e]

end N37

