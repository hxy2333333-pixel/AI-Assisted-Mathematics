import N37.Complexity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace N37

def intervalSum (f : Nat → ℚ) (a l : Nat) : ℚ :=
  ∑ i ∈ Finset.range l, f (a+i)

def Disc (f : Nat → ℚ) (μ C : ℚ) : Prop :=
  ∀ a l : Nat, |intervalSum f a l - (l:ℚ)*μ| ≤ C

theorem sumInterval_add (f : Nat → ℚ) (a l k : Nat) :
    intervalSum f a (l+k) = intervalSum f a l + intervalSum f (a+l) k := by
  unfold intervalSum
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem prefix_difference (f : Nat → ℚ) (a l : Nat) :
    intervalSum f a l = intervalSum f 0 (a+l) - intervalSum f 0 a := by
  rw [sumInterval_add, Nat.zero_add]
  ring

theorem prefix_of_group (f g : Nat → ℚ) (D : Nat)
    (hg : ∀ v, intervalSum f (D*v) D = g v) (u : Nat) :
    intervalSum f 0 (D*u) = intervalSum g 0 u := by
  induction u with
  | zero => simp [intervalSum]
  | succ u ih =>
    rw [Nat.mul_succ, sumInterval_add, Nat.zero_add, ih, hg]
    simp [intervalSum, Finset.sum_range_succ]

theorem prefix_split_group (f g : Nat → ℚ) (D : Nat)
    (hg : ∀ v, intervalSum f (D*v) D = g v) (u : Nat) :
    intervalSum f 0 u =
      intervalSum g 0 (u/D) + intervalSum f (D*(u/D)) (u%D) := by
  conv_lhs => rw [← Nat.div_add_mod u D]
  rw [sumInterval_add, Nat.zero_add, prefix_of_group _ _ _ hg]

/-- Isolation of the two partial end blocks. This does not lose a second
copy of the discrepancy constant on the middle interval. -/
theorem discrepancy_group_lift (f g : Nat → ℚ) (D : Nat)
    (μ C E : ℚ) (hg : ∀ v, intervalSum f (D*v) D = g v)
    (hD : Disc g ((D:ℚ)*μ) C)
    (hpartial : ∀ v r, r < D → |intervalSum f (D*v) r - (r:ℚ)*μ| ≤ E)
    (hpos : 0 < D) : Disc f μ (C+2*E) := by
  intro a l
  let u := a/D
  let v := (a+l)/D
  let r := a%D
  let s := (a+l)%D
  have huv : u ≤ v := Nat.div_le_div_right (Nat.le_add_right _ _)
  have e1 : a = D*u+r := (Nat.div_add_mod _ _).symm
  have e2 : a+l = D*v+s := (Nat.div_add_mod _ _).symm
  have e3 : v = u+(v-u) := by omega
  have sg : intervalSum g 0 v - intervalSum g 0 u = intervalSum g u (v-u) := by
    calc
      _ = intervalSum g 0 (u+(v-u)) - intervalSum g 0 u :=
        congrArg (fun k => intervalSum g 0 k - intervalSum g 0 u) e3
      _ = _ := (prefix_difference g u (v-u)).symm
  have ef : intervalSum f a l = intervalSum g u (v-u) +
      intervalSum f (D*v) s - intervalSum f (D*u) r := by
    rw [prefix_difference, prefix_split_group _ _ _ hg, prefix_split_group _ _ _ hg]
    change intervalSum g 0 v + intervalSum f (D*v) s -
      (intervalSum g 0 u + intervalSum f (D*u) r) = _
    linarith
  have c1 := congrArg (fun x : Nat => (x:ℚ)) e1
  have c2 := congrArg (fun x : Nat => (x:ℚ)) e2
  push_cast at c1 c2
  have ln : (l:ℚ) = (D:ℚ)*((v-u:Nat):ℚ)+(s:ℚ)-(r:ℚ) := by
    rw [Nat.cast_sub huv]
    linarith
  have eq : intervalSum f a l - (l:ℚ)*μ =
      (intervalSum g u (v-u) - ((v-u:Nat):ℚ)*((D:ℚ)*μ)) +
      (intervalSum f (D*v) s - (s:ℚ)*μ) -
      (intervalSum f (D*u) r - (r:ℚ)*μ) := by rw [ef,ln]; ring
  rw [eq, sub_eq_add_neg]
  have hM := hD u (v-u)
  have hs := hpartial v s (Nat.mod_lt _ hpos)
  have hr := hpartial u r (Nat.mod_lt _ hpos)
  calc
    _ ≤ |(intervalSum g u (v-u) - ((v-u:Nat):ℚ)*((D:ℚ)*μ)) +
      (intervalSum f (D*v) s - (s:ℚ)*μ)| +
      |-(intervalSum f (D*u) r - (r:ℚ)*μ)| := abs_add_le _ _
    _ ≤ C + E + E := by
      rw [abs_neg]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add hM hs)) hr
    _ = C+2*E := by ring

theorem interval_nonnegative {f : Nat → ℚ} (hf : ∀ i, 0 ≤ f i) (a l : Nat) :
    0 ≤ intervalSum f a l := Finset.sum_nonneg (fun _ _ => hf _)

theorem interval_le {f : Nat → ℚ} (hf : ∀ i, f i ≤ 1) (a l : Nat) :
    intervalSum f a l ≤ (l:ℚ) := by
  exact (Finset.sum_le_sum (g := fun _ => (1:ℚ)) (fun _ _ => hf _)).trans_eq (by simp)

theorem partial_bounded (f : Nat → ℚ) (D : Nat) (u : Nat) (μ E : ℚ)
    (h0 : ∀ i, 0≤f i) (h1 : intervalSum f (D*u) D ≤ E)
    (hμ : 0 ≤ μ) (hμE : (D:ℚ)*μ ≤ E) (r : Nat) (hr : r<D) :
    |intervalSum f (D*u) r - (r:ℚ)*μ| ≤ E := by
  have ha := interval_nonnegative h0 (D*u) r
  have hp : intervalSum f (D*u) r ≤ E := by
    have ht : D = r+(D-r) := by omega
    -- keep the base point fixed while using the decomposition of the length
    have eq : intervalSum f (D*u) D =
        intervalSum f (D*u) r + intervalSum f (D*u+r) (D-r) := by
      rw [← sumInterval_add]
      rw [← ht]
    have hg := interval_nonnegative h0 (D*u+r) (D-r)
    linarith
  have hc : (r:ℚ) ≤ D := by exact_mod_cast Nat.le_of_lt hr
  have hm0 : 0 ≤ (r:ℚ)*μ := mul_nonneg (by positivity) hμ
  have hm1 := (mul_le_mul_of_nonneg_right hc hμ).trans hμE
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem discrepancy_const (μ : ℚ) : Disc (fun _ => μ) μ 0 := by
  intro a l
  simp [intervalSum, nsmul_eq_mul]

noncomputable def atom (P : Nat → Prop) (i : Nat) : ℚ := by
  classical
  exact if P i then 1 else 0

theorem atom_nonneg (P : Nat → Prop) (i : Nat) : 0 ≤ atom P i := by
  unfold atom
  split <;> norm_num

theorem atom_le_one (P : Nat → Prop) (i : Nat) : atom P i ≤ 1 := by
  unfold atom
  split <;> norm_num

theorem uniqueHit_count (f : Nat → ℚ) (a l k : Nat)
    (hk : k<l) (hf : ∀ i<l, i≠k → f (a+i)=0) :
    intervalSum f a l = f (a+k) := by
  unfold intervalSum
  apply Finset.sum_eq_single k
  · intro i hi h
    exact hf i (Finset.mem_range.mp hi) h
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hk))

/-- Lifting an event on one residue progression into the original starts. -/
noncomputable def progression (D r : Nat) (g : Nat → ℚ) (n : Nat) : ℚ :=
  if n%D = r then g (n/D) else 0

theorem progression_group (D r : Nat) (g : Nat → ℚ) (u : Nat)
    (hD : 0<D) (hr : r<D) : intervalSum (progression D r g) (D*u) D = g u := by
  rw [uniqueHit_count _ _ _ r hr]
  · have h := divmod_mul D u r hD hr
    simp [progression,h.1,h.2]
  · intro i hi hin
    have h := divmod_mul D u i hD hi
    simp [progression,h.2,hin]

theorem discrepancy_progression (D r : Nat) (g : Nat → ℚ) (μ C : ℚ)
    (hD : 0<D) (hr : r<D) (h0 : ∀ u, 0≤g u) (h1 : ∀ u, g u≤1)
    (hm0 : 0≤μ) (hm1 : μ≤1) (hg : Disc g μ C) :
    Disc (progression D r g) (μ/(D:ℚ)) (C+2) := by
  have hd : (D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hD
  have he : (D:ℚ)*(μ/(D:ℚ)) = μ := by
    rw [mul_comm, div_mul_cancel₀ _ hd]
  have hh : Disc (progression D r g) (μ/(D:ℚ)) (C+2*1) := by
    apply discrepancy_group_lift _ g D _ C 1 (fun u => progression_group _ _ _ _ hD hr)
    · rwa [he]
    · intro u s hs
      have hn (i : Nat) : 0 ≤ progression D r g i := by
        unfold progression
        split
        · exact h0 _
        · norm_num
      exact partial_bounded _ D u _ _
        hn ((progression_group D r g u hD hr).trans_le (h1 _))
        (div_nonneg hm0 (by positivity)) (by rw [he]; exact hm1) _ hs
    · exact hD
  simpa using hh


/-- Parity of the first k bits, low bit first. -/
def lowParity : Nat → Nat → Bool
  | 0, _ => false
  | k+1, n => Bool.xor (n.testBit 0) (lowParity k (n/2))

theorem lowParity_twice (k n : Nat) :
    lowParity (k+1) (2*n) = lowParity k n := by
  have h : 2*n/2=n := by omega
  simp [lowParity, Nat.testBit_zero, h]

theorem lowParity_twice_add (k n : Nat) :
    lowParity (k+1) (2*n+1) = !(lowParity k n) := by
  have h : (2*n+1)/2=n := by omega
  have ht : (2*n+1)%2=1 := by omega
  simp [lowParity, Nat.testBit_zero, h, ht]

theorem parity_twoblock (k v : Nat) (b : Bool) :
    intervalSum (atom (fun i => lowParity (k+1) i=b)) (2*v) 2 = 1 := by
  unfold intervalSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
    atom, lowParity_twice, lowParity_twice_add]
  cases lowParity k v <;> cases b <;> simp

/-- One residue, plus a nonempty parity constraint on the quotient, has
uniform discrepancy at most two, independently of the number of bits. -/
theorem residue_parity_disc (D r k : Nat) (b : Bool) (hD : 0<D) (hr : r<D) :
    Disc (atom (fun n => n%D=r ∧ lowParity (k+1) (n/D)=b)) (1/((2*D : Nat):ℚ)) 2 := by
  let P := fun n => n%D=r ∧ lowParity (k+1) (n/D)=b
  let g := atom (fun i => lowParity (k+1) i=b)
  have he : atom P = progression D r g := by
    funext n
    by_cases hn : n%D=r <;> simp [P,g,atom,progression,hn]
  have hf (v : Nat) : intervalSum (atom P) ((2*D)*v) (2*D) = 1 := by
    rw [he, two_mul D, sumInterval_add]
    have e1 : (D+D)*v = D*(2*v) := by rw [two_mul, Nat.mul_add, Nat.add_mul]
    have e2 : (D+D)*v+D = D*(2*v+1) := by rw [e1, Nat.mul_add, Nat.mul_one]
    rw [e2,e1, progression_group D r g (2*v+1) hD hr, progression_group D r g (2*v) hD hr]
    have hh := parity_twoblock k v b
    simp only [intervalSum, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, add_zero, zero_add] at hh
    exact hh
  have hD' : 0 < 2*D := by omega
  have hμ : ((2*D : Nat):ℚ) * (1/((2*D : Nat):ℚ)) = 1 := by
    have hnz : ((2*D : Nat):ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hD'
    rw [mul_comm, div_mul_cancel₀ _ hnz]
  have hh : Disc (atom P) (1/((2*D : Nat):ℚ)) (0+2*1) := by
    apply discrepancy_group_lift _ (fun _ => (1:ℚ)) _ _ 0 1 hf
    · rw [hμ]
      exact discrepancy_const 1
    · intro v t ht
      apply partial_bounded _ _ _ _ _ (atom_nonneg _) ((hf v).le) (div_nonneg (by decide) (by exact_mod_cast Nat.zero_le (2*D))) (by rw [hμ]) _ ht
    · exact hD'
  simpa [P] using hh

theorem residue_disc (D r : Nat) (hD : 0<D) (hr : r<D) :
    Disc (atom (fun n => n%D=r)) (1/(D:ℚ)) 2 := by
  let g : Nat → ℚ := fun _ => 1
  have he : atom (fun n => n%D=r) = progression D r g := by
    funext n
    by_cases hn : n%D=r <;> simp [atom,progression,g,hn]
  rw [he]
  simpa [g] using discrepancy_progression D r g 1 0 hD hr (by simp [g])
    (by simp [g]) (by decide) (by decide) (discrepancy_const 1)

end N37

