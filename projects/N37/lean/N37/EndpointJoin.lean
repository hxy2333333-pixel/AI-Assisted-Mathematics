import N37.EndpointAddress
import Mathlib.Data.Nat.ModEq

open scoped BigOperators

namespace N37

def SignedAddress (j a b : Nat) (y : Nat→Bool) (tag : Option Bool) (v : Nat) : Prop :=
  SignedProbeFits j a b y (v/2) (v.testBit 0) tag

theorem parent_mod_split (D w : Nat) :
    w%(2*D)=2*(w/2%D)+(w.testBit 0).toNat := by
  rw [bit0_toNat]
  have h := Nat.div_add_mod (w%(2*D)) 2
  rw [Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2*D from ⟨_,rfl⟩)] at h
  exact h.symm

theorem address_equal_residue (k v w : Nat) :
    v%2^(k+1)=w%2^(k+1) ↔
      v/2%2^k=w/2%2^k ∧ v.testBit 0=w.testBit 0 := by
  rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm],
    parent_mod_split (2^k) w]
  exact address_even_residue _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) _

theorem prefix_address_cylinder (j b : Nat) (y : Nat→Bool) (tag : Option Bool)
    (hb : b<2^(j+2)) :
    ∃ k, ∀ v w, SignedAddress j 0 b y tag w →
    (SignedAddress j 0 b y tag v ∧ v.testBit 0=w.testBit 0 ↔ v%2^k=w%2^k) := by
  obtain ⟨k,_,h⟩ := prefix_probe_cylinder j b y hb
  refine ⟨k+1,?_⟩
  intro v w hw
  rw [address_equal_residue]
  constructor
  · rintro ⟨hv,he⟩
    have hv' : SignedProbeFits j 0 b y (v/2) (w.testBit 0) tag := by
      unfold SignedAddress at hv
      rwa [he] at hv
    exact ⟨(h _ _ _ _ hw).mp hv',he⟩
  · rintro ⟨he,heq⟩
    have hv := (h _ _ _ _ hw).mpr he
    exact ⟨by unfold SignedAddress; rwa [heq],heq⟩

theorem suffix_address_cylinder (j b : Nat) (y : Nat→Bool) (tag : Option Bool)
    (hb : b<2^(j+2)) :
    ∃ k, ∀ v w, SignedAddress j (2^(j+2)-1-b) (2^(j+2)-1) y tag w →
    (SignedAddress j (2^(j+2)-1-b) (2^(j+2)-1) y tag v ∧ v.testBit 0=w.testBit 0 ↔
      v%2^k=w%2^k ∧ (∀ η, tag=some η → lowParity (j+3) v=lowParity (j+3) w)) := by
  obtain ⟨k,_,h⟩ := suffix_probe_cylinder j b y hb
  refine ⟨k+1,?_⟩
  intro v w hw
  rw [address_equal_residue]
  constructor
  · rintro ⟨hv,he⟩
    unfold SignedAddress at hv
    rw [he] at hv
    obtain ⟨h1,h2⟩ := (h _ _ _ _ hw).mp hv
    refine ⟨⟨h1,he⟩,?_⟩
    intro η htag
    change (v.testBit 0 ^^ lowParity (j+2) (v/2)) =
      (w.testBit 0 ^^ lowParity (j+2) (w/2))
    rw [he,h2 η htag]
  · rintro ⟨⟨h1,he⟩,h2⟩
    refine ⟨?_,he⟩
    unfold SignedAddress
    rw [he]
    apply (h _ _ _ _ hw).mpr
    refine ⟨h1,?_⟩
    intro η he'
    have h3 := h2 η he'
    change (v.testBit 0 ^^ lowParity (j+2) (v/2)) =
      (w.testBit 0 ^^ lowParity (j+2) (w/2)) at h3
    rw [he] at h3
    cases hee : w.testBit 0 <;> simp [hee] at h3 <;> exact h3

theorem merge_residues (k l v w a : Nat) :
    (v%2^k=w%2^k ∧ (v+a)%2^l=(w+a)%2^l) ↔ v%2^(max k l)=w%2^(max k l) := by
  have eq : (v+a)%2^l=(w+a)%2^l ↔ v%2^l=w%2^l :=
    ⟨fun h => Nat.ModEq.add_right_cancel' a h,
     fun h => Nat.ModEq.add_right a h⟩
  rw [eq]
  by_cases hk : k≤l
  · rw [Nat.max_eq_right hk]
    exact ⟨fun h => h.2,fun h => ⟨Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hk) h,h⟩⟩
  · have hl : l≤k := by omega
    rw [Nat.max_eq_left hl]
    exact ⟨fun h => h.1,fun h => ⟨h,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hl) h⟩⟩

theorem parity_from_fixed_lower (r k v w : Nat) (h : v%2^k=w%2^k) :
    lowParity r v=lowParity r w ↔
      lowParity (r-k) (v/2^k)=lowParity (r-k) (w/2^k) := by
  by_cases hk : r≤k
  · have he : v%2^r=w%2^r := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hk) h
    rw [← lowParity_mod r v,← lowParity_mod r w,he,show r-k=0 by omega]
    simp [lowParity]
  · have hr : r=k+(r-k) := by omega
    conv_lhs => rw [hr,lowParity_split,lowParity_split,← lowParity_mod k v,← lowParity_mod k w,h]
    cases lowParity k (w%2^k) <;> simp

theorem optional_parity_atom (r k w : Nat) (tag : Option Bool) :
    ∃ μ : ℚ, Disc (atom (fun v => v%2^k=w%2^k ∧
      (∀ η, tag=some η → lowParity r v=lowParity r w))) μ 2 := by
  let D := 2^k
  have hD : 0<D := Nat.two_pow_pos _
  have hR : w%D<D := Nat.mod_lt _ hD
  cases tag with
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, and_true]
    exact ⟨1/(D:ℚ),residue_disc D (w%D) hD hR⟩
  | some eta =>
    have eq : (fun v => v % 2^k=w%2^k ∧ (∀ η, some eta=some η → lowParity r v=lowParity r w)) =
        (fun v => v % 2^k=w%2^k ∧ lowParity (r-k) (v/2^k)=lowParity (r-k) (w/2^k)) := by
      funext v; apply propext
      constructor
      · rintro ⟨ha,he⟩
        exact ⟨ha,(parity_from_fixed_lower _ _ _ _ ha).mp (he _ rfl)⟩
      · rintro ⟨ha,he⟩
        exact ⟨ha,fun _ _ => (parity_from_fixed_lower _ _ _ _ ha).mpr he⟩
    rw [eq]
    generalize r-k = c
    cases c with
    | zero =>
      simp [lowParity]
      exact ⟨1/(D:ℚ),residue_disc D (w%D) hD hR⟩
    | succ c =>
      exact ⟨1/((2*D:Nat):ℚ),residue_parity_disc D (w%D) c _ hD hR⟩

/-- Joint suffix–prefix address count with an arbitrary nonnegative
shift of the prefix. In the paper only shifts 0 and 1 are used. -/
theorem endpoint_join_discrepancy (j b c a : Nat) (y y' : Nat→Bool) (tag tag' : Option Bool)
    (hb : b<2^(j+2)) (hc : c<2^(j+2)) :
    ∃ μ : ℚ, Disc (atom (fun v =>
      SignedAddress j (2^(j+2)-1-b) (2^(j+2)-1) y tag v ∧
      SignedAddress j 0 c y' tag' (v+a))) μ 8 := by
  classical
  let P := fun v => SignedAddress j (2^(j+2)-1-b) (2^(j+2)-1) y tag v ∧
      SignedAddress j 0 c y' tag' (v+a)
  obtain ⟨k,hk⟩ := suffix_address_cylinder j b y tag hb
  obtain ⟨l,hl⟩ := prefix_address_cylinder j c y' tag' hc
  let Q (e : Bool × Bool) (v : Nat) := P v ∧ v.testBit 0=e.1 ∧ (v+a).testBit 0=e.2
  have hQ (e : Bool × Bool) : ∃ μ : ℚ, Disc (atom (Q e)) μ 2 := by
    by_cases h : ∃ v, Q e v
    · obtain ⟨v,⟨hP,hP'⟩,he,he'⟩ := h
      have eq : Q e = fun u => u%2^(max k l)=v%2^(max k l) ∧
          (∀ η, tag=some η → lowParity (j+3) u=lowParity (j+3) v) := by
        funext u; apply propext
        unfold Q P
        rw [← he, ← he']
        constructor
        · rintro ⟨⟨hL,hR⟩,h0,h1⟩
          obtain ⟨hx,hy⟩ := (hk u v hP).mp ⟨hL,h0⟩
          exact ⟨(merge_residues _ _ _ _ _).mp ⟨hx,(hl (u+a) (v+a) hP').mp ⟨hR,h1⟩⟩,hy⟩
        · rintro ⟨hx,hy⟩
          obtain ⟨h1,h2⟩ := (merge_residues _ _ _ _ _).mpr hx
          obtain ⟨hL,hL'⟩ := (hk u v hP).mpr ⟨h1,hy⟩
          obtain ⟨hR,hR'⟩ := (hl (u+a) (v+a) hP').mpr h2
          exact ⟨⟨hL,hR⟩,hL',hR'⟩
      rw [eq]
      exact optional_parity_atom (j+3) (max k l) v tag
    · have eq : atom (Q e)=fun _=>0 := by
        funext u
        have he : ¬ Q e u := fun h1 => h ⟨u,h1⟩
        simp [atom,he]
      rw [eq]; exact ⟨0,fun u t => (discrepancy_const 0 u t).trans (by decide)⟩
  let mu (e : Bool × Bool) := Classical.choose (hQ e)
  have hdisc := disc_sum (Finset.univ : Finset (Bool × Bool)) (fun e => atom (Q e)) mu
    (2:ℚ) (fun e _ => Classical.choose_spec (hQ e))
  have eq : atom P = fun u => ∑ e : Bool × Bool, atom (Q e) u := by
    funext u
    let e : Bool × Bool := (u.testBit 0,(u+a).testBit 0)
    by_cases hu : P u
    · rw [Finset.sum_eq_single e]
      · simp [Q,e,atom,hu]
      · intro z _ hn
        have hz : ¬ Q z u := by rintro ⟨_,he,he'⟩; exact hn (Prod.ext he.symm he'.symm)
        simp [atom,hz]
      · simp
    · have h0 (i : Bool × Bool) : ¬ Q i u := fun he => hu he.1
      simp [atom,hu,h0]
  rw [← eq] at hdisc
  refine ⟨∑ A, mu A,?_⟩
  norm_num [P] at hdisc ⊢
  exact hdisc

end N37

