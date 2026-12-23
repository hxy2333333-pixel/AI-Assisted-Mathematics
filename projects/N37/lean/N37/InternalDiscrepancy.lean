import N37.RelativeAddress
import N37.Balance

open scoped BigOperators

namespace N37

theorem bit0_toNat (a : Nat) : (a.testBit 0).toNat=a%2 := by
  rw [Nat.testBit_zero]
  by_cases h : a%2=1
  · simp [h]
  · have e : a%2=0 := by omega
    simp [e]

theorem address_partition (a : Nat) : a=2*(a/2)+(a.testBit 0).toNat := by
  rw [bit0_toNat,Nat.div_add_mod]

theorem address_even_residue (D r : Nat) (e : Bool) (_hr : r<D) (v : Nat) :
    v%(2*D)=2*r+e.toNat ↔ v/2%D=r ∧ v.testBit 0=e := by
  have eq : v%(2*D)=2*(v/2%D)+v%2 := by
    have he := Nat.div_add_mod (v%(2*D)) 2
    rw [Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 2 ∣ 2*D from ⟨_,rfl⟩)] at he
    exact he.symm
  rw [eq]
  constructor
  · intro h
    have hh : e.toNat < 2 := by cases e <;> decide
    have h0 : v%2=e.toNat := by omega
    have h1 : v/2%D=r := by omega
    refine ⟨h1,?_⟩
    rw [Nat.testBit_zero,h0]
    cases e <;> decide
  · rintro ⟨h1,h0⟩
    rw [h1,← bit0_toNat,h0]

def ProbeAddress (j a b : Nat) (y : Nat → Bool) (v : Nat) : Prop :=
  ProbeFits j a b y (v/2) (v.testBit 0)

private theorem class_cylinder_bound (k c w : Nat) (e : Bool) :
    ∃ μ : ℚ, Disc (atom (fun v =>
      (v.testBit 0=e ∧ (v/2)%2^k=w%2^k) ∧
        lowParity c ((v/2)/2^k)=lowParity c (w/2^k))) μ 2 := by
  let D := 2^k
  let r := w%D
  have hD : 0<D := Nat.two_pow_pos _
  have hr : r < D := Nat.mod_lt _ hD
  let T := 2*D
  let R := 2*r+e.toNat
  have hT : 0<T := by unfold T; omega
  have hR : R<T := by
    have he : e.toNat<2 := by cases e <;> decide
    unfold R T
    omega
  have eq : (fun v => (v.testBit 0=e ∧ (v/2)%2^k=w%2^k) ∧
        lowParity c ((v/2)/2^k)=lowParity c (w/2^k)) =
      (fun v => v%T=R ∧ lowParity c (v/T)=lowParity c (w/D)) := by
    funext v
    apply propext
    change ((v.testBit 0=e ∧ (v/2)%D=r) ∧ _) ↔ (v%T=R ∧ _)
    rw [address_even_residue D r e hr, Nat.div_div_eq_div_mul]
    exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨⟨b,a⟩,h⟩,fun ⟨⟨a,b⟩,h⟩ => ⟨⟨b,a⟩,h⟩⟩
  rw [eq]
  cases c with
  | zero =>
    simp only [lowParity, and_true]
    exact ⟨1/(T:ℚ),residue_disc T R hT hR⟩
  | succ c =>
    exact ⟨1/((2*T:Nat):ℚ),residue_parity_disc T R c _ hT hR⟩

theorem interval_probe_discrepancy (j a b : Nat) (y : Nat→Bool)
    (hab : a≤b) (hb : b<2^(j+2)) :
    ∃ μ : ℚ, Disc (atom (ProbeAddress j a b y)) μ 32 := by
  classical
  obtain ⟨k,c,hc⟩ := relative_interval_cylinder j a b y hab hb
  let P := ProbeAddress j a b y
  let Q (ei : Bool × Fin 8) (v : Nat) : Prop :=
    P v ∧ v.testBit 0=ei.1 ∧ (v/2)/2^k%8=ei.2.val
  have hlocal (ei : Bool × Fin 8) : ∃ μ : ℚ, Disc (atom (Q ei)) μ 2 := by
    by_cases hv : ∃ v, Q ei v
    · obtain ⟨v,hv1,hv2,hv3⟩ := hv
      have hp : ProbeFits j a b y (v/2) ei.1 := by
        unfold P ProbeAddress at hv1
        rwa [hv2] at hv1
      have eq : Q ei = fun u => (u.testBit 0=ei.1 ∧ (u/2)%2^(k+3)=(v/2)%2^(k+3)) ∧
          lowParity c ((u/2)/2^(k+3))=lowParity c ((v/2)/2^(k+3)) := by
        funext u; apply propext
        constructor
        · rintro ⟨hu1,hu2,hu3⟩
          unfold P ProbeAddress at hu1
          rw [hu2] at hu1
          have hq := (hc (u/2) (v/2) ei.1 hp (hu3.trans hv3.symm)).mp hu1
          exact ⟨⟨hu2,hq.1⟩,hq.2⟩
        · rintro ⟨⟨hu2,hres⟩,hpar⟩
          have h3 := ((div_mod_refine_iff k 3 _ _).mp hres).2
          have hP := (hc (u/2) (v/2) ei.1 hp h3).mpr ⟨hres,hpar⟩
          refine ⟨?_,hu2,h3.trans hv3⟩
          change ProbeFits j a b y (u/2) (u.testBit 0)
          rwa [hu2]
      rw [eq]
      exact class_cylinder_bound (k+3) c (v/2) ei.1
    · have eq : atom (Q ei) = fun _ => 0 := by
        funext u
        have hn : ¬ Q ei u := fun h => hv ⟨_,h⟩
        simp [atom,hn]
      rw [eq]
      refine ⟨0,?_⟩
      intro a l
      have hd := discrepancy_const 0 a l
      exact hd.trans (by decide)
  let mu (ei : Bool × Fin 8) := Classical.choose (hlocal ei)
  have hdisc := disc_sum (Finset.univ : Finset (Bool × Fin 8)) (fun ei => atom (Q ei)) mu
    (2:ℚ) (fun i _ => Classical.choose_spec (hlocal i))
  have eq : atom P = fun u => ∑ ei : Bool × Fin 8, atom (Q ei) u := by
    funext u
    let ei : Bool × Fin 8 := (u.testBit 0,⟨(u/2)/2^k%8,Nat.mod_lt _ (by decide)⟩)
    by_cases hu : P u
    · rw [Finset.sum_eq_single ei]
      · simp [Q,ei,atom,hu]
      · intro z _ hne
        have hz : ¬ Q z u := by
          rintro ⟨_,he,hr⟩
          exact hne (Prod.ext he.symm (Fin.ext hr.symm))
        simp [atom,hz]
      · simp
    · have h0 (i : Bool × Fin 8) : ¬ Q i u := fun he => hu he.1
      simp [atom,hu,h0]
  rw [← eq] at hdisc
  refine ⟨∑ A, mu A,?_⟩
  norm_num [P] at hdisc ⊢
  exact hdisc

end N37

