import N37.Bank
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Find

namespace N37

abbrev Alphabet := Fin 4 × Bool

def encode (p : Letter) (h : p.1 < 4) : Alphabet := (⟨p.1,h⟩,p.2)

def x (n : Nat) : Alphabet := encode (word 0 n) (word_valid 0 n)

def forget (a : Alphabet) : Letter := (a.1.val,a.2)

@[simp] theorem forget_x (n : Nat) : forget (x n) = word 0 n := rfl

theorem alphabet_card : Fintype.card Alphabet = 8 := by decide

def factorAt (n s : Nat) : Fin n → Alphabet := fun k => x (s+k.val)

def Factors (n : Nat) := {w : Fin n → Alphabet // ∃ s, w = factorAt n s}

noncomputable instance (n : Nat) : Fintype (Factors n) := by
  classical
  unfold Factors
  infer_instance

noncomputable def p (n : Nat) : Nat := Fintype.card (Factors n)

def factorElem (n s : Nat) : Factors n := ⟨factorAt n s,⟨s,rfl⟩⟩

theorem factor_eq_iff {n a a' : Nat} :
    factorAt n a = factorAt n a' ↔ WindowEq (word 0) n a a' := by
  constructor
  · intro eq k hk
    have hv := congrFun eq (⟨k,hk⟩ : Fin n)
    exact congrArg forget hv
  · intro he
    funext k
    have eq := he k.val k.isLt
    change encode _ _ = encode _ _
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (by exact congrArg (Prod.snd : Letter → Bool) eq)

theorem complexity_short (j n : Nat) (hn : 2*H j ≤ n) : H j*m j ≤ p n := by
  let A (w : Fin (H j) × Fin (m j)) :=
    placement j w.1.val w.2.val (0,false) w.1.isLt (by have := four_le_m (j+1); omega)
  let f (w : Fin (H j) × Fin (m j)) := factorElem n (A w).start
  have hf : Function.Injective f := by
    intro a b h
    have hg : WindowEq (word 0) n (A a).start (A b).start :=
      factor_eq_iff.mp (congrArg Subtype.val h)
    have q := short_placements_distinct j n _ _ _ _ hn a.1.isLt b.1.isLt
      a.2.isLt b.2.isLt (A a) (A b) hg
    exact Prod.ext (Fin.ext q.1) (Fin.ext q.2)
  simpa [p] using Fintype.card_le_of_injective f hf

theorem complexity_bank (j n s ell : Nat) (hn : 2*H j ≤ n)
    (hn' : H j*(B*ell+1) ≤ n) (hell : ell ≤ m j / 2)
    (hs : s ≤ j+2) (hp : 2^s ≤ ell) :
    H j*(m j/2)*(2^s) ≤ p n := by
  have hmy : 2^s ≤ m j := Nat.pow_le_pow_right (by decide) hs
  let A (w : Fin (H j) × Fin (m j/2) × Fin (2^s)) :=
    placement j w.1.val w.2.1.val (2*w.2.2.val,false) w.1.isLt
      (width_lt_pow_succ _ _ (Nat.lt_of_lt_of_le w.2.2.isLt hmy))
  let f (w : Fin (H j) × Fin (m j/2) × Fin (2^s)) := factorElem n (A w).start
  have hf : Function.Injective f := by
    intro a b h
    have hg : WindowEq (word 0) n (A a).start (A b).start :=
      factor_eq_iff.mp (congrArg Subtype.val h)
    have q := long_placements_distinct j n _ _ _ _ s ell _ _ hn hn' a.1.isLt b.1.isLt
      a.2.1.isLt b.2.1.isLt hell hs hp a.2.2.isLt b.2.2.isLt (A a) (A b) hg
    exact Prod.ext (Fin.ext q.1) (Prod.ext (Fin.ext q.2.1) (Fin.ext q.2.2))
  simpa [p, Nat.mul_assoc] using Fintype.card_le_of_injective f hf

theorem m_even (j : Nat) : 2*(m j/2) = m j := by
  unfold m
  rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem B_pos : 0 < B := by decide

/-- A single lower bound on every length of a scale, including the two ends.
This proves a bona fide limit, not merely a divergent subsequence. -/
theorem complexity_scale (j n : Nat) (hn : 2*H j ≤ n)
    (hu : n < 2*H (j+1)) : m j*n ≤ (32*B)*p n := by
  let D := B*H j
  have hD : 0<D := Nat.mul_pos B_pos (H_pos j)
  by_cases hsmall : n < 4*D
  · calc
      m j*n ≤ m j*(4*D) := Nat.mul_le_mul_left _ (Nat.le_of_lt hsmall)
      _ = (4*B)*(H j*m j) := by unfold D; ac_rfl
      _ ≤ (4*B)*p n := Nat.mul_le_mul_left _ (complexity_short j n hn)
      _ ≤ (32*B)*p n := Nat.mul_le_mul_right _ (by unfold B; decide)
  · let l := min (n/D-1) (m j/2)
    have h4 : 4 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
    have hpos : 0 < l := by
      have hm := four_le_m j
      unfold l
      omega
    have hcap : l ≤ m j/2 := Nat.min_le_right _ _
    obtain ⟨s, hs, hsl⟩ := power_sandwich l hpos
    have hss : s ≤ j+2 := by
      by_cases hp : s ≤ j+2
      · exact hp
      · have hx : m j < 2^s := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
    have hdlo : D * (l+1) ≤ n := by
      have hp : l+1 ≤ n/D := by
        have := Nat.min_le_left (n/D-1) (m j/2)
        omega
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hD).mp hp
    have hlen : H j*(B*l+1) ≤ n := by
      calc
        H j*(B*l+1) = D*l+ H j := by simp only [Nat.mul_add, Nat.mul_one, D]; congr 1; ac_rfl
        _ ≤ D*(l+1) := by
          rw [Nat.mul_succ]
          have hH : H j ≤ D := by
            simpa [D] using Nat.mul_le_mul_right (H j) (show 1 ≤ B by decide)
          omega
        _ ≤ n := hdlo
    have hb := complexity_bank j n s l hn hlen hcap hss hs
    have hd8 : n ≤ 8*D*l := by
      unfold l
      by_cases hcmp : n/D - 1 ≤ m j/2
      · rw [Nat.min_eq_left hcmp]
        have ht := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (n/D))
        have hek : n/D+1 ≤ 8*(n/D-1) := by omega
        have ht2 := Nat.mul_le_mul_right D hek
        calc
          n ≤ (n/D+1)*D := Nat.le_of_lt ht
          _ ≤ (8*(n/D-1))*D := ht2
          _ = 8*D*(n/D-1) := by ac_rfl
      · rw [Nat.min_eq_right (by omega)]
        have htt : 2*H (j+1) = 4*D*(m j/2) := by
          calc
            2*H (j+1) = 2*D*m j := by rw [H_step, q]; unfold D; ac_rfl
            _ = 2*D*(2*(m j/2)) := congrArg (fun k => 2*D*k) (m_even j).symm
            _ = 4*D*(m j/2) := by rw [show (4:Nat) = 2*2 by decide]; ac_rfl
        rw [htt] at hu
        exact Nat.le_trans (Nat.le_of_lt hu)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    calc
      m j*n ≤ m j*(8*D*l) := Nat.mul_le_mul_left _ hd8
      _ ≤ m j*(8*D*(2*2^s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hsl))
      _ = 32*B*(H j*(m j/2)*2^s) := by
        conv_lhs => rw [← m_even j]
        unfold D
        rw [show (32:Nat) = 2*8*2 by decide]
        ac_rfl
      _ ≤ 32*B*p n := Nat.mul_le_mul_left _ hb

theorem scale_exists (n : Nat) (hn : 2 ≤ n) : ∃ j, 2*H j ≤ n ∧ n < 2*H (j+1) := by
  let P (j : Nat) : Prop := n < 2*H (j+1)
  have hP : ∃ j, P j := by
    refine ⟨n, ?_⟩
    have := index_lt_H (n+1)
    unfold P
    omega
  let j := Nat.find hP
  refine ⟨j, ?_, Nat.find_spec hP⟩
  by_cases h : j=0
  · simpa [H,h] using hn
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    by_cases hl : n < 2*H j
    · have hp0 : P k := by simpa [P,hk] using hl
      have hp1 : j ≤ k := Nat.find_min' hP hp0
      omega
    · omega

/-- The quotient p(n)/n tends to infinity, expressed by integer thresholds. -/
def Superlinear (p : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ N : Nat, 0<N ∧ ∀ n ≥ N, K*n ≤ p n

theorem complexity_superlinear : Superlinear p := by
  intro K
  let J := 32*B*K
  refine ⟨2*H J, by have := H_pos J; omega, ?_⟩
  intro n hn
  have h2 : 2 ≤ n := by have := H_pos J; omega
  obtain ⟨j,hj,hu⟩ := scale_exists n h2
  have hJ : J ≤ j := by
    by_cases h : J ≤ j
    · exact h
    · have he := Nat.mul_le_mul_left 2 (H_le_at (j+1) J (by omega))
      omega
  have hm : 32*B*K ≤ m j := by
    have hpow : 2^J ≤ m j := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : J < 2^J := Nat.lt_two_pow_self
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hpow)
  have hf := complexity_scale j n hj hu
  have hh : (32*B)*(K*n) ≤ (32*B)*p n := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hm) hf
  exact Nat.le_of_mul_le_mul_left hh (by decide)

end N37

