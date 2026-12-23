import N37.Reading
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace N37

def Reading.fits (R : Reading) (j : Nat) (T : Option Bool) (b : Nat) : Prop :=
  ∃ e : Bool, (∀ z, T=some z → e=z) ∧ R.matchSign j b e

@[simp] theorem fits_none (R : Reading) (j b : Nat) :
    R.fits j none b ↔ ∃ e, R.matchSign j b e := by simp [Reading.fits]

@[simp] theorem fits_some (R : Reading) (j b : Nat) (e : Bool) :
    R.fits j (some e) b ↔ R.matchSign j b e := by
  constructor
  · rintro ⟨e',hh,hv⟩; rwa [hh e rfl] at hv
  · exact fun h => ⟨e,fun z hz => Option.some.inj hz,h⟩

@[simp] theorem fits_empty (j b : Nat) (T : Option Bool) : ¬ Reading.empty.fits j T b := by
  cases T <;> simp [Reading.matchSign]

@[simp] theorem fits_free (j b : Nat) (T : Option Bool) : Reading.free.fits j T b := by
  cases T <;> simp [Reading.matchSign]

theorem atom_congr (p q : Nat→Prop) (h : ∀ b, p b↔q b) : atom p=atom q :=
  congrArg atom (funext fun b => propext (h b))

theorem disc_zero (C : ℚ) (hC : 0≤C) : Disc (fun _ => 0) 0 C :=
  fun u t => (discrepancy_const 0 u t).trans hC

theorem disc_one (C : ℚ) (hC : 0≤C) : Disc (fun _ => 1) 1 C :=
  fun u t => (discrepancy_const 1 u t).trans hC

theorem reading_disc (j : Nat) (R : Reading) (L U : Prop)
    (hR : R.Valid (m j) L U) : ∃ μ : ℚ, Disc (atom (R.fits j none)) μ 32 := by
  cases R with
  | empty =>
    rw [atom_congr _ (fun _ => False) (by intro b; simp [Reading.matchSign]),show atom (fun _ => False) = (fun _ => 0) by funext b; unfold atom; split <;> simp_all]
    exact ⟨0,disc_zero 32 (by decide)⟩
  | free =>
    rw [atom_congr _ (fun _ => True) (fun b => iff_true_intro (fits_free _ _ _)),show atom (fun _ => True) = (fun _ => 1) by funext b; unfold atom; split <;> simp_all]
    exact ⟨1,disc_one 32 (by decide)⟩
  | interval lo hi y =>
    obtain ⟨hl,hh⟩ := hR.range _ _ _ rfl
    have he (b : Nat) : (Reading.interval lo hi y).fits j none b ↔ ProbeAddress j lo hi y b := by
      unfold Reading.fits
      rw [← sign_read_address]
      unfold SignedAddress SignedProbeFits ProbeAddress ProbeFits
      simp
    rw [atom_congr _ _ he]
    exact interval_probe_discrepancy j lo hi y hl hh

theorem free_as_single (j b h : Nat) :
    SignedAddress j h h (fun _ => false) none b := by
  rw [sign_read_address]
  refine ⟨probe j b h,by simp,?_⟩
  intro a ha hb
  have he : a=h := by omega
  simp [he]

theorem reading_suffix (j : Nat) (R : Reading) (L : Prop)
    (hR : R.Valid (m j) L True) (hE : R ≠ .empty) (T : Option Bool) :
    ∃ h<m j, ∃ y U, ∀ b,
      R.fits j T b ↔ SignedAddress j (m j-1-h) (m j-1) y U b := by
  cases R with
  | empty => contradiction
  | free =>
    refine ⟨0,by have := four_le_m j; omega,(fun _=>false),none,?_⟩
    intro b
    simp only [Nat.sub_zero]
    exact ⟨fun _ => free_as_single _ _ _, fun _ => fits_free _ _ _⟩
  | interval lo hi y =>
    have hhi := hR.right trivial _ _ _ rfl
    have h := hR.range _ _ _ rfl
    refine ⟨m j-1-lo,by have := four_le_m j; omega,y,T,?_⟩
    intro b
    have he : m j-1-(m j-1-lo)=lo := by omega
    rw [he,← hhi,sign_read_address]
    rfl

theorem reading_prefix (j : Nat) (R : Reading) (U : Prop)
    (hR : R.Valid (m j) True U) (hE : R ≠ .empty) (T : Option Bool) :
    ∃ h<m j, ∃ y U, ∀ b, R.fits j T b ↔ SignedAddress j 0 h y U b := by
  cases R with
  | empty => contradiction
  | free =>
    exact ⟨0,by have := four_le_m j; omega,(fun _=>false),none,
      fun _ => ⟨fun _ => free_as_single _ _ _,fun _ => fits_free _ _ _⟩⟩
  | interval lo hi y =>
    have h := hR.left trivial _ _ _ rfl
    subst lo
    refine ⟨hi,(hR.range _ _ _ rfl).2,y,T,?_⟩
    intro b
    rw [sign_read_address]
    rfl

theorem reading_pair_disc (j a : Nat) (R S : Reading) (L U : Prop)
    (hR : R.Valid (m j) L True) (hS : S.Valid (m j) True U) (T T' : Option Bool) :
    ∃ μ : ℚ, Disc (atom (fun b => R.fits j T b ∧ S.fits j T' (b+a))) μ 8 := by
  by_cases h1 : R=.empty
  · subst R
    rw [atom_congr _ (fun _ => False) (by intro b; simp [Reading.matchSign]),show atom (fun _ => False) = (fun _ => 0) by funext b; unfold atom; split <;> simp_all]
    exact ⟨0,disc_zero 8 (by decide)⟩
  by_cases h2 : S=.empty
  · subst S
    rw [atom_congr _ (fun _ => False) (by intro b; simp [Reading.matchSign]),show atom (fun _ => False) = (fun _ => 0) by funext b; unfold atom; split <;> simp_all]
    exact ⟨0,disc_zero 8 (by decide)⟩
  obtain ⟨k,hk,y,tag,hP⟩ := reading_suffix j R L hR h1 T
  obtain ⟨l,hl,z,tag',hP'⟩ := reading_prefix j S U hS h2 T'
  rw [atom_congr _ _ (fun b => and_congr (hP b) (hP' (b+a)))]
  exact endpoint_join_discrepancy j k l a y z tag tag' hk hl

theorem Reading.Valid.relax {R : Reading} {m : Nat} {L U L' U' : Prop}
    (h : R.Valid m L U) (hL : L'→L) (hU : U'→U) : R.Valid m L' U' :=
  ⟨h.range,fun h' => h.left (hL h'),fun h' => h.right (hU h')⟩

theorem disc_smul (f : Nat→ℚ) (c μ C : ℚ) (hc : 0≤c) (h : Disc f μ C) :
    Disc (fun n => c*f n) (c*μ) (c*C) := by
  intro a t
  have he : intervalSum (fun n => c*f n) a t = c*intervalSum f a t := by
    simp [intervalSum,Finset.mul_sum]
  rw [he, show c*intervalSum f a t - (t:ℚ)*(c*μ)=c*(intervalSum f a t-(t:ℚ)*μ) by ring,
    abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h a t) hc

theorem disc_neg (f : Nat→ℚ) (μ C : ℚ) (h : Disc f μ C) :
    Disc (fun n => -f n) (-μ) C := by
  intro a t
  have he : intervalSum (fun n => -f n) a t= -intervalSum f a t := by simp [intervalSum]
  rw [he,show -intervalSum f a t - (t:ℚ)*(-μ) = -(intervalSum f a t - (t:ℚ)*μ) by ring,abs_neg]
  exact h a t

theorem disc_enlarge (f : Nat→ℚ) (μ C D : ℚ) (h : Disc f μ C) (he : C≤D) :
    Disc f μ D := fun a t => (h a t).trans he

def Reading.weight (R : Reading) : Nat := match R with | .free => 2 | _ => 1

theorem reading_weight_le (R : Reading) : R.weight≤2 := by cases R <;> simp [Reading.weight]

theorem reading_maskSize (j a : Nat) (w : Fin t→Letter) (b i : Nat) (R : Reading)
    (hr : ∀ c e, PieceAllowed j a w i c e ↔ R.matchSign j c e)
    (hv : ∀ lo hi y, R=.interval lo hi y → lo≤hi) :
    (maskSize (pieceMask j a w (b%m (j+1)) i) : ℚ) = (R.weight:ℚ)*atom (R.fits j none) b := by
  classical
  have hs (e : Bool) : accepts (pieceMask j a w (b%m (j+1)) i) e = true ↔ R.matchSign j b e := by
    rw [pieceMask_iff,pieceAllowed_mod,hr]
  have eq (e : Bool) : accepts (pieceMask j a w (b%m (j+1)) i) e =
      decide (R.matchSign j b e) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hs e
  unfold maskSize
  rw [eq,eq]
  cases R with
  | empty =>
    have he (e : Bool) : decide ((Reading.empty).matchSign j b e)=false := decide_eq_false (by intro h; exact h)
    rw [he false,he true]
    simp [atom,Reading.matchSign]
  | free =>
    have he (e : Bool) : decide ((Reading.free).matchSign j b e)=true := decide_eq_true trivial
    norm_num [he,Reading.weight,atom,Reading.matchSign]
  | interval lo hi y =>
    let R := Reading.interval lo hi y
    have he : ¬ (R.matchSign j b false ∧ R.matchSign j b true) := by
      rintro ⟨h0,h1⟩
      have hal := hv lo hi y rfl
      have hh := (h0 lo (Nat.le_refl _) hal).trans (h1 lo (Nat.le_refl _) hal).symm
      cases hp : probe j b lo <;> simp [hp] at hh
    change (↑((decide (R.matchSign j b false)).toNat+(decide (R.matchSign j b true)).toNat):ℚ) =
      (R.weight:ℚ)*atom (R.fits j none) b
    by_cases h0 : R.matchSign j b false
    · have h1 : ¬ R.matchSign j b true := fun hh => he ⟨h0,hh⟩
      have hf : R.fits j none b := ⟨false,by simp,h0⟩
      simp [show (R.weight:ℚ)=1 by rfl,atom,h0,h1,hf]
    · by_cases h1 : R.matchSign j b true
      · have hf : R.fits j none b := ⟨true,by simp,h1⟩
        simp [R,Reading.weight,atom,h0,h1,hf]
      · have hf : ¬ R.fits j none b := by rintro ⟨e,_,hh⟩; cases e <;> contradiction
        simp [R,Reading.weight,atom,h0,h1,hf]

end N37
