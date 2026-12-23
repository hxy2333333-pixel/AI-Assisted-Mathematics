import N37.GlobalTemplate
import N37.ScaleDiscrepancy

open scoped BigOperators

namespace N37

def FixedPhaseDiscrepancy (C : ℚ) : Prop :=
  ∀ (j a t : Nat) (w : Fin t → Letter), a<q j → t≤2*q j+1 →
    ∃ μ : ℚ, 0≤μ ∧ μ≤1 ∧ Disc (phaseHits j a w) μ C

theorem disc_add (f g : Nat → ℚ) (μ ν C D : ℚ)
    (hf : Disc f μ C) (hg : Disc g ν D) :
    Disc (fun n => f n+g n) (μ+ν) (C+D) := by
  intro a l
  simp only [intervalSum, Finset.sum_add_distrib]
  have eq :
      (∑ i ∈ Finset.range l, f (a+i)) + (∑ i ∈ Finset.range l, g (a+i)) - (l:ℚ)*(μ+ν)
      = (intervalSum f a l-(l:ℚ)*μ) + (intervalSum g a l-(l:ℚ)*ν) := by
    unfold intervalSum; ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add (hf a l) (hg a l))

theorem disc_sum {α : Type} (S : Finset α) (f : α → Nat → ℚ) (μ : α → ℚ) (C : ℚ)
    (hf : ∀ A ∈ S, Disc (f A) (μ A) C) :
    Disc (fun t => ∑ A ∈ S, f A t) (∑ A ∈ S, μ A) ((S.card:ℚ)*C) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using discrepancy_const 0
  | @insert a S has ih =>
    have ha := hf a (Finset.mem_insert_self _ _)
    have hs := ih (fun B hb => hf B (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert has,Finset.card_insert_of_notMem has,Nat.cast_add,Nat.cast_one]
    ring_nf
    have hd := disc_add _ _ _ _ _ _ ha hs
    convert hd using 1; ring

theorem tiles_met_small (j r n : Nat) (hr : r<H j) (hn : n<2*H (j+1)) :
    tilesMet j r n≤2*q j+1 := by
  unfold tilesMet
  have hpos := H_pos j
  rw [H_step] at hn
  have h : r+n-1 < (2*q j+1)*H j := by
    simp only [Nat.add_mul,Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (q j) (H j)]
    omega
  have hd := (Nat.div_lt_iff_lt_mul hpos).mpr h
  omega

theorem phase_to_factor (j r : Nat) (w : Fin n → Letter) (C : ℚ) (hC : 0≤C)
    (hr : r<H j) (hn : 2*H j≤n ∨ (H j=1 ∧ n=1))
    (_ht : tilesMet j r n ≤ 2*q j+1)
    (hphase : ∀ u, OccursAt (word 0) w u → u%H j=r)
    (localDisc : ∀ A : Templates j r w, ∃ μ : ℚ, 0≤μ ∧ μ≤1 ∧
      Disc (phaseHits j A.val.1.val (fun i => raw (A.val.2 i))) μ C) :
    ∃ μ : ℚ, Disc (atom (OccursAt (word 0) w)) μ ((4*B:Nat)*(C+2)) := by
  classical
  let nu (A : Templates j r w) := Classical.choose (localDisc A)
  let μ (A : Templates j r w) := nu A / ((H j*q j : Nat):ℚ)
  have hA (A : Templates j r w) : Disc (templateSeq j r w A) (μ A) (C+2) := by
    have he := Classical.choose_spec (localDisc A)
    exact discrepancy_progression _ _ _ _ _ (total_mod _) (reduction_mod _ _ _ _ hr)
      (phaseHits_nonnegative _ _ _) (phaseHits_le_one _ _ _) he.1 he.2.1 he.2.2
  have he := disc_sum Finset.univ (templateSeq j r w) μ (C+2) (fun A _ => hA A)
  have hcard : (Fintype.card (Templates j r w):ℚ) ≤ (4*B:Nat) := by
    exact_mod_cast templates_card j r w hr hn
  refine ⟨∑ A, μ A, ?_⟩
  have hseq : atom (OccursAt (word 0) w) = fun s => ∑ A, templateSeq j r w A s :=
    funext (fun s => exact_template_decomposition j r w s hr hphase)
  rw [hseq]
  intro a l
  have h1 := he a l
  rw [Finset.card_univ] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hcard (by linarith))

theorem scale_of_pattern (n s : Nat) (hn : 0<n) :
    ∃ j r, r<H j ∧ (2*H j≤n ∨ (H j=1 ∧ n=1)) ∧ tilesMet j r n≤2*q j+1 ∧
      (∀ u, OccursAt (word 0) (fun k : Fin n => word 0 (s+k.val)) u → u%H j=r) := by
  by_cases h : n=1
  · subst n
    refine ⟨0,0,by decide,Or.inr ⟨rfl,rfl⟩,by decide,?_⟩
    intro _ _
    simp [H,Nat.mod_one]
  · obtain ⟨j,h1,h2⟩ := scale_exists n (by omega)
    refine ⟨j, s%H j,Nat.mod_lt _ (H_pos j),Or.inl h1,
      tiles_met_small _ _ _ (Nat.mod_lt _ (H_pos j)) h2,all_occurrences_phase _ _ _ h1⟩

noncomputable def occurrences (y : Nat → Alphabet) (w : Fin k → Alphabet) (a N : Nat) : ℚ :=
  intervalSum (atom (fun s => ∀ i : Fin k, y (s+i.val)=w i)) a (N+1-k)

def UniformFactorBalanced (y : Nat → Alphabet) (C : ℚ) : Prop :=
  ∀ (k N a b : Nat) (w : Fin k → Alphabet),
    |occurrences y w a N-occurrences y w b N|≤C

def FactorBalanced (y : Nat → Alphabet) : Prop :=
  ∀ (k : Nat) (w : Fin k → Alphabet), ∃ C : ℚ, ∀ N a b : Nat,
    |occurrences y w a N-occurrences y w b N|≤C

def UniformRecurrence8 (y : Nat → Alphabet) : Prop :=
  ∀ (n s : Nat), ∃ D : Nat, ∀ t : Nat, ∃ u,
    t ≤ u ∧ u < t+D ∧ ∀ k < n, y (u+k) = y (s+k)

theorem x_recurrence : UniformRecurrence8 x := by
  intro n s
  obtain ⟨D,hD⟩ := word_uniformly_recurrent n s
  refine ⟨D,?_⟩
  intro t
  obtain ⟨u, hu,hu',hword⟩ := hD t
  refine ⟨u,hu,hu',?_⟩
  intro k hk
  have he := hword k hk
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (by exact congrArg (Prod.snd : Letter → Bool) he)

theorem forget_injective : Function.Injective forget := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (by exact congrArg (Prod.snd : Letter → Bool) h)

theorem occurrence_indicator_translate (n : Nat) (w : Fin n → Alphabet) :
    atom (fun s => ∀ i : Fin n, x (s+i.val)=w i) =
    atom (OccursAt (word 0) (fun i => forget (w i))) := by
  funext s
  have he : (∀ i : Fin n, x (s+i.val)=w i) ↔
      OccursAt (word 0) (fun i => forget (w i)) s := by
    constructor
    · intro h i
      exact congrArg forget (h i)
    · intro h i
      exact forget_injective (h i)
  simp only [atom]; split <;> rename_i hh
  · simp [he.mp hh]
  · simp [show ¬ OccursAt (word 0) (fun i => forget (w i)) s from fun h => hh (he.mpr h)]

theorem compare_from_disc (f : Nat → ℚ) (a b L : Nat) (μ C : ℚ) (hd : Disc f μ C) :
    |intervalSum f a L - intervalSum f b L| ≤ 2*C := by
  exact (abs_sub_le _ ((L:ℚ)*μ) _).trans
    (by have h := hd b L; rw [abs_sub_comm] at h; linarith [hd a L])

/-- The only scale-sensitive missing hypothesis here is the uniform fixed-phase bound.
Periodicity of complete groups by itself suffices only for ordinary balance. -/
theorem uniform_balance_of_local (C : ℚ) (hC : 0≤C)
    (h : FixedPhaseDiscrepancy C) : UniformFactorBalanced x (2*((4*B:Nat)*(C+2))) := by
  intro n N a b w
  unfold occurrences
  rw [occurrence_indicator_translate]
  let v : Fin n → Letter := fun i => forget (w i)
  change |intervalSum (atom (OccursAt (word 0) v)) a (N+1-n) -
    intervalSum (atom (OccursAt (word 0) v)) b (N+1-n)| ≤ _
  by_cases hn : n=0
  · have he : atom (OccursAt (word 0) v) = fun _ => 1 := by
      funext u
      have hu : OccursAt (word 0) v u := by intro k; have := k.isLt; omega
      simp [atom,hu]
    simp only [he]
    unfold intervalSum
    simp
    positivity
  · by_cases hv : ∃ s, OccursAt (word 0) v s
    · obtain ⟨s,hs⟩ := hv
      have hword : v = fun k => word 0 (s+k.val) := (funext hs).symm
      obtain ⟨j,r,hr,hN,ht,hphase⟩ := scale_of_pattern n s (by omega)
      rw [← hword] at hphase
      have hloc (A : Templates j r v) := h j A.val.1.val (tilesMet j r n)
        (fun i => raw (A.val.2 i)) A.val.1.isLt ht
      obtain ⟨μ,hD⟩ := phase_to_factor j r v C hC hr hN ht hphase hloc
      exact compare_from_disc _ a b _ μ _ hD
    · have he : atom (OccursAt (word 0) v) = fun _ => 0 := by
        funext s
        have hn : ¬ OccursAt (word 0) v s := fun h => hv ⟨_,h⟩
        simp [atom,hn]
      simp [he,intervalSum]
      positivity

theorem ordinary_factor_balance : FactorBalanced x := by
  intro n w
  let v : Fin n → Letter := fun i => forget (w i)
  by_cases hn : n=0
  · refine ⟨0,?_⟩
    intro N a b
    unfold occurrences
    have he : atom (fun s => ∀ i : Fin n, x (s+i.val)=w i) = fun _ => 1 := by
      funext u
      have hu : ∀ i : Fin n, x (u+i.val)=w i := by intro k; have := k.isLt; omega
      simp [atom,hu]
    simp [he,intervalSum]
  · by_cases hv : ∃ s, OccursAt (word 0) v s
    · obtain ⟨s,hs⟩ := hv
      have hword : v = fun k => word 0 (s+k.val) := (funext hs).symm
      obtain ⟨j,r,hr,hN,ht,hphase⟩ := scale_of_pattern n s (by omega)
      rw [← hword] at hphase
      let C : ℚ := 2*(q (j+1):ℚ)
      have hC : 0≤C := by unfold C; positivity
      have hloc (A : Templates j r v) := phaseHits_disc_scale j A.val.1.val
        (fun i => raw (A.val.2 i)) A.val.1.isLt ht
      obtain ⟨μ,hD⟩ := phase_to_factor j r v C hC hr hN ht hphase hloc
      refine ⟨2*((4*B:Nat)*(C+2)),?_⟩
      intro N a b
      unfold occurrences
      rw [occurrence_indicator_translate]
      exact compare_from_disc _ a b _ μ _ hD
    · refine ⟨0,?_⟩
      intro N a b
      unfold occurrences
      rw [occurrence_indicator_translate]
      have he : atom (OccursAt (word 0) v) = fun _ => 0 := by
        funext s
        have hs : ¬ OccursAt (word 0) v s := fun h => hv ⟨_,h⟩
        simp [atom,hs]
      change |intervalSum (atom (OccursAt (word 0) v)) a _ -
        intervalSum (atom (OccursAt (word 0) v)) b _|≤0
      simp [he,intervalSum]

theorem q24_remaining_obligation (h : FixedPhaseDiscrepancy (60*(B:ℚ))) :
    UniformFactorBalanced x (512*(B:ℚ)^2) ∧ Superlinear p ∧ UniformRecurrence8 x := by
  have hbal := uniform_balance_of_local _ (by positivity) h
  refine ⟨?_,complexity_superlinear,x_recurrence⟩
  intro k N a b w
  exact (hbal k N a b w).trans (by norm_num [B])

end N37

