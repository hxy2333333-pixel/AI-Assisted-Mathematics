import N37.Templates

open scoped BigOperators

namespace N37

theorem total_mod (j : Nat) : 0 < H j*q j := Nat.mul_pos (H_pos j) (q_pos j)

theorem reduction_mod (j r : Nat) (w : Fin n → Letter) (A : Templates j r w)
    (hr : r<H j) : H j*A.val.1.val+r < H j*q j :=
  mul_add_lt_mul hr A.val.1.isLt

noncomputable def templateSeq (j r : Nat) (w : Fin n → Letter) (A : Templates j r w) :=
  progression (H j*q j) (H j*A.val.1.val+r)
    (phaseHits j A.val.1.val (fun i => raw (A.val.2 i)))

def TemplateHit (j r : Nat) (w : Fin n → Letter) (A : Templates j r w) (s : Nat) : Prop :=
  ∃ M, s=H j*(q j*M+A.val.1.val)+r ∧
    OccursAt (word j) (fun i => raw (A.val.2 i)) (q j*M+A.val.1.val)

theorem templateSeq_atom (j r : Nat) (w : Fin n → Letter)
    (A : Templates j r w) (hr : r<H j) (s : Nat) :
    templateSeq j r w A s = atom (TemplateHit j r w A) s := by
  classical
  unfold templateSeq progression
  have hloc : H j*A.val.1.val+r < H j*q j := reduction_mod _ _ _ A hr
  have e (M : Nat) :
      H j*(q j*M+A.val.1.val)+r = (H j*q j)*M+(H j*A.val.1.val+r) := by
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  by_cases he : s%(H j*q j)=H j*A.val.1.val+r
  · rw [ite_eq_left he]
    have hh : s=H j*(q j*(s/(H j*q j))+A.val.1.val)+r := by
      rw [e, ← he, Nat.div_add_mod]
    have iff : TemplateHit j r w A s ↔
        OccursAt (word j) (fun i => raw (A.val.2 i)) (q j*(s/(H j*q j))+A.val.1.val) := by
      constructor
      · rintro ⟨M,h1,h2⟩
        have h3 : s/(H j*q j)=M := by
          conv_lhs => rw [h1,e]
          exact (divmod_mul _ _ _ (total_mod _) hloc).1
        simpa only [h3] using h2
      · intro h; exact ⟨_, hh,h⟩
    simp [phaseHits,atom,iff]
  · rw [ite_eq_right he]
    have hA : ¬ TemplateHit j r w A s := by
      rintro ⟨M,h1,_⟩
      apply he
      rw [h1,e]
      exact (divmod_mul _ _ _ (total_mod _) hloc).2
    simp [atom,hA]

theorem template_unique (j r s : Nat) (w : Fin n → Letter)
    (hr : r<H j) (A A' : Templates j r w) :
    TemplateHit j r w A s → TemplateHit j r w A' s → A=A' := by
  rintro ⟨M,hM,he⟩ ⟨M',hM',he'⟩
  have hd : q j*M+A.val.1.val=q j*M'+A'.val.1.val := by
    have hL : s/H j = q j*M+A.val.1.val := by
      conv_lhs => rw [hM]
      exact (divmod_mul _ _ _ (H_pos j) hr).1
    have hR : s/H j = q j*M'+A'.val.1.val := by
      conv_lhs => rw [hM']
      exact (divmod_mul _ _ _ (H_pos j) hr).1
    exact hL.symm.trans hR
  have ha : A.val.1.val=A'.val.1.val := by
    have h := congrArg (· % q j) hd
    rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt A.val.1.isLt,
      Nat.mod_eq_of_lt A'.val.1.isLt] at h
  apply Subtype.ext
  apply Prod.ext (Fin.ext ha)
  funext i
  apply raw_injective
  exact (he i).symm.trans (by rw [hd]; exact he' i)

theorem template_exists_iff (j r s : Nat) (w : Fin n → Letter)
    (_hr : r<H j) (hphase : ∀ u, OccursAt (word 0) w u → u%H j=r) :
    OccursAt (word 0) w s ↔ ∃ A : Templates j r w, TemplateHit j r w A s := by
  constructor
  · intro hs
    have hsr := hphase s hs
    let u := s/H j
    let a : Fin (q j) := ⟨u%q j, Nat.mod_lt _ (q_pos _)⟩
    let M := u/q j
    let Av : Fin (tilesMet j r n) → LevelAlphabet j :=
      fun i => levelWord j (u+i.val)
    let A : Templates j r w := ⟨(a,Av),matching_template j r s w hsr hs⟩
    have hdiv : q j*M+a.val=u := Nat.div_add_mod _ _
    refine ⟨A,M,?_,?_⟩
    · change s=H j*(q j*M+a.val)+r
      rw [hdiv, ← hsr,Nat.div_add_mod]
    · intro i
      change word j (q j*M+a.val+i.val)=raw (levelWord j (u+i.val))
      rw [hdiv,raw_levelWord]
  · rintro ⟨A,M,h0,h1⟩
    rw [h0]
    exact template_reverse _ _ _ _ _ h1

/-- All starts of a given low-level factor are a disjoint union of its
compatible higher-level phase events; this identity holds for every start. -/
theorem exact_template_decomposition (j r : Nat) (w : Fin n → Letter) (s : Nat)
    (hr : r<H j) (hphase : ∀ u, OccursAt (word 0) w u → u%H j=r) :
    atom (OccursAt (word 0) w) s = ∑ A : Templates j r w, templateSeq j r w A s := by
  classical
  by_cases hs : OccursAt (word 0) w s
  · obtain ⟨A,hA⟩ := (template_exists_iff _ _ _ _ hr hphase).mp hs
    rw [Finset.sum_eq_single A]
    · simp [atom,hs,templateSeq_atom _ _ _ _ hr _,hA]
    · intro b _ hb
      have hB : ¬ TemplateHit j r w b s := fun hn => hb (template_unique _ _ _ _ hr b A hn hA)
      simp [templateSeq_atom _ _ _ _ hr _,atom,hB]
    · simp
  · have h0 (A : Templates j r w) : templateSeq j r w A s = 0 := by
      have hB : ¬ TemplateHit j r w A s :=
        fun h => hs ((template_exists_iff _ _ _ _ hr hphase).mpr ⟨A,h⟩)
      simp [templateSeq_atom _ _ _ _ hr _,atom,hB]
    simp [h0,atom,hs]

theorem all_occurrences_phase (j n s : Nat) (hn : 2*H j≤n) :
    ∀ u, OccursAt (word 0) (fun k : Fin n => word 0 (s+k.val)) u →
    u%H j=s%H j := by
  intro u hu
  apply phase_recognition _ _ _ _ hn
  intro k hk
  exact hu ⟨k,hk⟩

end N37

