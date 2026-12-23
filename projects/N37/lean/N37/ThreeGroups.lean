import N37.ReadingCount

open scoped BigOperators

namespace N37

theorem piece_full_unique (j a : Nat) (w : Fin t→Letter) (i b c : Nat) (e f : Bool)
    (h1 : a≤q j*i) (h2 : q j*(i+1)≤a+t)
    (hb : b<m (j+1)) (hc : c<m (j+1))
    (hp : PieceAllowed j a w i b e) (hq : PieceAllowed j a w i c f) :
    (b,e)=(c,f) := by
  apply image_injective j (b,e) (c,f) hb hc
  intro s hs
  have hel : q j*i+s-a<t := by rw [Nat.mul_succ] at h2; omega
  let k : Fin t := ⟨q j*i+s-a,hel⟩
  have he : a+k.val=q j*i+s := by change a+(q j*i+s-a)=_; omega
  have hi : (a+k.val)/q j=i := by rw [he,Nat.mul_add_div (q_pos _),Nat.div_eq_of_lt hs,Nat.add_zero]
  have hl : (a+k.val)%q j=s := by rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  exact (hl ▸ hp k hi).trans (hl ▸ hq k hi).symm

theorem word_address (j p : Nat) : (word j p).1=(p/B)%m j := by
  have he : B*(p/B)+p%B=p := Nat.div_add_mod _ _
  have h := congrArg Prod.fst (word_at_code j (p/B) (p%B) (Nat.mod_lt _ (by decide)))
  rwa [he] at h

theorem phase_three_residues (j a : Nat) (w : Fin t→Letter)
    (ha : a<q j) (hd : parentsMet j a t=3) :
    ∃ r<m (j+1), ∃ r'<m (j+1), ∀ u s, s<B →
      OccursAt (word j) w (q j*(B*u+s)+a) →
      u%m (j+1)=r ∨ u%m (j+1)=r' := by
  let D := m (j+1)
  have hD : 0<D := by have := four_le_m (j+1); omega
  by_cases hOcc : ∃ u s, s<B ∧ OccursAt (word j) w (q j*(B*u+s)+a)
  · obtain ⟨v,z,hz,hocc⟩ := hOcc
    let P := word (j+1) (B*v+z+1)
    have hpD : P.1<D := by unfold P; rw [word_address]; exact Nat.mod_lt _ hD
    have hE : 2*q j≤a+t := by
      have hdiv : (a+t-1)/q j=2 := by unfold parentsMet at hd; omega
      have hD' := Nat.div_add_mod (a+t-1) (q j)
      rw [hdiv] at hD'
      simp only [Nat.mul_comm (q j) 2] at hD'
      omega
    refine ⟨P.1,hpD,(P.1+D-1)%D,Nat.mod_lt _ hD,?_⟩
    intro u s hs hv
    let Q := word (j+1) (B*u+s+1)
    have hqD : Q.1<D := by unfold Q; rw [word_address]; exact Nat.mod_lt _ hD
    have hp := (piece_decomposition j a w _).mp hocc 1 (by omega)
    have hq := (piece_decomposition j a w _).mp hv 1 (by omega)
    change PieceAllowed j a w 1 P.1 P.2 at hp
    change PieceAllowed j a w 1 Q.1 Q.2 at hq
    have hm := piece_full_unique j a w 1 P.1 Q.1 P.2 Q.2
      (by simpa using ha.le) (by simpa [Nat.mul_comm] using hE) hpD hqD hp hq
    have he := congrArg Prod.fst hm
    change P.1=Q.1 at he
    have hPos : 0<B := by decide
    have hdiv : (B*u+s+1)/B=u+(s+1)/B := by rw [Nat.add_assoc,Nat.mul_add_div hPos]
    unfold Q at he
    rw [word_address (j+1) (B*u+s+1),hdiv] at he
    by_cases hx : s+1<B
    · left; simpa [Nat.div_eq_of_lt hx,D] using he.symm
    · right
      have hs' : s+1=B := by omega
      rw [hs',Nat.div_self hPos] at he
      rw [he]
      change u%D=((u+1)%D+D-1)%D
      rw [show (u+1)%D+D-1=(u+1)%D+(D-1) by omega,
        Nat.mod_add_mod,show u+1+(D-1)=u+D by omega,Nat.add_mod_right]
  · refine ⟨0,hD,0,hD,?_⟩
    exact fun u s hs hh => (hOcc ⟨u,s,hs,hh⟩).elim

theorem phase_group_bounded (j a : Nat) (w : Fin t→Letter) (u : Nat) :
    0≤intervalSum (phaseHits j a w) (B*u) B ∧
      intervalSum (phaseHits j a w) (B*u) B≤B :=
  ⟨interval_nonnegative (phaseHits_nonnegative _ _ _) _ _,
   interval_le (phaseHits_le_one _ _ _) _ _⟩

theorem phase_group_zero_at (j a : Nat) (w : Fin t→Letter) (u : Nat)
    (h : ∀ s<B, ¬ OccursAt (word j) w (q j*(B*u+s)+a)) :
    intervalSum (phaseHits j a w) (B*u) B = 0 := by
  unfold intervalSum
  apply Finset.sum_eq_zero
  intro s hs
  simp [phaseHits,atom,h s (Finset.mem_range.mp hs)]

theorem phase_three_group_disc (j a : Nat) (w : Fin t→Letter)
    (ha : a<q j) (ht : t≤2*q j+1) (hd : parentsMet j a t=3) :
    ∃ ν : ℚ, Disc (fun u => intervalSum (phaseHits j a w) (B*u) B) ν (4*B) := by
  let D := m (j+1)
  let g := fun u => intervalSum (phaseHits j a w) (B*u) B
  obtain ⟨r,hr,r',hr',h⟩ := phase_three_residues j a w ha hd
  have hD : 0<D := by have := four_le_m (j+1); omega
  have hper := phase_group_periodic j a w ha ht
  have hred (u : Nat) : g u=g (u%D) := by
    have he := Nat.mod_add_div u D
    conv_lhs => rw [← he,periodic_mul_shift g D hper]
  let S : Finset Nat := {r,r'}
  have ha' : ∀ x∈S, x<D := by
    intro x hx
    simp [S] at hx
    exact hx.elim (fun e => e.symm ▸ hr) (fun e => e.symm ▸ hr')
  let f := fun r => atom (fun u => u%D=r)
  have he : g = fun u => ∑ r ∈ S, g r * f r u := by
    funext u
    by_cases hm : u%D∈S
    · rw [Finset.sum_eq_single_of_mem (u%D) hm]
      · change g u=g (u%D)*atom (fun x => x%D=u%D) u
        rw [hred u]
        simp [atom]
      · intro b _ hb
        have hb' : u%D≠b := Ne.symm hb
        simp [f,atom,hb']
    · have h0 : g u=0 := phase_group_zero_at j a w u (fun s hs hh => hm (by simpa [S,D] using h u s hs hh))
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hb' : u%D≠b := fun he => hm (he ▸ hb)
      simp [f,atom,hb']
  have hbound (v : Nat) : 0≤g v ∧ g v≤B := phase_group_bounded j a w v
  let μ := fun r => g r * (1/(D:ℚ))
  have hD' : ∀ r ∈ S, Disc (fun u => g r*f r u) (μ r) (2*B) := by
    intro r hr
    have hrd : Disc (f r) (1/(D:ℚ)) 2 := residue_disc D r hD (ha' r hr)
    have he := disc_smul (f r) (g r) _ _ (hbound r).1 hrd
    exact disc_enlarge _ _ _ _ he (by linarith [(hbound r).2])
  have hC : S.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨∑ r ∈ S, μ r,?_⟩
  change Disc g _ _
  rw [he]
  apply disc_enlarge _ _ _ _ (disc_sum S _ _ (2*B) hD')
  have hc : (S.card:ℚ)≤2 := by exact_mod_cast hC
  exact (mul_le_mul_of_nonneg_right hc (show (0:ℚ)≤2*B by positivity)).trans (by ring_nf; exact le_refl _)

end N37
