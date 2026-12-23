import N37.Tiles

namespace N37

/-- A window here is indexed by offsets, not by absolute positions. -/
def WindowEq (x : Nat → Letter) (n s t : Nat) : Prop :=
  ∀ k < n, x (s+k) = x (t+k)

theorem succ_mod_ne {m r : Nat} (hm : 1 < m) (hr : r < m) :
    (r+1)%m ≠ r := by
  intro h
  by_cases hlt : r+1 < m
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have eq : r+1=m := by omega
    rw [eq, Nat.mod_self] at h
    omega

theorem mod_succ_injective {m x y : Nat} (hx : x < m) (hy : y < m) :
    (x+1)%m = (y+1)%m → x=y := by
  intro h
  by_cases h1 : x+1 < m <;> by_cases h2 : y+1 < m
  · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.add_right_cancel_iff] at h
  · have e : y+1=m := by omega
    rw [Nat.mod_eq_of_lt h1, e, Nat.mod_self] at h
    omega
  · have e : x+1=m := by omega
    rw [Nat.mod_eq_of_lt h2, e, Nat.mod_self] at h
    omega
  · omega

theorem div_add_carry (u k : Nat) (hk : k ≤ B) :
    (u+k)/B = u/B + (if B ≤ u%B+k then 1 else 0) := by
  unfold B at *
  split <;> omega

theorem phase_from_first_coordinates (j u v : Nat)
    (h : ∀ k ≤ B, (word j (u+k)).1 = (word j (v+k)).1) :
    u%q j = v%q j := by
  have hm : 1 < m j := by have := four_le_m j; omega
  have h0 : u/B % m j = v/B % m j := by
    simpa only [Nat.add_zero, word_first] using h 0 (by omega)
  have h1 : u%B = v%B := by
    have hu := Nat.mod_lt u (by decide : 0 < B)
    have hv := Nat.mod_lt v (by decide : 0 < B)
    by_cases hn : u%B = v%B
    · exact hn
    exfalso
    rcases (Nat.lt_or_gt_of_ne hn) with hh | hh
    · let k := B-v%B
      have hk : k ≤ B := Nat.sub_le _ _
      have a : ¬ B ≤ u%B+k := by omega
      have b : B ≤ v%B+k := by omega
      have h2 := h k hk
      simp only [word_first, div_add_carry _ _ hk, ite_eq_right a, ite_eq_left b, Nat.add_zero] at h2
      rw [h0, ← Nat.mod_add_mod (v/B) (m j) 1] at h2
      exact succ_mod_ne hm (Nat.mod_lt _ (by omega)) h2.symm
    · let k := B-u%B
      have hk : k ≤ B := Nat.sub_le _ _
      have a : B ≤ u%B+k := by omega
      have b : ¬ B ≤ v%B+k := by omega
      have h2 := h k hk
      simp only [word_first, div_add_carry _ _ hk, ite_eq_left a, ite_eq_right b, Nat.add_zero] at h2
      rw [← h0, ← Nat.mod_add_mod (u/B) (m j) 1] at h2
      exact succ_mod_ne hm (Nat.mod_lt _ (by omega)) h2
  have mm (s : Nat) : s%q j = B*(s/B%m j)+s%B := by
    have hh := Nat.div_add_mod (s%q j) B
    rw [show s%q j/B = s/B%m j by exact Nat.mod_mul_right_div_self _ _ _,
      Nat.mod_mod_of_dvd _ (show B ∣ q j from ⟨m j,rfl⟩)] at hh
    exact hh.symm
  rw [mm, mm, h0, h1]

theorem q_ge (j : Nat) : B+2 ≤ q j := by
  unfold q B
  have := four_le_m j
  omega

theorem phase_recognition (j n s t : Nat) (hn : 2*H j ≤ n)
    (he : WindowEq (word 0) n s t) : s % H j = t % H j := by
  induction j with
  | zero => simp [H, Nat.mod_one]
  | succ j ih =>
    have Hs := H_pos j
    have hj : 2*H j ≤ n := by have := H_succ_gt j; omega
    have hp := ih hj
    let d := s % H j
    let a := s/H j + 1
    let a' := t/H j + 1
    have hd : d < H j := Nat.mod_lt _ Hs
    have hcoord : ∀ k ≤ B, word j (a+k) = word j (a'+k) := by
      intro k hk
      apply block_injective j _ _ (word_valid _ _) (word_valid _ _)
      intro z hz
      have hkq : k+2 ≤ q j := Nat.le_trans (Nat.add_le_add_right hk 2) (q_ge j)
      have hlen : H j*(k+1)+z < n := by
        have hlt := mul_add_lt_mul (a := k+1) (b := q j) hz (by omega)
        rw [← H_step] at hlt
        omega
      let l := H j*(k+1)+z-d
      have hsub : d ≤ H j*(k+1)+z := by rw [Nat.mul_succ]; omega
      have hl : l < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen
      have hs : s+l = H j*(a+k)+z := by
        unfold l a d
        have h := Nat.div_add_mod s (H j)
        simp only [Nat.mul_add, Nat.mul_succ] at *
        omega
      have ht : t+l = H j*(a'+k)+z := by
        unfold l a' d
        have h := Nat.div_add_mod t (H j)
        simp only [Nat.mul_add, Nat.mul_succ] at *
        omega
      have eq := he l hl
      rw [hs, ht, word_block _ _ _ hz, word_block _ _ _ hz] at eq
      exact eq
    have hphase := phase_from_first_coordinates j a a'
      (fun k hk => congrArg Prod.fst (hcoord k hk))
    have hab : s/H j % q j = t/H j % q j := by
      unfold a a' at hphase
      apply mod_succ_injective (Nat.mod_lt _ (q_pos _)) (Nat.mod_lt _ (q_pos _))
      rwa [Nat.mod_add_mod, Nat.mod_add_mod]
    have mH (v : Nat) : v%H (j+1) = H j*(v/H j % q j)+v%H j := by
      rw [H_step]
      have hh := Nat.div_add_mod (v%(H j*q j)) (H j)
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show H j ∣ H j*q j from ⟨q j,rfl⟩)] at hh
      exact hh.symm
    rw [mH, mH, hab, hp]

end N37

