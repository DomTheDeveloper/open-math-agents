import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

-- x = p k and p ≤ 2k give p^2 ≤ 2 p k = 2x.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := fun x p ⟨k, hk⟩ h => by
  subst hk
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  · rw [Nat.mul_div_cancel_left k hp] at h; nlinarith
