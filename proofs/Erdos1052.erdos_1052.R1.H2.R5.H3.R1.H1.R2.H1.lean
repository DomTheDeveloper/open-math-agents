import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2

-- p^a is coprime to v, so p^a ∣ u; write u = p^a t and cancel p^a.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2.H1 := fun p a u v x hp h hv => by
  obtain ⟨t, rfl⟩ := ((Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hv)).dvd_of_dvd_mul_right (Dvd.intro x h.symm))
  exact ⟨t, rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) (by rw [← h, mul_assoc])⟩
