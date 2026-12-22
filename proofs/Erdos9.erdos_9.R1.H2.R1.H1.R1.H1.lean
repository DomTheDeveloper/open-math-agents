import OMAReductions.R_Erdos9_erdos_9_R1_H2_R1_H1_R1

-- minFac(r)^2 ≤ r < 2·4^t for composite r (Nat.minFac_sq_le_self), so minFac(r) ≤ 2·2^t.
theorem OMA.solution : OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1.H1 := fun t r h2 hr hp => by
  have := Nat.minFac_sq_le_self (by omega) hp
  have e : 4 ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  exact ⟨⟨r.minFac, Nat.lt_of_not_le fun c => by nlinarith [Nat.mul_le_mul c c, sq r.minFac]⟩, (Nat.minFac_prime (by omega)).two_le, Nat.minFac_dvd r⟩
