import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2

-- n = i + p k with i < p, so n / p^(d+1) = (n / p) / p^d = k / p^d (Nat.div_div_eq_div_mul).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2.H2 := fun p n i d hp hi hin ⟨k, hk⟩ => by
  rw [hk, Nat.mul_div_cancel_left k hp.pos, pow_succ', ← Nat.div_div_eq_div_mul, show n = i + p * k by omega, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hi, zero_add]
