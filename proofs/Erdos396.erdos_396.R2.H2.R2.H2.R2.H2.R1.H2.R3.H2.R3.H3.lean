import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

-- m mod p^(r+1) = m mod p^r + p^r d_r (Nat.mod_pow_succ) and p ≤ 2 d_r.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := fun p m r _ c => by
  rw [Nat.mod_pow_succ]
  nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) c, Nat.zero_le (m % p ^ r)]
