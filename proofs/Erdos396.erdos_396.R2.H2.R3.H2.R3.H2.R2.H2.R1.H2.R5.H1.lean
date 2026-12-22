import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R5

-- Take j = r + 1: n mod p^(r+1) = n mod p^r + p^r · ((n / p^r) mod p) (Nat.mod_pow_succ).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R5.H1 := fun p n r _ c =>
  ⟨r + 1, by omega, by rw [Nat.mod_pow_succ]; nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) c, Nat.zero_le (n % p ^ r)]⟩
