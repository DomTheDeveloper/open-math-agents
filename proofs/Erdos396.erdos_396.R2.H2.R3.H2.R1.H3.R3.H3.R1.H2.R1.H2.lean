import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1

-- Credit: @jacobtop-tcg
-- (n / p) / p^r = n / p^(r+1), and n mod p^(r+2) = n mod p^(r+1) + p^(r+1) d_(r+1) (Nat.mod_pow_succ) with p ≤ 2 d_(r+1).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1.H2 := fun n p r _ c => by
  rw [Nat.div_div_eq_div_mul, ← pow_succ'] at c
  rw [Nat.mod_pow_succ]
  nlinarith [pow_succ p (r + 1), Nat.mul_le_mul_left (p ^ (r + 1)) c, Nat.zero_le (n % p ^ (r + 1))]
