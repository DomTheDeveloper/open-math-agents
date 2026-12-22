import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2

-- The digit gives a carry p^(r+1) ≤ 2 (n mod p^(r+1)) (Nat.mod_pow_succ), so 2n ≥ p^(r+1) (2 (n / p^(r+1)) + 1).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2.H1 := fun p n r hp _ c => by
  have : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [Nat.mod_pow_succ]
    nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) c, Nat.zero_le (n % p ^ r)]
  refine (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).2 ?_
  have := Nat.div_add_mod n (p ^ (r + 1))
  nlinarith
