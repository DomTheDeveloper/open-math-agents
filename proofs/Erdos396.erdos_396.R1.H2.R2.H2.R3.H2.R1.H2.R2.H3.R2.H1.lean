import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R2

-- 2n = 2(n mod p^j) + p^j · 2(n / p^j), and 2(n mod p^j) / p^j is 1 or 0.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R2.H1 := fun p n j hp => by
  have q := pow_pos hp j
  rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith [Nat.div_add_mod n (p ^ j)], Nat.add_mul_div_left _ _ q]
  have := Nat.mod_lt n q
  split_ifs with h
  · rw [(Nat.div_eq_of_lt_le (by omega) (by omega) : 2 * (n % p ^ j) / p ^ j = 1)]; omega
  · rw [Nat.div_eq_of_lt (by omega)]; omega
