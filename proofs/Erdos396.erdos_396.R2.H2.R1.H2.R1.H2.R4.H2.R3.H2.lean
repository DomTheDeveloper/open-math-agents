import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3

-- Otherwise 2q = 2(q mod p^j) + p^j (2 (q / p^j)) with 2(q mod p^j) < p^j, so (2q) / p^j = 2 (q / p^j).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3.H2 :=
  fun p q j hp _ hc => not_lt.1 fun h => by
    have := Nat.div_add_mod q (p ^ j)
    rw [show 2 * q = 2 * (q % p ^ j) + p ^ j * (2 * (q / p ^ j)) by linarith,
      Nat.add_mul_div_left _ _ (pow_pos hp.pos j), Nat.div_eq_of_lt h] at hc
    omega
