import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4

-- The quotient jump gives a carry p^j ≤ 2 (n mod p^j); descending through the digits (Nat.mod_pow_succ) some digit d has p ≤ 2d.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4.H2 := fun p n hp ⟨j, h1, hc⟩ => by
  have hj : p ^ j ≤ 2 * (n % p ^ j) := not_lt.1 fun h => by
    have := Nat.div_add_mod n (p ^ j)
    rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith,
      Nat.add_mul_div_left _ _ (pow_pos hp.pos j), Nat.div_eq_of_lt h] at hc
    omega
  clear h1 hc
  induction j with
  | zero => rw [pow_zero] at hj; omega
  | succ j ih =>
    rw [Nat.mod_pow_succ] at hj
    by_cases h : p ≤ 2 * (n / p ^ j % p)
    · exact ⟨j, h⟩
    · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (n / p ^ j % p) + 1 ≤ p)])
