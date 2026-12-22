import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

-- Descend through the digits: n mod p^(j+1) = n mod p^j + p^j d_j (Nat.mod_pow_succ); if 2 d_j < p the carry is already at place j.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := fun p c hp ⟨j, h1, hj⟩ => by
  clear h1
  induction j with
  | zero => rw [pow_zero] at hj; omega
  | succ j ih =>
    rw [Nat.mod_pow_succ] at hj
    by_cases h : p ≤ 2 * (c / p ^ j % p)
    · exact ⟨j, h⟩
    · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (c / p ^ j % p) + 1 ≤ p)])
