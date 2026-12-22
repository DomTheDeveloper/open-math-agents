import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3

-- Credit: @futurum-dev
-- n mod p^(j+1) = n mod p^j + p^j d_j (Nat.mod_pow_succ): a carry descends to a digit with p ≤ 2d, and such a digit at r gives a carry at r + 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H1 := fun p q _ => ⟨fun ⟨j, h1, hj⟩ => by
  clear h1
  induction j with
  | zero => rw [pow_zero] at hj; omega
  | succ j ih =>
    rw [Nat.mod_pow_succ] at hj
    by_cases h : p ≤ 2 * (q / p ^ j % p)
    · exact ⟨j, h⟩
    · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (q / p ^ j % p) + 1 ≤ p)]),
  fun ⟨r, c⟩ => ⟨r + 1, by omega, by
    rw [Nat.mod_pow_succ]
    nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) c, Nat.zero_le (q % p ^ r)]⟩⟩
