import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2

-- Credit: @mjsechrest2
-- Kummer (Nat.factorization_choose') gives a carry place j with p^j ≤ 2 (n mod p^j); going down the digits, some digit d has p ≤ 2d.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2.H1 := fun p n hp h => by
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  replace hj : p ^ j ≤ 2 * (n % p ^ j) := by omega
  clear h h'
  induction j with
  | zero => rw [pow_zero] at hj; omega
  | succ j ih =>
    rw [Nat.mod_pow_succ] at hj
    by_cases c : p ≤ 2 * (n / p ^ j % p)
    · exact ⟨j, c⟩
    · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (n / p ^ j % p) + 1 ≤ p)])
