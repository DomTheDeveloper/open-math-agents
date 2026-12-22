import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1

-- Kummer (Nat.factorization_choose'): p ∣ C(2n, n) iff some base-p digit d of n has p ≤ 2d (a carry place j gives such a digit by descent, and conversely).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1.H1 := fun p q hp => ⟨fun h => by
    have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) h
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
    obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
    simp at hj
    replace hj : p ^ j ≤ 2 * (q % p ^ j) := by omega
    clear h h'
    induction j with
    | zero => rw [pow_zero] at hj; omega
    | succ j ih =>
      rw [Nat.mod_pow_succ] at hj
      by_cases c : p ≤ 2 * (q / p ^ j % p)
      · exact ⟨j, c⟩
      · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (q / p ^ j % p) + 1 ≤ p)])
  , fun ⟨r, c⟩ => Nat.dvd_of_factorization_pos (by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (q + q) < r + 1 + 1 + Nat.log p (q + q))]
      refine (Finset.card_pos.2 ⟨r + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩).ne'
      rw [Nat.mod_pow_succ]
      nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) c, Nat.zero_le (q % p ^ r)])⟩
