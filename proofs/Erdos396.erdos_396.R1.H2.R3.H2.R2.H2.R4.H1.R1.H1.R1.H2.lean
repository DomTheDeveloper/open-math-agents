import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1

-- Kummer (Nat.factorization_choose'): a carry at place j ≥ 1 in m + m makes the p-adic valuation of the central binomial positive.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H2 := fun m p j hp c => Nat.dvd_of_factorization_pos (by
  have : j ≠ 0 := by rintro rfl; rw [pow_zero] at c; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (m + m) < j + 1 + Nat.log p (m + m))]
  exact (Finset.card_pos.2 ⟨j, by simp; omega⟩).ne')
