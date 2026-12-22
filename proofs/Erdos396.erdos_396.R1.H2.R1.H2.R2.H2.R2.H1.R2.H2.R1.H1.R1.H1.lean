import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1

-- Credit: @weed1231
-- Kummer (Nat.factorization_choose'): a carry at place j in V + V makes the p-adic valuation of the central binomial positive.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H1_R1.H1 :=
  fun m p j hp hj hc => Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (m + m) < j + 1 + Nat.log p (m + m))]
    exact (Finset.card_pos.2 ⟨j, by simp; omega⟩).ne')
