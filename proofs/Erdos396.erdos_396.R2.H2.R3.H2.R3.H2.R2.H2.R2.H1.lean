import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2

-- Kummer (Nat.factorization_choose'): a carry at place j in V + V makes the p-adic valuation of the central binomial positive.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H1 :=
  fun p n hp ⟨j, hj, hc⟩ => Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
    exact (Finset.card_pos.2 ⟨j, by simp; omega⟩).ne')
