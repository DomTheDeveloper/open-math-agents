import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3

-- Credit: @dogaozden
-- Kummer (Nat.factorization_choose'): a carry at place j in V + V makes the p-adic valuation of the central binomial positive.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H1 :=
  fun n p j hp hj hc => Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
    refine (Finset.card_pos.2 ⟨j, ?_⟩).ne'
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨by omega, not_lt.1 fun h => ?_⟩
    have := Nat.div_add_mod n (p ^ j)
    rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith,
      Nat.add_mul_div_left _ _ (pow_pos hp.pos j)] at hc
    have := Nat.div_eq_of_lt (show 2 * (n % p ^ j) < p ^ j by linarith)
    omega)
