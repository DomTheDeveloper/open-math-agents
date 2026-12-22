import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2

-- Kummer (Nat.factorization_choose'): digit r of n in base p is at least p/2, so n + n carries at place r + 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H2 :=
  fun n p r hp hc => Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 2 + Nat.log p (n + n))]
    refine (Finset.card_pos.2 ⟨r + 1, ?_⟩).ne'
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mod_pow_succ]
    exact ⟨by omega, by nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) hc, Nat.zero_le (n % p ^ r)]⟩)
