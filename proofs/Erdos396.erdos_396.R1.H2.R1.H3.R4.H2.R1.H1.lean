import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1

-- Kummer (Nat.factorization_choose'): a base-p digit of n at least p/2 makes a carry in n + n, so p divides the central binomial.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1.H1 := fun n p hp _ ⟨r, hc⟩ => Nat.one_le_iff_ne_zero.2 (by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 1 + 1 + Nat.log p (n + n))]
  refine (Finset.card_pos.2 ⟨r + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩).ne'
  rw [Nat.mod_pow_succ]
  nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) hc.le, Nat.zero_le (n % p ^ r)])
