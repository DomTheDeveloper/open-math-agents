import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1

-- Credit: @jacobtop-tcg
-- Kummer (Nat.factorization_choose'): a base-p digit of n at least p/2 makes a carry in n + n, so p divides the central binomial.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1.H3 := fun p q hp hc => Nat.one_le_iff_ne_zero.2 (by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (q + q) < 1 + 1 + Nat.log p (q + q))]
  exact (Finset.card_pos.2 ⟨1, by simp; omega⟩).ne')
