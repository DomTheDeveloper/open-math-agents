import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3

-- For n = p^k the product of (1 + p^a) is 1 + n, which is not 2n (root reduction lemma prod_eq_two_mul).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3.H3 := by
  rintro n h p (_ | k) hp rfl <;> have := prod_eq_two_mul h
  · simp at this
  · simp [Nat.primeFactors_prime_pow, hp.factorization_pow, hp] at this
    linarith [Nat.one_lt_pow k.add_one_ne_zero hp.one_lt]
