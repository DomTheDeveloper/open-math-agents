import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2

-- Legendre's digit-sum formula (sub_one_mul_padicValNat_choose_eq_sub_sum_digits') makes the p-adic valuation of the central binomial positive.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2.H2 := fun p q hp h => by
  have : Fact p.Prime := ⟨hp⟩
  have := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact dvd_of_one_le_padicValNat (by grind)
