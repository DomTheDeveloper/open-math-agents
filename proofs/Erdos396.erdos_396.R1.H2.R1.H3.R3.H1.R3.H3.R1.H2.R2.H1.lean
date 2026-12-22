import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2

-- Credit: @weed1231
-- (a + L).descFactorial L = (a + 1).ascFactorial L = ∏ (a + 1 + i), and factorization turns the product into a sum.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := fun a L p => by
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range, Nat.factorization_prod fun i _ => by omega, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [add_right_comm]
