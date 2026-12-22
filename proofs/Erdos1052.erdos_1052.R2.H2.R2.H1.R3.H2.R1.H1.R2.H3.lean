import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2

-- Credit: @tomo3141592653
-- 2^a is even for a ≥ 1, so 1 + 2^a is odd.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R2.H3 := fun a h => by
  have o := (Nat.even_pow.2 ⟨even_two, (by omega : a ≠ 0)⟩).add_one
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (add_comm 1 (2 ^ a) ▸ o.not_two_dvd_nat), o⟩
