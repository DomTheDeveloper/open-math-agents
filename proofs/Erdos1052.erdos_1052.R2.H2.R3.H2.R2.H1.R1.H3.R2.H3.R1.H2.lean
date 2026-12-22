import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1

/-! Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3.R2.H3.R1.H2. -/
-- Credit: @justinehler

-- 2^a is even for a ≥ 1, so 1 + 2^a is odd.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1.H2 := fun a h _ => by
  have o := (Nat.even_pow.2 ⟨even_two, (by omega : a ≠ 0)⟩).add_one
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (add_comm 1 (2 ^ a) ▸ o.not_two_dvd_nat), o⟩
