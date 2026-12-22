import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

-- Credit: @dogaozden
-- e = 4(2k + 1), and x + 1 divides x^(2k+1) + 1 for x = 4365089^4 (Odd.nat_add_dvd_pow_add_pow).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H2 := fun e he => by
  obtain ⟨k, rfl⟩ : ∃ k, e = 4 * (2 * k + 1) := ⟨e / 8, by omega⟩
  rw [pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (4365089 ^ 4) 1 (odd_two_mul_add_one k)
