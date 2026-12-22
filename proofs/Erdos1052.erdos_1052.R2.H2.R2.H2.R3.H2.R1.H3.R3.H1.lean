import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R3

-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H1)
-- Residues of p^e modulo 3 and 4, and subset cardinalities.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R3.H1 := fun p e => by
  have := Nat.mod_lt p (show 3 > 0 by norm_num)
  rcases Nat.even_or_odd' e with ⟨r, rfl | rfl⟩ <;> interval_cases h : p % 3 <;>
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, pow_succ, pow_mul, Nat.mul_mod, h]
