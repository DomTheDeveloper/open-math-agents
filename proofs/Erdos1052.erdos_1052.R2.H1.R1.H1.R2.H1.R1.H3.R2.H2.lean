import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2

-- Credit: @josusanmartin
-- Residues of p^e modulo 3 and 4, and subset cardinalities.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2.H2 :=
  fun p e hp _ h ⟨r, hr⟩ => (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 (by
    subst hr; simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, pow_succ, pow_mul, Nat.mul_mod, h])
