import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

-- p ≡ 2 (mod 3) and e = 2k + 1, so p^e ≡ 2 · 4^k ≡ 2 (mod 3).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := fun p e hp ⟨k, hk⟩ => by
  subst hk
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num
