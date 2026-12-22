import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H3.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3.H1 := fun p e hp h2 h => by
  have : p ^ e % 4 = 1 := by
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 (hp.odd_of_ne_two h2)) with q | q <;> rcases h with ⟨r, rfl⟩ | h <;> simp_all [Nat.pow_mod, ← two_mul, pow_mul]
  have := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (n := 1 + p ^ e) (by omega)
  have := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) (n := 1 + p ^ e) (by omega)
  omega
