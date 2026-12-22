import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3.lean (via LTS Wiki)
-- Credit: @dogaozden
-- 2^a + 1 is odd, so p and r are odd primes; the smaller one squared is below p * r.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := by
  intro a p r ha hp hr hpr h
  have := Nat.le_of_dvd (by positivity) h
  obtain ⟨h1, h2⟩ := Nat.odd_mul.1 ((Nat.even_pow.2 ⟨even_two, by omega⟩).add_one.of_dvd_nat h)
  rw [Nat.odd_iff] at h1 h2
  have := hp.two_le
  have := hr.two_le
  rcases le_total p r with q | q
  · rw [min_eq_left q]; exact ⟨by omega, by nlinarith [lt_of_le_of_ne q hpr]⟩
  · rw [min_eq_right q]; exact ⟨by omega, by nlinarith [lt_of_le_of_ne q hpr.symm]⟩
