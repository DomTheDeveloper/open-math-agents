import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4

-- Kummer (Nat.factorization_choose'): p ∣ C(2q, q) gives a carry place j, so (2q) / p^j ≥ 2 (q / p^j) + 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R4.H3 := fun p q hp h => by
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  refine ⟨j, hj.1.1, (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2 ?_⟩
  have := Nat.div_add_mod q (p ^ j)
  nlinarith
