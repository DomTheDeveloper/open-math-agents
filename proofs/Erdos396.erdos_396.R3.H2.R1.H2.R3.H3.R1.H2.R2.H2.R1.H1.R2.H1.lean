import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2

-- Credit: @muhuuh
-- Kummer (Nat.factorization_choose'): p ∣ C(2n, n) gives a carry place j in n + n, i.e. p^j ≤ 2 (n mod p^j).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2.H1 := fun p n hp h => by
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  exact ⟨j, hj.1.1, by omega⟩
