import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4

-- Kummer (Nat.factorization_choose'): v_p(C(2q, q)) > 0 means the carry set is nonempty.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4.H1 := fun p q hp h => by
  have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)] at this
  obtain ⟨j, hj⟩ := Finset.card_pos.1 this
  simp at hj
  exact ⟨j, hj.1.1, by omega⟩
