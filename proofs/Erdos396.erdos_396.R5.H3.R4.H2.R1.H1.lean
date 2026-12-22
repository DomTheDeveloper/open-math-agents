import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4_H2_R1

-- Kummer (Nat.factorization_choose'): p ∣ C(2n, n) iff n + n has a carry at some place a.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R1.H1 := fun n p hp => ⟨fun h => by
    have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) h
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
    obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
    simp at hj
    exact ⟨j, by omega⟩, fun ⟨a, c⟩ => Nat.dvd_of_factorization_pos (by
    have : a ≠ 0 := by rintro rfl; rw [pow_zero] at c; omega
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < a + 1 + Nat.log p (n + n))]
    exact (Finset.card_pos.2 ⟨a, by simp; omega⟩).ne')⟩
