import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

-- A carry at place j (p^j ≤ 2(x mod p^j)) is counted by Kummer's theorem (Nat.factorization_choose'), so v_p(C(2x, x)) > 0.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1.H1 := fun p q d hp h => by
  have : d ≠ 0 := by rintro rfl; simp [Nat.mod_one] at h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_choose' hp (by omega : Nat.log p (q + q) < Nat.log p (q + q) + 1 + d)]
    exact (Finset.card_pos.2 ⟨d, by simp; omega⟩).ne')
