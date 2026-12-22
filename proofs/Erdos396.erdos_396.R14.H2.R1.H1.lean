import OMAReductions.R_Erdos396_erdos_396_R14_H2_R1

-- A carry at place j (p^j ≤ 2(x mod p^j)) is counted by Kummer's theorem (Nat.factorization_choose'), so v_p(C(2x, x)) > 0.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14_H2_R1.H1 := fun p x hp ⟨a, h⟩ => by
  have : a ≠ 0 := by rintro rfl; simp [Nat.mod_one] at h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_choose' hp (by omega : Nat.log p (x + x) < Nat.log p (x + x) + 1 + a)]
    exact (Finset.card_pos.2 ⟨a, by simp; omega⟩).ne')
