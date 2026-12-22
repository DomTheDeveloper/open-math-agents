import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

-- m = p a with a < p and p < 2a, so a + a has a carry at place 1; Kummer (Nat.factorization_choose') gives p ∣ C(2a, a).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H3 := fun p m hp ⟨a, ha⟩ h1 h2 => by
  subst ha
  rw [Nat.mul_div_cancel_left a hp.pos]
  have := Nat.lt_of_mul_lt_mul_left (sq p ▸ h1)
  have := Nat.le_of_mul_le_mul_left (by linarith : p * (p + 1) ≤ p * (2 * a)) hp.pos
  exact Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (a + a) < 1 + 1 + Nat.log p (a + a))]
    exact (Finset.card_pos.2 ⟨1, by simp [Nat.mod_eq_of_lt ‹a < p›]; omega⟩).ne')
