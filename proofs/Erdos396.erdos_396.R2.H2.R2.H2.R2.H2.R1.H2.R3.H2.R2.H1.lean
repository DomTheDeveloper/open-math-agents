import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

-- n ≡ i (mod p), so the last base-p digit of n is i with p ≤ 2i; Kummer (Nat.factorization_choose') gives a carry at place 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := fun p n i hp hi hn hd c => by
  have := ((Nat.modEq_iff_dvd' hn).2 hd).symm
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at this
  exact Nat.dvd_of_factorization_pos (by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < 1 + 1 + Nat.log p (n + n))]
    exact (Finset.card_pos.2 ⟨1, by simp; omega⟩).ne')
