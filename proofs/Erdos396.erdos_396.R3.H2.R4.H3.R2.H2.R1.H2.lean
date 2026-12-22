import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1

-- Kummer (Nat.factorization_choose'): with x = p a and i < p, (x + i) mod p^(k+1) = i + p (a mod p^k) ≥ x mod p^(k+1), so a carry of x + x persists.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1.H2 := fun x i p hp hi ⟨a, ha⟩ h => by
  subst ha
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  refine Nat.dvd_of_factorization_pos ?_
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (p * a + i + (p * a + i)) < k + 1 + 1 + Nat.log p (p * a + i + (p * a + i)))]
  refine (Finset.card_pos.2 ⟨k + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩).ne'
  have e : ∀ y < p, (p * a + y) % p ^ (k + 1) = y + p * (a % p ^ k) := fun y hy => by
    rw [pow_succ', Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hy, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hy, add_zero]
  have := e 0 hp.pos
  rw [add_zero, zero_add] at this
  rw [e i hi]
  omega
