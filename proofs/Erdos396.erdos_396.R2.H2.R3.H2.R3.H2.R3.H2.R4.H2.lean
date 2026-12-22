import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

-- Kummer (Nat.factorization_choose'): a carry of q + q at place j gives one of (pq + i) + (pq + i) at place j + 1, since (pq + i) mod p^(j+1) = i + p (q mod p^j).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H2 := fun p q i hp hi h => by
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  refine Nat.dvd_of_factorization_pos ?_
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : Nat.log p (p * q + i + (p * q + i)) < j + 1 + 1 + Nat.log p (p * q + i + (p * q + i)))]
  refine (Finset.card_pos.2 ⟨j + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩⟩).ne'
  rw [pow_succ', Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  nlinarith [Nat.mul_le_mul_left p hj.2]
