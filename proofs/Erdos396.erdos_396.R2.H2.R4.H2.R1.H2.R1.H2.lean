import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1

-- Digits below p/2 give 2(q mod p^i) < p^i for every i (induction via Nat.digits_def' and Nat.mod_mul), so Kummer (Nat.factorization_choose') counts no carries.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H2 := fun p q hp h hd => by
  have key (i) : ∀ q, (∀ d ∈ p.digits q, 2 * d < p) → 2 * (q % p ^ i) < p ^ i := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      intro q h
      rcases q.eq_zero_or_pos with rfl | q0
      · simp [pow_pos hp.pos]
      rw [Nat.digits_def' hp.one_lt q0] at h
      have := h _ List.mem_cons_self
      have := ih _ fun d hd => h d (List.mem_cons_of_mem _ hd)
      rw [pow_succ', Nat.mod_mul]
      nlinarith
  have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)] at this
  obtain ⟨j, hj⟩ := Finset.card_pos.1 this
  simp at hj
  have := key j q h
  omega
