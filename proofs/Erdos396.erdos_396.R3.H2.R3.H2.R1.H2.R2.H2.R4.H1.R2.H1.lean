import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2

-- p = 2: Nat.two_dvd_centralBinom_of_one_le. Otherwise a digit d ≥ p/2 at place r gives p^(r+1) ≤ 2(m mod p^(r+1)) (strong induction on m), then Kummer (Nat.factorization_choose').
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2.H1 := fun m p m0 hp h => by
  rcases h with rfl | ⟨d, hd, h⟩
  · exact Nat.two_dvd_centralBinom_of_one_le m0
  have key : ∀ q, d ∈ p.digits q → ∃ j, p ^ j ≤ 2 * (q % p ^ j) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      rcases q.eq_zero_or_pos with rfl | q0
      · simp
      rw [Nat.digits_def' hp.one_lt q0, List.mem_cons]
      rintro (rfl | hd)
      · exact ⟨1, by simpa using h⟩
      · obtain ⟨j, hj⟩ := ih _ (Nat.div_lt_self q0 hp.one_lt) hd
        exact ⟨j + 1, by rw [pow_succ', Nat.mod_mul]; nlinarith [Nat.mul_le_mul_left p hj, Nat.zero_le (q % p)]⟩
  obtain ⟨j, hj⟩ := key m hd
  have : j ≠ 0 := by rintro rfl; simp [Nat.mod_one] at hj
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_choose' hp (by omega : Nat.log p (m + m) < Nat.log p (m + m) + 1 + j)]
    exact (Finset.card_pos.2 ⟨j, by simp; omega⟩).ne')
