import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1

-- x ≡ p - d (mod p) with 2(p - d) ≥ p gives a carry at place 1, and there is one at place k ≥ 2; Kummer (Nat.factorization_choose') gives v_p ≥ 2.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H3 := fun x d p hp hd hdp hx ⟨k, hk, hc⟩ => by
  have := Nat.le_of_dvd (by omega) hx
  have := (Nat.modEq_iff_dvd' (n := p) (by omega : p - d ≤ x)).2 (by rw [show x - (p - d) = x + d - p by omega]; exact Nat.dvd_sub hx dvd_rfl)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p - d < p)] at this
  rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x), Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (x + x) < k + 1 + Nat.log p (x + x))]
  exact (Finset.card_pair (by omega : 1 ≠ k)).symm.le.trans (Finset.card_le_card fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp <;> omega)
