import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1

-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R2.H3.lean
-- Kummer (Nat.factorization_choose') gives a carry place j with p^j ≤ 2 (n mod p^j); going down the digits, some digit d has p ≤ 2d. As p is odd, p < 2d.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2_H2_R1.H3 := fun p q hp _ h => by
  have h' := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (lt_add_one _)] at h'
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h'
  simp at hj
  replace hj : p ^ j ≤ 2 * (q % p ^ j) := by omega
  clear h h'
  induction j with
  | zero => rw [pow_zero] at hj; omega
  | succ j ih =>
    rw [Nat.mod_pow_succ] at hj
    by_cases c : p ≤ 2 * (q / p ^ j % p)
    · exact ⟨j, by have := hp.eq_two_or_odd.resolve_left (by omega); omega⟩
    · exact ih (by nlinarith [pow_succ p j, Nat.mul_le_mul_left (p ^ j) (by omega : 2 * (q / p ^ j % p) + 1 ≤ p)])
