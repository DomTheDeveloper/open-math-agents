import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

-- Credit: @ajghergich
-- With j = k + 1: n mod p^(k+1) = n mod p^k + p^k * digit (Nat.mod_mul), and p ≤ 2 * digit.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H1 := fun n p j _ hj h => by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, Nat.mod_mul]
  simp at h
  nlinarith [Nat.mul_le_mul_left (p ^ k) h, Nat.zero_le (n % p ^ k)]
