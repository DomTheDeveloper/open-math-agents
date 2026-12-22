import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

-- Credit: @Whiteoak789
-- 2 ≤ B ≤ B!, so B!^(k+1) ≥ 2^(k+1) > k + 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := fun B k u _ h => by
  have := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left ((by omega : 2 ≤ B).trans B.self_le_factorial) (k + 1))
  have := Nat.le_mul_of_pos_right (B.factorial ^ (k + 1)) (by omega : 0 < u + 1)
  omega
