import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R3

-- m = p · (m / p) with m / p ≠ 0; padicValNat.mul and padicValNat.self.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R3.H1 := fun m p hp h hm => by
  have := Fact.mk hp
  conv_lhs => rw [← Nat.mul_div_cancel' h]
  rw [padicValNat.mul hp.ne_zero (Nat.div_pos (Nat.le_of_dvd (by omega) h) hp.pos).ne', padicValNat.self hp.one_lt, add_comm]
