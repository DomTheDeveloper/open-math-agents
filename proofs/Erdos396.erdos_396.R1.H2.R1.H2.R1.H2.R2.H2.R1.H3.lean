import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- i + 1 ≤ 18, so (2431 · 18!) / (i + 1) ≥ 649 > 2 · 18^2.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := fun t i hi => by
  have := Finset.mem_range.1 hi
  have : 649 ≤ 2431 * Nat.factorial 18 / (i + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by norm_num [Nat.factorial]; omega)
  have := Nat.le_mul_of_pos_right (2431 * Nat.factorial 18 / (i + 1)) (by omega : 0 < t + 1)
  omega
