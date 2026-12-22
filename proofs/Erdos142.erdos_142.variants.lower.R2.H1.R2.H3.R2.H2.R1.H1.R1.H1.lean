import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1

-- Credit: @weed1231
-- Eventually log p ≥ max C 1, and then C p / (log p)^6 ≤ p / (log p)^5.
open Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1.H1 := fun C => by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max C 1)] with p hp
  have := le_max_left C 1
  have := le_max_right C 1
  have hL : 0 < Real.log p := by simp at hp; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C ≤ Real.log p by simp at hp; linarith) (Nat.cast_nonneg p)) (pow_pos hL 5).le]
