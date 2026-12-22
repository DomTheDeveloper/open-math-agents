import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1_H2_R1

-- Credit: @josusanmartin
-- Pick N > K / c^2; then K < n c^2 and multiplying by n^3 gives the claim.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1_H2_R1.H2 := fun K c _ hc => by
  obtain ⟨N, hN⟩ := exists_nat_gt (K / c ^ 2)
  refine ⟨N + 1, fun n hn => ?_⟩
  have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith [mul_lt_mul_of_pos_right (by nlinarith : K < n * c ^ 2) (pow_pos (N.cast_add_one_pos.trans_le this) 3)]
