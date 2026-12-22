import OMAReductions.R_oeis_a262061_R1_H2_R1

-- Credit: @MatEE404
-- 1 + 1/n < exp(1/n) (Real.add_one_lt_exp), so (1 + 1/n)^n < exp(1/n)^n = e.
theorem OMA.solution : OMA.R_oeis_a262061_R1_H2_R1.H2 := fun n hn => by
  calc (1 + 1 / (n : ℝ)) ^ n < Real.exp (1 / n) ^ n := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (x := 1 / (n : ℝ)) (by positivity)]) (by positivity) (by omega)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
