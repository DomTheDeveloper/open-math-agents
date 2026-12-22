import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

-- Chebyshev's bound π(X) ≤ (log 4 + 1) X / log X (Chebyshev.eventually_primeCounting_le) with log X ≥ A (log 4 + 1).
open Finset Filter in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 := fun A _ => by
  obtain ⟨x, h⟩ := eventually_atTop.1 ((Chebyshev.eventually_primeCounting_le one_pos).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (A * (Real.log 4 + 1))).and (eventually_ge_atTop 2)))
  refine ⟨⌈x⌉₊, fun X hX => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h X ((Nat.le_ceil x).trans (by exact_mod_cast hX))
  have hl := Real.log_pos (by linarith : (1 : ℝ) < X)
  rw [Nat.floor_natCast, le_div_iff₀ hl] at h1
  have c := Nat.count_monotone Nat.Prime X.le_succ
  rw [Nat.count_eq_card_filter_range] at c
  have : (A : ℝ) * Nat.primeCounting X ≤ X := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg A), mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg X)]
  exact (Nat.mul_le_mul_left A c).trans (by exact_mod_cast this)
