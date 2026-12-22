import OMAReductions.R_oeis_a007497_R2_H2_R1

-- Step oeis-a007497.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a007497.R2.H2.R1
-- Credit: @DomTheDeveloper
-- H1 := ∀ m x y : ℕ, m = x * y → Nat.Coprime x y → (9 ∣ ArithmeticFunction.sigma 1 x ∨ (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y)) → 9 ∣ ArithmeticFunction.sigma 1 m

theorem OMA.solution : OMA.R_oeis_a007497_R2_H2_R1.H1 := by
  rintro m x y rfl hxy h
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hxy]
  rcases h with h | ⟨h1, h2⟩
  · exact Dvd.dvd.mul_right h _
  · simpa using mul_dvd_mul h1 h2
