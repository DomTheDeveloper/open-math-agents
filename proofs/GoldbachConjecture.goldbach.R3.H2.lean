import OMAReductions.R_GoldbachConjecture_goldbach_R3

-- Credit: @caa1982
-- This step is lemma goldbach_of_count of the ancestor reduction GoldbachConjecture.goldbach.R3.
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3.H2 := by
  intros
  apply OMA.R_GoldbachConjecture_goldbach_R3.goldbach_of_count <;> first | assumption | omega
