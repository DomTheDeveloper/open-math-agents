import OMAReductions.R_Green95_green_95_variants_three_palindromes_R1_H2_R1

-- This step is lemma short of the ancestor reduction Green95.green_95.variants.three_palindromes.R1.H2.R1.
theorem OMA.solution : OMA.R_Green95_green_95_variants_three_palindromes_R1_H2_R1.H2 := by
  intros
  apply OMA.R_Green95_green_95_variants_three_palindromes_R1_H2_R1.short <;> first | assumption | omega
