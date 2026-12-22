import OMAReductions.R_aist_alon_random_permutation_universality_R1

-- Credit: @IvanWest33
-- This step is lemma tendsto_probUniversal_of_ge_255 of the ancestor reduction aist-alon-random-permutation-universality.R1.
theorem OMA.solution : OMA.R_aist_alon_random_permutation_universality_R1.H1 := by
  intros
  apply OMA.R_aist_alon_random_permutation_universality_R1.tendsto_probUniversal_of_ge_255 <;> first | assumption | omega
