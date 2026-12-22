import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R4

-- This step is lemma latin_of_any_unique_repeated_minimum of the ancestor reduction opg-wide-partition-conjecture.R2.
theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H1_R4.H2 := by
  intros
  apply OMA.R_opg_wide_partition_conjecture_R2.latin_of_any_unique_repeated_minimum <;> first | assumption | omega
