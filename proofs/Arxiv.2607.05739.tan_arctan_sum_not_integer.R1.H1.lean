import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1

-- This step is lemma not_integer_of_residue of the ancestor reduction Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.
theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1.H1 := by
  intros
  apply ArctanCert.Periodic.not_integer_of_residue <;> first | assumption | omega
