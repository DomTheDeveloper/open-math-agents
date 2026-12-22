import OMAReductions.R_arxiv_1906_02538_R1

-- Credit: @mrcoven94
-- This step is lemma remove_squares of the ancestor reduction arxiv-1906.02538.R1.
theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H3 := by
  intros
  apply OMA.R_arxiv_1906_02538_R1.remove_squares <;> first | assumption | omega
