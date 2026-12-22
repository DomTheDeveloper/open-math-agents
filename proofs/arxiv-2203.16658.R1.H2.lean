import OMAReductions.R_arxiv_2203_16658_R1

-- Credit: @walterreade
-- This step is lemma small of the ancestor reduction arxiv-2203.16658.R1.
theorem OMA.solution : OMA.R_arxiv_2203_16658_R1.H2 := by
  intros
  apply OMA.R_arxiv_2203_16658_R1.small <;> first | assumption | omega
