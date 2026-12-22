import OMAReductions.R_arxiv_2205_12017_R1

-- Credit: @ehsanmok
-- This step is lemma small of the ancestor reduction arxiv-2205.12017.R1.
theorem OMA.solution : OMA.R_arxiv_2205_12017_R1.H1 := by
  intros
  apply OMA.R_arxiv_2205_12017_R1.small <;> first | assumption | omega
