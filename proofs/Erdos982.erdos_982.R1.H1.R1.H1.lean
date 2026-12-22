import OMAReductions.R_Erdos982_erdos_982_R1_H1_R1

-- This step is lemma no_mark of the ancestor reduction Erdos982.erdos_982.R1.H1.R1.
theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H1_R1.H1 := by
  intros
  apply AngleCertificate.no_mark <;> first | assumption | omega
