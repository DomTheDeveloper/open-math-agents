import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R2

-- Credit: @dogaozden
-- Residues of p^e modulo 3 and 4, and subset cardinalities.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R2.H2 :=
  fun _ _ _ _ a b c => ⟨Finset.card_le_card a, Finset.card_le_card b, Finset.card_le_card c⟩
