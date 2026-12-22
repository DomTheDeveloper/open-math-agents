import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1

-- The fibres of c over Fin q partition Icc 1 N, so the largest fibre has at least N / q elements.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1.H2 := fun N q _ c => by
  obtain ⟨t, -, ht⟩ := Finset.univ.exists_max_image (fun t => ((Finset.Icc 1 N).filter fun x => c x = t).card) ⟨c 0, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N) fun _ _ => Finset.mem_univ _
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact this.trans_le ((Finset.sum_le_sum fun u _ => ht u (Finset.mem_univ _)).trans (by simp))
