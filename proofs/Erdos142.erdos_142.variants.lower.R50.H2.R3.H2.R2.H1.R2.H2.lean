import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2

-- Credit: @MatEE404
-- The colour classes partition Icc 1 N, so the largest one has at least N / q elements.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2.H2 := fun M q f => by
  obtain ⟨t, -, ht⟩ := Finset.univ.exists_max_image (fun t => ((Finset.Icc 1 M).filter fun x => f x = t).card) ⟨f 0, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.Icc 1 M) fun _ _ => Finset.mem_univ _
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact this.trans_le ((Finset.sum_le_sum fun u _ => ht u (Finset.mem_univ _)).trans (by simp))
