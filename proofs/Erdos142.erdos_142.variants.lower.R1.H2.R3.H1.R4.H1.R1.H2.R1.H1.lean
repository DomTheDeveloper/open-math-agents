import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1

-- Credit: @futurum-dev
-- Each block {4i+1, ..., 4i+4} is a 4-term AP, so S misses one point of it; the (N+3)/4 blocks cover [1, N].
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1.H1 := fun N S hS hf => by
  have blk (a : ℕ) (h : Finset.Ico a (a + 4) ⊆ S) : False := by
    have := hf _ (Finset.coe_subset.2 h) ⟨a, 1, by simp, by
      ext x; simp only [Finset.coe_Ico, Set.mem_Ico, smul_eq_mul, mul_one]
      exact ⟨fun h => ⟨x - a, by norm_cast; omega, by omega⟩, fun ⟨n, h1, h2⟩ => by norm_cast at h1; omega⟩⟩
    norm_num at this
  have := Finset.sum_le_card_nsmul _ (fun i => (S.filter fun x => (x - 1) / 4 = i).card) 3 fun i (_ : i ∈ Finset.range ((N + 3) / 4)) => by
    have sub : S.filter (fun x => (x - 1) / 4 = i) ⊆ Finset.Ico (4 * i + 1) (4 * i + 1 + 4) := fun x hx => by
      have := Finset.mem_filter.1 hx; have := Finset.mem_Icc.1 (hS this.1); simp; omega
    by_contra c
    exact blk _ fun x hx => (Finset.mem_filter.1 ((Finset.eq_of_subset_of_card_le sub (by simp; omega)) ▸ hx)).1
  rw [← Finset.card_eq_sum_card_fiberwise fun x hx => by have := Finset.mem_Icc.1 (hS hx); simp; omega] at this
  simp at this
  omega
