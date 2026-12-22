import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R3_H3_R1

-- Credit: @dogaozden
-- Unitary divisor sum = ∏ (1 + p^a) and proper sum = full sum minus n (unitary-divisor lemmas of reduction Erdos1052.erdos_1052.R10.H2.R3).
open OMA.R_Erdos1052_erdos_1052_R10_H2_R3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R3_H3_R1.H1 := fun n => ⟨fun h => ⟨h.2, prod_eq_two_mul h⟩, fun h => ⟨by
  have := sum_udiv_eq_prod h.1.ne'
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv h.1.ne'), ← proper_eq_erase, h.2] at this
  omega, h.1⟩⟩
