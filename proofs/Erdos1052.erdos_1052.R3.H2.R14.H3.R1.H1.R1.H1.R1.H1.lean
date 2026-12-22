import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1

-- Credit: @dogaozden
-- Unitary divisors ↔ subsets of prime factors (bijection lemmas of reduction Erdos1052.erdos_1052.R3.H2.R14.H3.R1), so their sum is ∏ (1 + p^a).
open OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1.H1 := fun n => ⟨fun h => ⟨h.2, prod_eq_two_mul h⟩, fun h => ⟨by
  have : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← h.2, Finset.prod_one_add]
    exact Finset.sum_nbij' (·.primeFactors) (∏ p ∈ ·, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.2 (Nat.primeFactors_mono (mem_udiv.1 hd).1 h.1.ne'))
      (fun S hS => ppart_mem_udiv h.1.ne' (Finset.mem_powerset.1 hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.1 hS)) fun d hd => eq_ppart_of_mem_udiv hd
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv h.1.ne'), ← proper_eq_erase] at this
  omega, h.1⟩⟩
