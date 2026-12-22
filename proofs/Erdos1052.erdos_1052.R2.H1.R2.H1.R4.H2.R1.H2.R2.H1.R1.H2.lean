import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H1_R1

-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1.H2.lean
-- Credit: @bgross0; valuation counting argument adapted from @dogaozden's
-- Each odd prime power p^a makes 1 + p^a even, so 2^(number of odd primes) divides ∏ (1 + p^a) = 2n (lemmas of reduction Erdos1052.erdos_1052.R2).
open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H1_R1.H2 := fun n h => by
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← (sum_udiv_of_isUnitaryPerfect h).2, sum_udiv_eq_prod h.2.ne', ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [h.2.ne'])).1 this
  simp [Nat.factorization_mul, h.2.ne', Nat.prime_two.factorization_self] at this
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega
