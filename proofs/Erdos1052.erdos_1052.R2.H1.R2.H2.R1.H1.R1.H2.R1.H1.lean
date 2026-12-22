import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R1

-- Credit: @lennyRug
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
-- Each odd prime power p^a makes 1 + p^a even, so 2^(number of odd primes) divides ∏ (1 + p^a) = 2n (lemmas of reduction Erdos1052.erdos_1052.R2).
open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R1.H1 := fun n h => by
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← (sum_udiv_of_isUnitaryPerfect h).2, sum_udiv_eq_prod h.2.ne', ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [h.2.ne'])).1 this
  simp [Nat.factorization_mul, h.2.ne', Nat.prime_two.factorization_self] at this
  omega
