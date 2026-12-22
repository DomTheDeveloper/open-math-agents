import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1

-- Each odd prime power p^a makes 1 + p^a even, so 2^(number of odd primes) divides ∏ (1 + p^a) = 2n (lemmas of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1).
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H3 := fun n h => by
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← prod_eq_two_mul h, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [h.2.ne'])).1 this
  simp [Nat.factorization_mul, h.2.ne', Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at this
  omega
