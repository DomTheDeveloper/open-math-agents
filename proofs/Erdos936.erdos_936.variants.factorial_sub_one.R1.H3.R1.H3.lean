import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1

-- Every prime factor of n! is at most n, so it is a factor of primorial n.
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1.H3 := fun n =>
  Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => by
    have := Nat.prime_of_mem_primeFactors hp
    simp [← this.dvd_factorial, this, Nat.dvd_of_mem_primeFactors hp])
    fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
