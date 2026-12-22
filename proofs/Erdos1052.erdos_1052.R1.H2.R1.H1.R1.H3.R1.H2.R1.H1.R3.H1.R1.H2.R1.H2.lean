import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1

-- Credit: @lennyRug
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
-- ∏ (1 + p^a) = 2n: one prime factor is impossible, and for odd n each factor is even, so 2^ω(n) ∣ 2n forces ω(n) ≤ 1 (lemmas of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1).
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H2 := fun n h => by
  have hP := prod_eq_two_mul h
  have c2 : 2 ≤ n.primeFactors.card := by
    by_contra c
    obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : n.primeFactors.card ≤ 1)
    have hn := Nat.prod_factorization_pow_eq_self h.2.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hn
    rcases Finset.subset_singleton_iff.1 hp with e | e <;> rw [e] at hP hn <;> simp at hP hn
    · omega
    · obtain rfl : n = 1 := by omega
      simp at e
  have hc : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hP, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (Finset.ne_of_mem_erase hp)).pow).two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  refine ⟨by_contra fun o => ?_, by_contra fun q => ?_⟩
  · rw [Finset.erase_eq_of_notMem fun m => o (Nat.dvd_of_mem_primeFactors m)] at hc
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [h.2.ne'])).1 hc
    simp [Nat.factorization_mul, h.2.ne', Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd o] at this
    omega
  · simp only [not_exists, not_and, not_not] at q
    have := Finset.card_le_one.2 fun a ha b hb => (q a ha).trans (q b hb).symm
    omega
