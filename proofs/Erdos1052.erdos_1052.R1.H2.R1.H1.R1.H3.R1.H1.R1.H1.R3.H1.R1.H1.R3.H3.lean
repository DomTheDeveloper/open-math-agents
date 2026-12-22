import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3

-- Credit: @lennyRug
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
-- ∏ (1 + p^a) = 2n rules out a single prime factor, so some odd prime divides the odd part n / 2^v (lemmas of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1).
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3.H3 := fun n h => by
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
  obtain ⟨p, hp, h2⟩ : ∃ p ∈ n.primeFactors, p ≠ 2 := by
    by_contra q
    simp only [not_exists, not_and, not_not] at q
    have := Finset.card_le_one.2 fun a ha b hb => (q a ha).trans (q b hb).symm
    omega
  have d := pow_padicValNat_dvd (p := 2) (n := n)
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd h.2 d) (by positivity))
    ((Nat.Coprime.pow_right _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).2 h2)).dvd_of_dvd_mul_left
      ((Nat.mul_div_cancel' d).symm ▸ Nat.dvd_of_mem_primeFactors hp))
  exact ⟨_, Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 fun e => pow_succ_padicValNat_not_dvd h.2.ne'
    (pow_succ 2 _ ▸ Nat.mul_dvd_of_dvd_div d e)), by omega, (Nat.mul_div_cancel' d).symm⟩
