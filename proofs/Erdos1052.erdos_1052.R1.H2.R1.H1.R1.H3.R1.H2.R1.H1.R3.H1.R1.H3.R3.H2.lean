import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R3

-- With at most one prime factor, ∏ (1 + p^a) = 2n forces n = 1 (lemmas of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1).
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R3.H2 := fun n h => by
  have : 2 ≤ n.primeFactors.card := by
    by_contra c
    obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : n.primeFactors.card ≤ 1)
    have hP := prod_eq_two_mul h
    have hn := Nat.prod_factorization_pow_eq_self h.2.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hn
    rcases Finset.subset_singleton_iff.1 hp with e | e <;> rw [e] at hP hn <;> simp at hP hn
    · omega
    · obtain rfl : n = 1 := by omega
      simp at e
  exact ⟨this, fun hp => by simp [hp.primeFactors] at this⟩
