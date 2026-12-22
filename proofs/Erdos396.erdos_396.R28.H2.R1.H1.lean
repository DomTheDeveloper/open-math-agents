import OMAReductions.R_Erdos396_erdos_396_R28_H2_R1

-- descFactorial n m = ∏ (n - i); p^m ∣ (n - i) + (i + 1) with i + 1 < p^m gives v_p(n - i) ≤ v_p(i + 1), and these sum to v_p(m!) ≤ m.
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R28_H2_R1.H1 := fun m n p hm _ hp _ h => by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := Fact.mk hp
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod fun i hi => by simp at hi; omega, Finsupp.finsetSum_apply]
  refine (sum_le_sum fun i hi => ?_).trans ((?_ : ∑ i ∈ range (k + 1), padicValNat p (i + 1) = _).trans_le (padicValNat_factorial_le p (k + 1)))
  · rw [mem_range] at hi
    rw [Nat.factorization_def _ hp]
    have d := pow_padicValNat_dvd (p := p) (n := n - i)
    rw [show n + 1 = n - i + (i + 1) by omega] at h
    have : padicValNat p (n - i) ≤ k := by
      by_contra c
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right ((pow_dvd_pow p (by omega)).trans d)).1 h)
      have := Nat.lt_pow_self hp.one_lt (n := k + 1)
      omega
    exact (padicValNat_dvd_iff_le (by omega)).1 ((Nat.dvd_add_right d).1 ((pow_dvd_pow p (by omega)).trans h))
  · simp only [← Nat.factorization_def _ hp, ← prod_range_add_one_eq_factorial,
      Nat.factorization_prod fun _ _ => Nat.succ_ne_zero _, Finsupp.finsetSum_apply]
