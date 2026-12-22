import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3

-- Credit (first proof): @IgorReszczynski
-- p^(k+1) ∣ (n - i) + (i + 1) with i + 1 < p^(k+1) gives v_p(n - i) ≤ v_p(i + 1); the sum of these is v_p((k+1)!) ≤ k + 1.
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H1 := fun p k n hp hk h => by
  have := Fact.mk hp
  refine (sum_le_sum fun i hi => ?_).trans ((?_ : ∑ i ∈ range (k + 1), padicValNat p (i + 1) = _).trans_le (padicValNat_factorial_le p (k + 1)))
  · rw [mem_range] at hi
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
