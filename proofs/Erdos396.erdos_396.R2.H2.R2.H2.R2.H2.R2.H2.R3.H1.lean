import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Credit: @futurum-dev
-- p divides some factor n - i (i ≤ k) of the descending factorial, so n ≡ i (mod p) and n mod p = i ≤ k.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := fun n p k hp hk _ h => by
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, d⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  rw [Finset.mem_range] at hi
  have := (Nat.modEq_iff_dvd' (by omega)).2 d
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < p)] at this
  omega
