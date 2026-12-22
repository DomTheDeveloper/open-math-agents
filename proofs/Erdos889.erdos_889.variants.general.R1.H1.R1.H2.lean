import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

-- Credit: @lennyRug
-- K! · C(n+K, K) = (n+K).descFactorial K = ∏_{i<K} (n+1+i), so p divides one factor (Prime.dvd_finsetProd_iff).
theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := fun n K p h => by
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 h
  have := hd.trans (Dvd.intro_left _ (Nat.descFactorial_eq_factorial_mul_choose _ _).symm)
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range] at this
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
  exact ⟨i + 1, by simp at hi ⊢; omega, Nat.mem_primeFactors.2 ⟨hp, by rwa [← add_assoc, add_right_comm], by omega⟩⟩
