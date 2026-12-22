import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2

-- Legendre (sub_one_mul_padicValNat_factorial) with p = 2: v_2(m!) = m - (digit sum), and binary digits sum to the count of ones.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H2 := fun m => by
  have := Fact.mk Nat.prime_two
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have e : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.sum = l.count 1 := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => intro hl; have := hl x List.mem_cons_self; interval_cases x <;> simp_all <;> omega
  rw [e _ fun x hx => Nat.digits_lt_base (by norm_num) hx] at h
  rw [Nat.factorization_def _ Nat.prime_two]
  have := Nat.digit_sum_le 2 m
  rw [e _ fun x hx => Nat.digits_lt_base (by norm_num) hx] at this
  omega
