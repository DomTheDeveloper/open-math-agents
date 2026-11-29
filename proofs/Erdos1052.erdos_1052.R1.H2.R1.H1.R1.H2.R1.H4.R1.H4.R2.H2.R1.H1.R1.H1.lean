import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

/-!
# The exponent-64 case of Erdős 1052

The prime 316955440822738177 forces 251. Both 251 and 5 would supply 3.

Credit: @DomTheDeveloper. The Lucas certificate lemma follows upstream PR 57031.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)
set_option maxRecDepth 12000 in
private theorem certified251 : Nat.Prime 251 := by
  apply prime_of_cert 251 6 [2, 5, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified523 : Nat.Prime 523 := by
  apply prime_of_cert 523 2 [2, 3, 3, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified156901 : Nat.Prime 156901 := by
  apply prime_of_cert 156901 6 [2, 2, 3, 5, 5, 523] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified523

set_option maxRecDepth 12000 in
private theorem certified46146251 : Nat.Prime 46146251 := by
  apply prime_of_cert 46146251 6 [2, 5, 5, 5, 5, 19, 29, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified316955440822738177 : Nat.Prime 316955440822738177 := by
  apply prime_of_cert 316955440822738177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 156901, 46146251] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified156901
  · exact certified46146251

set_option maxRecDepth 12000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ _ _ h5 _ _ _
  exfalso
  have hz : Nat.Prime 11 := by decide
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({11} : Finset ℕ))
  obtain ⟨child, _, unique, _, _, _, root, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide, by decide, h5, hn.2.ne'⟩, by decide⟩
  have lift : 1 + 11 ^ 64 ∣ 1 + 11 ^ n.factorization 11 :=
    one_add_pow_dvd_of_odd_mul (by omega)
  have qroot : 316955440822738177 ∣ (1 : ℕ) + 11 ^ 64 := by decide +kernel
  have hq : 316955440822738177 ∈ P :=
    root _ certified316955440822738177 (by decide) (by simp) (qroot.trans lift)
  have h251 : 251 ∈ P := child 251 certified251 (by decide) (by simp) _ hq (by decide)
  have same : (251 : ℕ) = 5 :=
    unique 3 (by decide) (by decide) (by simp) 251 h251 5 h5P (by decide) (by decide)
  exact (by decide : (251 : ℕ) ≠ 5) same
