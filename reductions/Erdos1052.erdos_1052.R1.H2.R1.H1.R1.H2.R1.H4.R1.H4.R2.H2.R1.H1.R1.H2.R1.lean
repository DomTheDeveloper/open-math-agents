import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

/-!
# The remaining exponents of 11 in Erdős 1052

The successor chains rule out seven more valuations and leave exactly two exponent ranges.

Credit: @DomTheDeveloper. The Lucas certificate lemma follows upstream PR 57031.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1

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
private theorem certified103 : Nat.Prime 103 := by
  apply prime_of_cert 103 5 [2, 3, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified109 : Nat.Prime 109 := by
  apply prime_of_cert 109 6 [2, 2, 3, 3, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified167 : Nat.Prime 167 := by
  apply prime_of_cert 167 5 [2, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified173 : Nat.Prime 173 := by
  apply prime_of_cert 173 2 [2, 2, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified199 : Nat.Prime 199 := by
  apply prime_of_cert 199 3 [2, 3, 3, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified269 : Nat.Prime 269 := by
  apply prime_of_cert 269 2 [2, 2, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified311 : Nat.Prime 311 := by
  apply prime_of_cert 311 17 [2, 5, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified397 : Nat.Prime 397 := by
  apply prime_of_cert 397 5 [2, 2, 3, 3, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified743 : Nat.Prime 743 := by
  apply prime_of_cert 743 5 [2, 7, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified883 : Nat.Prime 883 := by
  apply prime_of_cert 883 2 [2, 3, 3, 7, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified1171 : Nat.Prime 1171 := by
  apply prime_of_cert 1171 2 [2, 3, 3, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified2971 : Nat.Prime 2971 := by
  apply prime_of_cert 2971 10 [2, 3, 3, 3, 5, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified4889 : Nat.Prime 4889 := by
  apply prime_of_cert 4889 3 [2, 2, 2, 13, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified6229 : Nat.Prime 6229 := by
  apply prime_of_cert 6229 2 [2, 2, 3, 3, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified173

set_option maxRecDepth 12000 in
private theorem certified7417 : Nat.Prime 7417 := by
  apply prime_of_cert 7417 5 [2, 2, 2, 3, 3, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified103

set_option maxRecDepth 12000 in
private theorem certified7681 : Nat.Prime 7681 := by
  apply prime_of_cert 7681 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

set_option maxRecDepth 12000 in
private theorem certified15361 : Nat.Prime 15361 := by
  apply prime_of_cert 15361 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified17203 : Nat.Prime 17203 := by
  apply prime_of_cert 17203 2 [2, 3, 47, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified19319 : Nat.Prime 19319 := by
  apply prime_of_cert 19319 11 [2, 13, 743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified743

set_option maxRecDepth 12000 in
private theorem certified25409 : Nat.Prime 25409 := by
  apply prime_of_cert 25409 3 [2, 2, 2, 2, 2, 2, 397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified397

set_option maxRecDepth 12000 in
private theorem certified29669 : Nat.Prime 29669 := by
  apply prime_of_cert 29669 2 [2, 2, 7417] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified7417

set_option maxRecDepth 12000 in
private theorem certified30187 : Nat.Prime 30187 := by
  apply prime_of_cert 30187 5 [2, 3, 3, 3, 13, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified38639 : Nat.Prime 38639 := by
  apply prime_of_cert 38639 29 [2, 19319] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact certified19319

set_option maxRecDepth 12000 in
private theorem certified39113 : Nat.Prime 39113 := by
  apply prime_of_cert 39113 3 [2, 2, 2, 4889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified4889

set_option maxRecDepth 12000 in
private theorem certified51283 : Nat.Prime 51283 := by
  apply prime_of_cert 51283 2 [2, 3, 3, 7, 11, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem certified59951 : Nat.Prime 59951 := by
  apply prime_of_cert 59951 11 [2, 5, 5, 11, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified109

set_option maxRecDepth 12000 in
private theorem certified158003 : Nat.Prime 158003 := by
  apply prime_of_cert 158003 2 [2, 13, 59, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified103

set_option maxRecDepth 12000 in
private theorem certified205133 : Nat.Prime 205133 := by
  apply prime_of_cert 205133 2 [2, 2, 51283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified51283

set_option maxRecDepth 12000 in
private theorem certified2190329 : Nat.Prime 2190329 := by
  apply prime_of_cert 2190329 6 [2, 2, 2, 7, 39113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified39113

set_option maxRecDepth 12000 in
private theorem certified15190529 : Nat.Prime 15190529 := by
  apply prime_of_cert 15190529 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 29669] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified29669

set_option maxRecDepth 12000 in
private theorem certified592476821 : Nat.Prime 592476821 := by
  apply prime_of_cert 592476821 7 [2, 2, 5, 13, 13, 59, 2971] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified2971

set_option maxRecDepth 12000 in
private theorem certified880232449 : Nat.Prime 880232449 := by
  apply prime_of_cert 880232449 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 6229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified6229

set_option maxRecDepth 12000 in
private theorem certified1184953643 : Nat.Prime 1184953643 := by
  apply prime_of_cert 1184953643 2 [2, 592476821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact certified592476821

set_option maxRecDepth 12000 in
private theorem certified1691123713 : Nat.Prime 1691123713 := by
  apply prime_of_cert 1691123713 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified17203

set_option maxRecDepth 12000 in
private theorem certified1760464897 : Nat.Prime 1760464897 := by
  apply prime_of_cert 1760464897 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 6229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified6229

set_option maxRecDepth 12000 in
private theorem certified7686743777 : Nat.Prime 7686743777 := by
  apply prime_of_cert 7686743777 3 [2, 2, 2, 2, 2, 1171, 205133] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified1171
  · exact certified205133

set_option maxRecDepth 12000 in
private theorem certified149300051969 : Nat.Prime 149300051969 := by
  apply prime_of_cert 149300051969 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 59951] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified59951

set_option maxRecDepth 12000 in
private theorem certified181688942081191 : Nat.Prime 181688942081191 := by
  apply prime_of_cert 181688942081191 3 [2, 3, 5, 19, 269, 1184953643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified269
  · exact certified1184953643

set_option maxRecDepth 12000 in
private theorem certified459565845280093 : Nat.Prime 459565845280093 := by
  apply prime_of_cert 459565845280093 2 [2, 2, 3, 3, 3, 17, 41, 38639, 158003] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified38639
  · exact certified158003

set_option maxRecDepth 12000 in
private theorem certified24218746606094333 : Nat.Prime 24218746606094333 := by
  apply prime_of_cert 24218746606094333 2 [2, 2, 31, 25409, 7686743777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified25409
  · exact certified7686743777

set_option maxRecDepth 12000 in
private theorem certified432205133115497383153 : Nat.Prime 432205133115497383153 := by
  apply prime_of_cert 432205133115497383153 5 [2, 2, 2, 2, 3, 3, 3, 7, 311, 459565845280093] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified311
  · exact certified459565845280093

set_option maxRecDepth 12000 in
private theorem certified668960152470852980519 : Nat.Prime 668960152470852980519 := by
  apply prime_of_cert 668960152470852980519 11 [2, 11, 29, 29, 199, 181688942081191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified199
  · exact certified181688942081191

set_option maxRecDepth 12000 in
private theorem certified72019615177179018262963851313153 : Nat.Prime 72019615177179018262963851313153 := by
  apply prime_of_cert 72019615177179018262963851313153 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2190329, 668960152470852980519] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified2190329
  · exact certified668960152470852980519

set_option maxRecDepth 12000 in
private theorem certified1578535964835518545627495431146947018052208210150401 : Nat.Prime 1578535964835518545627495431146947018052208210150401 := by
  apply prime_of_cert 1578535964835518545627495431146947018052208210150401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 13, 17, 883, 30187, 24218746606094333, 432205133115497383153] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact certified883
  · exact certified30187
  · exact certified24218746606094333
  · exact certified432205133115497383153

private def squareMod (p : Nat) : Nat → Nat
  | 0 => 11 % p
  | s + 1 => let x := squareMod p s; x * x % p

private theorem squareMod_spec (p s : Nat) : squareMod p s = 11^(2^s) % p := by
  induction s with
  | zero => simp [squareMod]
  | succ s ih =>
    rw [squareMod, ih, ← Nat.mul_mod, Nat.pow_succ 2 s, Nat.mul_two, Nat.pow_add]

private theorem checkedRoot (p k d : Nat) (hd : d = 2 ^ k)
    (run : (1 % p + squareMod p k) % p = 0) : p ∣ 1 + 11 ^ d := by
  apply Nat.dvd_of_mod_eq_zero
  calc
    (1 + 11 ^ d) % p = (1 % p + 11 ^ d % p) % p := Nat.add_mod _ _ _
    _ = (1 % p + squareMod p k) % p := by rw [hd, squareMod_spec]
    _ = 0 := run

private theorem liftDiv {e s : Nat} (h : s ∣ e) (ex : e%(2*s) ≠ s) : 2*s ∣ e := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.mod_two_eq_zero_or_one k with even | odd
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero even
    exact ⟨t, by rw [ht, Nat.mul_comm 2 s, Nat.mul_assoc]⟩
  · exact False.elim (ex (by rw [Nat.mul_comm 2 s, Nat.mul_mod_mul_left, odd, Nat.mul_one]))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem strongerExponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5 : 5 ∣ n) (h128 : 128 ∣ n.factorization 11) :
    8192 ∣ n.factorization 11 ∧ n.factorization 11 % 131072 ≠ 65536 := by
  have hz : Nat.Prime 11 := by decide
  obtain ⟨hzn, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({11} : Finset ℕ))
  obtain ⟨step, _, unique, _, _, _, kroot, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide, by decide, h5, hn.2.ne'⟩, by decide⟩
  have seed (d p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11)
      (divides : p ∣ 1 + 11 ^ d) (hl : n.factorization 11 % (2*d) = d) : p ∈ P :=
    kroot p hp h2 (by simpa using h11) (divides.trans (one_add_pow_dvd_of_odd_mul hl))
  have child (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h11 : q ≠ 11)
      (p : ℕ) (hp : p ∈ P) (hd : q ∣ p+1) : q ∈ P :=
    step q hq h2 (by simpa using h11) p hp hd
  have forbidden (p : ℕ) (hp : p ∈ P) (h3 : 3 ∣ p+1) (hne : p ≠ 5) : False :=
    hne (unique 3 (by decide) (by decide) (by simp) p hp 5 h5P h3 (by decide))
  have exclude128 : n.factorization 11 % 256 ≠ 128 := by
    intro hl
    have x0 := seed 128 15361 certified15361 (by decide) (by decide) (checkedRoot 15361 7 128 (by decide) (by decide +kernel)) hl
    have x1 := child 7681 certified7681 (by decide) (by decide) 15361 x0 (by decide +kernel)
    have x2 := child 23 (by decide +kernel) (by decide) (by decide) 7681 x1 (by decide +kernel)
    exact forbidden 23 x2 (by decide +kernel) (by decide)
  have exclude256 : n.factorization 11 % 512 ≠ 256 := by
    intro hl
    have x0 := seed 256 15190529 certified15190529 (by decide) (by decide) (checkedRoot 15190529 8 256 (by decide) (by decide +kernel)) hl
    exact forbidden 15190529 x0 (by decide +kernel) (by decide)
  have exclude512 : n.factorization 11 % 1024 ≠ 512 := by
    intro hl
    have x0 := seed 512 1578535964835518545627495431146947018052208210150401 certified1578535964835518545627495431146947018052208210150401 (by decide) (by decide) (checkedRoot 1578535964835518545627495431146947018052208210150401 9 512 (by decide) (by decide +kernel)) hl
    exact forbidden 1578535964835518545627495431146947018052208210150401 x0 (by decide +kernel) (by decide)
  have exclude1024 : n.factorization 11 % 2048 ≠ 1024 := by
    intro hl
    have x0 := seed 1024 1760464897 certified1760464897 (by decide) (by decide) (checkedRoot 1760464897 10 1024 (by decide) (by decide +kernel)) hl
    have x1 := child 880232449 certified880232449 (by decide) (by decide) 1760464897 x0 (by decide +kernel)
    have x2 := child 47 (by decide +kernel) (by decide) (by decide) 880232449 x1 (by decide +kernel)
    exact forbidden 47 x2 (by decide +kernel) (by decide)
  have exclude2048 : n.factorization 11 % 4096 ≠ 2048 := by
    intro hl
    have x0 := seed 2048 1691123713 certified1691123713 (by decide) (by decide) (checkedRoot 1691123713 11 2048 (by decide) (by decide +kernel)) hl
    have x1 := child 23 (by decide +kernel) (by decide) (by decide) 1691123713 x0 (by decide +kernel)
    exact forbidden 23 x1 (by decide +kernel) (by decide)
  have exclude4096 : n.factorization 11 % 8192 ≠ 4096 := by
    intro hl
    have x0 := seed 4096 72019615177179018262963851313153 certified72019615177179018262963851313153 (by decide) (by decide) (checkedRoot 72019615177179018262963851313153 12 4096 (by decide) (by decide +kernel)) hl
    have x1 := child 167 certified167 (by decide) (by decide) 72019615177179018262963851313153 x0 (by decide +kernel)
    exact forbidden 167 x1 (by decide +kernel) (by decide)
  have exclude65536 : n.factorization 11 % 131072 ≠ 65536 := by
    intro hl
    have x0 := seed 65536 149300051969 certified149300051969 (by decide) (by decide) (checkedRoot 149300051969 16 65536 (by decide) (by decide +kernel)) hl
    exact forbidden 149300051969 x0 (by decide +kernel) (by decide)
  have h256 : 256 ∣ n.factorization 11 := liftDiv h128 exclude128
  have h512 : 512 ∣ n.factorization 11 := liftDiv h256 exclude256
  have h1024 : 1024 ∣ n.factorization 11 := liftDiv h512 exclude512
  have h2048 : 2048 ∣ n.factorization 11 := liftDiv h1024 exclude1024
  have h4096 : 4096 ∣ n.factorization 11 := liftDiv h2048 exclude2048
  have h8192 : 8192 ∣ n.factorization 11 := liftDiv h4096 exclude4096
  exact ⟨h8192, exclude65536⟩

/-- The exponent of 11 has 2-adic valuation exactly 13. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 16384 = 8192 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

/-- The exponent of 11 is a multiple of 131072. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    131072 ∣ n.factorization 11 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A, first⟩ ⟨B, second⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs h128 h14 h15 ha h20 h28 h3 h5 h7 h13 hr
  obtain ⟨h8192, h16⟩ := strongerExponent hn hs h5 h128
  by_cases h13exp : n.factorization 11 % 16384 = 8192
  · exact le_trans (first n hn hs h13exp ha h20 h28 h3 h5 h7 h13 hr) (le_max_left _ _)
  · have h16384 : 16384 ∣ n.factorization 11 := liftDiv h8192 h13exp
    have h32768 : 32768 ∣ n.factorization 11 := liftDiv h16384 h14
    have h65536 : 65536 ∣ n.factorization 11 := liftDiv h32768 h15
    have h131072 : 131072 ∣ n.factorization 11 := liftDiv h65536 h16
    exact le_trans (second n hn hs h131072 ha h20 h28 h3 h5 h7 h13 hr) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1
