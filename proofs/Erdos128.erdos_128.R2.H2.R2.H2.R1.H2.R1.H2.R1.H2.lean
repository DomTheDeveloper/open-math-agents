import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-! Disproof of hypothesis H2 of reduction Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2.R1. -/

-- Step Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @DomTheDeveloper
-- Disproof. Counterexample: w = (348, 325, 324, 214, 201, 216, 0, 76, 45, 27, 224) / 2000 and
-- (d01, d12, d20) = (29/50, 17/25, 61/100) satisfy every hypothesis, yet every admissible s has
-- 50 * Q(s) > 1 (the true minimum is about 1.0249). The lower bound is proved on 14 boxes
-- (splitting s0, s1, s2, s10 at the midpoints) by degree-two products of the box constraints.

namespace OMA.P_Erdos128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2

set_option maxHeartbeats 800000 in
lemma leaf0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (_a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (_a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 _a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b9) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (_a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (_a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10)]

set_option maxHeartbeats 800000 in
lemma leaf2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (_a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b0),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10)]

set_option maxHeartbeats 800000 in
lemma leaf6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (0 : ℝ) ≤ s0) (b0 : s0 ≤ (87/1000 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (_b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (_b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b0),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 _b5),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 _b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 _b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 _b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 _b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 _b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10)]

set_option maxHeartbeats 800000 in
lemma leaf7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b0),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf8 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10)]

set_option maxHeartbeats 800000 in
lemma leaf10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (0 : ℝ) ≤ s1) (b1 : s1 ≤ (13/160 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b7) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b8) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10)]

set_option maxHeartbeats 800000 in
lemma leaf11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (7/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf12 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (0 : ℝ) ≤ s2) (b2 : s2 ≤ (81/1000 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (7/125 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 b0) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b4),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b7),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b3) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b9),
    mul_nonneg (sub_nonneg.2 b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10)]

set_option maxHeartbeats 800000 in
lemma leaf13 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (a0 : (87/1000 : ℝ) ≤ s0) (_b0 : s0 ≤ (87/500 : ℝ))
    (a1 : (13/160 : ℝ) ≤ s1) (_b1 : s1 ≤ (13/80 : ℝ))
    (a2 : (81/1000 : ℝ) ≤ s2) (_b2 : s2 ≤ (81/500 : ℝ))
    (a3 : (0 : ℝ) ≤ s3) (_b3 : s3 ≤ (107/1000 : ℝ))
    (a4 : (0 : ℝ) ≤ s4) (_b4 : s4 ≤ (201/2000 : ℝ))
    (a5 : (0 : ℝ) ≤ s5) (_b5 : s5 ≤ (27/250 : ℝ))
    (a6 : (0 : ℝ) ≤ s6) (b6 : s6 ≤ (0 : ℝ))
    (a7 : (0 : ℝ) ≤ s7) (_b7 : s7 ≤ (19/500 : ℝ))
    (a8 : (0 : ℝ) ≤ s8) (_b8 : s8 ≤ (9/400 : ℝ))
    (a9 : (0 : ℝ) ≤ s9) (_b9 : s9 ≤ (27/2000 : ℝ))
    (a10 : (0 : ℝ) ≤ s10) (b10 : s10 ≤ (14/125 : ℝ))
    (_e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2))
    (_e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2))
    (_e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2))
    (_e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2))
    (_e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2))
    (_e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2))
    (_e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2))
    (_e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2))
    (_e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2))
    (_e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2))
    (_e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  linarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 _b0),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a3),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b6),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 _b8),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 _b9),
    mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 _b0) (sub_nonneg.2 _b1),
    mul_nonneg (sub_nonneg.2 _b0) (sub_nonneg.2 _b2),
    mul_nonneg (sub_nonneg.2 _b0) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 _b0) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 _b0) (sub_nonneg.2 _b7),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a4),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 _b1) (sub_nonneg.2 _b8),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a5),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 _b2) (sub_nonneg.2 _b9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 _b4) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 _b5) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a7),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a8),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a9),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 a10),
    mul_nonneg (sub_nonneg.2 a7) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a8) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a9) (sub_nonneg.2 b10),
    mul_nonneg (sub_nonneg.2 a10) (sub_nonneg.2 b10)]

lemma key (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ)
    (l0 : (0 : ℝ) ≤ s0) (u0 : s0 ≤ (87/500 : ℝ))
    (l1 : (0 : ℝ) ≤ s1) (u1 : s1 ≤ (13/80 : ℝ))
    (l2 : (0 : ℝ) ≤ s2) (u2 : s2 ≤ (81/500 : ℝ))
    (l3 : (0 : ℝ) ≤ s3) (u3 : s3 ≤ (107/1000 : ℝ))
    (l4 : (0 : ℝ) ≤ s4) (u4 : s4 ≤ (201/2000 : ℝ))
    (l5 : (0 : ℝ) ≤ s5) (u5 : s5 ≤ (27/250 : ℝ))
    (l6 : (0 : ℝ) ≤ s6) (u6 : s6 ≤ (0 : ℝ))
    (l7 : (0 : ℝ) ≤ s7) (u7 : s7 ≤ (19/500 : ℝ))
    (l8 : (0 : ℝ) ≤ s8) (u8 : s8 ≤ (9/400 : ℝ))
    (l9 : (0 : ℝ) ≤ s9) (u9 : s9 ≤ (27/2000 : ℝ))
    (l10 : (0 : ℝ) ≤ s10) (u10 : s10 ≤ (14/125 : ℝ))
    (hsum : s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 = 1/2)
    (hQ : 50 * ((29/50 : ℝ) * s0 * s1 + (17/25 : ℝ) * s1 * s2 + (61/100 : ℝ) * s2 * s0 +
        s0 * (s3 + s7) + s1 * (s4 + s8) + s2 * (s5 + s9) +
        (s3 + s4 + s5 + s6) * (s7 + s8 + s9 + s10) -
        (s3 * s7 + s4 * s8 + s5 * s9)) ≤ 1) : False := by
  have _e0 : s0 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s0 * (1/2) := by rw [hsum]
  have _e1 : s1 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s1 * (1/2) := by rw [hsum]
  have _e2 : s2 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s2 * (1/2) := by rw [hsum]
  have _e3 : s3 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s3 * (1/2) := by rw [hsum]
  have _e4 : s4 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s4 * (1/2) := by rw [hsum]
  have _e5 : s5 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s5 * (1/2) := by rw [hsum]
  have _e6 : s6 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s6 * (1/2) := by rw [hsum]
  have _e7 : s7 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s7 * (1/2) := by rw [hsum]
  have _e8 : s8 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s8 * (1/2) := by rw [hsum]
  have _e9 : s9 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s9 * (1/2) := by rw [hsum]
  have _e10 : s10 * (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) = s10 * (1/2) := by rw [hsum]
  rcases le_total s0 (87/1000 : ℝ) with h0 | h0
  ·
    rcases le_total s1 (13/160 : ℝ) with h2 | h2
    ·
      rcases le_total s2 (81/1000 : ℝ) with h4 | h4
      · exact leaf0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 l1 h2 l2 h4 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
      ·
        rcases le_total s10 (7/125 : ℝ) with h7 | h7
        · exact leaf1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 l1 h2 h4 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h7 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 l1 h2 h4 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h7 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
    ·
      rcases le_total s2 (81/1000 : ℝ) with h11 | h11
      ·
        rcases le_total s10 (7/125 : ℝ) with h13 | h13
        · exact leaf3 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 h2 u1 l2 h11 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h13 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf4 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 h2 u1 l2 h11 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h13 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
      ·
        rcases le_total s10 (7/125 : ℝ) with h17 | h17
        · exact leaf5 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 h2 u1 h11 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h17 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 l0 h0 h2 u1 h11 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h17 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
  ·
    rcases le_total s1 (13/160 : ℝ) with h21 | h21
    ·
      rcases le_total s2 (81/1000 : ℝ) with h23 | h23
      ·
        rcases le_total s10 (7/125 : ℝ) with h25 | h25
        · exact leaf7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 l1 h21 l2 h23 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h25 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf8 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 l1 h21 l2 h23 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h25 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
      ·
        rcases le_total s10 (7/125 : ℝ) with h29 | h29
        · exact leaf9 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 l1 h21 h23 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h29 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 l1 h21 h23 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h29 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
    ·
      rcases le_total s2 (81/1000 : ℝ) with h33 | h33
      ·
        rcases le_total s10 (7/125 : ℝ) with h35 | h35
        · exact leaf11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 h21 u1 l2 h33 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 h35 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
        · exact leaf12 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 h21 u1 l2 h33 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 h35 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ
      · exact leaf13 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 h0 u0 h21 u1 h33 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 l9 u9 l10 u10 _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 _e10 hsum hQ

end OMA.P_Erdos128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2

open OMA.P_Erdos128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2 in
theorem OMA.disproof : ¬ (OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2) := by
  intro h
  obtain ⟨s, hs, hsum, hQ⟩ := h ![348/2000, 325/2000, 324/2000, 214/2000, 201/2000, 216/2000, 0, 76/2000, 45/2000, 27/2000, 224/2000] (29/50) (17/25) (61/100)
    (by intro u; fin_cases u <;> norm_num) (by simp [Fin.sum_univ_succ]; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact key (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
    (hs 0).1 (by have := (hs 0).2; simp at this; linarith) (hs 1).1 (by have := (hs 1).2; simp at this; linarith) (hs 2).1 (by have := (hs 2).2; simp at this; linarith) (hs 3).1 (by have := (hs 3).2; simp at this; linarith) (hs 4).1 (by have := (hs 4).2; simp at this; linarith) (hs 5).1 (by have := (hs 5).2; simp at this; linarith) (hs 6).1 (by have := (hs 6).2; simp at this; linarith) (hs 7).1 (by have := (hs 7).2; simp at this; linarith) (hs 8).1 (by have := (hs 8).2; simp at this; linarith) (hs 9).1 (by have := (hs 9).2; simp at this; linarith) (hs 10).1 (by have := (hs 10).2; simp at this; linarith)
    (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum; simp at hsum; linarith) hQ
