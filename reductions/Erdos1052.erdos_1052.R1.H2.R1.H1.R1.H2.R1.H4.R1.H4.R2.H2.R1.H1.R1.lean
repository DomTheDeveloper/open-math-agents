import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1
-- Credit: @DomTheDeveloper
-- The finite-window soundness lemmas follow @radmickey’s repeated-11 reduction
-- (upstream PR 57031) and its previously merged finite-window predecessors.
-- Here the cut states and the four surviving no-13 cases are different.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq one_add_pow_dvd_of_odd_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
-- Section 1. The checks, as computable functions on lists of numbers. The repeated prime `z` is a parameter.

/-- The products of the sublists of a list that are at most `N`. -/
private def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- A trial factor, chosen from the composite window candidates. Each use checks the divisor. -/
private def trialFactor (v : ℕ) : ℕ :=
  (if Nat.ble v 42927 then (if Nat.ble v 7807 then (if Nat.ble v 2403 then (if Nat.ble v 865 then (if Nat.ble v 247 then (if Nat.ble v 87 then (if Nat.ble v 27 then (if Nat.ble v 15 then 3 else (if Nat.ble v 21 then 3 else 3)) else (if Nat.ble v 63 then (if Nat.ble v 55 then 5 else 3) else (if Nat.ble v 85 then 5 else 3))) else (if Nat.ble v 153 then (if Nat.ble v 121 then (if Nat.ble v 111 then 3 else 11) else (if Nat.ble v 123 then 3 else 3)) else (if Nat.ble v 175 then (if Nat.ble v 171 then 3 else 5) else (if Nat.ble v 243 then 3 else 13)))) else (if Nat.ble v 483 then (if Nat.ble v 351 then (if Nat.ble v 255 then (if Nat.ble v 253 then 11 else 3) else (if Nat.ble v 343 then 7 else 3)) else (if Nat.ble v 447 then (if Nat.ble v 445 then 5 else 3) else (if Nat.ble v 481 then 13 else 3))) else (if Nat.ble v 615 then (if Nat.ble v 507 then (if Nat.ble v 495 then 3 else 3) else (if Nat.ble v 511 then 7 else 3)) else (if Nat.ble v 687 then (if Nat.ble v 681 then 3 else 3) else (if Nat.ble v 703 then 19 else 5))))) else (if Nat.ble v 1375 then (if Nat.ble v 975 then (if Nat.ble v 895 then (if Nat.ble v 867 then 3 else (if Nat.ble v 891 then 3 else 5)) else (if Nat.ble v 963 then (if Nat.ble v 945 then 3 else 3) else (if Nat.ble v 973 then 7 else 3))) else (if Nat.ble v 1225 then (if Nat.ble v 1023 then (if Nat.ble v 1015 then 5 else 3) else (if Nat.ble v 1203 then 3 else 5)) else (if Nat.ble v 1341 then (if Nat.ble v 1227 then 3 else 3) else (if Nat.ble v 1363 then 29 else 5)))) else (if Nat.ble v 1927 then (if Nat.ble v 1731 then (if Nat.ble v 1705 then (if Nat.ble v 1407 then 3 else 5) else (if Nat.ble v 1707 then 3 else 3)) else (if Nat.ble v 1791 then (if Nat.ble v 1735 then 5 else 3) else (if Nat.ble v 1891 then 31 else 41))) else (if Nat.ble v 1983 then (if Nat.ble v 1947 then (if Nat.ble v 1935 then 3 else 3) else (if Nat.ble v 1981 then 7 else 3)) else (if Nat.ble v 2047 then (if Nat.ble v 2031 then 3 else 23) else (if Nat.ble v 2401 then 7 else 3)))))) else (if Nat.ble v 4905 then (if Nat.ble v 3555 then (if Nat.ble v 2751 then (if Nat.ble v 2455 then (if Nat.ble v 2407 then 29 else (if Nat.ble v 2451 then 3 else 5)) else (if Nat.ble v 2463 then (if Nat.ble v 2461 then 23 else 3) else (if Nat.ble v 2661 then 3 else 3))) else (if Nat.ble v 3387 then (if Nat.ble v 2815 then (if Nat.ble v 2793 then 3 else 5) else (if Nat.ble v 3385 then 5 else 3)) else (if Nat.ble v 3415 then (if Nat.ble v 3411 then 3 else 5) else (if Nat.ble v 3553 then 11 else 3)))) else (if Nat.ble v 3895 then (if Nat.ble v 3855 then (if Nat.ble v 3567 then (if Nat.ble v 3565 then 5 else 3) else (if Nat.ble v 3783 then 3 else 3)) else (if Nat.ble v 3867 then (if Nat.ble v 3865 then 5 else 3) else (if Nat.ble v 3871 then 7 else 5))) else (if Nat.ble v 4095 then (if Nat.ble v 3903 then (if Nat.ble v 3901 then 47 else 3) else (if Nat.ble v 4063 then 17 else 3)) else (if Nat.ble v 4807 then (if Nat.ble v 4803 then 3 else 11) else (if Nat.ble v 4815 then 3 else 3))))) else (if Nat.ble v 6775 then (if Nat.ble v 5367 then (if Nat.ble v 4927 then (if Nat.ble v 4911 then 3 else (if Nat.ble v 4923 then 3 else 13)) else (if Nat.ble v 5301 then (if Nat.ble v 5245 then 5 else 3) else (if Nat.ble v 5365 then 5 else 3))) else (if Nat.ble v 6745 then (if Nat.ble v 5631 then (if Nat.ble v 5587 then 37 else 3) else (if Nat.ble v 6621 then 3 else 5)) else (if Nat.ble v 6753 then (if Nat.ble v 6747 then 3 else 3) else (if Nat.ble v 6771 then 3 else 5)))) else (if Nat.ble v 7167 then (if Nat.ble v 7111 then (if Nat.ble v 6831 then (if Nat.ble v 6817 then 17 else 3) else (if Nat.ble v 7107 then 3 else 13)) else (if Nat.ble v 7135 then (if Nat.ble v 7131 then 3 else 5) else (if Nat.ble v 7165 then 5 else 3))) else (if Nat.ble v 7735 then (if Nat.ble v 7711 then (if Nat.ble v 7567 then 7 else 11) else (if Nat.ble v 7731 then 3 else 5)) else (if Nat.ble v 7791 then (if Nat.ble v 7743 then 3 else 3) else (if Nat.ble v 7803 then 3 else 37))))))) else (if Nat.ble v 20811 then (if Nat.ble v 13635 then (if Nat.ble v 10713 then (if Nat.ble v 9823 then (if Nat.ble v 9607 then (if Nat.ble v 8127 then 3 else (if Nat.ble v 9393 then 3 else 13)) else (if Nat.ble v 9805 then (if Nat.ble v 9615 then 3 else 5) else (if Nat.ble v 9807 then 3 else 11))) else (if Nat.ble v 10491 then (if Nat.ble v 9855 then (if Nat.ble v 9847 then 43 else 3) else (if Nat.ble v 10405 then 5 else 3)) else (if Nat.ble v 10645 then (if Nat.ble v 10603 then 23 else 5) else (if Nat.ble v 10647 then 3 else 3)))) else (if Nat.ble v 13221 then (if Nat.ble v 11005 then (if Nat.ble v 10735 then (if Nat.ble v 10731 then 3 else 5) else (if Nat.ble v 10921 then 67 else 5)) else (if Nat.ble v 11175 then (if Nat.ble v 11007 then 3 else 3) else (if Nat.ble v 11263 then 7 else 3))) else (if Nat.ble v 13495 then (if Nat.ble v 13485 then (if Nat.ble v 13243 then 17 else 3) else (if Nat.ble v 13491 then 3 else 5)) else (if Nat.ble v 13543 then (if Nat.ble v 13507 then 13 else 29) else (if Nat.ble v 13551 then 3 else 3))))) else (if Nat.ble v 15615 then (if Nat.ble v 14331 then (if Nat.ble v 14215 then (if Nat.ble v 13645 then 5 else (if Nat.ble v 13647 then 3 else 5)) else (if Nat.ble v 14263 then (if Nat.ble v 14223 then 3 else 17) else (if Nat.ble v 14271 then 3 else 3))) else (if Nat.ble v 15423 then (if Nat.ble v 14761 then (if Nat.ble v 14335 then 5 else 29) else (if Nat.ble v 15135 then 3 else 3)) else (if Nat.ble v 15471 then (if Nat.ble v 15463 then 7 else 3) else (if Nat.ble v 15487 then 17 else 3)))) else (if Nat.ble v 19611 then (if Nat.ble v 19177 then (if Nat.ble v 16383 then (if Nat.ble v 16255 then 5 else 3) else (if Nat.ble v 18633 then 3 else 127)) else (if Nat.ble v 19263 then (if Nat.ble v 19215 then 3 else 3) else (if Nat.ble v 19557 then 3 else 3))) else (if Nat.ble v 19647 then (if Nat.ble v 19621 then (if Nat.ble v 19615 then 5 else 7) else (if Nat.ble v 19623 then 3 else 3)) else (if Nat.ble v 19711 then (if Nat.ble v 19695 then 3 else 23) else (if Nat.ble v 20725 then 5 else 3)))))) else (if Nat.ble v 30975 then (if Nat.ble v 26443 then (if Nat.ble v 21471 then (if Nat.ble v 21291 then (if Nat.ble v 21207 then 3 else (if Nat.ble v 21273 then 3 else 3)) else (if Nat.ble v 21427 then (if Nat.ble v 21295 then 5 else 7) else (if Nat.ble v 21463 then 13 else 3))) else (if Nat.ble v 22351 then (if Nat.ble v 22011 then (if Nat.ble v 21843 then 3 else 3) else (if Nat.ble v 22015 then 5 else 7)) else (if Nat.ble v 26401 then (if Nat.ble v 22527 then 3 else 17) else (if Nat.ble v 26421 then 3 else 31)))) else (if Nat.ble v 28527 then (if Nat.ble v 27081 then (if Nat.ble v 26983 then (if Nat.ble v 26971 then 7 else 11) else (if Nat.ble v 27015 then 3 else 3)) else (if Nat.ble v 27205 then (if Nat.ble v 27087 then 3 else 5) else (if Nat.ble v 28431 then 3 else 3))) else (if Nat.ble v 30733 then (if Nat.ble v 29281 then (if Nat.ble v 28543 then 17 else 7) else (if Nat.ble v 29523 then 3 else 73)) else (if Nat.ble v 30927 then (if Nat.ble v 30847 then 109 else 3) else (if Nat.ble v 30943 then 11 else 3))))) else (if Nat.ble v 39225 then (if Nat.ble v 32511 then (if Nat.ble v 31165 then (if Nat.ble v 30985 then 5 else (if Nat.ble v 30987 then 3 else 5)) else (if Nat.ble v 31213 then (if Nat.ble v 31167 then 3 else 7) else (if Nat.ble v 31215 then 3 else 3))) else (if Nat.ble v 37453 then (if Nat.ble v 32763 then (if Nat.ble v 32761 then 181 else 3) else (if Nat.ble v 32767 then 7 else 13)) else (if Nat.ble v 38463 then (if Nat.ble v 38355 then 3 else 3) else (if Nat.ble v 39223 then 61 else 3)))) else (if Nat.ble v 41967 then (if Nat.ble v 39295 then (if Nat.ble v 39243 then (if Nat.ble v 39231 then 3 else 3) else (if Nat.ble v 39247 then 13 else 5)) else (if Nat.ble v 41623 then (if Nat.ble v 41451 then 3 else 107) else (if Nat.ble v 41881 then 7 else 3))) else (if Nat.ble v 42583 then (if Nat.ble v 42525 then (if Nat.ble v 42415 then 5 else 3) else (if Nat.ble v 42547 then 157 else 97)) else (if Nat.ble v 42855 then (if Nat.ble v 42591 then 3 else 3) else (if Nat.ble v 42921 then 3 else 3)))))))) else (if Nat.ble v 422751 then (if Nat.ble v 116643 then (if Nat.ble v 62335 then (if Nat.ble v 57087 then (if Nat.ble v 52803 then (if Nat.ble v 44031 then (if Nat.ble v 43687 then 7 else (if Nat.ble v 44023 then 7 else 3)) else (if Nat.ble v 45055 then (if Nat.ble v 44703 then 3 else 5) else (if Nat.ble v 52717 then 7 else 3))) else (if Nat.ble v 53965 then (if Nat.ble v 52887 then (if Nat.ble v 52843 then 7 else 3) else (if Nat.ble v 53943 then 3 else 5)) else (if Nat.ble v 56641 then (if Nat.ble v 54031 then 71 else 13) else (if Nat.ble v 57055 then 5 else 3)))) else (if Nat.ble v 61467 then (if Nat.ble v 59047 then (if Nat.ble v 58803 then (if Nat.ble v 58563 then 3 else 3) else (if Nat.ble v 59025 then 3 else 137)) else (if Nat.ble v 60543 then (if Nat.ble v 60541 then 13 else 3) else (if Nat.ble v 61213 then 41 else 3))) else (if Nat.ble v 61951 then (if Nat.ble v 61855 then (if Nat.ble v 61695 then 3 else 5) else (if Nat.ble v 61887 then 3 else 41)) else (if Nat.ble v 61975 then (if Nat.ble v 61971 then 3 else 5) else (if Nat.ble v 62331 then 3 else 5))))) else (if Nat.ble v 85051 then (if Nat.ble v 65535 then (if Nat.ble v 62463 then (if Nat.ble v 62427 then 3 else (if Nat.ble v 62431 then 149 else 3)) else (if Nat.ble v 65523 then (if Nat.ble v 65023 then 7 else 3) else (if Nat.ble v 65527 then 7 else 3))) else (if Nat.ble v 78451 then (if Nat.ble v 76863 then (if Nat.ble v 76861 then 101 else 3) else (if Nat.ble v 78447 then 3 else 19)) else (if Nat.ble v 83247 then (if Nat.ble v 78463 then 7 else 3) else (if Nat.ble v 84831 then 3 else 17)))) else (if Nat.ble v 89407 then (if Nat.ble v 85855 then (if Nat.ble v 85167 then (if Nat.ble v 85095 then 3 else 3) else (if Nat.ble v 85183 then 7 else 5)) else (if Nat.ble v 88047 then (if Nat.ble v 87375 then 3 else 3) else (if Nat.ble v 88063 then 83 else 29))) else (if Nat.ble v 107887 then (if Nat.ble v 105687 then (if Nat.ble v 90111 then 3 else 3) else (if Nat.ble v 107865 then 3 else 13)) else (if Nat.ble v 114465 then (if Nat.ble v 114111 then 3 else 3) else (if Nat.ble v 116641 then 7 else 3)))))) else (if Nat.ble v 234253 then (if Nat.ble v 131047 then (if Nat.ble v 123697 then (if Nat.ble v 121065 then (if Nat.ble v 117105 then 3 else (if Nat.ble v 117853 then 67 else 3)) else (if Nat.ble v 122935 then (if Nat.ble v 122427 then 3 else 5) else (if Nat.ble v 123391 then 163 else 7))) else (if Nat.ble v 124671 then (if Nat.ble v 123903 then (if Nat.ble v 123711 then 3 else 3) else (if Nat.ble v 124663 then 7 else 3)) else (if Nat.ble v 124863 then (if Nat.ble v 124855 then 5 else 3) else (if Nat.ble v 130047 then 3 else 7)))) else (if Nat.ble v 171421 then (if Nat.ble v 169663 then (if Nat.ble v 153723 then (if Nat.ble v 131055 then 3 else 3) else (if Nat.ble v 153727 then 7 else 13)) else (if Nat.ble v 170335 then (if Nat.ble v 170103 then 3 else 5) else (if Nat.ble v 170367 then 3 else 37))) else (if Nat.ble v 180223 then (if Nat.ble v 178815 then (if Nat.ble v 171423 then 3 else 3) else (if Nat.ble v 180201 then 3 else 229)) else (if Nat.ble v 233283 then (if Nat.ble v 211375 then 5 else 3) else (if Nat.ble v 233287 then 79 else 433))))) else (if Nat.ble v 290641 then (if Nat.ble v 247423 then (if Nat.ble v 244855 then (if Nat.ble v 234255 then 3 else (if Nat.ble v 235707 then 3 else 5)) else (if Nat.ble v 246783 then (if Nat.ble v 245871 then 3 else 3) else (if Nat.ble v 247395 then 3 else 11))) else (if Nat.ble v 260095 then (if Nat.ble v 249327 then (if Nat.ble v 247807 then 7 else 3) else (if Nat.ble v 249343 then 23 else 5)) else (if Nat.ble v 262141 then (if Nat.ble v 262095 then 3 else 11) else (if Nat.ble v 262143 then 3 else 13)))) else (if Nat.ble v 340671 then (if Nat.ble v 322101 then (if Nat.ble v 307447 then (if Nat.ble v 305053 then 7 else 7) else (if Nat.ble v 307455 then 3 else 3)) else (if Nat.ble v 339327 then (if Nat.ble v 338073 then 3 else 3) else (if Nat.ble v 340207 then 7 else 3))) else (if Nat.ble v 357631 then (if Nat.ble v 342825 then (if Nat.ble v 340735 then 5 else 3) else (if Nat.ble v 342843 then 3 else 43)) else (if Nat.ble v 360403 then (if Nat.ble v 360381 then 3 else 383) else (if Nat.ble v 360447 then 3 else 3))))))) else (if Nat.ble v 1283061 then (if Nat.ble v 685651 then (if Nat.ble v 498687 then (if Nat.ble v 471415 then (if Nat.ble v 468423 then (if Nat.ble v 466575 then 3 else (if Nat.ble v 467785 then 5 else 3)) else (if Nat.ble v 468511 then (if Nat.ble v 468507 then 3 else 257) else (if Nat.ble v 469467 then 3 else 5))) else (if Nat.ble v 494791 then (if Nat.ble v 490981 then (if Nat.ble v 489711 then 3 else 23) else (if Nat.ble v 491743 then 7 else 11)) else (if Nat.ble v 495615 then (if Nat.ble v 494847 then 3 else 3) else (if Nat.ble v 498655 then 5 else 3)))) else (if Nat.ble v 614911 then (if Nat.ble v 524283 then (if Nat.ble v 524191 then (if Nat.ble v 520191 then 3 else 19) else (if Nat.ble v 524223 then 3 else 3)) else (if Nat.ble v 610107 then (if Nat.ble v 581283 then 3 else 3) else (if Nat.ble v 614895 then 3 else 11))) else (if Nat.ble v 678655 then (if Nat.ble v 644203 then (if Nat.ble v 641541 then 3 else 7) else (if Nat.ble v 673353 then 3 else 5)) else (if Nat.ble v 681343 then (if Nat.ble v 680415 then 3 else 13) else (if Nat.ble v 681471 then 3 else 773))))) else (if Nat.ble v 981963 then (if Nat.ble v 933133 then (if Nat.ble v 720895 then (if Nat.ble v 685687 then 139 else (if Nat.ble v 715263 then 3 else 5)) else (if Nat.ble v 845503 then (if Nat.ble v 845481 then 3 else 23) else (if Nat.ble v 931705 then 5 else 23))) else (if Nat.ble v 936843 then (if Nat.ble v 935571 then (if Nat.ble v 933135 then 3 else 3) else (if Nat.ble v 936841 then 43 else 3)) else (if Nat.ble v 937015 then (if Nat.ble v 936847 then 271 else 5) else (if Nat.ble v 937023 then 3 else 3)))) else (if Nat.ble v 1048383 then (if Nat.ble v 989695 then (if Nat.ble v 987133 then (if Nat.ble v 983487 then 3 else 7) else (if Nat.ble v 987135 then 3 else 5)) else (if Nat.ble v 997311 then (if Nat.ble v 991231 then 23 else 3) else (if Nat.ble v 1040383 then 17 else 3))) else (if Nat.ble v 1162567 then (if Nat.ble v 1048567 then (if Nat.ble v 1048443 then 3 else 13) else (if Nat.ble v 1048575 then 3 else 7)) else (if Nat.ble v 1229791 then (if Nat.ble v 1220215 then 5 else 71) else (if Nat.ble v 1229823 then 3 else 3)))))) else (if Nat.ble v 2080767 then (if Nat.ble v 1690963 then (if Nat.ble v 1360831 then (if Nat.ble v 1346707 then (if Nat.ble v 1288165 then 5 else (if Nat.ble v 1288407 then 3 else 347)) else (if Nat.ble v 1352295 then (if Nat.ble v 1352041 then 1093 else 3) else (if Nat.ble v 1357311 then 3 else 41))) else (if Nat.ble v 1430527 then (if Nat.ble v 1362943 then (if Nat.ble v 1362687 then 3 else 83) else (if Nat.ble v 1371303 then 3 else 7)) else (if Nat.ble v 1441527 then (if Nat.ble v 1441525 then 5 else 3) else (if Nat.ble v 1441791 then 3 else 41)))) else (if Nat.ble v 1874031 then (if Nat.ble v 1866303 then (if Nat.ble v 1866267 then (if Nat.ble v 1863411 then 3 else 3) else (if Nat.ble v 1866271 then 11 else 3)) else (if Nat.ble v 1873683 then (if Nat.ble v 1871143 then 331 else 3) else (if Nat.ble v 1873695 then 3 else 3))) else (if Nat.ble v 1974267 then (if Nat.ble v 1963927 then (if Nat.ble v 1874047 then 7 else 7) else (if Nat.ble v 1966975 then 5 else 3)) else (if Nat.ble v 1979391 then (if Nat.ble v 1974271 then 13 else 3) else (if Nat.ble v 1982463 then 3 else 3))))) else (if Nat.ble v 2725887 then (if Nat.ble v 2566123 then (if Nat.ble v 2097145 then (if Nat.ble v 2096767 then 233 else (if Nat.ble v 2097135 then 3 else 5)) else (if Nat.ble v 2097151 then (if Nat.ble v 2097147 then 3 else 7) else (if Nat.ble v 2459583 then 3 else 7))) else (if Nat.ble v 2704585 then (if Nat.ble v 2576793 then (if Nat.ble v 2576331 then 3 else 3) else (if Nat.ble v 2576815 then 5 else 5)) else (if Nat.ble v 2721663 then (if Nat.ble v 2704587 then 3 else 3) else (if Nat.ble v 2725375 then 5 else 3)))) else (if Nat.ble v 3543121 then (if Nat.ble v 2883055 then (if Nat.ble v 2861055 then (if Nat.ble v 2742607 then 7 else 3) else (if Nat.ble v 2883051 then 3 else 5)) else (if Nat.ble v 2883583 then (if Nat.ble v 2883561 then 3 else 743) else (if Nat.ble v 3381927 then 3 else 457))) else (if Nat.ble v 3747373 then (if Nat.ble v 3742287 then (if Nat.ble v 3732535 then 5 else 3) else (if Nat.ble v 3747367 then 13 else 7)) else (if Nat.ble v 3748095 then (if Nat.ble v 3748063 then 11 else 3) else (if Nat.ble v 3958783 then 19 else 17)))))))))

private def comp (v : ℕ) : Bool :=
  let q := trialFactor v
  (Nat.blt 1 q && Nat.blt q v) && (v % q == 0)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
private def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
private def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
private def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `z ^ j ≤ N` and `d` a product of distinct open members of
`X` with `z ^ j * d ≤ N`, the only number `2 ^ i * z ^ j * d - 1` in `[N, 2 * N)`. -/
private def candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
  (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / z ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
private def cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N

/-- Membership in a list, as a computation on numerals. -/
private def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
private def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
private def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- Select the least remaining candidate and discard the composite and previously decided ones. -/
private def firstLive (X Y : List ℕ) (_ : ℕ) (l : List ℕ) : Option (ℕ × List ℕ) :=
  let active := l.filter (fun v => !(dead X Y v))
  match minOpt active with
  | none => none
  | some v => some (v, active.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
private def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` alone is already too large. -/
private def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- The number of `j ≥ 1` with `z ^ j ≤ N`: the fibers `2 ^ k * z ^ j - 1` that are bounded one by one. -/
private def jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOkA (b z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * (z ^ b + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
      (2 * 2 ^ 64 * z ^ b * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
private def lowOk (b z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA b z (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * z ^ e * ∏ P` (`K = z ^ e`, `K' = 1 + z ^ e`,
`32 ≤ e`, `m = 2 mod 4`). -/
private structure Ctx (b z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hz : z.Prime
  hz5 : 5 ≤ z
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((z : ℚ) ^ b + 1) / (z : ℚ) ^ b
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
private def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

private theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

private theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

private theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

private theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  cases hc : comp p with
  | false => rfl
  | true =>
    change ((Nat.blt 1 (trialFactor p) && Nat.blt (trialFactor p) p) && (p % trialFactor p == 0)) = true at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2) with h | h <;> omega

private theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

private theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by simpa only [List.mem_singleton.mp hw] using Nat.le_refl v⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (hmin w hw)

private theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

private theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

private theorem firstLive_some (X Y : List ℕ) (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ)
    (h : firstLive X Y f l = some (y,r)) :
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  unfold firstLive at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i v hv
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hin,least⟩ := minOpt_some _ _ hv
    have hy := List.mem_filter.mp hin
    exact ⟨hy.1, by simpa using hy.2,
      fun x hx hd => least x (List.mem_filter.mpr ⟨hx, by simp [hd]⟩),
      fun x hx hd hxy => List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx, by simp [hd]⟩, by simp [hxy]⟩,
      fun x hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).1⟩

private theorem firstLive_none (X Y : List ℕ) (f : ℕ) (l : List ℕ) (_ : l.length < f)
    (h : firstLive X Y f l = none) : ∀ v ∈ l, dead X Y v = true := by
  unfold firstLive at h
  dsimp only at h
  split at h
  · rename_i hn
    have empty := minOpt_none _ hn
    intro v hv
    cases hd : dead X Y v with
    | true => rfl
    | false =>
      have mem : v ∈ l.filter (fun u => !(dead X Y u)) := List.mem_filter.mpr ⟨hv, by simp [hd]⟩
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim
  · contradiction

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h5, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

private theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

private theorem cand_mem {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands z X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C.hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc5 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

private theorem extend {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

private theorem up_kill {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
private theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

private theorem final_ineq {b z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ b + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ b * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ b + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ b * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk b z X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C.hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc5 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.hz hz2 (C.hP q hqP).1 (C.hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.hz Nat.prime_two).mp (C.hz.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ b + 1) / (z : ℚ) ^ b) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y`
the closure moves to `y`, without `y` the search goes on in the same window. -/
private def search (b z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA b z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search b z holes f X Y (2 * N - 1) O S Pi (candsA z O (2 * N - 1))
      | some (y, r) =>
        search b z holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA z (opensCons y X O) y) &&
          search b z holes f X (y :: Y) N O S Pi r

private theorem sound {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search b z holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA z (opensCons y X (opens X)) y = cands z (y :: X) y := by
            unfold cands
            rw [opens_cons]
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
private theorem chunk_sound {b z m K K' : ℕ} {P : Finset ℕ} (C : Ctx b z P m K K') (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search b z holes f X Y N (opens X) (succProd X) X.prod (cands z X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h
private theorem eleven_only {e : ℕ} : ∀ c : ℕ, c.Prime → c ∣ 11^e → c ∈ ({11} : Finset ℕ) :=
  fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))

private theorem setting {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P, p) (hm : 64 ≤ m) (b : ℕ) (hb : b ≤ e) (ha : m % 4 = 2) : Ctx b 11 P m (11^e) (1+11^e) := by
  obtain ⟨reach, _, unique, reserve, _, sq, _, _⟩ := facts hP eleven_only E
  refine { hz := by norm_num, hz5 := by decide, hP := hP, E := E,
           hK0 := by positivity, hKK := by omega, hKq := ?_,
           s1 := fun c hc h2 h11 => reach c hc h2 (by simpa using h11),
           s3 := fun c hc h2 h11 => unique c hc h2 (by simpa using h11),
           s6 := fun c hc h2 h11 => sq c hc h2 (by simpa using h11), hc5 := ?_, hm := hm }
  · push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 11) hb
    nlinarith
  · intro p hp hd
    have h5 := reach 5 (by norm_num) (by decide) (by decide) p hp hd
    exact reserve 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha) p hp hd

/-- Each listed state has already been excluded by an earlier certificate. -/
private def Covered (P : Finset ℕ) (states : List (List ℕ × List ℕ × ℕ)) : Prop :=
  ∀ X Y N, (X,Y,N) ∈ states → St P X Y N → False

private theorem coveredNil {P : Finset ℕ} : Covered P [] := by
  intro X Y N h
  cases h

private theorem coveredCons {P : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    {rest : List (List ℕ × List ℕ × ℕ)} (first : St P X Y N → False)
    (remaining : Covered P rest) : Covered P ((X,Y,N) :: rest) := by
  intro A B t h hs
  rcases List.mem_cons.mp h with eq | mem
  · simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl, rfl⟩
    exact first hs
  · exact remaining A B t mem hs


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need43 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7] [11,13,43] 3 → False := by
  have cut8 : St P [3,5,7] [11,13,43] 17 → False := by
    have cut0 : St P [223,127,61,31,3,5,7] [11,13,43] 223 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 223 (by decide) ?_
      decide +kernel
    have cut3 : St P [127,61,31,3,5,7] [223,11,13,43] 127 → False := by
      have cut1 : St P [307,241,127,61,31,3,5,7] [223,11,13,43] 307 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 307 (by decide) ?_
        decide +kernel
      have cut2 : St P [307,127,61,31,3,5,7] [241,223,11,13,43] 307 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 307 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut1 (coveredCons cut2 coveredNil)) 55 _ _ 127 (by decide) ?_
      decide +kernel
    have cut5 : St P [61,31,3,5,7] [127,11,13,43] 121 → False := by
      have cut4 : St P [241,61,31,3,5,7] [223,127,11,13,43] 241 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 241 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut4 coveredNil) 55 _ _ 121 (by decide) ?_
      decide +kernel
    have cut6 : St P [127,31,3,5,7] [61,11,13,43] 127 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 127 (by decide) ?_
      decide +kernel
    have cut7 : St P [31,3,5,7] [127,61,11,13,43] 121 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 121 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut0 (coveredCons cut3 (coveredCons cut5 (coveredCons cut6 (coveredCons cut7 coveredNil))))) 55 _ _ 17 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut8 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need31 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,43] [11,13,31] 3 → False := by
  have cut0 : St P [3,5,7,43] [11,13,31] 65 → False := by
    refine chunk_sound C _ coveredNil 55 _ _ 65 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut0 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need61 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,43] [11,13,61] 3 → False := by
  have cut8 : St P [127,31,3,5,7,43] [11,13,61] 127 → False := by
    have cut0 : St P [241,223,127,31,3,5,7,43] [11,13,61] 961 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 961 (by decide) ?_
      decide +kernel
    have cut1 : St P [223,127,31,3,5,7,43] [241,11,13,61] 445 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 445 (by decide) ?_
      decide +kernel
    have cut2 : St P [307,241,127,31,3,5,7,43] [223,11,13,61] 613 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 613 (by decide) ?_
      decide +kernel
    have cut3 : St P [601,241,127,31,3,5,7,43] [433,307,223,11,13,61] 601 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 601 (by decide) ?_
      decide +kernel
    have cut5 : St P [241,127,31,3,5,7,43] [601,433,307,223,11,13,61] 481 → False := by
      have cut4 : St P [967,241,127,31,3,5,7,43] [601,433,307,223,11,13,61] 967 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut4 coveredNil) 55 _ _ 481 (by decide) ?_
      decide +kernel
    have cut7 : St P [127,31,3,5,7,43] [241,223,11,13,61] 253 → False := by
      have cut6 : St P [307,127,31,3,5,7,43] [241,223,11,13,61] 613 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 613 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut6 coveredNil) 55 _ _ 253 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut0 (coveredCons cut1 (coveredCons cut2 (coveredCons cut3 (coveredCons cut5 (coveredCons cut7 coveredNil)))))) 55 _ _ 127 (by decide) ?_
    decide +kernel
  have cut11 : St P [31,3,5,7,43] [127,11,13,61] 121 → False := by
    have cut9 : St P [307,241,31,3,5,7,43] [223,127,11,13,61] 307 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 307 (by decide) ?_
      decide +kernel
    have cut10 : St P [31,3,5,7,43] [241,223,127,11,13,61] 241 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 241 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut9 (coveredCons cut10 coveredNil)) 55 _ _ 121 (by decide) ?_
    decide +kernel
  have cut12 : St P [3,5,7,43] [31,11,13,61] 65 → False := by
    refine chunk_sound C _ coveredNil 55 _ _ 65 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut8 (coveredCons cut11 (coveredCons cut12 coveredNil))) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need127 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,43] [11,13,127] 3 → False := by
  have cut28 : St P [3,5,7,43] [11,13,127] 17 → False := by
    have cut24 : St P [61,31,3,5,7,43] [11,13,127] 61 → False := by
      have cut0 : St P [967,487,241,223,61,31,3,5,7,43] [11,13,127] 967 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
        decide +kernel
      have cut3 : St P [241,223,61,31,3,5,7,43] [487,11,13,127] 961 → False := by
        have cut1 : St P [1783,967,241,223,61,31,3,5,7,43] [487,11,13,127] 1783 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1783 (by decide) ?_
          decide +kernel
        have cut2 : St P [967,241,223,61,31,3,5,7,43] [1783,487,11,13,127] 1933 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut1 (coveredCons cut2 coveredNil)) 55 _ _ 961 (by decide) ?_
        decide +kernel
      have cut5 : St P [223,61,31,3,5,7,43] [241,11,13,127] 445 → False := by
        have cut4 : St P [223,61,31,3,5,7,43] [487,241,11,13,127] 889 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 889 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut4 coveredNil) 55 _ _ 445 (by decide) ?_
        decide +kernel
      have cut23 : St P [61,31,3,5,7,43] [223,11,13,127] 241 → False := by
        have cut10 : St P [307,241,61,31,3,5,7,43] [223,11,13,127] 307 → False := by
          have cut6 : St P [967,613,487,307,241,61,31,3,5,7,43] [223,11,13,127] 967 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
            decide +kernel
          have cut9 : St P [307,241,61,31,3,5,7,43] [487,223,11,13,127] 613 → False := by
            have cut7 : St P [967,613,307,241,61,31,3,5,7,43] [487,223,11,13,127] 1933 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
              decide +kernel
            have cut8 : St P [967,307,241,61,31,3,5,7,43] [613,487,223,11,13,127] 1933 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut7 (coveredCons cut8 coveredNil)) 55 _ _ 613 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut6 (coveredCons cut9 coveredNil)) 55 _ _ 307 (by decide) ?_
          decide +kernel
        have cut18 : St P [241,61,31,3,5,7,43] [307,223,11,13,127] 241 → False := by
          have cut11 : St P [601,487,241,61,31,3,5,7,43] [307,223,11,13,127] 601 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 601 (by decide) ?_
            decide +kernel
          have cut13 : St P [487,241,61,31,3,5,7,43] [601,307,223,11,13,127] 487 → False := by
            have cut12 : St P [967,487,241,61,31,3,5,7,43] [1231,601,307,223,11,13,127] 967 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut12 coveredNil) 55 _ _ 487 (by decide) ?_
            decide +kernel
          have cut14 : St P [967,601,241,61,31,3,5,7,43] [487,307,223,11,13,127] 967 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
            decide +kernel
          have cut17 : St P [241,61,31,3,5,7,43] [601,487,307,223,11,13,127] 481 → False := by
            have cut16 : St P [967,241,61,31,3,5,7,43] [853,601,487,307,223,11,13,127] 967 → False := by
              have cut15 : St P [967,241,61,31,3,5,7,43] [1693,1231,853,601,487,307,223,11,13,127] 1933 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut15 coveredNil) 55 _ _ 967 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut16 coveredNil) 55 _ _ 481 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut11 (coveredCons cut13 (coveredCons cut14 (coveredCons cut17 coveredNil)))) 55 _ _ 241 (by decide) ?_
          decide +kernel
        have cut20 : St P [307,61,31,3,5,7,43] [241,223,11,13,127] 307 → False := by
          have cut19 : St P [487,307,61,31,3,5,7,43] [241,223,11,13,127] 487 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 487 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut19 coveredNil) 55 _ _ 307 (by decide) ?_
          decide +kernel
        have cut21 : St P [487,61,31,3,5,7,43] [307,241,223,11,13,127] 487 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 487 (by decide) ?_
          decide +kernel
        have cut22 : St P [61,31,3,5,7,43] [601,487,307,241,223,11,13,127] 481 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 481 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut10 (coveredCons cut18 (coveredCons cut20 (coveredCons cut21 (coveredCons cut22 coveredNil))))) 55 _ _ 241 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut0 (coveredCons cut3 (coveredCons cut5 (coveredCons cut23 coveredNil)))) 55 _ _ 61 (by decide) ?_
      decide +kernel
    have cut27 : St P [31,3,5,7,43] [61,11,13,127] 121 → False := by
      have cut25 : St P [307,241,31,3,5,7,43] [223,61,11,13,127] 307 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 307 (by decide) ?_
        decide +kernel
      have cut26 : St P [31,3,5,7,43] [241,223,61,11,13,127] 241 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 241 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut25 (coveredCons cut26 coveredNil)) 55 _ _ 121 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut24 (coveredCons cut27 coveredNil)) 55 _ _ 17 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut28 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need241 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,43] [11,13,241] 3 → False := by
  have cut90 : St P [3,5,7,43] [11,13,241] 17 → False := by
    have cut85 : St P [61,31,3,5,7,43] [11,13,241] 121 → False := by
      have cut29 : St P [223,127,61,31,3,5,7,43] [11,13,241] 445 → False := by
        have cut1 : St P [5323,1933,1783,967,487,223,127,61,31,3,5,7,43] [11,13,241] 5323 → False := by
          have cut0 : St P [8191,5323,1933,1783,967,487,223,127,61,31,3,5,7,43] [5503,11,13,241] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut0 coveredNil) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut2 : St P [1933,1783,967,487,223,127,61,31,3,5,7,43] [5323,11,13,241] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut4 : St P [1783,967,487,223,127,61,31,3,5,7,43] [1933,11,13,241] 3565 → False := by
          have cut3 : St P [5323,1783,967,487,223,127,61,31,3,5,7,43] [1933,11,13,241] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut3 coveredNil) 55 _ _ 3565 (by decide) ?_
          decide +kernel
        have cut11 : St P [967,487,223,127,61,31,3,5,7,43] [1783,11,13,241] 1933 → False := by
          have cut5 : St P [8191,5503,5323,1933,967,487,223,127,61,31,3,5,7,43] [1783,11,13,241] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          have cut6 : St P [5323,1933,967,487,223,127,61,31,3,5,7,43] [5503,1783,11,13,241] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          have cut7 : St P [5503,1933,967,487,223,127,61,31,3,5,7,43] [5323,1783,11,13,241] 5503 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5503 (by decide) ?_
            decide +kernel
          have cut8 : St P [1933,967,487,223,127,61,31,3,5,7,43] [5503,5323,1783,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          have cut9 : St P [5323,967,487,223,127,61,31,3,5,7,43] [1933,1783,11,13,241] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          have cut10 : St P [967,487,223,127,61,31,3,5,7,43] [5323,1933,1783,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut5 (coveredCons cut6 (coveredCons cut7 (coveredCons cut8 (coveredCons cut9 (coveredCons cut10 coveredNil)))))) 55 _ _ 1933 (by decide) ?_
          decide +kernel
        have cut12 : St P [1783,487,223,127,61,31,3,5,7,43] [967,11,13,241] 3565 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3565 (by decide) ?_
          decide +kernel
        have cut13 : St P [487,223,127,61,31,3,5,7,43] [1783,967,11,13,241] 3889 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3889 (by decide) ?_
          decide +kernel
        have cut26 : St P [967,223,127,61,31,3,5,7,43] [487,11,13,241] 967 → False := by
          have cut14 : St P [1951,1933,1783,967,223,127,61,31,3,5,7,43] [487,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut15 : St P [2683,1933,1783,967,223,127,61,31,3,5,7,43] [1951,487,11,13,241] 2683 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
            decide +kernel
          have cut16 : St P [1933,1783,967,223,127,61,31,3,5,7,43] [2683,1951,487,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          have cut17 : St P [1951,1783,967,223,127,61,31,3,5,7,43] [1933,487,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut19 : St P [1783,967,223,127,61,31,3,5,7,43] [1951,1933,487,11,13,241] 1783 → False := by
            have cut18 : St P [2683,1783,967,223,127,61,31,3,5,7,43] [1951,1933,487,11,13,241] 2683 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut18 coveredNil) 55 _ _ 1783 (by decide) ?_
            decide +kernel
          have cut20 : St P [1951,1933,967,223,127,61,31,3,5,7,43] [1783,487,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut21 : St P [2683,1933,967,223,127,61,31,3,5,7,43] [1951,1783,487,11,13,241] 2683 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
            decide +kernel
          have cut22 : St P [1933,967,223,127,61,31,3,5,7,43] [2683,1951,1783,487,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          have cut23 : St P [1951,967,223,127,61,31,3,5,7,43] [1933,1783,487,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut25 : St P [967,223,127,61,31,3,5,7,43] [1951,1933,1783,487,11,13,241] 1933 → False := by
            have cut24 : St P [2683,967,223,127,61,31,3,5,7,43] [1951,1933,1783,487,11,13,241] 2683 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut24 coveredNil) 55 _ _ 1933 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut14 (coveredCons cut15 (coveredCons cut16 (coveredCons cut17 (coveredCons cut19 (coveredCons cut20 (coveredCons cut21 (coveredCons cut22 (coveredCons cut23 (coveredCons cut25 coveredNil)))))))))) 55 _ _ 967 (by decide) ?_
          decide +kernel
        have cut27 : St P [1783,223,127,61,31,3,5,7,43] [967,487,11,13,241] 1783 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1783 (by decide) ?_
          decide +kernel
        have cut28 : St P [223,127,61,31,3,5,7,43] [1783,967,487,11,13,241] 1777 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1777 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut1 (coveredCons cut2 (coveredCons cut4 (coveredCons cut11 (coveredCons cut12 (coveredCons cut13 (coveredCons cut26 (coveredCons cut27 (coveredCons cut28 coveredNil))))))))) 55 _ _ 445 (by decide) ?_
        decide +kernel
      have cut45 : St P [487,307,127,61,31,3,5,7,43] [223,11,13,241] 487 → False := by
        have cut31 : St P [5323,4903,1933,967,613,487,307,127,61,31,3,5,7,43] [223,11,13,241] 5323 → False := by
          have cut30 : St P [8191,5323,4903,1933,967,613,487,307,127,61,31,3,5,7,43] [5503,223,11,13,241] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut30 coveredNil) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut33 : St P [4903,1933,967,613,487,307,127,61,31,3,5,7,43] [5323,223,11,13,241] 4903 → False := by
          have cut32 : St P [8191,4903,1933,967,613,487,307,127,61,31,3,5,7,43] [5503,5323,223,11,13,241] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut32 coveredNil) 55 _ _ 4903 (by decide) ?_
          decide +kernel
        have cut35 : St P [5323,1933,967,613,487,307,127,61,31,3,5,7,43] [4903,223,11,13,241] 5323 → False := by
          have cut34 : St P [8191,5323,1933,967,613,487,307,127,61,31,3,5,7,43] [5503,4903,223,11,13,241] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut34 coveredNil) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut36 : St P [1933,967,613,487,307,127,61,31,3,5,7,43] [5323,4903,223,11,13,241] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut40 : St P [967,613,487,307,127,61,31,3,5,7,43] [1933,223,11,13,241] 3865 → False := by
          have cut37 : St P [5323,4903,967,613,487,307,127,61,31,3,5,7,43] [1933,223,11,13,241] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          have cut38 : St P [4903,967,613,487,307,127,61,31,3,5,7,43] [5323,1933,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut39 : St P [5323,967,613,487,307,127,61,31,3,5,7,43] [4903,1933,223,11,13,241] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut37 (coveredCons cut38 (coveredCons cut39 coveredNil))) 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut41 : St P [4903,613,487,307,127,61,31,3,5,7,43] [967,223,11,13,241] 4903 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
          decide +kernel
        have cut42 : St P [613,487,307,127,61,31,3,5,7,43] [4903,967,223,11,13,241] 4897 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 4897 (by decide) ?_
          decide +kernel
        have cut44 : St P [967,487,307,127,61,31,3,5,7,43] [613,223,11,13,241] 1933 → False := by
          have cut43 : St P [1933,967,487,307,127,61,31,3,5,7,43] [613,223,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut43 coveredNil) 55 _ _ 1933 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut31 (coveredCons cut33 (coveredCons cut35 (coveredCons cut36 (coveredCons cut40 (coveredCons cut41 (coveredCons cut42 (coveredCons cut44 coveredNil)))))))) 55 _ _ 487 (by decide) ?_
        decide +kernel
      have cut62 : St P [307,127,61,31,3,5,7,43] [487,223,11,13,241] 613 → False := by
        have cut57 : St P [967,613,307,127,61,31,3,5,7,43] [487,223,11,13,241] 1933 → False := by
          have cut46 : St P [4903,1951,1933,967,613,307,127,61,31,3,5,7,43] [487,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut47 : St P [1951,1933,967,613,307,127,61,31,3,5,7,43] [4903,487,223,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut48 : St P [4903,2683,1933,967,613,307,127,61,31,3,5,7,43] [1951,487,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut49 : St P [2683,1933,967,613,307,127,61,31,3,5,7,43] [4903,1951,487,223,11,13,241] 2683 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
            decide +kernel
          have cut50 : St P [4903,1933,967,613,307,127,61,31,3,5,7,43] [2683,1951,487,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut51 : St P [1933,967,613,307,127,61,31,3,5,7,43] [4903,2683,1951,487,223,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          have cut52 : St P [4903,1951,967,613,307,127,61,31,3,5,7,43] [1933,487,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut53 : St P [1951,967,613,307,127,61,31,3,5,7,43] [4903,1933,487,223,11,13,241] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut54 : St P [4903,2683,967,613,307,127,61,31,3,5,7,43] [1951,1933,487,223,11,13,241] 4903 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
            decide +kernel
          have cut55 : St P [2683,967,613,307,127,61,31,3,5,7,43] [4903,1951,1933,487,223,11,13,241] 2683 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
            decide +kernel
          have cut56 : St P [967,613,307,127,61,31,3,5,7,43] [2683,1951,1933,487,223,11,13,241] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut46 (coveredCons cut47 (coveredCons cut48 (coveredCons cut49 (coveredCons cut50 (coveredCons cut51 (coveredCons cut52 (coveredCons cut53 (coveredCons cut54 (coveredCons cut55 (coveredCons cut56 coveredNil))))))))))) 55 _ _ 1933 (by decide) ?_
          decide +kernel
        have cut58 : St P [613,307,127,61,31,3,5,7,43] [967,487,223,11,13,241] 1225 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1225 (by decide) ?_
          decide +kernel
        have cut61 : St P [967,307,127,61,31,3,5,7,43] [613,487,223,11,13,241] 967 → False := by
          have cut59 : St P [1933,967,307,127,61,31,3,5,7,43] [1951,613,487,223,11,13,241] 1933 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
            decide +kernel
          have cut60 : St P [967,307,127,61,31,3,5,7,43] [1933,613,487,223,11,13,241] 1933 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut59 (coveredCons cut60 coveredNil)) 55 _ _ 967 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut57 (coveredCons cut58 (coveredCons cut61 coveredNil))) 55 _ _ 613 (by decide) ?_
        decide +kernel
      have cut64 : St P [601,487,127,61,31,3,5,7,43] [307,223,11,13,241] 601 → False := by
        have cut63 : St P [1201,967,601,487,127,61,31,3,5,7,43] [307,223,11,13,241] 1201 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1201 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut63 coveredNil) 55 _ _ 601 (by decide) ?_
        decide +kernel
      have cut67 : St P [487,127,61,31,3,5,7,43] [601,307,223,11,13,241] 487 → False := by
        have cut66 : St P [967,487,127,61,31,3,5,7,43] [1231,601,307,223,11,13,241] 967 → False := by
          have cut65 : St P [967,487,127,61,31,3,5,7,43] [1777,1693,1231,601,307,223,11,13,241] 967 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 967 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut65 coveredNil) 55 _ _ 967 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut66 coveredNil) 55 _ _ 487 (by decide) ?_
        decide +kernel
      have cut77 : St P [127,61,31,3,5,7,43] [487,307,223,11,13,241] 505 → False := by
        have cut68 : St P [1201,967,601,127,61,31,3,5,7,43] [487,307,223,11,13,241] 1201 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1201 (by decide) ?_
          decide +kernel
        have cut69 : St P [967,601,127,61,31,3,5,7,43] [1201,487,307,223,11,13,241] 1933 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
          decide +kernel
        have cut70 : St P [601,127,61,31,3,5,7,43] [967,487,307,223,11,13,241] 1201 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1201 (by decide) ?_
          decide +kernel
        have cut76 : St P [127,61,31,3,5,7,43] [853,601,487,307,223,11,13,241] 505 → False := by
          have cut71 : St P [1231,967,127,61,31,3,5,7,43] [853,601,487,307,223,11,13,241] 1231 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1231 (by decide) ?_
            decide +kernel
          have cut72 : St P [1693,967,127,61,31,3,5,7,43] [1231,853,601,487,307,223,11,13,241] 1693 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1693 (by decide) ?_
            decide +kernel
          have cut73 : St P [1777,967,127,61,31,3,5,7,43] [1693,1231,853,601,487,307,223,11,13,241] 1777 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1777 (by decide) ?_
            decide +kernel
          have cut74 : St P [967,127,61,31,3,5,7,43] [1777,1693,1231,853,601,487,307,223,11,13,241] 1933 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
            decide +kernel
          have cut75 : St P [127,61,31,3,5,7,43] [1693,1231,967,853,601,487,307,223,11,13,241] 1009 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 1009 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut71 (coveredCons cut72 (coveredCons cut73 (coveredCons cut74 (coveredCons cut75 coveredNil))))) 55 _ _ 505 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut68 (coveredCons cut69 (coveredCons cut70 (coveredCons cut76 coveredNil)))) 55 _ _ 505 (by decide) ?_
        decide +kernel
      have cut79 : St P [223,61,31,3,5,7,43] [127,11,13,241] 445 → False := by
        have cut78 : St P [223,61,31,3,5,7,43] [487,127,11,13,241] 889 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 889 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut78 coveredNil) 55 _ _ 445 (by decide) ?_
        decide +kernel
      have cut84 : St P [61,31,3,5,7,43] [223,127,11,13,241] 121 → False := by
        have cut81 : St P [307,61,31,3,5,7,43] [223,127,11,13,241] 307 → False := by
          have cut80 : St P [487,307,61,31,3,5,7,43] [223,127,11,13,241] 487 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 487 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut80 coveredNil) 55 _ _ 307 (by decide) ?_
          decide +kernel
        have cut82 : St P [487,61,31,3,5,7,43] [307,223,127,11,13,241] 487 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 487 (by decide) ?_
          decide +kernel
        have cut83 : St P [61,31,3,5,7,43] [601,487,307,223,127,11,13,241] 481 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 481 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut81 (coveredCons cut82 (coveredCons cut83 coveredNil))) 55 _ _ 121 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut29 (coveredCons cut45 (coveredCons cut62 (coveredCons cut64 (coveredCons cut67 (coveredCons cut77 (coveredCons cut79 (coveredCons cut84 coveredNil)))))))) 55 _ _ 121 (by decide) ?_
      decide +kernel
    have cut86 : St P [223,127,31,3,5,7,43] [61,11,13,241] 445 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 445 (by decide) ?_
      decide +kernel
    have cut88 : St P [127,31,3,5,7,43] [223,61,11,13,241] 253 → False := by
      have cut87 : St P [307,127,31,3,5,7,43] [223,61,11,13,241] 613 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 613 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut87 coveredNil) 55 _ _ 253 (by decide) ?_
      decide +kernel
    have cut89 : St P [31,3,5,7,43] [223,127,61,11,13,241] 241 → False := by
      refine chunk_sound C _ coveredNil 55 _ _ 241 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut85 (coveredCons cut86 (coveredCons cut88 (coveredCons cut89 coveredNil)))) 55 _ _ 17 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut90 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem supply7 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241] [11,13,223,307] 3 → False := by
  have cut303 : St P [3,5,7,31,43,61,127,241] [11,13,223,307] 9 → False := by
    have cut204 : St P [1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 1201 → False := by
      have cut198 : St P [1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 3865 → False := by
        have cut189 : St P [5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 5323 → False := by
          have cut145 : St P [15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 15583 → False := by
            have cut60 : St P [58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 116641 → False := by
              have cut9 : St P [466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 466567 → False := by
                have cut0 : St P [720763,676147,524287,468421,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [11,13,223,307] 720763 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                  decide +kernel
                have cut1 : St P [676147,524287,468421,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut2 : St P [524287,468421,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut3 : St P [676147,468421,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut6 : St P [676147,524287,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,11,13,223,307] 676147 → False := by
                  have cut4 : St P [1048573,720763,676147,524287,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,11,13,223,307] 1048573 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 1048573 (by decide) ?_
                    decide +kernel
                  have cut5 : St P [676147,524287,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,468421,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut4 (coveredCons cut5 coveredNil)) 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut7 : St P [524287,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut8 : St P [676147,466567,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,468421,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut0 (coveredCons cut1 (coveredCons cut2 (coveredCons cut3 (coveredCons cut6 (coveredCons cut7 (coveredCons cut8 coveredNil))))))) 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut18 : St P [234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,11,13,223,307] 468421 → False := by
                have cut10 : St P [720763,676147,524287,468421,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,11,13,223,307] 720763 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                  decide +kernel
                have cut11 : St P [676147,524287,468421,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,466567,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut12 : St P [524287,468421,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,466567,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut13 : St P [676147,468421,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,466567,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut14 : St P [720763,676147,524287,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,466567,11,13,223,307] 720763 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                  decide +kernel
                have cut15 : St P [676147,524287,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,468421,466567,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut16 : St P [524287,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,466567,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut17 : St P [676147,234211,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,468421,466567,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut10 (coveredCons cut11 (coveredCons cut12 (coveredCons cut13 (coveredCons cut14 (coveredCons cut15 (coveredCons cut16 (coveredCons cut17 coveredNil)))))))) 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut24 : St P [131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,11,13,223,307] 262141 → False := by
                have cut21 : St P [524287,466567,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,11,13,223,307] 524287 → False := by
                  have cut19 : St P [720763,676147,524287,466567,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,11,13,223,307] 720763 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                    decide +kernel
                  have cut20 : St P [676147,524287,466567,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,234211,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut19 (coveredCons cut20 coveredNil)) 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut23 : St P [524287,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,11,13,223,307] 524287 → False := by
                  have cut22 : St P [676147,524287,131071,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut22 coveredNil) 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut21 (coveredCons cut23 coveredNil)) 55 _ _ 262141 (by decide) ?_
                decide +kernel
              have cut29 : St P [466567,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,11,13,223,307] 466567 → False := by
                have cut26 : St P [524287,468421,466567,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,11,13,223,307] 524287 → False := by
                  have cut25 : St P [676147,524287,468421,466567,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut25 coveredNil) 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut27 : St P [676147,524287,466567,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,131071,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut28 : St P [524287,466567,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,131071,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut26 (coveredCons cut27 (coveredCons cut28 coveredNil))) 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut34 : St P [234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,11,13,223,307] 468421 → False := by
                have cut31 : St P [524287,468421,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,11,13,223,307] 524287 → False := by
                  have cut30 : St P [676147,524287,468421,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut30 coveredNil) 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut32 : St P [676147,524287,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,466567,131071,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut33 : St P [524287,234211,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,466567,131071,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut31 (coveredCons cut32 (coveredCons cut33 coveredNil))) 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut39 : St P [117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,11,13,223,307] 117127 → False := by
                have cut36 : St P [524287,466567,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,11,13,223,307] 524287 → False := by
                  have cut35 : St P [676147,524287,466567,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut35 coveredNil) 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut38 : St P [117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,131071,11,13,223,307] 468505 → False := by
                  have cut37 : St P [676147,524287,117127,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,131071,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut37 coveredNil) 55 _ _ 468505 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut36 (coveredCons cut38 coveredNil)) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut53 : St P [131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,11,13,223,307] 131071 → False := by
                have cut44 : St P [466567,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,11,13,223,307] 466567 → False := by
                  have cut41 : St P [524287,468421,466567,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,11,13,223,307] 524287 → False := by
                    have cut40 : St P [676147,524287,468421,466567,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,11,13,223,307] 676147 → False := by
                      refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                      decide +kernel
                    refine chunk_sound C _ (coveredCons cut40 coveredNil) 55 _ _ 524287 (by decide) ?_
                    decide +kernel
                  have cut42 : St P [676147,524287,466567,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,117127,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  have cut43 : St P [524287,466567,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,117127,11,13,223,307] 524287 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut41 (coveredCons cut42 (coveredCons cut43 coveredNil))) 55 _ _ 466567 (by decide) ?_
                  decide +kernel
                have cut49 : St P [234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,117127,11,13,223,307] 468421 → False := by
                  have cut46 : St P [524287,468421,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,117127,11,13,223,307] 524287 → False := by
                    have cut45 : St P [676147,524287,468421,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,117127,11,13,223,307] 676147 → False := by
                      refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                      decide +kernel
                    refine chunk_sound C _ (coveredCons cut45 coveredNil) 55 _ _ 524287 (by decide) ?_
                    decide +kernel
                  have cut47 : St P [676147,524287,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,466567,117127,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  have cut48 : St P [524287,234211,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,468421,466567,117127,11,13,223,307] 524287 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut46 (coveredCons cut47 (coveredCons cut48 coveredNil))) 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut51 : St P [466567,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,117127,11,13,223,307] 466567 → False := by
                  have cut50 : St P [676147,524287,466567,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,117127,11,13,223,307] 676147 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut50 coveredNil) 55 _ _ 466567 (by decide) ?_
                  decide +kernel
                have cut52 : St P [524287,131071,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,117127,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut44 (coveredCons cut49 (coveredCons cut51 (coveredCons cut52 coveredNil)))) 55 _ _ 131071 (by decide) ?_
                decide +kernel
              have cut54 : St P [468421,466567,234211,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut55 : St P [466567,234211,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,131071,117127,11,13,223,307] 466567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut56 : St P [468421,234211,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,117127,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut57 : St P [234211,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,466567,131071,117127,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut58 : St P [466567,58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,117127,11,13,223,307] 466567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut59 : St P [58321,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,131071,117127,11,13,223,307] 466561 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466561 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut9 (coveredCons cut18 (coveredCons cut24 (coveredCons cut29 (coveredCons cut34 (coveredCons cut39 (coveredCons cut53 (coveredCons cut54 (coveredCons cut55 (coveredCons cut56 (coveredCons cut57 (coveredCons cut58 (coveredCons cut59 coveredNil))))))))))))) 55 _ _ 116641 (by decide) ?_
              decide +kernel
            have cut97 : St P [38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,11,13,223,307] 76861 → False := by
              have cut62 : St P [493567,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,11,13,223,307] 493567 → False := by
                have cut61 : St P [676147,524287,493567,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut61 coveredNil) 55 _ _ 493567 (by decide) ?_
                decide +kernel
              have cut67 : St P [468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,58321,11,13,223,307] 468421 → False := by
                have cut63 : St P [720763,676147,524287,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,58321,11,13,223,307] 720763 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                  decide +kernel
                have cut64 : St P [676147,524287,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [720763,493567,58321,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut65 : St P [720763,524287,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,493567,58321,11,13,223,307] 720763 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 720763 (by decide) ?_
                  decide +kernel
                have cut66 : St P [676147,468421,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,58321,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut63 (coveredCons cut64 (coveredCons cut65 (coveredCons cut66 coveredNil)))) 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut72 : St P [234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,58321,11,13,223,307] 468421 → False := by
                have cut68 : St P [524287,493567,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut69 : St P [676147,524287,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,468421,58321,11,13,223,307] 676147 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 676147 (by decide) ?_
                  decide +kernel
                have cut70 : St P [524287,234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [676147,493567,468421,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut71 : St P [234211,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,468421,58321,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut68 (coveredCons cut69 (coveredCons cut70 (coveredCons cut71 coveredNil)))) 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut73 : St P [493567,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,58321,11,13,223,307] 493567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                decide +kernel
              have cut74 : St P [524287,131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,234211,58321,11,13,223,307] 524287 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                decide +kernel
              have cut75 : St P [131071,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,234211,58321,11,13,223,307] 524281 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 524281 (by decide) ?_
                decide +kernel
              have cut84 : St P [117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,58321,11,13,223,307] 117127 → False := by
                have cut76 : St P [493567,468421,234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut77 : St P [524287,468421,234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,131071,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut78 : St P [468421,234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,131071,58321,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut79 : St P [493567,234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,131071,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut80 : St P [524287,234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,468421,131071,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut81 : St P [234211,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,468421,131071,58321,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut82 : St P [493567,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut83 : St P [524287,117127,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,234211,131071,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut76 (coveredCons cut77 (coveredCons cut78 (coveredCons cut79 (coveredCons cut80 (coveredCons cut81 (coveredCons cut82 (coveredCons cut83 coveredNil)))))))) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut93 : St P [131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,11,13,223,307] 131071 → False := by
                have cut85 : St P [493567,468421,234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut86 : St P [524287,468421,234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,117127,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut87 : St P [468421,234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,117127,58321,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut88 : St P [493567,234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,117127,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut89 : St P [524287,234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,468421,117127,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                have cut90 : St P [234211,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [524287,493567,468421,117127,58321,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut91 : St P [493567,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,117127,58321,11,13,223,307] 493567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 493567 (by decide) ?_
                  decide +kernel
                have cut92 : St P [524287,131071,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,234211,117127,58321,11,13,223,307] 524287 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524287 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut85 (coveredCons cut86 (coveredCons cut87 (coveredCons cut88 (coveredCons cut89 (coveredCons cut90 (coveredCons cut91 (coveredCons cut92 coveredNil)))))))) 55 _ _ 131071 (by decide) ?_
                decide +kernel
              have cut94 : St P [468421,234211,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,58321,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut95 : St P [234211,38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,131071,117127,58321,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut96 : St P [38431,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,117127,58321,11,13,223,307] 307441 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 307441 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut62 (coveredCons cut67 (coveredCons cut72 (coveredCons cut73 (coveredCons cut74 (coveredCons cut75 (coveredCons cut84 (coveredCons cut93 (coveredCons cut94 (coveredCons cut95 (coveredCons cut96 coveredNil))))))))))) 55 _ _ 76861 (by decide) ?_
              decide +kernel
            have cut127 : St P [16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,11,13,223,307] 32761 → False := by
              have cut108 : St P [117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,11,13,223,307] 117127 → False := by
                have cut98 : St P [468421,466567,234211,131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut99 : St P [466567,234211,131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,38431,11,13,223,307] 466567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                  decide +kernel
                have cut100 : St P [468421,234211,131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,38431,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut101 : St P [234211,131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,466567,38431,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut102 : St P [466567,131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,38431,11,13,223,307] 466567 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                  decide +kernel
                have cut103 : St P [131071,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,234211,38431,11,13,223,307] 524281 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 524281 (by decide) ?_
                  decide +kernel
                have cut105 : St P [466567,234211,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,38431,11,13,223,307] 466567 → False := by
                  have cut104 : St P [468421,466567,234211,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,38431,11,13,223,307] 468421 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut104 coveredNil) 55 _ _ 466567 (by decide) ?_
                  decide +kernel
                have cut106 : St P [234211,117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,38431,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                have cut107 : St P [117127,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,38431,11,13,223,307] 234253 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 234253 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut98 (coveredCons cut99 (coveredCons cut100 (coveredCons cut101 (coveredCons cut102 (coveredCons cut103 (coveredCons cut105 (coveredCons cut106 (coveredCons cut107 coveredNil))))))))) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut110 : St P [466567,234211,131071,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,38431,11,13,223,307] 466567 → False := by
                have cut109 : St P [468421,466567,234211,131071,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,38431,11,13,223,307] 468421 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut109 coveredNil) 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut111 : St P [234211,131071,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,117127,38431,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut112 : St P [131071,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,117127,38431,11,13,223,307] 262141 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 262141 (by decide) ?_
                decide +kernel
              have cut113 : St P [466567,234211,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,38431,11,13,223,307] 466567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut114 : St P [234211,58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,131071,117127,38431,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              have cut115 : St P [58321,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [234211,131071,117127,38431,11,13,223,307] 466561 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466561 (by decide) ?_
                decide +kernel
              have cut126 : St P [16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,11,13,223,307] 65521 → False := by
                have cut120 : St P [131071,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,11,13,223,307] 131071 → False := by
                  have cut118 : St P [234211,131071,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,11,13,223,307] 468421 → False := by
                    have cut116 : St P [468421,234211,131071,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,58321,38431,11,13,223,307] 468421 → False := by
                      refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                      decide +kernel
                    have cut117 : St P [234211,131071,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,468421,58321,38431,11,13,223,307] 468421 → False := by
                      refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                      decide +kernel
                    refine chunk_sound C _ (coveredCons cut116 (coveredCons cut117 coveredNil)) 55 _ _ 468421 (by decide) ?_
                    decide +kernel
                  have cut119 : St P [131071,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,234211,58321,38431,11,13,223,307] 524281 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 524281 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut118 (coveredCons cut119 coveredNil)) 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                have cut123 : St P [117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,58321,38431,11,13,223,307] 117127 → False := by
                  have cut121 : St P [468421,234211,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,131071,58321,38431,11,13,223,307] 468421 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                    decide +kernel
                  have cut122 : St P [234211,117127,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [468421,131071,58321,38431,11,13,223,307] 468421 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut121 (coveredCons cut122 coveredNil)) 55 _ _ 117127 (by decide) ?_
                  decide +kernel
                have cut125 : St P [234211,131071,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,38431,11,13,223,307] 468421 → False := by
                  have cut124 : St P [468421,234211,131071,16381,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [493567,117127,58321,38431,11,13,223,307] 468421 → False := by
                    refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                    decide +kernel
                  refine chunk_sound C _ (coveredCons cut124 coveredNil) 55 _ _ 468421 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut120 (coveredCons cut123 (coveredCons cut125 coveredNil))) 55 _ _ 65521 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut108 (coveredCons cut110 (coveredCons cut111 (coveredCons cut112 (coveredCons cut113 (coveredCons cut114 (coveredCons cut115 (coveredCons cut126 coveredNil)))))))) 55 _ _ 32761 (by decide) ?_
              decide +kernel
            have cut129 : St P [131071,117127,58321,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,11,13,223,307] 131071 → False := by
              have cut128 : St P [466567,262111,234211,131071,117127,58321,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,11,13,223,307] 466567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut128 coveredNil) 55 _ _ 131071 (by decide) ?_
              decide +kernel
            have cut130 : St P [117127,58321,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,16381,11,13,223,307] 117127 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 117127 (by decide) ?_
              decide +kernel
            have cut131 : St P [131071,58321,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,16381,11,13,223,307] 131071 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
              decide +kernel
            have cut132 : St P [58321,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,16381,11,13,223,307] 116641 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 116641 (by decide) ?_
              decide +kernel
            have cut134 : St P [117127,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,16381,11,13,223,307] 117127 → False := by
              have cut133 : St P [131071,117127,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,16381,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut133 coveredNil) 55 _ _ 117127 (by decide) ?_
              decide +kernel
            have cut136 : St P [38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,16381,11,13,223,307] 76861 → False := by
              have cut135 : St P [131071,38431,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,16381,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut135 coveredNil) 55 _ _ 76861 (by decide) ?_
              decide +kernel
            have cut144 : St P [15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,16381,11,13,223,307] 31165 → False := by
              have cut137 : St P [131071,117127,58321,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,16381,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              have cut138 : St P [117127,58321,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,38431,16381,11,13,223,307] 117127 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut139 : St P [131071,58321,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,38431,16381,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              have cut140 : St P [58321,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,38431,16381,11,13,223,307] 116641 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 116641 (by decide) ?_
                decide +kernel
              have cut142 : St P [117127,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,16381,11,13,223,307] 117127 → False := by
                have cut141 : St P [131071,117127,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,16381,11,13,223,307] 131071 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut141 coveredNil) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut143 : St P [131071,15583,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,58321,38431,16381,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut137 (coveredCons cut138 (coveredCons cut139 (coveredCons cut140 (coveredCons cut142 (coveredCons cut143 coveredNil)))))) 55 _ _ 31165 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut60 (coveredCons cut97 (coveredCons cut127 (coveredCons cut129 (coveredCons cut130 (coveredCons cut131 (coveredCons cut132 (coveredCons cut134 (coveredCons cut136 (coveredCons cut144 coveredNil)))))))))) 55 _ _ 15583 (by decide) ?_
            decide +kernel
          have cut169 : St P [16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,11,13,223,307] 32761 → False := by
            have cut148 : St P [117127,85711,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,11,13,223,307] 117127 → False := by
              have cut146 : St P [466567,234211,131071,117127,85711,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,11,13,223,307] 466567 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 466567 (by decide) ?_
                decide +kernel
              have cut147 : St P [234211,131071,117127,85711,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [466567,15583,11,13,223,307] 468421 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 468421 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut146 (coveredCons cut147 coveredNil)) 55 _ _ 117127 (by decide) ?_
              decide +kernel
            have cut149 : St P [85711,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,15583,11,13,223,307] 85711 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
              decide +kernel
            have cut150 : St P [131071,117127,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,15583,11,13,223,307] 131071 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
              decide +kernel
            have cut151 : St P [117127,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,85711,15583,11,13,223,307] 117127 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 117127 (by decide) ?_
              decide +kernel
            have cut152 : St P [131071,58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,85711,15583,11,13,223,307] 131071 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
              decide +kernel
            have cut153 : St P [58321,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [131071,117127,85711,15583,11,13,223,307] 233281 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 233281 (by decide) ?_
              decide +kernel
            have cut154 : St P [85711,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,15583,11,13,223,307] 85711 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
              decide +kernel
            have cut158 : St P [38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,15583,11,13,223,307] 76861 → False := by
              have cut156 : St P [117127,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,15583,11,13,223,307] 117127 → False := by
                have cut155 : St P [131071,117127,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,15583,11,13,223,307] 131071 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut155 coveredNil) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut157 : St P [131071,38431,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,85711,58321,15583,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut156 (coveredCons cut157 coveredNil)) 55 _ _ 76861 (by decide) ?_
              decide +kernel
            have cut163 : St P [58321,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,15583,11,13,223,307] 58321 → False := by
              have cut160 : St P [85711,58321,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,15583,11,13,223,307] 85711 → False := by
                have cut159 : St P [117127,85711,58321,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,15583,11,13,223,307] 117127 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 117127 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut159 coveredNil) 55 _ _ 85711 (by decide) ?_
                decide +kernel
              have cut161 : St P [131071,117127,58321,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,38431,15583,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              have cut162 : St P [58321,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,85711,38431,15583,11,13,223,307] 116641 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 116641 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut160 (coveredCons cut161 (coveredCons cut162 coveredNil))) 55 _ _ 58321 (by decide) ?_
              decide +kernel
            have cut168 : St P [16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,15583,11,13,223,307] 65521 → False := by
              have cut164 : St P [85711,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,15583,11,13,223,307] 85711 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
                decide +kernel
              have cut166 : St P [117127,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,38431,15583,11,13,223,307] 117127 → False := by
                have cut165 : St P [131071,117127,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,38431,15583,11,13,223,307] 131071 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut165 coveredNil) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut167 : St P [131071,16381,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,85711,58321,38431,15583,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut164 (coveredCons cut166 (coveredCons cut167 coveredNil))) 55 _ _ 65521 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut148 (coveredCons cut149 (coveredCons cut150 (coveredCons cut151 (coveredCons cut152 (coveredCons cut153 (coveredCons cut154 (coveredCons cut158 (coveredCons cut163 (coveredCons cut168 coveredNil)))))))))) 55 _ _ 32761 (by decide) ?_
            decide +kernel
          have cut179 : St P [38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,11,13,223,307] 38431 → False := by
            have cut175 : St P [58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,11,13,223,307] 58321 → False := by
              have cut171 : St P [117127,85711,58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,11,13,223,307] 117127 → False := by
                have cut170 : St P [131071,117127,85711,58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,11,13,223,307] 131071 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut170 coveredNil) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              have cut172 : St P [85711,58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [117127,16381,15583,11,13,223,307] 85711 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
                decide +kernel
              have cut174 : St P [117127,58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,16381,15583,11,13,223,307] 117127 → False := by
                have cut173 : St P [131071,117127,58321,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,16381,15583,11,13,223,307] 131071 → False := by
                  refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                  decide +kernel
                refine chunk_sound C _ (coveredCons cut173 coveredNil) 55 _ _ 117127 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut171 (coveredCons cut172 (coveredCons cut174 coveredNil))) 55 _ _ 58321 (by decide) ?_
              decide +kernel
            have cut176 : St P [117127,85711,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,16381,15583,11,13,223,307] 117127 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 117127 (by decide) ?_
              decide +kernel
            have cut178 : St P [38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,16381,15583,11,13,223,307] 76861 → False := by
              have cut177 : St P [131071,117127,38431,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,16381,15583,11,13,223,307] 131071 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 131071 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut177 coveredNil) 55 _ _ 76861 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut175 (coveredCons cut176 (coveredCons cut178 coveredNil))) 55 _ _ 38431 (by decide) ?_
            decide +kernel
          have cut180 : St P [85711,58321,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,16381,15583,11,13,223,307] 85711 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
            decide +kernel
          have cut181 : St P [58321,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,38431,16381,15583,11,13,223,307] 116641 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 116641 (by decide) ?_
            decide +kernel
          have cut182 : St P [85711,8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,38431,16381,15583,11,13,223,307] 85711 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 85711 (by decide) ?_
            decide +kernel
          have cut183 : St P [8191,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [85711,58321,38431,16381,15583,11,13,223,307] 65521 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 65521 (by decide) ?_
            decide +kernel
          have cut184 : St P [38431,15583,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [8191,11,13,223,307] 38431 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 38431 (by decide) ?_
            decide +kernel
          have cut185 : St P [15583,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,8191,11,13,223,307] 31165 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 31165 (by decide) ?_
            decide +kernel
          have cut187 : St P [38431,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,8191,11,13,223,307] 38431 → False := by
            have cut186 : St P [38431,5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [58321,15583,8191,11,13,223,307] 76861 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 76861 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut186 coveredNil) 55 _ _ 38431 (by decide) ?_
            decide +kernel
          have cut188 : St P [5323,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,15583,8191,11,13,223,307] 42577 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 42577 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut145 (coveredCons cut169 (coveredCons cut179 (coveredCons cut180 (coveredCons cut181 (coveredCons cut182 (coveredCons cut183 (coveredCons cut184 (coveredCons cut185 (coveredCons cut187 (coveredCons cut188 coveredNil))))))))))) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut190 : St P [38431,16381,15583,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [5323,11,13,223,307] 38431 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 38431 (by decide) ?_
          decide +kernel
        have cut191 : St P [16381,15583,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,5323,11,13,223,307] 32761 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 32761 (by decide) ?_
          decide +kernel
        have cut192 : St P [15583,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,5323,11,13,223,307] 15583 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 15583 (by decide) ?_
          decide +kernel
        have cut193 : St P [38431,16381,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,5323,11,13,223,307] 38431 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 38431 (by decide) ?_
          decide +kernel
        have cut194 : St P [16381,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [38431,15583,5323,11,13,223,307] 32761 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 32761 (by decide) ?_
          decide +kernel
        have cut196 : St P [8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,5323,11,13,223,307] 16381 → False := by
          have cut195 : St P [38431,8191,1933,1201,967,601,487,3,5,7,31,43,61,127,241] [16381,15583,5323,11,13,223,307] 38431 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 38431 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut195 coveredNil) 55 _ _ 16381 (by decide) ?_
          decide +kernel
        have cut197 : St P [1933,1201,967,601,487,3,5,7,31,43,61,127,241] [8191,5323,11,13,223,307] 15457 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 15457 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut189 (coveredCons cut190 (coveredCons cut191 (coveredCons cut192 (coveredCons cut193 (coveredCons cut194 (coveredCons cut196 (coveredCons cut197 coveredNil)))))))) 55 _ _ 3865 (by decide) ?_
        decide +kernel
      have cut199 : St P [15583,8191,5323,1201,967,601,487,3,5,7,31,43,61,127,241] [1933,11,13,223,307] 15583 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15583 (by decide) ?_
        decide +kernel
      have cut200 : St P [8191,5323,1201,967,601,487,3,5,7,31,43,61,127,241] [15583,1933,11,13,223,307] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      have cut201 : St P [5323,1201,967,601,487,3,5,7,31,43,61,127,241] [8191,1933,11,13,223,307] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut203 : St P [8191,1201,967,601,487,3,5,7,31,43,61,127,241] [5323,1933,11,13,223,307] 8191 → False := by
        have cut202 : St P [15583,8191,1201,967,601,487,3,5,7,31,43,61,127,241] [5323,1933,11,13,223,307] 15583 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 15583 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut202 coveredNil) 55 _ _ 8191 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut198 (coveredCons cut199 (coveredCons cut200 (coveredCons cut201 (coveredCons cut203 coveredNil))))) 55 _ _ 1201 (by decide) ?_
      decide +kernel
    have cut208 : St P [1933,967,601,487,3,5,7,31,43,61,127,241] [1201,11,13,223,307] 3865 → False := by
      have cut206 : St P [8191,5323,1933,967,601,487,3,5,7,31,43,61,127,241] [1201,11,13,223,307] 8191 → False := by
        have cut205 : St P [15583,8191,5323,1933,967,601,487,3,5,7,31,43,61,127,241] [1201,11,13,223,307] 15583 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 15583 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut205 coveredNil) 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut207 : St P [8191,1933,967,601,487,3,5,7,31,43,61,127,241] [5323,1201,11,13,223,307] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut206 (coveredCons cut207 coveredNil)) 55 _ _ 3865 (by decide) ?_
      decide +kernel
    have cut211 : St P [967,601,487,3,5,7,31,43,61,127,241] [1933,1201,11,13,223,307] 3865 → False := by
      have cut209 : St P [8191,5323,967,601,487,3,5,7,31,43,61,127,241] [1933,1201,11,13,223,307] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut210 : St P [8191,967,601,487,3,5,7,31,43,61,127,241] [5323,1933,1201,11,13,223,307] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut209 (coveredCons cut210 coveredNil)) 55 _ _ 3865 (by decide) ?_
      decide +kernel
    have cut213 : St P [601,487,3,5,7,31,43,61,127,241] [967,11,13,223,307] 1201 → False := by
      have cut212 : St P [1201,601,487,3,5,7,31,43,61,127,241] [967,11,13,223,307] 4801 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4801 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut212 coveredNil) 55 _ _ 1201 (by decide) ?_
      decide +kernel
    have cut246 : St P [487,3,5,7,31,43,61,127,241] [601,11,13,223,307] 487 → False := by
      have cut215 : St P [5323,1933,1231,967,487,3,5,7,31,43,61,127,241] [601,11,13,223,307] 5323 → False := by
        have cut214 : St P [8191,5323,1933,1231,967,487,3,5,7,31,43,61,127,241] [5503,601,11,13,223,307] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut214 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut217 : St P [1933,1231,967,487,3,5,7,31,43,61,127,241] [5323,601,11,13,223,307] 3865 → False := by
        have cut216 : St P [8191,1933,1231,967,487,3,5,7,31,43,61,127,241] [5503,5323,601,11,13,223,307] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut216 coveredNil) 55 _ _ 3865 (by decide) ?_
        decide +kernel
      have cut218 : St P [5323,1231,967,487,3,5,7,31,43,61,127,241] [1933,601,11,13,223,307] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut219 : St P [1231,967,487,3,5,7,31,43,61,127,241] [5323,1933,601,11,13,223,307] 4921 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4921 (by decide) ?_
        decide +kernel
      have cut224 : St P [1693,967,487,3,5,7,31,43,61,127,241] [1231,601,11,13,223,307] 1693 → False := by
        have cut221 : St P [5323,1933,1693,967,487,3,5,7,31,43,61,127,241] [1231,601,11,13,223,307] 5323 → False := by
          have cut220 : St P [8191,5323,1933,1693,967,487,3,5,7,31,43,61,127,241] [5503,1231,601,11,13,223,307] 8191 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut220 coveredNil) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut222 : St P [1933,1693,967,487,3,5,7,31,43,61,127,241] [5323,1231,601,11,13,223,307] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut223 : St P [5323,1693,967,487,3,5,7,31,43,61,127,241] [1933,1231,601,11,13,223,307] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut221 (coveredCons cut222 (coveredCons cut223 coveredNil))) 55 _ _ 1693 (by decide) ?_
        decide +kernel
      have cut228 : St P [1777,967,487,3,5,7,31,43,61,127,241] [1693,1231,601,11,13,223,307] 1777 → False := by
        have cut226 : St P [1933,1777,967,487,3,5,7,31,43,61,127,241] [1693,1231,601,11,13,223,307] 3865 → False := by
          have cut225 : St P [5323,1933,1777,967,487,3,5,7,31,43,61,127,241] [1693,1231,601,11,13,223,307] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut225 coveredNil) 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut227 : St P [5323,1777,967,487,3,5,7,31,43,61,127,241] [1933,1693,1231,601,11,13,223,307] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut226 (coveredCons cut227 coveredNil)) 55 _ _ 1777 (by decide) ?_
        decide +kernel
      have cut239 : St P [967,487,3,5,7,31,43,61,127,241] [1777,1693,1231,601,11,13,223,307] 1933 → False := by
        have cut230 : St P [3373,1933,967,487,3,5,7,31,43,61,127,241] [1777,1693,1231,601,11,13,223,307] 3373 → False := by
          have cut229 : St P [5323,3373,1933,967,487,3,5,7,31,43,61,127,241] [1777,1693,1231,601,11,13,223,307] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut229 coveredNil) 55 _ _ 3373 (by decide) ?_
          decide +kernel
        have cut232 : St P [3583,1933,967,487,3,5,7,31,43,61,127,241] [3373,1777,1693,1231,601,11,13,223,307] 3583 → False := by
          have cut231 : St P [5323,3583,1933,967,487,3,5,7,31,43,61,127,241] [3373,1777,1693,1231,601,11,13,223,307] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut231 coveredNil) 55 _ _ 3583 (by decide) ?_
          decide +kernel
        have cut233 : St P [5323,1933,967,487,3,5,7,31,43,61,127,241] [5503,3583,3373,1777,1693,1231,601,11,13,223,307] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut234 : St P [1933,967,487,3,5,7,31,43,61,127,241] [5323,3583,3373,1777,1693,1231,601,11,13,223,307] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut235 : St P [3373,967,487,3,5,7,31,43,61,127,241] [1933,1777,1693,1231,601,11,13,223,307] 3373 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3373 (by decide) ?_
          decide +kernel
        have cut236 : St P [3583,967,487,3,5,7,31,43,61,127,241] [3373,1933,1777,1693,1231,601,11,13,223,307] 3583 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3583 (by decide) ?_
          decide +kernel
        have cut237 : St P [5323,967,487,3,5,7,31,43,61,127,241] [3583,3373,1933,1777,1693,1231,601,11,13,223,307] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut238 : St P [967,487,3,5,7,31,43,61,127,241] [5323,3583,3373,1933,1777,1693,1231,601,11,13,223,307] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut230 (coveredCons cut232 (coveredCons cut233 (coveredCons cut234 (coveredCons cut235 (coveredCons cut236 (coveredCons cut237 (coveredCons cut238 coveredNil)))))))) 55 _ _ 1933 (by decide) ?_
        decide +kernel
      have cut240 : St P [1231,487,3,5,7,31,43,61,127,241] [967,601,11,13,223,307] 4921 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4921 (by decide) ?_
        decide +kernel
      have cut241 : St P [1693,487,3,5,7,31,43,61,127,241] [1231,967,601,11,13,223,307] 3385 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 3385 (by decide) ?_
        decide +kernel
      have cut242 : St P [1777,487,3,5,7,31,43,61,127,241] [1693,1231,967,601,11,13,223,307] 3553 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 3553 (by decide) ?_
        decide +kernel
      have cut245 : St P [487,3,5,7,31,43,61,127,241] [1777,1693,1231,967,601,11,13,223,307] 1945 → False := by
        have cut243 : St P [3583,487,3,5,7,31,43,61,127,241] [3373,1777,1693,1231,967,601,11,13,223,307] 3583 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3583 (by decide) ?_
          decide +kernel
        have cut244 : St P [487,3,5,7,31,43,61,127,241] [3583,3373,1777,1693,1231,967,601,11,13,223,307] 1945 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1945 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut243 (coveredCons cut244 coveredNil)) 55 _ _ 1945 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut215 (coveredCons cut217 (coveredCons cut218 (coveredCons cut219 (coveredCons cut224 (coveredCons cut228 (coveredCons cut239 (coveredCons cut240 (coveredCons cut241 (coveredCons cut242 (coveredCons cut245 coveredNil))))))))))) 55 _ _ 487 (by decide) ?_
      decide +kernel
    have cut302 : St P [3,5,7,31,43,61,127,241] [487,11,13,223,307] 257 → False := by
      have cut247 : St P [1951,1933,1201,967,601,3,5,7,31,43,61,127,241] [487,11,13,223,307] 3901 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
        decide +kernel
      have cut249 : St P [1933,1201,967,601,3,5,7,31,43,61,127,241] [1951,487,11,13,223,307] 1933 → False := by
        have cut248 : St P [1933,1201,967,601,3,5,7,31,43,61,127,241] [2683,1951,487,11,13,223,307] 1933 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut248 coveredNil) 55 _ _ 1933 (by decide) ?_
        decide +kernel
      have cut250 : St P [1951,1201,967,601,3,5,7,31,43,61,127,241] [1933,487,11,13,223,307] 1951 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 1951 (by decide) ?_
        decide +kernel
      have cut251 : St P [1201,967,601,3,5,7,31,43,61,127,241] [1951,1933,487,11,13,223,307] 2401 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 2401 (by decide) ?_
        decide +kernel
      have cut255 : St P [967,601,3,5,7,31,43,61,127,241] [1201,487,11,13,223,307] 1933 → False := by
        have cut252 : St P [1951,1933,967,601,3,5,7,31,43,61,127,241] [1201,487,11,13,223,307] 3901 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
          decide +kernel
        have cut253 : St P [1933,967,601,3,5,7,31,43,61,127,241] [1951,1201,487,11,13,223,307] 1933 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
          decide +kernel
        have cut254 : St P [967,601,3,5,7,31,43,61,127,241] [1951,1933,1201,487,11,13,223,307] 1933 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut252 (coveredCons cut253 (coveredCons cut254 coveredNil))) 55 _ _ 1933 (by decide) ?_
        decide +kernel
      have cut258 : St P [601,3,5,7,31,43,61,127,241] [967,487,11,13,223,307] 1201 → False := by
        have cut256 : St P [1201,601,3,5,7,31,43,61,127,241] [1951,967,487,11,13,223,307] 2401 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2401 (by decide) ?_
          decide +kernel
        have cut257 : St P [601,3,5,7,31,43,61,127,241] [1951,1201,967,487,11,13,223,307] 2401 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2401 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut256 (coveredCons cut257 coveredNil)) 55 _ _ 1201 (by decide) ?_
        decide +kernel
      have cut262 : St P [853,3,5,7,31,43,61,127,241] [601,487,11,13,223,307] 853 → False := by
        have cut260 : St P [1933,967,853,3,5,7,31,43,61,127,241] [601,487,11,13,223,307] 3865 → False := by
          have cut259 : St P [5323,1933,967,853,3,5,7,31,43,61,127,241] [601,487,11,13,223,307] 5323 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut259 coveredNil) 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut261 : St P [5323,967,853,3,5,7,31,43,61,127,241] [1933,601,487,11,13,223,307] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut260 (coveredCons cut261 coveredNil)) 55 _ _ 853 (by decide) ?_
        decide +kernel
      have cut301 : St P [3,5,7,31,43,61,127,241] [853,601,487,11,13,223,307] 513 → False := by
        have cut263 : St P [1951,1933,1231,967,3,5,7,31,43,61,127,241] [853,601,487,11,13,223,307] 3901 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
          decide +kernel
        have cut264 : St P [2683,1933,1231,967,3,5,7,31,43,61,127,241] [1951,853,601,487,11,13,223,307] 2683 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
          decide +kernel
        have cut265 : St P [1933,1231,967,3,5,7,31,43,61,127,241] [2683,1951,853,601,487,11,13,223,307] 3865 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
          decide +kernel
        have cut266 : St P [1951,1231,967,3,5,7,31,43,61,127,241] [1933,853,601,487,11,13,223,307] 3901 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
          decide +kernel
        have cut267 : St P [2683,1231,967,3,5,7,31,43,61,127,241] [1951,1933,853,601,487,11,13,223,307] 2683 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
          decide +kernel
        have cut268 : St P [1231,967,3,5,7,31,43,61,127,241] [2683,1951,1933,853,601,487,11,13,223,307] 2461 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2461 (by decide) ?_
          decide +kernel
        have cut295 : St P [967,3,5,7,31,43,61,127,241] [1231,853,601,487,11,13,223,307] 967 → False := by
          have cut269 : St P [1951,1933,1693,967,3,5,7,31,43,61,127,241] [1231,853,601,487,11,13,223,307] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut270 : St P [2683,1933,1693,967,3,5,7,31,43,61,127,241] [1951,1231,853,601,487,11,13,223,307] 2683 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
            decide +kernel
          have cut271 : St P [1933,1693,967,3,5,7,31,43,61,127,241] [2683,1951,1231,853,601,487,11,13,223,307] 3865 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3865 (by decide) ?_
            decide +kernel
          have cut272 : St P [1951,1693,967,3,5,7,31,43,61,127,241] [1933,1231,853,601,487,11,13,223,307] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut274 : St P [1693,967,3,5,7,31,43,61,127,241] [1951,1933,1231,853,601,487,11,13,223,307] 1693 → False := by
            have cut273 : St P [2683,1693,967,3,5,7,31,43,61,127,241] [1951,1933,1231,853,601,487,11,13,223,307] 2683 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut273 coveredNil) 55 _ _ 1693 (by decide) ?_
            decide +kernel
          have cut275 : St P [1951,1933,1777,967,3,5,7,31,43,61,127,241] [1693,1231,853,601,487,11,13,223,307] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut277 : St P [1933,1777,967,3,5,7,31,43,61,127,241] [1951,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
            have cut276 : St P [2683,1933,1777,967,3,5,7,31,43,61,127,241] [1951,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut276 coveredNil) 55 _ _ 1933 (by decide) ?_
            decide +kernel
          have cut280 : St P [1777,967,3,5,7,31,43,61,127,241] [1933,1693,1231,853,601,487,11,13,223,307] 1777 → False := by
            have cut279 : St P [1777,967,3,5,7,31,43,61,127,241] [1951,1933,1693,1231,853,601,487,11,13,223,307] 1777 → False := by
              have cut278 : St P [2683,1777,967,3,5,7,31,43,61,127,241] [1951,1933,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut278 coveredNil) 55 _ _ 1777 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut279 coveredNil) 55 _ _ 1777 (by decide) ?_
            decide +kernel
          have cut281 : St P [3373,1951,1933,967,3,5,7,31,43,61,127,241] [1777,1693,1231,853,601,487,11,13,223,307] 3373 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3373 (by decide) ?_
            decide +kernel
          have cut282 : St P [3583,1951,1933,967,3,5,7,31,43,61,127,241] [3373,1777,1693,1231,853,601,487,11,13,223,307] 3583 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3583 (by decide) ?_
            decide +kernel
          have cut283 : St P [1951,1933,967,3,5,7,31,43,61,127,241] [3583,3373,1777,1693,1231,853,601,487,11,13,223,307] 3901 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 3901 (by decide) ?_
            decide +kernel
          have cut288 : St P [1933,967,3,5,7,31,43,61,127,241] [1951,1777,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
            have cut285 : St P [2683,1933,967,3,5,7,31,43,61,127,241] [3373,1951,1777,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
              have cut284 : St P [2683,1933,967,3,5,7,31,43,61,127,241] [3583,3373,1951,1777,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut284 coveredNil) 55 _ _ 2683 (by decide) ?_
              decide +kernel
            have cut287 : St P [1933,967,3,5,7,31,43,61,127,241] [2683,1951,1777,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
              have cut286 : St P [1933,967,3,5,7,31,43,61,127,241] [3583,3373,2683,1951,1777,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut286 coveredNil) 55 _ _ 1933 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut285 (coveredCons cut287 coveredNil)) 55 _ _ 1933 (by decide) ?_
            decide +kernel
          have cut294 : St P [967,3,5,7,31,43,61,127,241] [1933,1777,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
            have cut290 : St P [1951,967,3,5,7,31,43,61,127,241] [1933,1777,1693,1231,853,601,487,11,13,223,307] 1951 → False := by
              have cut289 : St P [1951,967,3,5,7,31,43,61,127,241] [3583,3373,1933,1777,1693,1231,853,601,487,11,13,223,307] 1951 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 1951 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut289 coveredNil) 55 _ _ 1951 (by decide) ?_
              decide +kernel
            have cut292 : St P [2683,967,3,5,7,31,43,61,127,241] [1951,1933,1777,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
              have cut291 : St P [2683,967,3,5,7,31,43,61,127,241] [3583,3373,1951,1933,1777,1693,1231,853,601,487,11,13,223,307] 2683 → False := by
                refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
                decide +kernel
              refine chunk_sound C _ (coveredCons cut291 coveredNil) 55 _ _ 2683 (by decide) ?_
              decide +kernel
            have cut293 : St P [967,3,5,7,31,43,61,127,241] [3373,2683,1951,1933,1777,1693,1231,853,601,487,11,13,223,307] 1933 → False := by
              refine chunk_sound C _ coveredNil 55 _ _ 1933 (by decide) ?_
              decide +kernel
            refine chunk_sound C _ (coveredCons cut290 (coveredCons cut292 (coveredCons cut293 coveredNil))) 55 _ _ 1933 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut269 (coveredCons cut270 (coveredCons cut271 (coveredCons cut272 (coveredCons cut274 (coveredCons cut275 (coveredCons cut277 (coveredCons cut280 (coveredCons cut281 (coveredCons cut282 (coveredCons cut283 (coveredCons cut288 (coveredCons cut294 coveredNil))))))))))))) 55 _ _ 967 (by decide) ?_
          decide +kernel
        have cut296 : St P [1231,3,5,7,31,43,61,127,241] [967,853,601,487,11,13,223,307] 1231 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1231 (by decide) ?_
          decide +kernel
        have cut297 : St P [1693,3,5,7,31,43,61,127,241] [1231,967,853,601,487,11,13,223,307] 1693 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1693 (by decide) ?_
          decide +kernel
        have cut298 : St P [1777,3,5,7,31,43,61,127,241] [1693,1231,967,853,601,487,11,13,223,307] 1777 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1777 (by decide) ?_
          decide +kernel
        have cut299 : St P [1951,3,5,7,31,43,61,127,241] [1777,1693,1231,967,853,601,487,11,13,223,307] 1951 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 1951 (by decide) ?_
          decide +kernel
        have cut300 : St P [3,5,7,31,43,61,127,241] [1951,1777,1693,1231,967,853,601,487,11,13,223,307] 2049 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 2049 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut263 (coveredCons cut264 (coveredCons cut265 (coveredCons cut266 (coveredCons cut267 (coveredCons cut268 (coveredCons cut295 (coveredCons cut296 (coveredCons cut297 (coveredCons cut298 (coveredCons cut299 (coveredCons cut300 coveredNil)))))))))))) 55 _ _ 513 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut247 (coveredCons cut249 (coveredCons cut250 (coveredCons cut251 (coveredCons cut255 (coveredCons cut258 (coveredCons cut262 (coveredCons cut301 coveredNil)))))))) 55 _ _ 257 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut204 (coveredCons cut208 (coveredCons cut211 (coveredCons cut213 (coveredCons cut246 (coveredCons cut302 coveredNil)))))) 55 _ _ 9 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut303 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem with223 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241,223] [11,13,487,967] 3 → False := by
  have cut48 : St P [3,5,7,31,43,61,127,241,223] [11,13,487,967] 129 → False := by
    have cut5 : St P [5323,1951,1783,3,5,7,31,43,61,127,241,223] [11,13,487,967] 5323 → False := by
      have cut1 : St P [8191,5503,5323,1951,1783,3,5,7,31,43,61,127,241,223] [11,13,487,967] 8191 → False := by
        have cut0 : St P [8191,5503,5323,1951,1783,3,5,7,31,43,61,127,241,223] [15607,11,13,487,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut0 coveredNil) 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut2 : St P [15607,8191,5323,1951,1783,3,5,7,31,43,61,127,241,223] [5503,11,13,487,967] 15607 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
        decide +kernel
      have cut3 : St P [8191,5323,1951,1783,3,5,7,31,43,61,127,241,223] [15607,5503,11,13,487,967] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      have cut4 : St P [5323,1951,1783,3,5,7,31,43,61,127,241,223] [8191,5503,11,13,487,967] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut1 (coveredCons cut2 (coveredCons cut3 (coveredCons cut4 coveredNil)))) 55 _ _ 5323 (by decide) ?_
      decide +kernel
    have cut9 : St P [1951,1783,3,5,7,31,43,61,127,241,223] [5323,11,13,487,967] 3901 → False := by
      have cut6 : St P [8191,5503,1951,1783,3,5,7,31,43,61,127,241,223] [5323,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut7 : St P [15607,8191,1951,1783,3,5,7,31,43,61,127,241,223] [5503,5323,11,13,487,967] 15607 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
        decide +kernel
      have cut8 : St P [8191,1951,1783,3,5,7,31,43,61,127,241,223] [15607,5503,5323,11,13,487,967] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut6 (coveredCons cut7 (coveredCons cut8 coveredNil))) 55 _ _ 3901 (by decide) ?_
      decide +kernel
    have cut21 : St P [1783,3,5,7,31,43,61,127,241,223] [1951,11,13,487,967] 1783 → False := by
      have cut11 : St P [5323,2683,1783,3,5,7,31,43,61,127,241,223] [1951,11,13,487,967] 5323 → False := by
        have cut10 : St P [8191,5323,2683,1783,3,5,7,31,43,61,127,241,223] [5503,1951,11,13,487,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut10 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut13 : St P [2683,1783,3,5,7,31,43,61,127,241,223] [5323,1951,11,13,487,967] 2683 → False := by
        have cut12 : St P [2683,1783,3,5,7,31,43,61,127,241,223] [5503,5323,1951,11,13,487,967] 5365 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5365 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut12 coveredNil) 55 _ _ 2683 (by decide) ?_
        decide +kernel
      have cut15 : St P [5503,5323,1783,3,5,7,31,43,61,127,241,223] [2683,1951,11,13,487,967] 5503 → False := by
        have cut14 : St P [8191,5503,5323,1783,3,5,7,31,43,61,127,241,223] [15493,2683,1951,11,13,487,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut14 coveredNil) 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut17 : St P [5323,1783,3,5,7,31,43,61,127,241,223] [5503,2683,1951,11,13,487,967] 5323 → False := by
        have cut16 : St P [8191,5323,1783,3,5,7,31,43,61,127,241,223] [15493,5503,2683,1951,11,13,487,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut16 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut18 : St P [8191,5503,1783,3,5,7,31,43,61,127,241,223] [5323,2683,1951,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut20 : St P [1783,3,5,7,31,43,61,127,241,223] [5503,5323,2683,1951,11,13,487,967] 7129 → False := by
        have cut19 : St P [8191,1783,3,5,7,31,43,61,127,241,223] [15493,5503,5323,2683,1951,11,13,487,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut19 coveredNil) 55 _ _ 7129 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut11 (coveredCons cut13 (coveredCons cut15 (coveredCons cut17 (coveredCons cut18 (coveredCons cut20 coveredNil)))))) 55 _ _ 1783 (by decide) ?_
      decide +kernel
    have cut27 : St P [5323,1951,3,5,7,31,43,61,127,241,223] [1783,11,13,487,967] 5323 → False := by
      have cut23 : St P [8191,5503,5323,1951,3,5,7,31,43,61,127,241,223] [1783,11,13,487,967] 8191 → False := by
        have cut22 : St P [9811,8191,5503,5323,1951,3,5,7,31,43,61,127,241,223] [1783,11,13,487,967] 9811 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut22 coveredNil) 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut24 : St P [9811,8191,5323,1951,3,5,7,31,43,61,127,241,223] [5503,1783,11,13,487,967] 9811 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
        decide +kernel
      have cut25 : St P [8191,5323,1951,3,5,7,31,43,61,127,241,223] [9811,5503,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut26 : St P [5323,1951,3,5,7,31,43,61,127,241,223] [8191,5503,1783,11,13,487,967] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut23 (coveredCons cut24 (coveredCons cut25 (coveredCons cut26 coveredNil)))) 55 _ _ 5323 (by decide) ?_
      decide +kernel
    have cut32 : St P [1951,3,5,7,31,43,61,127,241,223] [5323,1783,11,13,487,967] 3901 → False := by
      have cut28 : St P [8191,5503,1951,3,5,7,31,43,61,127,241,223] [5323,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut29 : St P [9811,8191,1951,3,5,7,31,43,61,127,241,223] [5503,5323,1783,11,13,487,967] 9811 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
        decide +kernel
      have cut30 : St P [8191,1951,3,5,7,31,43,61,127,241,223] [9811,5503,5323,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut31 : St P [1951,3,5,7,31,43,61,127,241,223] [8191,5503,5323,1783,11,13,487,967] 7801 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 7801 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut28 (coveredCons cut29 (coveredCons cut30 (coveredCons cut31 coveredNil)))) 55 _ _ 3901 (by decide) ?_
      decide +kernel
    have cut37 : St P [2683,3,5,7,31,43,61,127,241,223] [1951,1783,11,13,487,967] 2683 → False := by
      have cut33 : St P [5503,5323,2683,3,5,7,31,43,61,127,241,223] [1951,1783,11,13,487,967] 5503 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut34 : St P [8191,5323,2683,3,5,7,31,43,61,127,241,223] [5503,1951,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut35 : St P [5503,2683,3,5,7,31,43,61,127,241,223] [5323,1951,1783,11,13,487,967] 5503 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut36 : St P [8191,2683,3,5,7,31,43,61,127,241,223] [5503,5323,1951,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut33 (coveredCons cut34 (coveredCons cut35 (coveredCons cut36 coveredNil)))) 55 _ _ 2683 (by decide) ?_
      decide +kernel
    have cut47 : St P [3,5,7,31,43,61,127,241,223] [2683,1951,1783,11,13,487,967] 4097 → False := by
      have cut38 : St P [9811,8191,5503,5323,3,5,7,31,43,61,127,241,223] [2683,1951,1783,11,13,487,967] 9811 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
        decide +kernel
      have cut39 : St P [8191,5503,5323,3,5,7,31,43,61,127,241,223] [9811,2683,1951,1783,11,13,487,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut43 : St P [5323,3,5,7,31,43,61,127,241,223] [5503,2683,1951,1783,11,13,487,967] 5323 → False := by
        have cut42 : St P [8191,5323,3,5,7,31,43,61,127,241,223] [5503,2683,1951,1783,11,13,487,967] 8191 → False := by
          have cut40 : St P [9811,8191,5323,3,5,7,31,43,61,127,241,223] [15493,5503,2683,1951,1783,11,13,487,967] 9811 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
            decide +kernel
          have cut41 : St P [8191,5323,3,5,7,31,43,61,127,241,223] [15493,9811,5503,2683,1951,1783,11,13,487,967] 16381 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut40 (coveredCons cut41 coveredNil)) 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut42 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut45 : St P [5503,3,5,7,31,43,61,127,241,223] [5323,2683,1951,1783,11,13,487,967] 5503 → False := by
        have cut44 : St P [8191,5503,3,5,7,31,43,61,127,241,223] [9811,5323,2683,1951,1783,11,13,487,967] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut44 coveredNil) 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut46 : St P [9811,8191,3,5,7,31,43,61,127,241,223] [5503,5323,2683,1951,1783,11,13,487,967] 9811 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 9811 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut38 (coveredCons cut39 (coveredCons cut43 (coveredCons cut45 (coveredCons cut46 coveredNil))))) 55 _ _ 4097 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut5 (coveredCons cut9 (coveredCons cut21 (coveredCons cut27 (coveredCons cut32 (coveredCons cut37 (coveredCons cut47 coveredNil))))))) 55 _ _ 129 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut48 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem need967 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241,307] [11,13,967] 3 → False := by
  have cut52 : St P [3,5,7,31,43,61,127,241,307] [11,13,967] 257 → False := by
    have cut3 : St P [5323,487,3,5,7,31,43,61,127,241,307] [613,11,13,967] 5323 → False := by
      have cut0 : St P [8191,5503,5323,487,3,5,7,31,43,61,127,241,307] [613,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut1 : St P [15583,8191,5323,487,3,5,7,31,43,61,127,241,307] [5503,613,11,13,967] 15583 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15583 (by decide) ?_
        decide +kernel
      have cut2 : St P [8191,5323,487,3,5,7,31,43,61,127,241,307] [15583,5503,613,11,13,967] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut0 (coveredCons cut1 (coveredCons cut2 coveredNil))) 55 _ _ 5323 (by decide) ?_
      decide +kernel
    have cut6 : St P [487,3,5,7,31,43,61,127,241,307] [5323,613,11,13,967] 3889 → False := by
      have cut4 : St P [8191,5503,487,3,5,7,31,43,61,127,241,307] [5323,613,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut5 : St P [8191,487,3,5,7,31,43,61,127,241,307] [5503,5323,613,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut4 (coveredCons cut5 coveredNil)) 55 _ _ 3889 (by decide) ?_
      decide +kernel
    have cut17 : St P [4903,1951,613,3,5,7,31,43,61,127,241,307] [487,11,13,967] 4903 → False := by
      have cut12 : St P [5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [487,11,13,967] 5323 → False := by
        have cut8 : St P [8191,5503,5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [487,11,13,967] 8191 → False := by
          have cut7 : St P [8191,5503,5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [15607,487,11,13,967] 16381 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut7 coveredNil) 55 _ _ 8191 (by decide) ?_
          decide +kernel
        have cut9 : St P [15607,8191,5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [5503,487,11,13,967] 15607 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
          decide +kernel
        have cut10 : St P [8191,5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [15607,5503,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        have cut11 : St P [5323,4903,1951,613,3,5,7,31,43,61,127,241,307] [8191,5503,487,11,13,967] 5323 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut8 (coveredCons cut9 (coveredCons cut10 (coveredCons cut11 coveredNil)))) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut13 : St P [8191,5503,4903,1951,613,3,5,7,31,43,61,127,241,307] [5323,487,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut14 : St P [15607,8191,4903,1951,613,3,5,7,31,43,61,127,241,307] [5503,5323,487,11,13,967] 15607 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
        decide +kernel
      have cut15 : St P [8191,4903,1951,613,3,5,7,31,43,61,127,241,307] [15607,5503,5323,487,11,13,967] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      have cut16 : St P [4903,1951,613,3,5,7,31,43,61,127,241,307] [8191,5503,5323,487,11,13,967] 4903 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut12 (coveredCons cut13 (coveredCons cut14 (coveredCons cut15 (coveredCons cut16 coveredNil))))) 55 _ _ 4903 (by decide) ?_
      decide +kernel
    have cut25 : St P [1951,613,3,5,7,31,43,61,127,241,307] [4903,487,11,13,967] 3901 → False := by
      have cut18 : St P [8191,5503,5323,1951,613,3,5,7,31,43,61,127,241,307] [4903,487,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut19 : St P [15607,8191,5323,1951,613,3,5,7,31,43,61,127,241,307] [5503,4903,487,11,13,967] 15607 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
        decide +kernel
      have cut20 : St P [8191,5323,1951,613,3,5,7,31,43,61,127,241,307] [15607,5503,4903,487,11,13,967] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      have cut21 : St P [5323,1951,613,3,5,7,31,43,61,127,241,307] [8191,5503,4903,487,11,13,967] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut24 : St P [1951,613,3,5,7,31,43,61,127,241,307] [5323,4903,487,11,13,967] 3901 → False := by
        have cut22 : St P [8191,5503,1951,613,3,5,7,31,43,61,127,241,307] [5323,4903,487,11,13,967] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        have cut23 : St P [8191,1951,613,3,5,7,31,43,61,127,241,307] [5503,5323,4903,487,11,13,967] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut22 (coveredCons cut23 coveredNil)) 55 _ _ 3901 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut18 (coveredCons cut19 (coveredCons cut20 (coveredCons cut21 (coveredCons cut24 coveredNil))))) 55 _ _ 3901 (by decide) ?_
      decide +kernel
    have cut29 : St P [4903,2683,613,3,5,7,31,43,61,127,241,307] [1951,487,11,13,967] 4903 → False := by
      have cut27 : St P [5323,4903,2683,613,3,5,7,31,43,61,127,241,307] [1951,487,11,13,967] 5323 → False := by
        have cut26 : St P [8191,5323,4903,2683,613,3,5,7,31,43,61,127,241,307] [5503,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut26 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut28 : St P [4903,2683,613,3,5,7,31,43,61,127,241,307] [5503,5323,1951,487,11,13,967] 4903 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4903 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut27 (coveredCons cut28 coveredNil)) 55 _ _ 4903 (by decide) ?_
      decide +kernel
    have cut32 : St P [2683,613,3,5,7,31,43,61,127,241,307] [4903,1951,487,11,13,967] 2683 → False := by
      have cut30 : St P [5323,2683,613,3,5,7,31,43,61,127,241,307] [5503,4903,1951,487,11,13,967] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut31 : St P [2683,613,3,5,7,31,43,61,127,241,307] [5323,4903,1951,487,11,13,967] 5365 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5365 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut30 (coveredCons cut31 coveredNil)) 55 _ _ 2683 (by decide) ?_
      decide +kernel
    have cut40 : St P [4903,613,3,5,7,31,43,61,127,241,307] [2683,1951,487,11,13,967] 4903 → False := by
      have cut34 : St P [5503,5323,4903,613,3,5,7,31,43,61,127,241,307] [2683,1951,487,11,13,967] 5503 → False := by
        have cut33 : St P [8191,5503,5323,4903,613,3,5,7,31,43,61,127,241,307] [15493,2683,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut33 coveredNil) 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut36 : St P [5323,4903,613,3,5,7,31,43,61,127,241,307] [5503,2683,1951,487,11,13,967] 5323 → False := by
        have cut35 : St P [8191,5323,4903,613,3,5,7,31,43,61,127,241,307] [15493,5503,2683,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut35 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut37 : St P [8191,5503,4903,613,3,5,7,31,43,61,127,241,307] [5323,2683,1951,487,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut39 : St P [4903,613,3,5,7,31,43,61,127,241,307] [5503,5323,2683,1951,487,11,13,967] 4903 → False := by
        have cut38 : St P [8191,4903,613,3,5,7,31,43,61,127,241,307] [15493,5503,5323,2683,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut38 coveredNil) 55 _ _ 4903 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut34 (coveredCons cut36 (coveredCons cut37 (coveredCons cut39 coveredNil)))) 55 _ _ 4903 (by decide) ?_
      decide +kernel
    have cut47 : St P [613,3,5,7,31,43,61,127,241,307] [4903,2683,1951,487,11,13,967] 4897 → False := by
      have cut41 : St P [8191,5503,5323,613,3,5,7,31,43,61,127,241,307] [4903,2683,1951,487,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut43 : St P [5323,613,3,5,7,31,43,61,127,241,307] [5503,4903,2683,1951,487,11,13,967] 5323 → False := by
        have cut42 : St P [8191,5323,613,3,5,7,31,43,61,127,241,307] [15493,5503,4903,2683,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut42 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut44 : St P [8191,5503,613,3,5,7,31,43,61,127,241,307] [5323,4903,2683,1951,487,11,13,967] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut46 : St P [613,3,5,7,31,43,61,127,241,307] [5503,5323,4903,2683,1951,487,11,13,967] 4897 → False := by
        have cut45 : St P [8191,613,3,5,7,31,43,61,127,241,307] [15493,5503,5323,4903,2683,1951,487,11,13,967] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut45 coveredNil) 55 _ _ 4897 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut41 (coveredCons cut43 (coveredCons cut44 (coveredCons cut46 coveredNil)))) 55 _ _ 4897 (by decide) ?_
      decide +kernel
    have cut51 : St P [3,5,7,31,43,61,127,241,307] [613,487,11,13,967] 1025 → False := by
      have cut48 : St P [5323,1951,3,5,7,31,43,61,127,241,307] [613,487,11,13,967] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut49 : St P [2683,3,5,7,31,43,61,127,241,307] [1951,613,487,11,13,967] 2683 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
        decide +kernel
      have cut50 : St P [3,5,7,31,43,61,127,241,307] [2683,1951,613,487,11,13,967] 4097 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4097 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut48 (coveredCons cut49 (coveredCons cut50 coveredNil))) 55 _ _ 1025 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut3 (coveredCons cut6 (coveredCons cut17 (coveredCons cut25 (coveredCons cut29 (coveredCons cut32 (coveredCons cut40 (coveredCons cut47 (coveredCons cut51 coveredNil))))))))) 55 _ _ 257 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut52 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem with307 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241,307] [11,13,487,613] 3 → False := by
  have cut34 : St P [3,5,7,31,43,61,127,241,307] [11,13,487,613] 5 → False := by
    have cut7 : St P [1951,1933,967,3,5,7,31,43,61,127,241,307] [11,13,487,613] 3901 → False := by
      have cut0 : St P [8191,5503,5323,1951,1933,967,3,5,7,31,43,61,127,241,307] [11,13,487,613] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut1 : St P [15607,8191,5323,1951,1933,967,3,5,7,31,43,61,127,241,307] [5503,11,13,487,613] 15607 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 15607 (by decide) ?_
        decide +kernel
      have cut2 : St P [8191,5323,1951,1933,967,3,5,7,31,43,61,127,241,307] [15607,5503,11,13,487,613] 16381 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
        decide +kernel
      have cut3 : St P [5323,1951,1933,967,3,5,7,31,43,61,127,241,307] [8191,5503,11,13,487,613] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut6 : St P [1951,1933,967,3,5,7,31,43,61,127,241,307] [5323,11,13,487,613] 3901 → False := by
        have cut4 : St P [8191,5503,1951,1933,967,3,5,7,31,43,61,127,241,307] [5323,11,13,487,613] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        have cut5 : St P [8191,1951,1933,967,3,5,7,31,43,61,127,241,307] [5503,5323,11,13,487,613] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut4 (coveredCons cut5 coveredNil)) 55 _ _ 3901 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut0 (coveredCons cut1 (coveredCons cut2 (coveredCons cut3 (coveredCons cut6 coveredNil))))) 55 _ _ 3901 (by decide) ?_
      decide +kernel
    have cut10 : St P [2683,1933,967,3,5,7,31,43,61,127,241,307] [1951,11,13,487,613] 2683 → False := by
      have cut8 : St P [5323,2683,1933,967,3,5,7,31,43,61,127,241,307] [5503,1951,11,13,487,613] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut9 : St P [2683,1933,967,3,5,7,31,43,61,127,241,307] [5323,1951,11,13,487,613] 5365 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5365 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut8 (coveredCons cut9 coveredNil)) 55 _ _ 2683 (by decide) ?_
      decide +kernel
    have cut17 : St P [1933,967,3,5,7,31,43,61,127,241,307] [2683,1951,11,13,487,613] 3865 → False := by
      have cut11 : St P [8191,5503,5323,1933,967,3,5,7,31,43,61,127,241,307] [2683,1951,11,13,487,613] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut13 : St P [5323,1933,967,3,5,7,31,43,61,127,241,307] [5503,2683,1951,11,13,487,613] 5323 → False := by
        have cut12 : St P [8191,5323,1933,967,3,5,7,31,43,61,127,241,307] [15493,5503,2683,1951,11,13,487,613] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut12 coveredNil) 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut14 : St P [8191,5503,1933,967,3,5,7,31,43,61,127,241,307] [5323,2683,1951,11,13,487,613] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut16 : St P [1933,967,3,5,7,31,43,61,127,241,307] [5503,5323,2683,1951,11,13,487,613] 7729 → False := by
        have cut15 : St P [8191,1933,967,3,5,7,31,43,61,127,241,307] [15493,5503,5323,2683,1951,11,13,487,613] 16381 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut15 coveredNil) 55 _ _ 7729 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut11 (coveredCons cut13 (coveredCons cut14 (coveredCons cut16 coveredNil)))) 55 _ _ 3865 (by decide) ?_
      decide +kernel
    have cut29 : St P [967,3,5,7,31,43,61,127,241,307] [1933,11,13,487,613] 1933 → False := by
      have cut18 : St P [5503,5323,1951,967,3,5,7,31,43,61,127,241,307] [1933,11,13,487,613] 5503 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5503 (by decide) ?_
        decide +kernel
      have cut19 : St P [8191,5323,1951,967,3,5,7,31,43,61,127,241,307] [5503,1933,11,13,487,613] 8191 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
        decide +kernel
      have cut21 : St P [1951,967,3,5,7,31,43,61,127,241,307] [5323,1933,11,13,487,613] 3901 → False := by
        have cut20 : St P [8191,1951,967,3,5,7,31,43,61,127,241,307] [5503,5323,1933,11,13,487,613] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut20 coveredNil) 55 _ _ 3901 (by decide) ?_
        decide +kernel
      have cut22 : St P [5323,2683,967,3,5,7,31,43,61,127,241,307] [1951,1933,11,13,487,613] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut23 : St P [2683,967,3,5,7,31,43,61,127,241,307] [5323,1951,1933,11,13,487,613] 5365 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5365 (by decide) ?_
        decide +kernel
      have cut28 : St P [967,3,5,7,31,43,61,127,241,307] [2683,1951,1933,11,13,487,613] 3865 → False := by
        have cut24 : St P [8191,5503,5323,967,3,5,7,31,43,61,127,241,307] [2683,1951,1933,11,13,487,613] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        have cut26 : St P [5323,967,3,5,7,31,43,61,127,241,307] [5503,2683,1951,1933,11,13,487,613] 5323 → False := by
          have cut25 : St P [8191,5323,967,3,5,7,31,43,61,127,241,307] [15493,5503,2683,1951,1933,11,13,487,613] 16381 → False := by
            refine chunk_sound C _ coveredNil 55 _ _ 16381 (by decide) ?_
            decide +kernel
          refine chunk_sound C _ (coveredCons cut25 coveredNil) 55 _ _ 5323 (by decide) ?_
          decide +kernel
        have cut27 : St P [8191,5503,967,3,5,7,31,43,61,127,241,307] [5323,2683,1951,1933,11,13,487,613] 8191 → False := by
          refine chunk_sound C _ coveredNil 55 _ _ 8191 (by decide) ?_
          decide +kernel
        refine chunk_sound C _ (coveredCons cut24 (coveredCons cut26 (coveredCons cut27 coveredNil))) 55 _ _ 3865 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut18 (coveredCons cut19 (coveredCons cut21 (coveredCons cut22 (coveredCons cut23 (coveredCons cut28 coveredNil)))))) 55 _ _ 1933 (by decide) ?_
      decide +kernel
    have cut33 : St P [3,5,7,31,43,61,127,241,307] [967,11,13,487,613] 1025 → False := by
      have cut30 : St P [5323,1951,3,5,7,31,43,61,127,241,307] [967,11,13,487,613] 5323 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 5323 (by decide) ?_
        decide +kernel
      have cut31 : St P [2683,3,5,7,31,43,61,127,241,307] [1951,967,11,13,487,613] 2683 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 2683 (by decide) ?_
        decide +kernel
      have cut32 : St P [3,5,7,31,43,61,127,241,307] [2683,1951,967,11,13,487,613] 4097 → False := by
        refine chunk_sound C _ coveredNil 55 _ _ 4097 (by decide) ?_
        decide +kernel
      refine chunk_sound C _ (coveredCons cut30 (coveredCons cut31 (coveredCons cut32 coveredNil))) 55 _ _ 1025 (by decide) ?_
      decide +kernel
    refine chunk_sound C _ (coveredCons cut7 (coveredCons cut10 (coveredCons cut17 (coveredCons cut29 (coveredCons cut33 coveredNil))))) 55 _ _ 5 (by decide) ?_
    decide +kernel
  refine chunk_sound C _ (coveredCons cut34 coveredNil) 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem over223 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241,223,487,967] [11,13] 3 → False := by
  refine chunk_sound C _ coveredNil 55 _ _ 3 (by decide) ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem over307 {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 8 11 P m K K') : St P [3,5,7,31,43,61,127,241,307,487,613,967] [11,13] 3 → False := by
  refine chunk_sound C _ coveredNil 55 _ _ 3 (by decide) ?_
  decide +kernel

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
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock0 : Nat.Prime 5021 ∧ Nat.Prime 5189 ∧ Nat.Prime 5273 ∧ Nat.Prime 5393 ∧ Nat.Prime 5449 ∧ Nat.Prime 5981 ∧ Nat.Prime 6473 ∧ Nat.Prime 6547 ∧ Nat.Prime 7213 ∧ Nat.Prime 7433 := by
  have primeIndex0 : Nat.Prime 5021 := by
    apply prime_of_cert 5021 3 [2, 2, 5, 251] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex1 : Nat.Prime 5189 := by
    apply prime_of_cert 5189 2 [2, 2, 1297] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have primeIndex2 : Nat.Prime 5273 := by
    apply prime_of_cert 5273 3 [2, 2, 2, 659] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex3 : Nat.Prime 5393 := by
    apply prime_of_cert 5393 3 [2, 2, 2, 2, 337] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex4 : Nat.Prime 5449 := by
    apply prime_of_cert 5449 7 [2, 2, 2, 3, 227] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex5 : Nat.Prime 5981 := by
    apply prime_of_cert 5981 3 [2, 2, 5, 13, 23] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex6 : Nat.Prime 6473 := by
    apply prime_of_cert 6473 3 [2, 2, 2, 809] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex7 : Nat.Prime 6547 := by
    apply prime_of_cert 6547 2 [2, 3, 1091] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have primeIndex8 : Nat.Prime 7213 := by
    apply prime_of_cert 7213 5 [2, 2, 3, 601] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex9 : Nat.Prime 7433 := by
    apply prime_of_cert 7433 3 [2, 2, 2, 929] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex0, primeIndex1, primeIndex2, primeIndex3, primeIndex4, primeIndex5, primeIndex6, primeIndex7, primeIndex8, primeIndex9⟩

private theorem primeIndex0 : Nat.Prime 5021 := primeBlock0.1

private theorem primeIndex1 : Nat.Prime 5189 := primeBlock0.2.1

private theorem primeIndex2 : Nat.Prime 5273 := primeBlock0.2.2.1

private theorem primeIndex3 : Nat.Prime 5393 := primeBlock0.2.2.2.1

private theorem primeIndex4 : Nat.Prime 5449 := primeBlock0.2.2.2.2.1

private theorem primeIndex5 : Nat.Prime 5981 := primeBlock0.2.2.2.2.2.1

private theorem primeIndex6 : Nat.Prime 6473 := primeBlock0.2.2.2.2.2.2.1

private theorem primeIndex7 : Nat.Prime 6547 := primeBlock0.2.2.2.2.2.2.2.1

private theorem primeIndex8 : Nat.Prime 7213 := primeBlock0.2.2.2.2.2.2.2.2.1

private theorem primeIndex9 : Nat.Prime 7433 := primeBlock0.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock1 : Nat.Prime 8369 ∧ Nat.Prime 8887 ∧ Nat.Prime 9283 ∧ Nat.Prime 9497 ∧ Nat.Prime 10313 ∧ Nat.Prime 11057 ∧ Nat.Prime 11161 ∧ Nat.Prime 11213 ∧ Nat.Prime 11273 ∧ Nat.Prime 11549 := by
  have primeIndex10 : Nat.Prime 8369 := by
    apply prime_of_cert 8369 3 [2, 2, 2, 2, 523] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex11 : Nat.Prime 8887 := by
    apply prime_of_cert 8887 3 [2, 3, 1481] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have primeIndex12 : Nat.Prime 9283 := by
    apply prime_of_cert 9283 2 [2, 3, 7, 13, 17] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex13 : Nat.Prime 9497 := by
    apply prime_of_cert 9497 3 [2, 2, 2, 1187] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex14 : Nat.Prime 10313 := by
    apply prime_of_cert 10313 3 [2, 2, 2, 1289] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex15 : Nat.Prime 11057 := by
    apply prime_of_cert 11057 3 [2, 2, 2, 2, 691] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex16 : Nat.Prime 11161 := by
    apply prime_of_cert 11161 7 [2, 2, 2, 3, 3, 5, 31] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex17 : Nat.Prime 11213 := by
    apply prime_of_cert 11213 2 [2, 2, 2803] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have primeIndex18 : Nat.Prime 11273 := by
    apply prime_of_cert 11273 3 [2, 2, 2, 1409] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex19 : Nat.Prime 11549 := by
    apply prime_of_cert 11549 2 [2, 2, 2887] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex10, primeIndex11, primeIndex12, primeIndex13, primeIndex14, primeIndex15, primeIndex16, primeIndex17, primeIndex18, primeIndex19⟩

private theorem primeIndex10 : Nat.Prime 8369 := primeBlock1.1

private theorem primeIndex11 : Nat.Prime 8887 := primeBlock1.2.1

private theorem primeIndex12 : Nat.Prime 9283 := primeBlock1.2.2.1

private theorem primeIndex13 : Nat.Prime 9497 := primeBlock1.2.2.2.1

private theorem primeIndex14 : Nat.Prime 10313 := primeBlock1.2.2.2.2.1

private theorem primeIndex15 : Nat.Prime 11057 := primeBlock1.2.2.2.2.2.1

private theorem primeIndex16 : Nat.Prime 11161 := primeBlock1.2.2.2.2.2.2.1

private theorem primeIndex17 : Nat.Prime 11213 := primeBlock1.2.2.2.2.2.2.2.1

private theorem primeIndex18 : Nat.Prime 11273 := primeBlock1.2.2.2.2.2.2.2.2.1

private theorem primeIndex19 : Nat.Prime 11549 := primeBlock1.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock2 : Nat.Prime 12109 ∧ Nat.Prime 13093 ∧ Nat.Prime 14369 ∧ Nat.Prime 15091 ∧ Nat.Prime 15271 ∧ Nat.Prime 15671 ∧ Nat.Prime 16673 ∧ Nat.Prime 19211 ∧ Nat.Prime 19421 ∧ Nat.Prime 23099 := by
  have primeIndex20 : Nat.Prime 12109 := by
    apply prime_of_cert 12109 6 [2, 2, 3, 1009] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex21 : Nat.Prime 13093 := by
    apply prime_of_cert 13093 6 [2, 2, 3, 1091] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex22 : Nat.Prime 14369 := by
    apply prime_of_cert 14369 3 [2, 2, 2, 2, 2, 449] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex23 : Nat.Prime 15091 := by
    apply prime_of_cert 15091 2 [2, 3, 5, 503] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex24 : Nat.Prime 15271 := by
    apply prime_of_cert 15271 11 [2, 3, 5, 509] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex25 : Nat.Prime 15671 := by
    apply prime_of_cert 15671 13 [2, 5, 1567] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  have primeIndex26 : Nat.Prime 16673 := by
    apply prime_of_cert 16673 3 [2, 2, 2, 2, 2, 521] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex27 : Nat.Prime 19211 := by
    apply prime_of_cert 19211 6 [2, 5, 17, 113] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex28 : Nat.Prime 19421 := by
    apply prime_of_cert 19421 3 [2, 2, 5, 971] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex29 : Nat.Prime 23099 := by
    apply prime_of_cert 23099 2 [2, 11549] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first
      | exact primeIndex19
      | decide +kernel
  exact ⟨primeIndex20, primeIndex21, primeIndex22, primeIndex23, primeIndex24, primeIndex25, primeIndex26, primeIndex27, primeIndex28, primeIndex29⟩

private theorem primeIndex20 : Nat.Prime 12109 := primeBlock2.1

private theorem primeIndex21 : Nat.Prime 13093 := primeBlock2.2.1

private theorem primeIndex22 : Nat.Prime 14369 := primeBlock2.2.2.1

private theorem primeIndex23 : Nat.Prime 15091 := primeBlock2.2.2.2.1

private theorem primeIndex24 : Nat.Prime 15271 := primeBlock2.2.2.2.2.1

private theorem primeIndex25 : Nat.Prime 15671 := primeBlock2.2.2.2.2.2.1

private theorem primeIndex26 : Nat.Prime 16673 := primeBlock2.2.2.2.2.2.2.1

private theorem primeIndex27 : Nat.Prime 19211 := primeBlock2.2.2.2.2.2.2.2.1

private theorem primeIndex28 : Nat.Prime 19421 := primeBlock2.2.2.2.2.2.2.2.2.1

private theorem primeIndex29 : Nat.Prime 23099 := primeBlock2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock3 : Nat.Prime 23173 ∧ Nat.Prime 23633 ∧ Nat.Prime 30757 ∧ Nat.Prime 35221 ∧ Nat.Prime 36389 ∧ Nat.Prime 37217 ∧ Nat.Prime 41233 ∧ Nat.Prime 42569 ∧ Nat.Prime 44497 ∧ Nat.Prime 51797 := by
  have primeIndex30 : Nat.Prime 23173 := by
    apply prime_of_cert 23173 5 [2, 2, 3, 1931] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex31 : Nat.Prime 23633 := by
    apply prime_of_cert 23633 5 [2, 2, 2, 2, 7, 211] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex32 : Nat.Prime 30757 := by
    apply prime_of_cert 30757 5 [2, 2, 3, 11, 233] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex33 : Nat.Prime 35221 := by
    apply prime_of_cert 35221 6 [2, 2, 3, 5, 587] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex34 : Nat.Prime 36389 := by
    apply prime_of_cert 36389 3 [2, 2, 11, 827] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex35 : Nat.Prime 37217 := by
    apply prime_of_cert 37217 3 [2, 2, 2, 2, 2, 1163] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex36 : Nat.Prime 41233 := by
    apply prime_of_cert 41233 5 [2, 2, 2, 2, 3, 859] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex37 : Nat.Prime 42569 := by
    apply prime_of_cert 42569 3 [2, 2, 2, 17, 313] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex38 : Nat.Prime 44497 := by
    apply prime_of_cert 44497 5 [2, 2, 2, 2, 3, 3, 3, 103] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex39 : Nat.Prime 51797 := by
    apply prime_of_cert 51797 3 [2, 2, 23, 563] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex30, primeIndex31, primeIndex32, primeIndex33, primeIndex34, primeIndex35, primeIndex36, primeIndex37, primeIndex38, primeIndex39⟩

private theorem primeIndex30 : Nat.Prime 23173 := primeBlock3.1

private theorem primeIndex31 : Nat.Prime 23633 := primeBlock3.2.1

private theorem primeIndex32 : Nat.Prime 30757 := primeBlock3.2.2.1

private theorem primeIndex33 : Nat.Prime 35221 := primeBlock3.2.2.2.1

private theorem primeIndex34 : Nat.Prime 36389 := primeBlock3.2.2.2.2.1

private theorem primeIndex35 : Nat.Prime 37217 := primeBlock3.2.2.2.2.2.1

private theorem primeIndex36 : Nat.Prime 41233 := primeBlock3.2.2.2.2.2.2.1

private theorem primeIndex37 : Nat.Prime 42569 := primeBlock3.2.2.2.2.2.2.2.1

private theorem primeIndex38 : Nat.Prime 44497 := primeBlock3.2.2.2.2.2.2.2.2.1

private theorem primeIndex39 : Nat.Prime 51797 := primeBlock3.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock4 : Nat.Prime 53633 ∧ Nat.Prime 59561 ∧ Nat.Prime 61141 ∧ Nat.Prime 61687 ∧ Nat.Prime 71293 ∧ Nat.Prime 76099 ∧ Nat.Prime 82189 ∧ Nat.Prime 86171 ∧ Nat.Prime 86381 ∧ Nat.Prime 92489 := by
  have primeIndex40 : Nat.Prime 53633 := by
    apply prime_of_cert 53633 3 [2, 2, 2, 2, 2, 2, 2, 419] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex41 : Nat.Prime 59561 := by
    apply prime_of_cert 59561 3 [2, 2, 2, 5, 1489] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex42 : Nat.Prime 61141 := by
    apply prime_of_cert 61141 6 [2, 2, 3, 5, 1019] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex43 : Nat.Prime 61687 := by
    apply prime_of_cert 61687 6 [2, 3, 3, 23, 149] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex44 : Nat.Prime 71293 := by
    apply prime_of_cert 71293 5 [2, 2, 3, 13, 457] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex45 : Nat.Prime 76099 := by
    apply prime_of_cert 76099 7 [2, 3, 11, 1153] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex46 : Nat.Prime 82189 := by
    apply prime_of_cert 82189 10 [2, 2, 3, 3, 3, 761] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex47 : Nat.Prime 86171 := by
    apply prime_of_cert 86171 7 [2, 5, 7, 1231] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex48 : Nat.Prime 86381 := by
    apply prime_of_cert 86381 3 [2, 2, 5, 7, 617] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex49 : Nat.Prime 92489 := by
    apply prime_of_cert 92489 3 [2, 2, 2, 11, 1051] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex40, primeIndex41, primeIndex42, primeIndex43, primeIndex44, primeIndex45, primeIndex46, primeIndex47, primeIndex48, primeIndex49⟩

private theorem primeIndex40 : Nat.Prime 53633 := primeBlock4.1

private theorem primeIndex41 : Nat.Prime 59561 := primeBlock4.2.1

private theorem primeIndex42 : Nat.Prime 61141 := primeBlock4.2.2.1

private theorem primeIndex43 : Nat.Prime 61687 := primeBlock4.2.2.2.1

private theorem primeIndex44 : Nat.Prime 71293 := primeBlock4.2.2.2.2.1

private theorem primeIndex45 : Nat.Prime 76099 := primeBlock4.2.2.2.2.2.1

private theorem primeIndex46 : Nat.Prime 82189 := primeBlock4.2.2.2.2.2.2.1

private theorem primeIndex47 : Nat.Prime 86171 := primeBlock4.2.2.2.2.2.2.2.1

private theorem primeIndex48 : Nat.Prime 86381 := primeBlock4.2.2.2.2.2.2.2.2.1

private theorem primeIndex49 : Nat.Prime 92489 := primeBlock4.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock5 : Nat.Prime 94531 ∧ Nat.Prime 98057 ∧ Nat.Prime 109789 ∧ Nat.Prime 114089 ∧ Nat.Prime 122921 ∧ Nat.Prime 128657 ∧ Nat.Prime 133493 ∧ Nat.Prime 152197 ∧ Nat.Prime 157877 ∧ Nat.Prime 189061 := by
  have primeIndex50 : Nat.Prime 94531 := by
    apply prime_of_cert 94531 10 [2, 3, 5, 23, 137] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex51 : Nat.Prime 98057 := by
    apply prime_of_cert 98057 3 [2, 2, 2, 7, 17, 103] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex52 : Nat.Prime 109789 := by
    apply prime_of_cert 109789 10 [2, 2, 3, 7, 1307] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex53 : Nat.Prime 114089 := by
    apply prime_of_cert 114089 3 [2, 2, 2, 13, 1097] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex54 : Nat.Prime 122921 := by
    apply prime_of_cert 122921 3 [2, 2, 2, 5, 7, 439] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex55 : Nat.Prime 128657 := by
    apply prime_of_cert 128657 6 [2, 2, 2, 2, 11, 17, 43] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex56 : Nat.Prime 133493 := by
    apply prime_of_cert 133493 3 [2, 2, 23, 1451] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex57 : Nat.Prime 152197 := by
    apply prime_of_cert 152197 5 [2, 2, 3, 11, 1153] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex58 : Nat.Prime 157877 := by
    apply prime_of_cert 157877 3 [2, 2, 29, 1361] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex59 : Nat.Prime 189061 := by
    apply prime_of_cert 189061 10 [2, 2, 3, 5, 23, 137] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex50, primeIndex51, primeIndex52, primeIndex53, primeIndex54, primeIndex55, primeIndex56, primeIndex57, primeIndex58, primeIndex59⟩

private theorem primeIndex50 : Nat.Prime 94531 := primeBlock5.1

private theorem primeIndex51 : Nat.Prime 98057 := primeBlock5.2.1

private theorem primeIndex52 : Nat.Prime 109789 := primeBlock5.2.2.1

private theorem primeIndex53 : Nat.Prime 114089 := primeBlock5.2.2.2.1

private theorem primeIndex54 : Nat.Prime 122921 := primeBlock5.2.2.2.2.1

private theorem primeIndex55 : Nat.Prime 128657 := primeBlock5.2.2.2.2.2.1

private theorem primeIndex56 : Nat.Prime 133493 := primeBlock5.2.2.2.2.2.2.1

private theorem primeIndex57 : Nat.Prime 152197 := primeBlock5.2.2.2.2.2.2.2.1

private theorem primeIndex58 : Nat.Prime 157877 := primeBlock5.2.2.2.2.2.2.2.2.1

private theorem primeIndex59 : Nat.Prime 189061 := primeBlock5.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock6 : Nat.Prime 189401 ∧ Nat.Prime 247613 ∧ Nat.Prime 257189 ∧ Nat.Prime 267671 ∧ Nat.Prime 292493 ∧ Nat.Prime 298937 ∧ Nat.Prime 321289 ∧ Nat.Prime 406093 ∧ Nat.Prime 529577 ∧ Nat.Prime 589181 := by
  have primeIndex60 : Nat.Prime 189401 := by
    apply prime_of_cert 189401 15 [2, 2, 2, 5, 5, 947] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex61 : Nat.Prime 247613 := by
    apply prime_of_cert 247613 2 [2, 2, 103, 601] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex62 : Nat.Prime 257189 := by
    apply prime_of_cert 257189 3 [2, 2, 113, 569] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex63 : Nat.Prime 267671 := by
    apply prime_of_cert 267671 17 [2, 5, 13, 29, 71] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex64 : Nat.Prime 292493 := by
    apply prime_of_cert 292493 3 [2, 2, 83, 881] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex65 : Nat.Prime 298937 := by
    apply prime_of_cert 298937 3 [2, 2, 2, 11, 43, 79] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex66 : Nat.Prime 321289 := by
    apply prime_of_cert 321289 7 [2, 2, 2, 3, 11, 1217] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex67 : Nat.Prime 406093 := by
    apply prime_of_cert 406093 6 [2, 2, 3, 43, 787] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex68 : Nat.Prime 529577 := by
    apply prime_of_cert 529577 3 [2, 2, 2, 53, 1249] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex69 : Nat.Prime 589181 := by
    apply prime_of_cert 589181 3 [2, 2, 5, 89, 331] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex60, primeIndex61, primeIndex62, primeIndex63, primeIndex64, primeIndex65, primeIndex66, primeIndex67, primeIndex68, primeIndex69⟩

private theorem primeIndex60 : Nat.Prime 189401 := primeBlock6.1

private theorem primeIndex61 : Nat.Prime 247613 := primeBlock6.2.1

private theorem primeIndex62 : Nat.Prime 257189 := primeBlock6.2.2.1

private theorem primeIndex63 : Nat.Prime 267671 := primeBlock6.2.2.2.1

private theorem primeIndex64 : Nat.Prime 292493 := primeBlock6.2.2.2.2.1

private theorem primeIndex65 : Nat.Prime 298937 := primeBlock6.2.2.2.2.2.1

private theorem primeIndex66 : Nat.Prime 321289 := primeBlock6.2.2.2.2.2.2.1

private theorem primeIndex67 : Nat.Prime 406093 := primeBlock6.2.2.2.2.2.2.2.1

private theorem primeIndex68 : Nat.Prime 529577 := primeBlock6.2.2.2.2.2.2.2.2.1

private theorem primeIndex69 : Nat.Prime 589181 := primeBlock6.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock7 : Nat.Prime 639043 ∧ Nat.Prime 661721 ∧ Nat.Prime 689713 ∧ Nat.Prime 713501 ∧ Nat.Prime 802073 ∧ Nat.Prime 1372981 ∧ Nat.Prime 1565867 ∧ Nat.Prime 1681003 ∧ Nat.Prime 1885151 ∧ Nat.Prime 2384497 := by
  have primeIndex70 : Nat.Prime 639043 := by
    apply prime_of_cert 639043 2 [2, 3, 73, 1459] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex71 : Nat.Prime 661721 := by
    apply prime_of_cert 661721 3 [2, 2, 2, 5, 71, 233] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex72 : Nat.Prime 689713 := by
    apply prime_of_cert 689713 5 [2, 2, 2, 2, 3, 14369] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex22
      | decide +kernel
  have primeIndex73 : Nat.Prime 713501 := by
    apply prime_of_cert 713501 3 [2, 2, 5, 5, 5, 1427] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex74 : Nat.Prime 802073 := by
    apply prime_of_cert 802073 3 [2, 2, 2, 107, 937] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex75 : Nat.Prime 1372981 := by
    apply prime_of_cert 1372981 26 [2, 2, 3, 5, 7, 7, 467] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex76 : Nat.Prime 1565867 := by
    apply prime_of_cert 1565867 2 [2, 19, 89, 463] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex77 : Nat.Prime 1681003 := by
    apply prime_of_cert 1681003 11 [2, 3, 3, 47, 1987] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex78 : Nat.Prime 1885151 := by
    apply prime_of_cert 1885151 7 [2, 5, 5, 37, 1019] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex79 : Nat.Prime 2384497 := by
    apply prime_of_cert 2384497 5 [2, 2, 2, 2, 3, 3, 29, 571] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex70, primeIndex71, primeIndex72, primeIndex73, primeIndex74, primeIndex75, primeIndex76, primeIndex77, primeIndex78, primeIndex79⟩

private theorem primeIndex70 : Nat.Prime 639043 := primeBlock7.1

private theorem primeIndex71 : Nat.Prime 661721 := primeBlock7.2.1

private theorem primeIndex72 : Nat.Prime 689713 := primeBlock7.2.2.1

private theorem primeIndex73 : Nat.Prime 713501 := primeBlock7.2.2.2.1

private theorem primeIndex74 : Nat.Prime 802073 := primeBlock7.2.2.2.2.1

private theorem primeIndex75 : Nat.Prime 1372981 := primeBlock7.2.2.2.2.2.1

private theorem primeIndex76 : Nat.Prime 1565867 := primeBlock7.2.2.2.2.2.2.1

private theorem primeIndex77 : Nat.Prime 1681003 := primeBlock7.2.2.2.2.2.2.2.1

private theorem primeIndex78 : Nat.Prime 1885151 := primeBlock7.2.2.2.2.2.2.2.2.1

private theorem primeIndex79 : Nat.Prime 2384497 := primeBlock7.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock8 : Nat.Prime 2786321 ∧ Nat.Prime 3424073 ∧ Nat.Prime 3827221 ∧ Nat.Prime 4395497 ∧ Nat.Prime 4640777 ∧ Nat.Prime 5336381 ∧ Nat.Prime 7416361 ∧ Nat.Prime 13035571 ∧ Nat.Prime 13152673 ∧ Nat.Prime 13371103 := by
  have primeIndex80 : Nat.Prime 2786321 := by
    apply prime_of_cert 2786321 3 [2, 2, 2, 2, 5, 29, 1201] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex81 : Nat.Prime 3424073 := by
    apply prime_of_cert 3424073 3 [2, 2, 2, 17, 17, 1481] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex82 : Nat.Prime 3827221 := by
    apply prime_of_cert 3827221 6 [2, 2, 3, 5, 227, 281] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex83 : Nat.Prime 4395497 := by
    apply prime_of_cert 4395497 3 [2, 2, 2, 7, 7, 11213] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex17
      | decide +kernel
  have primeIndex84 : Nat.Prime 4640777 := by
    apply prime_of_cert 4640777 3 [2, 2, 2, 7, 79, 1049] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex85 : Nat.Prime 5336381 := by
    apply prime_of_cert 5336381 3 [2, 2, 5, 7, 47, 811] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex86 : Nat.Prime 7416361 := by
    apply prime_of_cert 7416361 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex87 : Nat.Prime 13035571 := by
    apply prime_of_cert 13035571 3 [2, 3, 5, 293, 1483] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex88 : Nat.Prime 13152673 := by
    apply prime_of_cert 13152673 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 1171] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex89 : Nat.Prime 13371103 := by
    apply prime_of_cert 13371103 3 [2, 3, 3, 3, 247613] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex61
      | decide +kernel
  exact ⟨primeIndex80, primeIndex81, primeIndex82, primeIndex83, primeIndex84, primeIndex85, primeIndex86, primeIndex87, primeIndex88, primeIndex89⟩

private theorem primeIndex80 : Nat.Prime 2786321 := primeBlock8.1

private theorem primeIndex81 : Nat.Prime 3424073 := primeBlock8.2.1

private theorem primeIndex82 : Nat.Prime 3827221 := primeBlock8.2.2.1

private theorem primeIndex83 : Nat.Prime 4395497 := primeBlock8.2.2.2.1

private theorem primeIndex84 : Nat.Prime 4640777 := primeBlock8.2.2.2.2.1

private theorem primeIndex85 : Nat.Prime 5336381 := primeBlock8.2.2.2.2.2.1

private theorem primeIndex86 : Nat.Prime 7416361 := primeBlock8.2.2.2.2.2.2.1

private theorem primeIndex87 : Nat.Prime 13035571 := primeBlock8.2.2.2.2.2.2.2.1

private theorem primeIndex88 : Nat.Prime 13152673 := primeBlock8.2.2.2.2.2.2.2.2.1

private theorem primeIndex89 : Nat.Prime 13371103 := primeBlock8.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock9 : Nat.Prime 15594629 ∧ Nat.Prime 26071141 ∧ Nat.Prime 28277141 ∧ Nat.Prime 28564009 ∧ Nat.Prime 31815461 ∧ Nat.Prime 35564761 ∧ Nat.Prime 47392381 ∧ Nat.Prime 53484413 ∧ Nat.Prime 62248793 ∧ Nat.Prime 67887077 := by
  have primeIndex90 : Nat.Prime 15594629 := by
    apply prime_of_cert 15594629 10 [2, 2, 7, 241, 2311] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex91 : Nat.Prime 26071141 := by
    apply prime_of_cert 26071141 7 [2, 2, 3, 5, 293, 1483] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex92 : Nat.Prime 28277141 := by
    apply prime_of_cert 28277141 10 [2, 2, 5, 1123, 1259] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex93 : Nat.Prime 28564009 := by
    apply prime_of_cert 28564009 7 [2, 2, 2, 3, 11, 257, 421] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex94 : Nat.Prime 31815461 := by
    apply prime_of_cert 31815461 7 [2, 2, 5, 179, 8887] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex11
      | decide +kernel
  have primeIndex95 : Nat.Prime 35564761 := by
    apply prime_of_cert 35564761 19 [2, 2, 2, 3, 3, 5, 7, 11, 1283] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex96 : Nat.Prime 47392381 := by
    apply prime_of_cert 47392381 6 [2, 2, 3, 3, 5, 7, 29, 1297] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex97 : Nat.Prime 53484413 := by
    apply prime_of_cert 53484413 2 [2, 2, 13371103] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first
      | exact primeIndex89
      | decide +kernel
  have primeIndex98 : Nat.Prime 62248793 := by
    apply prime_of_cert 62248793 3 [2, 2, 2, 61, 199, 641] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex99 : Nat.Prime 67887077 := by
    apply prime_of_cert 67887077 3 [2, 2, 19, 23, 71, 547] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex90, primeIndex91, primeIndex92, primeIndex93, primeIndex94, primeIndex95, primeIndex96, primeIndex97, primeIndex98, primeIndex99⟩

private theorem primeIndex90 : Nat.Prime 15594629 := primeBlock9.1

private theorem primeIndex91 : Nat.Prime 26071141 := primeBlock9.2.1

private theorem primeIndex92 : Nat.Prime 28277141 := primeBlock9.2.2.1

private theorem primeIndex93 : Nat.Prime 28564009 := primeBlock9.2.2.2.1

private theorem primeIndex94 : Nat.Prime 31815461 := primeBlock9.2.2.2.2.1

private theorem primeIndex95 : Nat.Prime 35564761 := primeBlock9.2.2.2.2.2.1

private theorem primeIndex96 : Nat.Prime 47392381 := primeBlock9.2.2.2.2.2.2.1

private theorem primeIndex97 : Nat.Prime 53484413 := primeBlock9.2.2.2.2.2.2.2.1

private theorem primeIndex98 : Nat.Prime 62248793 := primeBlock9.2.2.2.2.2.2.2.2.1

private theorem primeIndex99 : Nat.Prime 67887077 := primeBlock9.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock10 : Nat.Prime 95110361 ∧ Nat.Prime 269665073 ∧ Nat.Prime 592880653 ∧ Nat.Prime 1283625913 ∧ Nat.Prime 1508116661 ∧ Nat.Prime 2164868701 ∧ Nat.Prime 5937987557 ∧ Nat.Prime 7981661881 ∧ Nat.Prime 20405494957 ∧ Nat.Prime 35273039401 := by
  have primeIndex100 : Nat.Prime 95110361 := by
    apply prime_of_cert 95110361 3 [2, 2, 2, 5, 59, 191, 211] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex101 : Nat.Prime 269665073 := by
    apply prime_of_cert 269665073 3 [2, 2, 2, 2, 131, 128657] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex55
      | decide +kernel
  have primeIndex102 : Nat.Prime 592880653 := by
    apply prime_of_cert 592880653 6 [2, 2, 3, 3, 7, 13, 137, 1321] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex103 : Nat.Prime 1283625913 := by
    apply prime_of_cert 1283625913 5 [2, 2, 2, 3, 53484413] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex97
      | decide +kernel
  have primeIndex104 : Nat.Prime 1508116661 := by
    apply prime_of_cert 1508116661 3 [2, 2, 5, 769, 98057] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex51
      | decide +kernel
  have primeIndex105 : Nat.Prime 2164868701 := by
    apply prime_of_cert 2164868701 2 [2, 2, 3, 5, 5, 1847, 3907] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex106 : Nat.Prime 5937987557 := by
    apply prime_of_cert 5937987557 2 [2, 2, 23, 101, 639043] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex70
      | decide +kernel
  have primeIndex107 : Nat.Prime 7981661881 := by
    apply prime_of_cert 7981661881 11 [2, 2, 2, 3, 3, 5, 29, 29, 41, 643] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex108 : Nat.Prime 20405494957 := by
    apply prime_of_cert 20405494957 14 [2, 2, 3, 7, 11, 953, 23173] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex30
      | decide +kernel
  have primeIndex109 : Nat.Prime 35273039401 := by
    apply prime_of_cert 35273039401 7 [2, 2, 2, 3, 3, 5, 5, 47, 293, 1423] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨primeIndex100, primeIndex101, primeIndex102, primeIndex103, primeIndex104, primeIndex105, primeIndex106, primeIndex107, primeIndex108, primeIndex109⟩

private theorem primeIndex100 : Nat.Prime 95110361 := primeBlock10.1

private theorem primeIndex101 : Nat.Prime 269665073 := primeBlock10.2.1

private theorem primeIndex102 : Nat.Prime 592880653 := primeBlock10.2.2.1

private theorem primeIndex103 : Nat.Prime 1283625913 := primeBlock10.2.2.2.1

private theorem primeIndex104 : Nat.Prime 1508116661 := primeBlock10.2.2.2.2.1

private theorem primeIndex105 : Nat.Prime 2164868701 := primeBlock10.2.2.2.2.2.1

private theorem primeIndex106 : Nat.Prime 5937987557 := primeBlock10.2.2.2.2.2.2.1

private theorem primeIndex107 : Nat.Prime 7981661881 := primeBlock10.2.2.2.2.2.2.2.1

private theorem primeIndex108 : Nat.Prime 20405494957 := primeBlock10.2.2.2.2.2.2.2.2.1

private theorem primeIndex109 : Nat.Prime 35273039401 := primeBlock10.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock11 : Nat.Prime 36716449417 ∧ Nat.Prime 55665356141 ∧ Nat.Prime 111349165273 ∧ Nat.Prime 141912771239 ∧ Nat.Prime 165768537521 ∧ Nat.Prime 177519233483 ∧ Nat.Prime 773339215189 ∧ Nat.Prime 1246977386971 ∧ Nat.Prime 1951402384429 ∧ Nat.Prime 4702664630197 := by
  have primeIndex110 : Nat.Prime 36716449417 := by
    apply prime_of_cert 36716449417 11 [2, 2, 2, 3, 977, 1565867] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex76
      | decide +kernel
  have primeIndex111 : Nat.Prime 55665356141 := by
    apply prime_of_cert 55665356141 3 [2, 2, 5, 101, 1193, 23099] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex29
      | decide +kernel
  have primeIndex112 : Nat.Prime 111349165273 := by
    apply prime_of_cert 111349165273 5 [2, 2, 2, 3, 47, 61, 331, 4889] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex113 : Nat.Prime 141912771239 := by
    apply prime_of_cert 141912771239 13 [2, 7, 503, 1049, 19211] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex27
      | decide +kernel
  have primeIndex114 : Nat.Prime 165768537521 := by
    apply prime_of_cert 165768537521 3 [2, 2, 2, 2, 5, 47, 2887, 15271] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex24
      | decide +kernel
  have primeIndex115 : Nat.Prime 177519233483 := by
    apply prime_of_cert 177519233483 2 [2, 41, 2164868701] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first
      | exact primeIndex105
      | decide +kernel
  have primeIndex116 : Nat.Prime 773339215189 := by
    apply prime_of_cert 773339215189 6 [2, 2, 3, 443, 9283, 15671] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex12
      | exact primeIndex25
      | decide +kernel
  have primeIndex117 : Nat.Prime 1246977386971 := by
    apply prime_of_cert 1246977386971 2 [2, 3, 5, 7, 5937987557] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex106
      | decide +kernel
  have primeIndex118 : Nat.Prime 1951402384429 := by
    apply prime_of_cert 1951402384429 14 [2, 2, 3, 7, 41, 317, 683, 2617] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have primeIndex119 : Nat.Prime 4702664630197 := by
    apply prime_of_cert 4702664630197 5 [2, 2, 3, 3, 13, 17, 857, 689713] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex72
      | decide +kernel
  exact ⟨primeIndex110, primeIndex111, primeIndex112, primeIndex113, primeIndex114, primeIndex115, primeIndex116, primeIndex117, primeIndex118, primeIndex119⟩

private theorem primeIndex110 : Nat.Prime 36716449417 := primeBlock11.1

private theorem primeIndex111 : Nat.Prime 55665356141 := primeBlock11.2.1

private theorem primeIndex112 : Nat.Prime 111349165273 := primeBlock11.2.2.1

private theorem primeIndex113 : Nat.Prime 141912771239 := primeBlock11.2.2.2.1

private theorem primeIndex114 : Nat.Prime 165768537521 := primeBlock11.2.2.2.2.1

private theorem primeIndex115 : Nat.Prime 177519233483 := primeBlock11.2.2.2.2.2.1

private theorem primeIndex116 : Nat.Prime 773339215189 := primeBlock11.2.2.2.2.2.2.1

private theorem primeIndex117 : Nat.Prime 1246977386971 := primeBlock11.2.2.2.2.2.2.2.1

private theorem primeIndex118 : Nat.Prime 1951402384429 := primeBlock11.2.2.2.2.2.2.2.2.1

private theorem primeIndex119 : Nat.Prime 4702664630197 := primeBlock11.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock12 : Nat.Prime 30277164043193 ∧ Nat.Prime 33714884229217 ∧ Nat.Prime 76632896469061 ∧ Nat.Prime 110366155999741 ∧ Nat.Prime 541028249071570661 ∧ Nat.Prime 6773252811881236867 ∧ Nat.Prime 36684968468392674349 ∧ Nat.Prime 23360190343863455255753897 ∧ Nat.Prime 36123396542237915182866917 ∧ Nat.Prime 199505629454028359771143201093 := by
  have primeIndex120 : Nat.Prime 30277164043193 := by
    apply prime_of_cert 30277164043193 3 [2, 2, 2, 11, 881, 1459, 267671] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex63
      | decide +kernel
  have primeIndex121 : Nat.Prime 33714884229217 := by
    apply prime_of_cert 33714884229217 5 [2, 2, 2, 2, 2, 3, 523, 15091, 44497] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex23
      | exact primeIndex38
      | decide +kernel
  have primeIndex122 : Nat.Prime 76632896469061 := by
    apply prime_of_cert 76632896469061 2 [2, 2, 3, 3, 3, 5, 141912771239] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex113
      | decide +kernel
  have primeIndex123 : Nat.Prime 110366155999741 := by
    apply prime_of_cert 110366155999741 10 [2, 2, 3, 5, 1433, 1283625913] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex103
      | decide +kernel
  have primeIndex124 : Nat.Prime 541028249071570661 := by
    apply prime_of_cert 541028249071570661 10 [2, 2, 5, 353, 76632896469061] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex122
      | decide +kernel
  have primeIndex125 : Nat.Prime 6773252811881236867 := by
    apply prime_of_cert 6773252811881236867 2 [2, 3, 3, 11161, 33714884229217] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex16
      | exact primeIndex121
      | decide +kernel
  have primeIndex126 : Nat.Prime 36684968468392674349 := by
    apply prime_of_cert 36684968468392674349 6 [2, 2, 3, 907, 5981, 298937, 1885151] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex5
      | exact primeIndex65
      | exact primeIndex78
      | decide +kernel
  have primeIndex127 : Nat.Prime 23360190343863455255753897 := by
    apply prime_of_cert 23360190343863455255753897 3 [2, 2, 2, 593, 727, 6773252811881236867] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex125
      | decide +kernel
  have primeIndex128 : Nat.Prime 36123396542237915182866917 := by
    apply prime_of_cert 36123396542237915182866917 3 [2, 2, 7, 1103, 1499, 4395497, 177519233483] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex83
      | exact primeIndex115
      | decide +kernel
  have primeIndex129 : Nat.Prime 199505629454028359771143201093 := by
    apply prime_of_cert 199505629454028359771143201093 7 [2, 2, 3, 11, 23, 1291, 61687, 661721, 1246977386971] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex43
      | exact primeIndex71
      | exact primeIndex117
      | decide +kernel
  exact ⟨primeIndex120, primeIndex121, primeIndex122, primeIndex123, primeIndex124, primeIndex125, primeIndex126, primeIndex127, primeIndex128, primeIndex129⟩

private theorem primeIndex120 : Nat.Prime 30277164043193 := primeBlock12.1

private theorem primeIndex121 : Nat.Prime 33714884229217 := primeBlock12.2.1

private theorem primeIndex122 : Nat.Prime 76632896469061 := primeBlock12.2.2.1

private theorem primeIndex123 : Nat.Prime 110366155999741 := primeBlock12.2.2.2.1

private theorem primeIndex124 : Nat.Prime 541028249071570661 := primeBlock12.2.2.2.2.1

private theorem primeIndex125 : Nat.Prime 6773252811881236867 := primeBlock12.2.2.2.2.2.1

private theorem primeIndex126 : Nat.Prime 36684968468392674349 := primeBlock12.2.2.2.2.2.2.1

private theorem primeIndex127 : Nat.Prime 23360190343863455255753897 := primeBlock12.2.2.2.2.2.2.2.1

private theorem primeIndex128 : Nat.Prime 36123396542237915182866917 := primeBlock12.2.2.2.2.2.2.2.2.1

private theorem primeIndex129 : Nat.Prime 199505629454028359771143201093 := primeBlock12.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem primeBlock13 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  have primeIndex130 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
    apply prime_of_cert 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 [2, 2, 3, 3, 3, 5, 11, 29, 31, 41, 43, 71, 113, 127, 281, 283, 86171, 122921, 1681003, 7416361, 47392381, 35273039401, 111349165273, 165768537521] (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact primeIndex47
      | exact primeIndex54
      | exact primeIndex77
      | exact primeIndex86
      | exact primeIndex96
      | exact primeIndex109
      | exact primeIndex112
      | exact primeIndex114
      | decide +kernel
  exact primeIndex130

private theorem primeIndex130 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := primeBlock13


private theorem mod_of_dvd_two_mod_four {d m : ℕ} (hd : d ∣ m) (hd2 : d % 2 = 1) (hm : m % 4 = 2) :
    m % (2 * (2 * d)) = 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 4 = 2 := by
    have h1 := Nat.mul_mod d k 4
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hd4 with h | h <;> interval_cases hkk : k % 4 <;> simp_all
  have hd0 : 0 < d := by omega
  have hk' : k = 4 * (k / 4) + 2 := by omega
  rw [hk', show d * (4 * (k / 4) + 2) = 2 * d + 2 * (2 * d) * (k / 4) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]


/-- Exhaust the 101 prime indices left by the parent residue test below 1523.
Each row supplies a factor of 2^(2*r)+1 and a short closure obstruction. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem strongerIndex {m K K' : ℕ} {P : Finset ℕ} (C : Ctx 8 11 P m K K')
    (binary : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ 2^m+1 → p ∈ P)
    (h5 : 5 ∈ P) (h13 : 13 ∉ P) (h4 : m%4=2) {r : ℕ}
    (hr : r.Prime) (ho : Odd r) (hd : r ∣ m) (lower : 131 ≤ r)
    (res : r%8=1 ∨ r%8=3) : 1523 ≤ r := by
  by_contra! small
  have sieve : ∀ a : Fin 1523, 131 ≤ a.val → a.val.Prime → (a.val%8=1 ∨ a.val%8=3) → a.val ∈ [131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 307, 313, 331, 337, 347, 353, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 857, 859, 881, 883, 907, 929, 937, 947, 953, 971, 977, 1009, 1019, 1033, 1049, 1051, 1091, 1097, 1123, 1129, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1249, 1259, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1409, 1427, 1433, 1451, 1459, 1481, 1483, 1489, 1499] := by decide +kernel
  have choices := sieve ⟨r,small⟩ lower hr res
  have lift : 2^(2*r)+1 ∣ 2^m+1 := by
    simpa only [Nat.add_comm 1 _] using one_add_pow_dvd_of_odd_mul
      (z:=2) (e0:=2*r) (mod_of_dvd_two_mod_four hd (Nat.odd_iff.mp ho) h4)
  have seed (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 11) (h : q ∣ 2^(2*r)+1) : q ∈ P :=
    binary q hp h2 hz (h.trans lift)
  have bad3 (q : ℕ) (hq : q ∈ P) (hne : q ≠ 5) (h : 3 ∣ q+1) : False :=
    hne (C.s3 3 (by decide) (by decide) (by decide) q hq 5 h5 h (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have v0 := seed 269665073 primeIndex101 (by decide) (by decide) (by decide +kernel)
    exact bad3 269665073 v0 (by decide) (by decide +kernel)
  · have v0 := seed 189061 primeIndex59 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 94531 primeIndex50 (by decide) (by decide) 189061 v0 (by decide +kernel)
    have v2 := C.s1 23633 primeIndex31 (by decide) (by decide) 94531 v1 (by decide +kernel)
    exact bad3 23633 v2 (by decide) (by decide +kernel)
  · have v0 := seed 557 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 557 v0 (by decide) (by decide +kernel)
  · have v0 := seed 653 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 653 v0 (by decide) (by decide +kernel)
  · have v0 := seed 31815461 primeIndex94 (by decide) (by decide) (by decide +kernel)
    exact bad3 31815461 v0 (by decide) (by decide +kernel)
  · have v0 := seed 773 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 773 v0 (by decide) (by decide +kernel)
  · have v0 := seed 95110361 primeIndex100 (by decide) (by decide) (by decide +kernel)
    exact bad3 95110361 v0 (by decide) (by decide +kernel)
  · have v0 := seed 5449 primeIndex4 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 5449 v0 (by decide +kernel)
  · have v0 := seed 30757 primeIndex32 (by decide) (by decide) (by decide +kernel)
    exact C.s6 13 (by decide +kernel) (by decide) (by decide) 30757 v0 (by decide +kernel)
  · have v0 := seed 15594629 primeIndex90 (by decide) (by decide) (by decide +kernel)
    exact bad3 15594629 v0 (by decide) (by decide +kernel)
  · have v0 := seed 5021 primeIndex0 (by decide) (by decide) (by decide +kernel)
    exact bad3 5021 v0 (by decide) (by decide +kernel)
  · have v0 := seed 28564009 primeIndex93 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 28564009 v0 (by decide +kernel)
  · have v0 := seed 3827221 primeIndex82 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 461 (by decide +kernel) (by decide) (by decide) 3827221 v0 (by decide +kernel)
    exact bad3 461 v1 (by decide) (by decide +kernel)
  · have v0 := seed 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 primeIndex130 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 37 (by decide +kernel) (by decide) (by decide) 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 v0 (by decide +kernel)
    have v2 := C.s1 19 (by decide +kernel) (by decide) (by decide) 37 v1 (by decide +kernel)
    exact C.hc5 19 v2 (by decide +kernel)
  · have v0 := seed 1229 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 1229 v0 (by decide) (by decide +kernel)
  · have v0 := seed 42569 primeIndex37 (by decide) (by decide) (by decide +kernel)
    exact bad3 42569 v0 (by decide) (by decide +kernel)
  · have v0 := seed 589181 primeIndex69 (by decide) (by decide) (by decide +kernel)
    exact bad3 589181 v0 (by decide) (by decide +kernel)
  · have v0 := seed 5393 primeIndex3 (by decide) (by decide) (by decide +kernel)
    exact bad3 5393 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2777 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 2777 v0 (by decide) (by decide +kernel)
  · have v0 := seed 541028249071570661 primeIndex124 (by decide) (by decide) (by decide +kernel)
    exact bad3 541028249071570661 v0 (by decide) (by decide +kernel)
  · have v0 := seed 4549 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact C.hc5 4549 v0 (by decide +kernel)
  · have v0 := seed 3209 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 3209 v0 (by decide) (by decide +kernel)
  · have v0 := seed 1637 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 1637 v0 (by decide) (by decide +kernel)
  · have v0 := seed 53633 primeIndex40 (by decide) (by decide) (by decide +kernel)
    exact bad3 53633 v0 (by decide) (by decide +kernel)
  · have v0 := seed 1733 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 1733 v0 (by decide) (by decide +kernel)
  · have v0 := seed 773339215189 primeIndex116 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 773339215189 v0 (by decide +kernel)
  · have v0 := seed 3593 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 3593 v0 (by decide) (by decide +kernel)
  · have v0 := seed 71293 primeIndex44 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 829 (by decide +kernel) (by decide) (by decide) 71293 v0 (by decide +kernel)
    exact C.hc5 829 v1 (by decide +kernel)
  · have v0 := seed 1372981 primeIndex75 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 13 (by decide +kernel) (by decide) (by decide) 1372981 v0 (by decide +kernel)
    exact h13 v1
  · have v0 := seed 3929 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 3929 v0 (by decide) (by decide +kernel)
  · have v0 := seed 1997 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 1997 v0 (by decide) (by decide +kernel)
  · have v0 := seed 16673 primeIndex26 (by decide) (by decide) (by decide +kernel)
    exact bad3 16673 v0 (by decide) (by decide +kernel)
  · have v0 := seed 8369 primeIndex10 (by decide) (by decide) (by decide +kernel)
    exact bad3 8369 v0 (by decide) (by decide +kernel)
  · have v0 := seed 67887077 primeIndex99 (by decide) (by decide) (by decide +kernel)
    exact bad3 67887077 v0 (by decide) (by decide +kernel)
  · have v0 := seed 51797 primeIndex39 (by decide) (by decide) (by decide +kernel)
    exact bad3 51797 v0 (by decide) (by decide +kernel)
  · have v0 := seed 257189 primeIndex62 (by decide) (by decide) (by decide +kernel)
    exact bad3 257189 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2384497 primeIndex79 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 47 (by decide +kernel) (by decide) (by decide) 2384497 v0 (by decide +kernel)
    exact bad3 47 v1 (by decide) (by decide +kernel)
  · have v0 := seed 2309 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 2309 v0 (by decide) (by decide +kernel)
  · have v0 := seed 35221 primeIndex33 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 1601 (by decide +kernel) (by decide) (by decide) 35221 v0 (by decide +kernel)
    exact bad3 1601 v1 (by decide) (by decide +kernel)
  · have v0 := seed 23360190343863455255753897 primeIndex127 (by decide) (by decide) (by decide +kernel)
    exact bad3 23360190343863455255753897 v0 (by decide) (by decide +kernel)
  · have v0 := seed 7213 primeIndex8 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 3607 (by decide +kernel) (by decide) (by decide) 7213 v0 (by decide +kernel)
    have v2 := C.s1 41 (by decide +kernel) (by decide) (by decide) 3607 v1 (by decide +kernel)
    exact bad3 41 v2 (by decide) (by decide +kernel)
  · have v0 := seed 86381 primeIndex48 (by decide) (by decide) (by decide +kernel)
    exact bad3 86381 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2477 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 2477 v0 (by decide) (by decide +kernel)
  · have v0 := seed 62248793 primeIndex98 (by decide) (by decide) (by decide +kernel)
    exact bad3 62248793 v0 (by decide) (by decide +kernel)
  · have v0 := seed 7981661881 primeIndex107 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 53 (by decide +kernel) (by decide) (by decide) 7981661881 v0 (by decide +kernel)
    exact bad3 53 v1 (by decide) (by decide +kernel)
  · have v0 := seed 5273 primeIndex2 (by decide) (by decide) (by decide +kernel)
    exact bad3 5273 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2693 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 2693 v0 (by decide) (by decide +kernel)
  · have v0 := seed 1951402384429 primeIndex118 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 1951402384429 v0 (by decide +kernel)
  · have v0 := seed 11057 primeIndex15 (by decide) (by decide) (by decide +kernel)
    exact bad3 11057 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2957 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 2957 v0 (by decide) (by decide +kernel)
  · have v0 := seed 82189 primeIndex46 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 82189 v0 (by decide +kernel)
  · have v0 := seed 1508116661 primeIndex104 (by decide) (by decide) (by decide +kernel)
    exact bad3 1508116661 v0 (by decide) (by decide +kernel)
  · have v0 := seed 406093 primeIndex67 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 13 (by decide +kernel) (by decide) (by decide) 406093 v0 (by decide +kernel)
    exact h13 v1
  · have v0 := seed 6473 primeIndex6 (by decide) (by decide) (by decide +kernel)
    exact bad3 6473 v0 (by decide) (by decide +kernel)
  · have v0 := seed 5336381 primeIndex85 (by decide) (by decide) (by decide +kernel)
    exact bad3 5336381 v0 (by decide) (by decide +kernel)
  · have v0 := seed 36389 primeIndex34 (by decide) (by decide) (by decide +kernel)
    exact bad3 36389 v0 (by decide) (by decide +kernel)
  · have v0 := seed 4702664630197 primeIndex119 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 227 (by decide +kernel) (by decide) (by decide) 4702664630197 v0 (by decide +kernel)
    exact bad3 227 v1 (by decide) (by decide +kernel)
  · have v0 := seed 41233 primeIndex36 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 53 (by decide +kernel) (by decide) (by decide) 41233 v0 (by decide +kernel)
    exact bad3 53 v1 (by decide) (by decide +kernel)
  · have v0 := seed 292493 primeIndex64 (by decide) (by decide) (by decide +kernel)
    exact bad3 292493 v0 (by decide) (by decide +kernel)
  · have v0 := seed 3533 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 3533 v0 (by decide) (by decide +kernel)
  · have v0 := seed 36684968468392674349 primeIndex126 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 36684968468392674349 v0 (by decide +kernel)
  · have v0 := seed 7433 primeIndex9 (by decide) (by decide) (by decide +kernel)
    exact bad3 7433 v0 (by decide) (by decide +kernel)
  · have v0 := seed 802073 primeIndex74 (by decide) (by decide) (by decide +kernel)
    exact bad3 802073 v0 (by decide) (by decide +kernel)
  · have v0 := seed 189401 primeIndex60 (by decide) (by decide) (by decide +kernel)
    exact bad3 189401 v0 (by decide) (by decide +kernel)
  · have v0 := seed 20405494957 primeIndex108 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 139 (by decide +kernel) (by decide) (by decide) 20405494957 v0 (by decide +kernel)
    exact C.hc5 139 v1 (by decide +kernel)
  · have v0 := seed 19421 primeIndex28 (by decide) (by decide) (by decide +kernel)
    exact bad3 19421 v0 (by decide) (by decide +kernel)
  · have v0 := seed 36716449417 primeIndex110 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 23 (by decide +kernel) (by decide) (by decide) 36716449417 v0 (by decide +kernel)
    exact bad3 23 v1 (by decide) (by decide +kernel)
  · have v0 := seed 12109 primeIndex20 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 12109 v0 (by decide +kernel)
  · have v0 := seed 61141 primeIndex42 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 19 (by decide +kernel) (by decide) (by decide) 61141 v0 (by decide +kernel)
    exact C.hc5 19 v1 (by decide +kernel)
  · have v0 := seed 4133 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 4133 v0 (by decide) (by decide +kernel)
  · have v0 := seed 4640777 primeIndex84 (by decide) (by decide) (by decide +kernel)
    exact bad3 4640777 v0 (by decide) (by decide +kernel)
  · have v0 := seed 92489 primeIndex49 (by decide) (by decide) (by decide +kernel)
    exact bad3 92489 v0 (by decide) (by decide +kernel)
  · have v0 := seed 13093 primeIndex21 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 6547 primeIndex7 (by decide) (by decide) 13093 v0 (by decide +kernel)
    have v2 := C.s1 1637 (by decide +kernel) (by decide) (by decide) 6547 v1 (by decide +kernel)
    exact bad3 1637 v2 (by decide) (by decide +kernel)
  · have v0 := seed 114089 primeIndex53 (by decide) (by decide) (by decide +kernel)
    exact bad3 114089 v0 (by decide) (by decide +kernel)
  · have v0 := seed 4493 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 4493 v0 (by decide) (by decide +kernel)
  · have v0 := seed 4517 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    exact bad3 4517 v0 (by decide) (by decide +kernel)
  · have v0 := seed 152197 primeIndex57 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 76099 primeIndex45 (by decide) (by decide) 152197 v0 (by decide +kernel)
    exact C.hc5 76099 v1 (by decide +kernel)
  · have v0 := seed 37217 primeIndex35 (by decide) (by decide) (by decide +kernel)
    exact bad3 37217 v0 (by decide) (by decide +kernel)
  · have v0 := seed 13152673 primeIndex88 (by decide) (by decide) (by decide +kernel)
    exact C.s6 19 (by decide +kernel) (by decide) (by decide) 13152673 v0 (by decide +kernel)
  · have v0 := seed 9497 primeIndex13 (by decide) (by decide) (by decide +kernel)
    exact bad3 9497 v0 (by decide) (by decide +kernel)
  · have v0 := seed 55665356141 primeIndex111 (by decide) (by decide) (by decide +kernel)
    exact bad3 55665356141 v0 (by decide) (by decide +kernel)
  · have v0 := seed 2786321 primeIndex80 (by decide) (by decide) (by decide +kernel)
    exact bad3 2786321 v0 (by decide) (by decide +kernel)
  · have v0 := seed 321289 primeIndex66 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 321289 v0 (by decide +kernel)
  · have v0 := seed 529577 primeIndex68 (by decide) (by decide) (by decide +kernel)
    exact bad3 529577 v0 (by decide) (by decide +kernel)
  · have v0 := seed 28277141 primeIndex92 (by decide) (by decide) (by decide +kernel)
    exact bad3 28277141 v0 (by decide) (by decide +kernel)
  · have v0 := seed 35564761 primeIndex95 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 23 (by decide +kernel) (by decide) (by decide) 35564761 v0 (by decide +kernel)
    exact bad3 23 v1 (by decide) (by decide +kernel)
  · have v0 := seed 10313 primeIndex14 (by decide) (by decide) (by decide +kernel)
    exact bad3 10313 v0 (by decide) (by decide +kernel)
  · have v0 := seed 199505629454028359771143201093 primeIndex129 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 13 (by decide +kernel) (by decide) (by decide) 199505629454028359771143201093 v0 (by decide +kernel)
    exact h13 v1
  · have v0 := seed 5189 primeIndex1 (by decide) (by decide) (by decide +kernel)
    exact bad3 5189 v0 (by decide) (by decide +kernel)
  · have v0 := seed 109789 primeIndex52 (by decide) (by decide) (by decide +kernel)
    exact C.hc5 109789 v0 (by decide +kernel)
  · have v0 := seed 592880653 primeIndex102 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 47 (by decide +kernel) (by decide) (by decide) 592880653 v0 (by decide +kernel)
    exact bad3 47 v1 (by decide) (by decide +kernel)
  · have v0 := seed 157877 primeIndex58 (by decide) (by decide) (by decide +kernel)
    exact bad3 157877 v0 (by decide) (by decide +kernel)
  · have v0 := seed 11273 primeIndex18 (by decide) (by decide) (by decide +kernel)
    exact bad3 11273 v0 (by decide) (by decide +kernel)
  · have v0 := seed 713501 primeIndex73 (by decide) (by decide) (by decide +kernel)
    exact bad3 713501 v0 (by decide) (by decide +kernel)
  · have v0 := seed 110366155999741 primeIndex123 (by decide) (by decide) (by decide +kernel)
    exact C.s6 19 (by decide +kernel) (by decide) (by decide) 110366155999741 v0 (by decide +kernel)
  · have v0 := seed 133493 primeIndex56 (by decide) (by decide) (by decide +kernel)
    exact bad3 133493 v0 (by decide) (by decide +kernel)
  · have v0 := seed 30277164043193 primeIndex120 (by decide) (by decide) (by decide +kernel)
    exact bad3 30277164043193 v0 (by decide) (by decide +kernel)
  · have v0 := seed 3424073 primeIndex81 (by decide) (by decide) (by decide +kernel)
    exact bad3 3424073 v0 (by decide) (by decide +kernel)
  · have v0 := seed 26071141 primeIndex91 (by decide) (by decide) (by decide +kernel)
    have v1 := C.s1 13035571 primeIndex87 (by decide) (by decide) 26071141 v0 (by decide +kernel)
    have v2 := C.s1 23 (by decide +kernel) (by decide) (by decide) 13035571 v1 (by decide +kernel)
    exact bad3 23 v2 (by decide) (by decide +kernel)
  · have v0 := seed 59561 primeIndex41 (by decide) (by decide) (by decide +kernel)
    exact bad3 59561 v0 (by decide) (by decide +kernel)
  · have v0 := seed 36123396542237915182866917 primeIndex128 (by decide) (by decide) (by decide +kernel)
    exact bad3 36123396542237915182866917 v0 (by decide) (by decide +kernel)

/-- The supplier of seven is 223, with 487 present. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 1523 ≤ r) →
    31 ∣ n → 43 ∣ n → 61 ∣ n → 127 ∣ n → 241 ∣ n → 223 ∣ n → 487 ∣ n → ¬ 307 ∣ n → ¬ 967 ∣ n →
    padicValNat 2 n ≤ A

/-- The supplier of seven is 223, with 967 present. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 1523 ≤ r) →
    31 ∣ n → 43 ∣ n → 61 ∣ n → 127 ∣ n → 241 ∣ n → 223 ∣ n → 967 ∣ n → ¬ 307 ∣ n → ¬ 487 ∣ n →
    padicValNat 2 n ≤ A

/-- The supplier of seven is 307, with 487 and 967 present. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 1523 ≤ r) →
    31 ∣ n → 43 ∣ n → 61 ∣ n → 127 ∣ n → 241 ∣ n → 307 ∣ n → 487 ∣ n → 967 ∣ n → ¬ 223 ∣ n → ¬ 613 ∣ n →
    padicValNat 2 n ≤ A

/-- The supplier of seven is 307, with 613 and 967 present. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 1523 ≤ r) →
    31 ∣ n → 43 ∣ n → 61 ∣ n → 127 ∣ n → 241 ∣ n → 307 ∣ n → 613 ∣ n → 967 ∣ n → ¬ 223 ∣ n → ¬ 487 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1.H1 :=
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 1400000 in
  by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨D, hD⟩ ⟨F, hF⟩
  refine ⟨max 63 (max A (max B (max D F))), ?_⟩
  intro n h hs he ha h20 h28 h3 h5 h7 h13 hpr
  by_cases hm : 64 ≤ padicValNat 2 n
  swap
  · omega
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated h.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  have iffP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 11) : p ∈ P ↔ p ∣ n := by
    simp [P,Finset.mem_erase,h2,hz,Nat.mem_primeFactors,hp,h.2.ne']
  have zP : 11 ∉ P := by simp [P]
  have below (p : ℕ) (hp : p ∈ P) : ¬ p < 3 := by
    have hl := (hP p hp).1.two_le
    have hn := (hP p hp).2
    omega
  have state (X Y : List ℕ) (i : ∀ x ∈ X, x ∈ P) (nd : X.Nodup) (a : ∀ y ∈ Y, y ∉ P) : St P X Y 3 :=
    ⟨i,nd,a,fun p hp hlt => (below p hp hlt).elim⟩
  have two : 2 ≤ n.factorization 11 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 11)
      h.2.ne').mp ((hs 11).2 rfl).2.2
  have C := setting hP E hm 8 (by omega) ha
  have fromP (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have m3 : 3 ∈ P := (iffP 3 (by decide) (by decide) (by decide)).mpr h3
  have m5 : 5 ∈ P := (iffP 5 (by decide) (by decide) (by decide)).mpr h5
  have m7 : 7 ∈ P := (iffP 7 (by decide) (by decide) (by decide)).mpr h7
  have m13 : 13 ∉ P := fun hh => h13 (fromP 13 hh)
  have binary := (facts hP eleven_only E).2.1
  have better (r : ℕ) (hr : r.Prime) (ho : Odd r) (hd : r ∣ padicValNat 2 n) : 1523 ≤ r :=
    strongerIndex C (fun p hp h2 h11 hh => binary p hp h2 (by simpa using h11) hh)
      m5 m13 ha hr ho hd (hpr r hr ho hd)
      (NovemberFiveIndex.seed_restriction (z := 11) h (by decide) (Or.inl rfl) hs ha h5 hd ho)
  have m43 : 43 ∈ P := by
    by_contra missing
    apply need43 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have m31 : 31 ∈ P := by
    by_contra missing
    apply need31 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have m61 : 61 ∈ P := by
    by_contra missing
    apply need61 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have m127 : 127 ∈ P := by
    by_contra missing
    apply need127 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have m241 : 241 ∈ P := by
    by_contra missing
    apply need241 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have ssupply7 : 223 ∈ P ∨ 307 ∈ P := by
    by_contra missing
    have ⟨noFirst, noSecond⟩ := not_or.mp missing
    apply supply7 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
  have swith223 : 223 ∈ P → 487 ∈ P ∨ 967 ∈ P := by
    intro m223
    by_contra missing
    have ⟨noFirst, noSecond⟩ := not_or.mp missing
    apply with223 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
  have sneed967 : 307 ∈ P → 967 ∈ P := by
    intro m307
    by_contra missing
    apply need967 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
  have swith307 : 307 ∈ P → 487 ∈ P ∨ 613 ∈ P := by
    intro m307
    by_contra missing
    have ⟨noFirst, noSecond⟩ := not_or.mp missing
    apply with307 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> assumption
  have sover223 : 223 ∈ P → 487 ∈ P → 967 ∈ P → False := by
    intro m223 m487 m967
    apply over223 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> assumption
  have sover307 : 307 ∈ P → 487 ∈ P → 613 ∈ P → 967 ∈ P → False := by
    intro m307 m487 m613 m967
    apply over307 C
    refine state _ _ ?_ (by decide) ?_
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> assumption
  have one7 : 223 ∈ P → 307 ∈ P → False := by
    intro u v
    have eq := C.s3 7 (by decide) (by decide) (by decide) 223 u 307 v (by decide) (by decide)
    omega
  rcases ssupply7 with u | v
  · have v' : 307 ∉ P := one7 u
    rcases swith223 u with l | k
    · have k' : 967 ∉ P := sover223 u l
      have val := hA n h hs he ha h20 h28 h3 h5 h7 h13 better
        (fromP 31 m31) (fromP 43 m43) (fromP 61 m61) (fromP 127 m127) (fromP 241 m241)
        (fromP 223 u) (fromP 487 l)
        (fun hn => v' ((iffP 307 (by decide) (by decide) (by decide)).mpr hn)) (fun hn => k' ((iffP 967 (by decide) (by decide) (by decide)).mpr hn))
      omega
    · have l' : 487 ∉ P := fun l => sover223 u l k
      have val := hB n h hs he ha h20 h28 h3 h5 h7 h13 better
        (fromP 31 m31) (fromP 43 m43) (fromP 61 m61) (fromP 127 m127) (fromP 241 m241)
        (fromP 223 u) (fromP 967 k)
        (fun hn => v' ((iffP 307 (by decide) (by decide) (by decide)).mpr hn)) (fun hn => l' ((iffP 487 (by decide) (by decide) (by decide)).mpr hn))
      omega
  · have u' : 223 ∉ P := fun u => one7 u v
    have k := sneed967 v
    rcases swith307 v with l | d
    · have d' : 613 ∉ P := fun d => sover307 v l d k
      have val := hD n h hs he ha h20 h28 h3 h5 h7 h13 better
        (fromP 31 m31) (fromP 43 m43) (fromP 61 m61) (fromP 127 m127) (fromP 241 m241)
        (fromP 307 v) (fromP 487 l) (fromP 967 k)
        (fun hn => u' ((iffP 223 (by decide) (by decide) (by decide)).mpr hn)) (fun hn => d' ((iffP 613 (by decide) (by decide) (by decide)).mpr hn))
      omega
    · have l' : 487 ∉ P := fun l => sover307 v l d k
      have val := hF n h hs he ha h20 h28 h3 h5 h7 h13 better
        (fromP 31 m31) (fromP 43 m43) (fromP 61 m61) (fromP 127 m127) (fromP 241 m241)
        (fromP 307 v) (fromP 613 d) (fromP 967 k)
        (fun hn => u' ((iffP 223 (by decide) (by decide) (by decide)).mpr hn)) (fun hn => l' ((iffP 487 (by decide) (by decide) (by decide)).mpr hn))
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1
