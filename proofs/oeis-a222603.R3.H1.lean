import OMAReductions.R_oeis_a222603_R3

-- Step oeis-a222603.R3.H1: hypothesis H1 of reduction oeis-a222603.R3
-- Credit: @DomTheDeveloper

namespace OMA.P_oeis_a222603_R3_H1

open OMA.S_oeis_a222603

theorem prac_iff (n : ℕ) : IsPractical n ↔
    0 < n ∧ ∀ m ∈ Finset.range (n + 1), ∃ s ∈ n.divisors.powerset, s.sum id = m := by
  simp only [IsPractical, Finset.mem_range, Finset.mem_powerset, Nat.lt_succ_iff]

instance : DecidablePred IsPractical := fun n => decidable_of_iff _ (prac_iff n).symm

theorem prac_two_mul {p : ℕ} (hp : IsPractical p) : IsPractical (2 * p) := by
  obtain ⟨hp0, hp⟩ := hp
  have hsub : p.divisors ⊆ (2 * p).divisors := Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left _ _)
  refine ⟨by omega, fun m hm => ?_⟩
  by_cases hmp : m ≤ p
  · obtain ⟨s, hs, hsum⟩ := hp m hmp
    exact ⟨s, hs.trans hsub, hsum⟩
  · by_cases hm2 : m = 2 * p
    · refine ⟨{2 * p}, ?_, by simp [hm2]⟩
      simp [Nat.mem_divisors]; omega
    · obtain ⟨s, hs, hsum⟩ := hp (m - p) (by omega)
      have hps : p ∉ s := by
        intro hin
        have : p ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hin
        omega
      refine ⟨insert p s, ?_, ?_⟩
      · rw [Finset.insert_subset_iff]
        exact ⟨Nat.mem_divisors.2 ⟨dvd_mul_left _ _, by omega⟩, hs.trans hsub⟩
      · rw [Finset.sum_insert hps, hsum]; simp; omega

end OMA.P_oeis_a222603_R3_H1

open OMA.S_oeis_a222603 OMA.P_oeis_a222603_R3_H1 in
theorem OMA.solution : OMA.R_oeis_a222603_R3.H1 := by
  show ∀ p : ℕ, IsPractical p → p < h p ∧ IsPractical (h p) ∧ h p ≤ 2 * p
  intro p hp
  have h2 : IsPractical 2 := by decide
  have hmem : 2 * p ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)} :=
    ⟨by have := hp.1; omega, prac_two_mul hp, 2, h2, by ring⟩
  have hin := Nat.sInf_mem ⟨_, hmem⟩
  exact ⟨hin.1, hin.2.1, Nat.sInf_le hmem⟩

