import OMAReductions.R_oeis_a222603_R3

-- Step oeis-a222603.R3.H2: hypothesis H2 of reduction oeis-a222603.R3
-- Credit: @DomTheDeveloper

namespace OMA.P_oeis_a222603_R3_H2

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

def memb (p q : ℕ) : Prop := p < q ∧ IsPractical q ∧ q < 2 * (p + 1) ∧ IsPractical (2 * (p + 1) - q)
instance (p q : ℕ) : Decidable (memb p q) := by unfold memb; infer_instance

theorem mem_iff (p q : ℕ) : q ∈ {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)} ↔ memb p q := by
  constructor
  · rintro ⟨h1, h2, r, hr, he⟩
    have := hr.1
    refine ⟨h1, h2, by omega, ?_⟩
    rw [show 2 * (p + 1) - q = r by omega]; exact hr
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, _, h4, by omega⟩

theorem h_eq (p q : ℕ) (hq : memb p q) (hmin : ∀ q' ∈ Finset.range q, ¬ memb p q') : h p = q := by
  apply le_antisymm (Nat.sInf_le ((mem_iff p q).2 hq))
  apply le_csInf ⟨q, (mem_iff p q).2 hq⟩
  intro b hb
  by_contra hlt
  exact hmin b (Finset.mem_range.2 (by omega)) ((mem_iff p b).1 hb)

theorem adj (p q : ℕ) (hp : IsPractical p) (hq : memb p q) (hmin : ∀ q' ∈ Finset.range q, ¬ memb p q') :
    H.Reachable p q := by
  apply SimpleGraph.Adj.reachable
  rw [H, SimpleGraph.fromRel_adj]
  exact ⟨(Nat.ne_of_lt hq.1), Or.inl ⟨hp, hq.2.1, hq.1, h_eq p q hq hmin⟩⟩

end OMA.P_oeis_a222603_R3_H2

open OMA.S_oeis_a222603 OMA.P_oeis_a222603_R3_H2 in
theorem OMA.solution : OMA.R_oeis_a222603_R3.H2 := by
  show IsPractical 30 ∧ ∀ p : ℕ, IsPractical p → p ≤ 30 → H.Reachable 1 p
  have r2 : H.Reachable 1 2 := adj 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r4 : H.Reachable 1 4 := r2.trans (adj 2 4 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r6 : H.Reachable 1 6 := r4.trans (adj 4 6 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r8 : H.Reachable 1 8 := r6.trans (adj 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r12 : H.Reachable 1 12 := r8.trans (adj 8 12 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r18 : H.Reachable 1 18 := r12.trans (adj 12 18 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r16 : H.Reachable 1 16 := r18.trans (adj 16 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  have r20 : H.Reachable 1 20 := r18.trans (adj 18 20 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r24 : H.Reachable 1 24 := r20.trans (adj 20 24 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r30 : H.Reachable 1 30 := r24.trans (adj 24 30 (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have r28 : H.Reachable 1 28 := r30.trans (adj 28 30 (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  refine ⟨by decide +kernel, fun p hp hle => ?_⟩
  interval_cases p <;> first
    | exact SimpleGraph.Reachable.refl _
    | assumption
    | exact absurd hp (by decide +kernel)
