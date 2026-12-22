import OMAReductions.R_oeis_a072669_R1

-- k = count Prime n (Nat.nth_count); n + 1 is even and not 2, so count Prime (n + 2) = k + 1.
theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := fun n hn hn2 => by
  have : ¬ (n + 1).Prime := fun h => by
    rcases hn.eq_two_or_odd' with rfl | ho
    · norm_num at hn2
    rcases h.eq_two_or_odd' with h2 | h2
    · have := hn.two_le; omega
    · exact Nat.not_even_iff_odd.2 h2 ho.add_one
  exact ⟨_, Nat.nth_count hn, by rw [← Nat.nth_count hn2]; simp [Nat.count_succ, hn, this]⟩
