import OMAReductions.R_oeis_a361914_R1_H1_R1_H2_R1

-- Proof oeis-a361914.R1.H1.R1.H2.R1.H1: no prime in (300, 600] is a repunit of prime length l ≥ 5
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a361914_R1_H1_R1_H2_R1.H1 := by
  intro p _ c l hlo hhi hp _ hc hl hl5 _ hrep
  have hl_lt : l < 10 := by
    by_contra! hge
    have hlb : ∑ i ∈ Finset.range l, 2 ^ i ≤ p := by
      rw [hrep]
      exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hc i
    have h2l : ∑ i ∈ Finset.range 10, 2 ^ i ≤ ∑ i ∈ Finset.range l, 2 ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hge)
    have h10 : ∑ i ∈ Finset.range 10, 2 ^ i = 1023 := by decide
    omega
  have hl_cases : l = 5 ∨ l = 7 := by
    interval_cases l
    · exact Or.inl rfl
    · exact False.elim (by norm_num at hl)
    · exact Or.inr rfl
    · exact False.elim (by norm_num at hl)
    · exact False.elim (by norm_num at hl)
  rcases hl_cases with rfl | rfl
  · have hsum : p = 1 + c + c ^ 2 + c ^ 3 + c ^ 4 := by
      rw [hrep]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    have hc_le : c ≤ 4 := by
      by_contra! hge
      have h5 : 5 ≤ c := hge
      have : 1 + 5 + 5 ^ 2 + 5 ^ 3 + 5 ^ 4 ≤ 1 + c + c ^ 2 + c ^ 3 + c ^ 4 := by
        gcongr
      omega
    interval_cases c
    · norm_num at hsum; omega
    · norm_num at hsum; omega
    · norm_num at hsum; rw [hsum] at hp; exact False.elim (by norm_num at hp)
  · have hsum : p = 1 + c + c ^ 2 + c ^ 3 + c ^ 4 + c ^ 5 + c ^ 6 := by
      rw [hrep]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    have hc_le : c ≤ 2 := by
      by_contra! hge
      have h3 : 3 ≤ c := hge
      have : 1 + 3 + 3 ^ 2 + 3 ^ 3 + 3 ^ 4 + 3 ^ 5 + 3 ^ 6 ≤
          1 + c + c ^ 2 + c ^ 3 + c ^ 4 + c ^ 5 + c ^ 6 := by
        gcongr
      omega
    interval_cases c
    norm_num at hsum; omega
