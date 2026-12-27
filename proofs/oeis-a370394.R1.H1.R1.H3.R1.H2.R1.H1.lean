import OMAReductions.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1

-- Problem: oeis-a370394.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade's cutoff, https://lefttosolve.com/r/151485
-- Source: https://oeis.org/A370394

/- Enumerate the quotient by 81 separately for each residue.
   Supply the first descending iterate for every case. -/
theorem OMA.solution : OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro q hq hr
  rcases hr with hr | hr | hr | hr
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 3 ∧ q = 81 * t + 16 :=
      ⟨q / 81, by omega, by omega⟩
    interval_cases t
    · exact ⟨23, by decide +kernel⟩
    · exact ⟨30, by decide +kernel⟩
    · exact ⟨23, by decide +kernel⟩
    · exact ⟨23, by decide +kernel⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 3 ∧ q = 81 * t + 52 :=
      ⟨q / 81, by omega, by omega⟩
    interval_cases t
    · exact ⟨28, by decide +kernel⟩
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨28, by decide +kernel⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 2 ∧ q = 81 * t + 67 :=
      ⟨q / 81, by omega, by omega⟩
    interval_cases t
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨35, by decide +kernel⟩
    · exact ⟨23, by decide +kernel⟩
  · obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t ≤ 2 ∧ q = 81 * t + 73 :=
      ⟨q / 81, by omega, by omega⟩
    interval_cases t
    · exact ⟨25, by decide +kernel⟩
    · exact ⟨28, by decide +kernel⟩
    · exact ⟨23, by decide +kernel⟩
