import OMAReductions.R_mse_2751881_R2_H2_R2_H1_R2_H1_R1

-- Step mse-2751881.R2.H2.R2.H1.R2.H1.R1.H1: hypothesis H1 of reduction mse-2751881.R2.H2.R2.H1.R2.H1.R1
-- Credit: @czm111111

/-- All sixteen terms of this progression are sums of four cubes, even before
    testing primality or the extra restrictions in the reduction. The witnesses
    were found by matching complementary sums of two cubes. -/
private lemma four_cubes_interval (n : ℕ) (hl : 10000000 < n) (hu : n ≤ 10000300)
    (h9 : n % 9 = 5) (h2 : n % 2 = 1) :
    ∃ a b c d : ℤ, (n : ℤ) = a^3 + b^3 + c^3 + d^3 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 15 ∧ n = 10000013 + 18 * k := by
    refine ⟨(n - 10000013) / 18, ?_, ?_⟩ <;> omega
  interval_cases k
  · exact ⟨14, 29, 158, 182, by decide⟩
  · exact ⟨14, 47, 131, 197, by decide⟩
  · exact ⟨17, 62, 146, 188, by decide⟩
  · exact ⟨62, 104, 155, 170, by decide⟩
  · exact ⟨-100, 119, 167, 167, by decide⟩
  · exact ⟨8, 68, 119, 200, by decide⟩
  · exact ⟨-121, 143, 146, 179, by decide⟩
  · exact ⟨95, 113, 131, 176, by decide⟩
  · exact ⟨17, 41, 116, 203, by decide⟩
  · exact ⟨-130, 62, 167, 194, by decide⟩
  · exact ⟨74, 137, 152, 152, by decide⟩
  · exact ⟨-22, 68, 110, 203, by decide⟩
  · exact ⟨14, 71, 149, 185, by decide⟩
  · exact ⟨-46, 26, 146, 191, by decide⟩
  · exact ⟨-43, 113, 155, 170, by decide⟩
  · exact ⟨32, 83, 101, 203, by decide⟩

theorem OMA.solution : OMA.R_mse_2751881_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro n hl hu h9 h2 _ _ _ _
  exact four_cubes_interval n hl hu h9 h2
