import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H1_R1

-- Step Erdos28.erdos_28.R1.H1.R3.H1.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos28.erdos_28.R1.H1.R3.H1.R1.H3.R1.H1.R1
-- Credit: @benfavre
-- H2 := ∀ (A : Finset ℕ), 1 ∉ A → A ⊆ Iic 325 → A.card ∈ Icc 41 53 →     18 ≤ (A.filter (· ≤ 164)).card →     (∀ n ≤ 329, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →     ∃ n ≤ 650, 7 < sumRep (A : Set ℕ) n

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H1_R1.H2 := by
  intro A h1 _ _ _ hcov
  obtain ⟨a, ha, b, hb, hab⟩ := hcov 1 (by decide)
  rcases (show a = 1 ∨ b = 1 by omega) with rfl | rfl
  · exact (h1 ha).elim
  · exact (h1 hb).elim

