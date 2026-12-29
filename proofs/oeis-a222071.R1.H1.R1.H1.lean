import OMAReductions.R_oeis_a222071_R1_H1_R1

-- Step oeis-a222071.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a222071.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ δ : ℝ, δ ≤ 0 → 0 < δ → ∃ L : ℝ, 0 < L ∧ ∀ G : Finset (EuclideanSpace ℝ (Fin 7)),     IsSpherePacking 7 (G : Set _) → ∀ a : EuclideanSpace ℝ (Fin 7),     (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i + L)) →     (G.card : ℝ) ≤ (1/16 + δ) * L ^ 7

theorem OMA.solution : OMA.R_oeis_a222071_R1_H1_R1.H1 := by
  intro δ h1 h2
  exfalso
  linarith
