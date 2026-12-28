import OMAReductions.R_oeis_a054639_R1_H2_R1

-- Step oeis-a054639.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a054639.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ N : ℕ in atTop,     (@Nat.count (fun p : ℕ =>       (p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)) ∧       ∃ q > B, q.Prime ∧ 2 < q ∧ q ∣ p - 1 ∧         (2 : ZMod p) ^ ((p - 1) / q) = 1) (Classical.decPred _) N : ℝ) *       Real.log (N : ℝ) / N ≤ ε

theorem OMA.solution : OMA.R_oeis_a054639_R1_H2_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
