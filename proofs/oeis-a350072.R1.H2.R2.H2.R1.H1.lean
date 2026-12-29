import OMAReductions.R_oeis_a350072_R1_H2_R2_H2_R1

-- Step oeis-a350072.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a350072.R1.H2.R2.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (S : Finset ℕ), 2 ∈ S → 17 ≤ S.card →     (∀ p ∈ S, p.Prime ∧ p % 6 = 5 ∧ nextPrime p % 6 = 1) →     (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → ∃ u ∈ S, nextPrime u = q) →     (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →       ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ p^2+p+1) →     ∀ M ∈ S, 4624 ≤ nextPrime M → (∀ p ∈ S, p ≠ M → 4 * nextPrime p ≤ M) →       ¬ (∏ p ∈ S, (p^2+p+1)) ∣ (∏ p ∈ S, nextPrime p ^ 2)

theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R2_H2_R1.H1 := by
  intro S htwo _ facts
  have bad : (2 : ℕ) % 6 = 5 := (facts 2 htwo).2.1
  exact absurd bad (by decide)
