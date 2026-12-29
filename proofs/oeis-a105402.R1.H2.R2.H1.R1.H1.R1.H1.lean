import OMAReductions.R_oeis_a105402_R1_H2_R2_H1_R1_H1_R1

-- Step oeis-a105402.R1.H2.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a105402.R1.H2.R2.H1.R1.H1.R1
-- Credit: @AIandLabor
-- H1 := ∀ (S : Finset ℕ), 2 ∈ S → 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p % 3 = 2) →     (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧       ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →     False

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H1_R1.H1
  intro S h2S _ hP _
  rcases hP 2 h2S with ⟨_, h3lt2, _⟩
  omega
