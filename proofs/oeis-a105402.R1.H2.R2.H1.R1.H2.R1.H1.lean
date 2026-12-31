import OMAReductions.R_oeis_a105402_R1_H2_R2_H1_R1_H2_R1

-- Step oeis-a105402.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a105402.R1.H2.R2.H1.R1.H2.R1
-- Credit: @AIandLabor
-- H1 := ∀ (S : Finset ℕ), 2 ∈ S → 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p) → (∃ p ∈ S, p % 3 = 1) →     (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (p % 3 = 1 → 5 ≤ m) ∧       (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧       ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →     False

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a105402_R1_H2_R2_H1_R1_H2_R1.H1
  intro S h2_in _ h_prime _ _
  have h_pr := h_prime 2 h2_in
  have h3 := h_pr.2
  have h2_prime := h_pr.1
  have : 2 % 2 = 0 := rfl
  have : ¬ 3 < 2 := by norm_num
  exact this h3
