import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H2_R1

-- Step MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R2.H2.R1.H1: hypothesis H1 of reduction MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R2.H2.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ m : ℕ in atTop,     (((Finset.Icc 1 m).filter (fun k => ∀ i < 2 * k, ¬ Nat.nth Nat.Prime i ∣ S (2 * k))).card : ℝ) ≤       (1 + ε) * ((m : ℝ) / Real.log m)

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R2_H2_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
