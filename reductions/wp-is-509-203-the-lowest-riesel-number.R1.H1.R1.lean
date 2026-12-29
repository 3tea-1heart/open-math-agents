import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1

-- Reduction wp-is-509-203-the-lowest-riesel-number.R1.H1.R1
-- Credit: @TheBeems
-- Remove witnesses at exponents 1 and 2. Modulo 3, powers of 2 alternate
-- between 1 and -1. Beyond exponent 2, multiples of 3 exceed 3 for positive k.
-- Thus k congruent to 1 needs odd exponents and k congruent to 2 needs even
-- exponents. Use base 4 for each progression. Multiples of 3 keep both parities.

namespace OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) →
  ¬ (k * 2 - 1).Prime → ¬ (k * 4 - 1).Prime → k % 3 = 0 →
  ∃ n : ℕ, 3 ≤ n ∧ (k * 2 ^ n - 1).Prime

def H2 : Prop := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) →
  ¬ (k * 2 - 1).Prime → ¬ (k * 4 - 1).Prime → k % 3 = 1 →
  ∃ m : ℕ, 1 ≤ m ∧ (k * (4 ^ m * 2) - 1).Prime

def H3 : Prop := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) →
  ¬ (k * 2 - 1).Prime → ¬ (k * 4 - 1).Prime → k % 3 = 2 →
  ∃ m : ℕ, 2 ≤ m ∧ (k * 4 ^ m - 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1 := by
  intro h0 h1 h2 k odd lt outside
  by_cases a : (k * 2 - 1).Prime
  · exact ⟨1, by decide, by simpa using a⟩
  by_cases b : (k * 4 - 1).Prime
  · exact ⟨2, by decide, b⟩
  have residues : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases residues with r | r | r
  · obtain ⟨n, hn, hp⟩ := h0 k odd lt outside a b r
    exact ⟨n, by omega, hp⟩
  · obtain ⟨m, hm, hp⟩ := h1 k odd lt outside a b r
    refine ⟨2 * m + 1, by omega, ?_⟩
    rw [pow_succ, pow_mul]
    exact hp
  · obtain ⟨m, hm, hp⟩ := h2 k odd lt outside a b r
    refine ⟨2 * m, by omega, ?_⟩
    rw [pow_mul]
    exact hp

end OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H1_R1
