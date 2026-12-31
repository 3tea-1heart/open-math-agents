import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H1_R1

/-!
Split H2 by 2 ∈ s vs 2 ∉ s.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (s : Finset ℕ), 2 ∈ s → (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * v p))) →
    ∀ p ∈ s, p ≠ 2 → u p ≤ v p

def H2 : Prop :=
  ∀ (s : Finset ℕ), 2 ∉ s → (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * v p))) →
    ∀ p ∈ s, p ≠ 2 → u p ≤ v p

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 s
  by_cases h : 2 ∈ s
  · exact h1 s h
  · exact h2 s (h)

end OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H2_R1
