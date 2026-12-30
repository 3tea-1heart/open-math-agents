import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3_H2_R1

/-!
Split H3 at t = 13.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1_H3_R1

open Filter Nat

def H1 : Prop :=
  ∀ t ∈ Finset.Icc 3 24, t ≤ 13 → ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
    0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∀ a : ℕ, 2 ≤ a → a + d ≤ N → (∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) →
      a.primeFactorsList.length + (a + d).primeFactorsList.length = t →
      ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
        b.primeFactorsList.length + (b + d).primeFactorsList.length < t

def H2 : Prop :=
  ∀ t ∈ Finset.Icc 3 24, 13 < t → ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ,
    0 < d → 2 ∣ d → (d : ℝ) ≤ C * Real.log N →
    ∀ a : ℕ, 2 ≤ a → a + d ≤ N → (∀ j : ℕ, 0 < j → j < d → ¬ (a + j).Prime) →
      a.primeFactorsList.length + (a + d).primeFactorsList.length = t →
      ∃ b : ℕ, 2 ≤ b ∧ b + d ≤ N ∧ (∀ j : ℕ, 0 < j → j < d → ¬ (b + j).Prime) ∧
        b.primeFactorsList.length + (b + d).primeFactorsList.length < t

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1.H3 := by
  intro h1 h2 t hmem
  by_cases h : t ≤ 13
  · exact h1 t hmem h
  · exact h2 t hmem (Nat.lt_of_not_ge h)

end OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1_H3_R1
