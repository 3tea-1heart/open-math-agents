import OMAReductions.R_Erdos967_erdos_967_variants_finite_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos967_erdos_967_variants_finite_R3_H2_R1

open Filter Finset IntermediateField
open scoped Topology
open MvPolynomial

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 3 ≤ k → ∀ (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    2 < (∏ i, (1 - 1 / (p i : ℝ))⁻¹) - (∏ i, (1 + 1 / (p i : ℝ))⁻¹) →
    ∀ (t : ℝ), t ≠ 0 → ∀ (I : Finset (Fin k)), I.card + 2 ≤ k →
      ∃ l : Fin k, ¬ IsAlgebraic
        (IntermediateField.adjoin ℚ
          ((fun i => (p i : ℂ) ^ ((t : ℂ) * Complex.I)) '' (I : Set (Fin k))))
        ((p l : ℂ) ^ ((t : ℂ) * Complex.I))

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 3 ≤ k → ∀ (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    2 < (∏ i, (1 - 1 / (p i : ℝ))⁻¹) - (∏ i, (1 + 1 / (p i : ℝ))⁻¹) →
    ∀ (t : ℝ), t ≠ 0 → ∀ (I : Finset (Fin k)), I.card + 2 ≤ k →
      ∃ l : Fin k, ¬ IsAlgebraic
        (IntermediateField.adjoin ℚ
          ((fun i => (p i : ℂ) ^ ((t : ℂ) * Complex.I)) '' (I : Set (Fin k))))
        ((p l : ℂ) ^ ((t : ℂ) * Complex.I))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R3.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos967_erdos_967_variants_finite_R3_H2_R1
