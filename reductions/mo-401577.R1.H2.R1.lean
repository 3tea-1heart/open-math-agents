import OMAReductions.R_mo_401577_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_401577_R1_H2_R1

open OMA.S_mo_401577
open MeasureTheory Set Filter
open scoped Topology

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ),
    IsSmoothDomain Ω → (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
    1 < p → p < (n : ℝ) → IsPHarmonicOn Ω p u →
    dimH (criticalSet Ω u \ {x | ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n), HasStrictFDerivAt (gradient u) (e : _ →L[ℝ] _) x})
      ≤ ENNReal.ofReal ((n : ℝ) - 2)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ),
    IsSmoothDomain Ω → (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) →
    1 < p → p < (n : ℝ) → IsPHarmonicOn Ω p u →
    dimH (criticalSet Ω u \ {x | ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n), HasStrictFDerivAt (gradient u) (e : _ →L[ℝ] _) x})
      ≤ ENNReal.ofReal ((n : ℝ) - 2)

theorem main : H1 → H2 → OMA.R_mo_401577_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_401577_R1_H2_R1
