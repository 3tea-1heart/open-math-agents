import OMAReductions.R_wp_abundance_conjecture_R1

/-!
Split H1 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_wp_abundance_conjecture_R1_H1_R1

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_wp_abundance_conjecture
open scoped AlgebraicGeometry BigOperators

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K), Finite K → IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (d : ℕ), 1 ≤ d → d ≤ 3 → topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
      IsNef f L → IsSemiample L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K), ¬ Finite K → IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (d : ℕ), 1 ≤ d → d ≤ 3 → topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
      IsNef f L → IsSemiample L

theorem main : H1 → H2 → OMA.R_wp_abundance_conjecture_R1.H1 := by
  intro h1 h2 K _ _ _ X _ _ f
  by_cases h : Finite K
  · exact h1 K X f h
  · exact h2 K X f (h)

end OMA.R_wp_abundance_conjecture_R1_H1_R1
