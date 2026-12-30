import OMAReductions.R_wp_green_s_conjecture_R1

/-!
Split H1 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_wp_green_s_conjecture_R1_H1_R1

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_wp_green_s_conjecture
open scoped AlgebraicGeometry BigOperators TensorProduct

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K), Finite K → Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    3 ≤ sectionRank f canonical → sectionRank f canonical ≤ 9 →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K), ¬ Finite K → Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    3 ≤ sectionRank f canonical → sectionRank f canonical ≤ 9 →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c

theorem main : H1 → H2 → OMA.R_wp_green_s_conjecture_R1.H1 := by
  intro h1 h2 K _ _ _ C _ _ f
  by_cases h : Finite K
  · exact h1 K C f h
  · exact h2 K C f (h)

end OMA.R_wp_green_s_conjecture_R1_H1_R1
