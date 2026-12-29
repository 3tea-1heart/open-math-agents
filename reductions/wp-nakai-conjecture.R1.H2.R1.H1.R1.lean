import OMAReductions.R_wp_nakai_conjecture_R1_H2_R1

/-!
Split H1 by Finite A vs ¬ Finite A.
-/

namespace OMA.R_wp_nakai_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_nakai_conjecture

def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A], Finite A → Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    ringKrullDim A = (2 : WithBot ℕ∞) →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A], ¬ Finite A → Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    ringKrullDim A = (2 : WithBot ℕ∞) →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

theorem main : H1 → H2 → OMA.R_wp_nakai_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 A _ _ _ _
  by_cases h : Finite A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_wp_nakai_conjecture_R1_H2_R1_H1_R1
