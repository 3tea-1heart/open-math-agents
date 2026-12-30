import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1

/-!
Split H2 at Fintype.card W = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph LinearArboricityConjecture

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ), Fintype.card W ≤ 10 → 2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k + 1) →
    8 * k ≤ Fintype.card W + 7 →
    (¬ ∃ (D : Fin k → SimpleGraph W) (μ : W → W),
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      Function.Involutive μ ∧ (∀ v, μ v ≠ v) ∧
      (∀ u v, G.Adj u v ↔
        (μ u = v ∧ ∀ i, ¬ (D i).Adj u v) ∨ (μ u ≠ v ∧ ∃! i, (D i).Adj u v))) →
    HasLinearForestDecomposition G (k + 1)

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card W → 2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k + 1) →
    8 * k ≤ Fintype.card W + 7 →
    (¬ ∃ (D : Fin k → SimpleGraph W) (μ : W → W),
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      Function.Involutive μ ∧ (∀ v, μ v ≠ v) ∧
      (∀ u v, G.Adj u v ↔
        (μ u = v ∧ ∀ i, ¬ (D i).Adj u v) ∨ (μ u ≠ v ∧ ∃! i, (D i).Adj u v))) →
    HasLinearForestDecomposition G (k + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 W _ _ G _ k
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W G k h
  · exact h2 W G k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H2_R1
