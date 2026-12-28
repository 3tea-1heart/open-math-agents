import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2_H2_R1

open SimpleGraph LinearArboricityConjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → 2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k) → 4 * k ≤ Fintype.card V + 3 →
    (¬ ∃ D : Fin k → SimpleGraph V,
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v) →
    HasLinearForestDecomposition G (k + 1)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → 2 ≤ k → (∀ v, (G.neighborSet v).ncard = 2 * k) → 4 * k ≤ Fintype.card V + 3 →
    (¬ ∃ D : Fin k → SimpleGraph V,
      (∀ i, (D i).Connected ∧ (∀ v, ((D i).neighborSet v).ncard = 2) ∧ D i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v) →
    HasLinearForestDecomposition G (k + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 V _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R2_H2_R1
