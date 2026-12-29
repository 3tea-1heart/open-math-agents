import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

/-!
Split H2 at Fintype.card W = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1

open LinearArboricityConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ), Fintype.card W ≤ 10 → k ≠ 1 →
    (∀ w, G.degree w = 2*k) →
    ¬ (∃ C : Fin k → SimpleGraph W,
      (∀ i, (C i).Connected ∧ (∀ v, (C i).degree v = 2) ∧ C i ≤ G) ∧
        ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v) →
    HasLinearForestDecomposition G (k+1)

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card W → k ≠ 1 →
    (∀ w, G.degree w = 2*k) →
    ¬ (∃ C : Fin k → SimpleGraph W,
      (∀ i, (C i).Connected ∧ (∀ v, (C i).degree v = 2) ∧ C i ≤ G) ∧
        ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v) →
    HasLinearForestDecomposition G (k+1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 W _ G _ k
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W G k h
  · exact h2 W G k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2_H2_R1
