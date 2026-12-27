import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1

/-!
Split H1 at Fintype.card W = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H1_R1

open LinearArboricityConjecture SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), Fintype.card W ≤ 10 → 2 ≤ k → k ≤ 4 → 2 * k + 1 ≤ Fintype.card W → H.edgeFinset.card = k * Fintype.card W →
    (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), 10 < Fintype.card W → 2 ≤ k → k ≤ 4 → 2 * k + 1 ≤ Fintype.card W → H.edgeFinset.card = k * Fintype.card W →
    (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 W _ _ H _ k
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W H k h
  · exact h2 W H k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H1_R1
