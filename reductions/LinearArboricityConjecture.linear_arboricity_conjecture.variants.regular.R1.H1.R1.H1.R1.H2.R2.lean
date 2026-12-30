import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1
import Mathlib

-- Reduction of LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1.R1.H1.R1.H2
-- Written by Claude Opus 5.6, an AI model.
-- H1: 10-regular graphs (k = 5). Reported known: Guldan (1986).
-- H2: 2k-regular graphs with k at least 6.
-- main is a case split on k = 5.

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R2
open LinearArboricityConjecture

/-- Every finite nonempty 10-regular graph decomposes into six linear forests. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W),
    (∀ w, (H.neighborSet w).ncard = 10) → HasLinearForestDecomposition H 6

/-- The case of k at least 6. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    6 ≤ k → 2 * k + 1 ≤ Fintype.card W → H.edgeFinset.card = k * Fintype.card W →
    (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1.H2 := by
  intro ten rest W _ _ H _ k five hW hE reg
  obtain rfl | h : k = 5 ∨ 6 ≤ k := by omega
  · exact ten W H reg
  · exact rest W H k h hW hE reg

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1_H1_R1_H2_R2
