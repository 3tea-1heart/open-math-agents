import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2_H3_R1

open Finset SimpleGraph LinearArboricityConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → (∀ v, G.degree v = 2 * k + 1) → HasLinearForestDecomposition G (k + 1)

variable {V : Type}

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → (∀ v, G.degree v = 2 * k + 1) → HasLinearForestDecomposition G (k + 1)

variable {V : Type}

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2.H3 := by
  intro h1 h2 V _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R2_H3_R1
