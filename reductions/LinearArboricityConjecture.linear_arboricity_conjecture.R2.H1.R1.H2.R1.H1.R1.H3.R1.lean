import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1

open Finset SimpleGraph LinearArboricityConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → 2 ≤ k → 4*k+6 ≤ Fintype.card V →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → 2 ≤ k → 4*k+6 ≤ Fintype.card V →
    G.Connected → G.IsBipartite → (∀ v, G.degree v = 2*k) →
      HasLinearForestDecomposition G (k+1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 V _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1_H3_R1
