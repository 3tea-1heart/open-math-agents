import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1

/-!
Split H1 by G.Adj 0 1 vs ¬ G.Adj 0 1.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)), G.Adj 0 1 → G.CliqueFree 3 → ∀ W : Finset (Fin 25),
    W.card = 21 → ∃ c : Fin 25 → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else 0) ≤ (32 : ℕ)

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)), ¬ G.Adj 0 1 → G.CliqueFree 3 → ∀ W : Finset (Fin 25),
    W.card = 21 → ∃ c : Fin 25 → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else 0) ≤ (32 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 G
  by_cases h : G.Adj 0 1
  · exact h1 G h
  · exact h2 G (h)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H1_R1
