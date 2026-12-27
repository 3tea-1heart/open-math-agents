import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1_H2_R1

open Finset Matrix SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.Connected → 64 ≤ Fintype.card V → (∀ v, G.degree v = 6) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) →
    (∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ a : Fin 8 ↪ V, (∀ i, G.Adj (a i) (a (i+1))) → ∃ i, G.Adj (a i) (a (i+1+1))) →
    ∃ j : ℕ, 4 ≤ j ∧ ∃ a : Fin (2^j) ↪ V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      ∀ i, ¬ G.Adj (a i) (a (i+1+1))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.Connected → 64 ≤ Fintype.card V → (∀ v, G.degree v = 6) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) →
    (∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ a : Fin 8 ↪ V, (∀ i, G.Adj (a i) (a (i+1))) → ∃ i, G.Adj (a i) (a (i+1+1))) →
    ∃ j : ℕ, 4 ≤ j ∧ ∃ a : Fin (2^j) ↪ V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      ∀ i, ¬ G.Adj (a i) (a (i+1+1))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1_H2_R1
