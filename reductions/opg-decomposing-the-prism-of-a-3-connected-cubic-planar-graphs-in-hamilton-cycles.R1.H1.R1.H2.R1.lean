import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1_H2_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ), Fintype.card V ≤ 10 → 3 ≤ n → ∀ (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)),
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
    (∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i))) →
    ¬(∃ S : Finset (Fin (2 * n)), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ), 10 < Fintype.card V → 3 ≤ n → ∀ (φ : Fin (2 * n) ≃ V) (τ : Fin (2 * n) → Fin (2 * n)),
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (∀ i : Fin (2 * n), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
    (∀ i : Fin (2 * n), τ (τ i) = i ∧ τ i ≠ i ∧
      (τ i).1 ≠ (i.1 + 1) % (2 * n) ∧ i.1 ≠ ((τ i).1 + 1) % (2 * n) ∧ G.Adj (φ i) (φ (τ i))) →
    ¬(∃ S : Finset (Fin (2 * n)), (∀ i, i ∈ S ↔ τ i ∈ S) ∧
      ∀ (b : Bool) (u : Fin (2 * n)), (u ∈ S ↔ b = true) → u < τ u →
        (∀ c₁ c₂ : Fin (2 * n), (c₁ ∈ S ↔ b = true) → c₁ < τ c₁ →
          (c₂ ∈ S ↔ b = true) → c₂ < τ c₂ →
          ((u < c₁ ∧ c₁ < τ u ∧ τ u < τ c₁) ∨ (c₁ < u ∧ u < τ c₁ ∧ τ c₁ < τ u)) →
          ((u < c₂ ∧ c₂ < τ u ∧ τ u < τ c₂) ∨ (c₂ < u ∧ u < τ c₂ ∧ τ c₂ < τ u)) → c₁ = c₂) ∧
        ((∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
            ¬((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u))) →
          u.1 % 2 = (τ u).1 % 2) ∧
        (∀ c : Fin (2 * n), (c ∈ S ↔ b = true) → c < τ c →
          ((u < c ∧ c < τ u ∧ τ u < τ c) ∨ (c < u ∧ u < τ c ∧ τ c < τ u)) →
          u.1 % 2 ≠ (τ u).1 % 2 ∨ c.1 % 2 ≠ (τ c).1 % 2)) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

theorem main : H1 → H2 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _ n
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G n h
  · exact h2 V G n (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R1_H2_R1
