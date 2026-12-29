import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1

/-!
Split H2 on adjacency of vertices 0 and 1 in G.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    81 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    (∀ S : Finset (Fin 25), S.card ≤ 16 → ∀ p : Fin 25 → Bool,
      ∃ D ⊆ Sᶜ, G.IsIndepSet (D : Set (Fin 25)) ∧
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (if p i = p j then (-1:ℤ) else 1) else 0) +
          2 * ((Sᶜ.card : ℤ) - D.card) + 104 ≤ 2 * (G.edgeFinset.card : ℤ)) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    81 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    (∀ S : Finset (Fin 25), S.card ≤ 16 → ∀ p : Fin 25 → Bool,
      ∃ D ⊆ Sᶜ, G.IsIndepSet (D : Set (Fin 25)) ∧
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (if p i = p j then (-1:ℤ) else 1) else 0) +
          2 * ((Sᶜ.card : ℤ) - D.card) + 104 ≤ 2 * (G.edgeFinset.card : ℤ)) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 G
  by_cases h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 G h
  · exact h2 G h

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1_H2_R1
