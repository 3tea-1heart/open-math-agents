import OMAReductions.R_mo_26890_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_26890_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (m n : ℕ), m ≤ 300 → ∀ (G : SimpleGraph (Fin n)), 1 ≤ m → G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m)

def H2 : Prop :=
  ∀ (m n : ℕ), 300 < m → ∀ (G : SimpleGraph (Fin n)), 1 ≤ m → G.IsEdgeConnected (2*m+2) →
    ∀ (s t u : Fin n), s ≠ t → t ≠ u → s ≠ u →
      ∃ p : G.Walk s u, p.IsTrail ∧ t ∈ p.support ∧
        (G.deleteEdges {e | e ∈ p.edges}).IsEdgeConnected (2*m)

theorem main : H1 → H2 → OMA.R_mo_26890_R1_H1_R1.H2 := by
  intro h1 h2 m n
  by_cases h : m ≤ 300
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_mo_26890_R1_H1_R1_H2_R1
