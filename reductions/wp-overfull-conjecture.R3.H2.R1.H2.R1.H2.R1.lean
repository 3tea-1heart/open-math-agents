import OMAReductions.R_wp_overfull_conjecture_R3_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H2_R1

open Finset
open Classical in

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj] (D : ℕ), Fintype.card V ≤ 10 → Fintype.card V < 2 ^ 99 → Fintype.card V < 3 * D → K.maxDegree ≤ D →
    (∀ v, ∃ w, K.Adj v w) → ¬ K.lineGraph.Colorable D →
    (∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D) →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1)) →
    Odd (Fintype.card V) → ∑ v, K.degree v = D * (Fintype.card V - 1) →
    ∀ v, D ≤ K.degree v + 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj] (D : ℕ), 10 < Fintype.card V → Fintype.card V < 2 ^ 99 → Fintype.card V < 3 * D → K.maxDegree ≤ D →
    (∀ v, ∃ w, K.Adj v w) → ¬ K.lineGraph.Colorable D →
    (∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D) →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1)) →
    Odd (Fintype.card V) → ∑ v, K.degree v = D * (Fintype.card V - 1) →
    ∀ v, D ≤ K.degree v + 1

theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ K _ D
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V K D h
  · exact h2 V K D (Nat.lt_of_not_ge h)

end OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H2_R1
