import OMAReductions.R_wp_overfull_conjecture_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_wp_overfull_conjecture_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R1.H1 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_overfull_conjecture_R1_H1_R1
