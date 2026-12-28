import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Fintype.card V ≤ 10 → k * (Fintype.card V - 1) < 2 * G.edgeSet.ncard → ∃ m ∈ G.cycleLengths, k < m

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 10 < Fintype.card V → k * (Fintype.card V - 1) < 2 * G.edgeSet.ncard → ∃ m ∈ G.cycleLengths, k < m

theorem main : H1 → H2 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1_H1_R1
