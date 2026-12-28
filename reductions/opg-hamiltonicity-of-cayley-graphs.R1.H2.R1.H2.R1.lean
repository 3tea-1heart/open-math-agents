import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1_H2_R1

open OMA.S_opg_hamiltonicity_of_cayley_graphs

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Fintype.card G ≤ 10 → 4 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, orderOf s < Fintype.card G) →
    (cayley S).IsHamiltonian

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 10 < Fintype.card G → 4 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, orderOf s < Fintype.card G) →
    (cayley S).IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ _
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1_H2_R1
