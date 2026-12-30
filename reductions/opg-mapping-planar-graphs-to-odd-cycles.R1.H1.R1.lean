import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → IsPlanar G → ((4 : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    Nonempty (G →g cycleGraph 3)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → IsPlanar G → ((4 : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    Nonempty (G →g cycleGraph 3)

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1
