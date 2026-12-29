import OMAReductions.R_opg_m_n_cycle_covers_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_m_n_cycle_covers_R2_H1_R1

open OMA.S_opg_m_n_cycle_covers SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 4 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (∀ v : V, (G.neighborSet v).ncard ≤ 3) →
    (∃ v : V, Odd (G.neighborSet v).ncard) →
    (¬ ∃ A B : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B) →
      ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → 4 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (∀ v : V, (G.neighborSet v).ncard ≤ 3) →
    (∃ v : V, Odd (G.neighborSet v).ncard) →
    (¬ ∃ A B : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B) →
      ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R2.H1 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_m_n_cycle_covers_R2_H1_R1
