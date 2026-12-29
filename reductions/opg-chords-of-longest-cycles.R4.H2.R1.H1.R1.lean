import OMAReductions.R_opg_chords_of_longest_cycles_R4_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1

open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R4
open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      8 ≤ c.length →
      (∃ v : V, v ∉ c.support) →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∃ v : V, v ∉ c.support ∧ ∀ w : V, w ∉ c.support → ¬ G.Adj v w) →
      HasChord c

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      8 ≤ c.length →
      (∃ v : V, v ∉ c.support) →
      ¬ (G.induce {v : V | v ∉ c.support}).Connected →
      (∃ v : V, v ∉ c.support ∧ ∀ w : V, w ∉ c.support → ¬ G.Adj v w) →
      HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R4_H2_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H1_R1
