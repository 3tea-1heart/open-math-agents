import OMAReductions.R_Erdos128_erdos_128_R2_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    ¬ G.Colorable 3 →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∃ v : V, 29 * (G.neighborSet v).ncard ≤ 10 * Fintype.card V) →
    (∃ (M W9 : Set V) (tag : V → Fin 4) (idx : V → Fin 5),
      Disjoint M W9 ∧ 2 * Fintype.card V < 3 * M.ncard ∧ 10 * M.ncard < 9 * Fintype.card V ∧
      3 * W9.ncard + 6 * (Fintype.card V - M.ncard - W9.ncard) < Fintype.card V ∧
      5 * Fintype.card V < 6 * (M ∪ W9).ncard ∧ G.IsIndepSet W9 ∧
      (∀ x ∈ M, tag x = 0 ∨ tag x = 1 ∨ tag x = 2) ∧ (∀ x ∈ W9, tag x = 3) ∧
      ∀ x ∈ M ∪ W9, ∀ y ∈ M ∪ W9, G.Adj x y →
        (tag x = 0 ∧ tag y = 0 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 0 ∧ tag y = 1 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 1 ∧ tag y = 0 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 1 ∧ tag y = 2) ∨ (tag x = 2 ∧ tag y = 1) ∨
        (tag x = 3 ∧ tag y = 0 ∧ idx y = idx x) ∨ (tag x = 0 ∧ tag y = 3 ∧ idx y = idx x) ∨
        (tag x = 3 ∧ tag y = 1 ∧ (idx y = idx x ∨ idx y = idx x + 2 ∨ idx y = idx x + 3)) ∨
        (tag x = 1 ∧ tag y = 3 ∧ (idx x = idx y ∨ idx x = idx y + 2 ∨ idx x = idx y + 3))) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    ¬ G.Colorable 3 →
    (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
    (∃ v : V, 29 * (G.neighborSet v).ncard ≤ 10 * Fintype.card V) →
    (∃ (M W9 : Set V) (tag : V → Fin 4) (idx : V → Fin 5),
      Disjoint M W9 ∧ 2 * Fintype.card V < 3 * M.ncard ∧ 10 * M.ncard < 9 * Fintype.card V ∧
      3 * W9.ncard + 6 * (Fintype.card V - M.ncard - W9.ncard) < Fintype.card V ∧
      5 * Fintype.card V < 6 * (M ∪ W9).ncard ∧ G.IsIndepSet W9 ∧
      (∀ x ∈ M, tag x = 0 ∨ tag x = 1 ∨ tag x = 2) ∧ (∀ x ∈ W9, tag x = 3) ∧
      ∀ x ∈ M ∪ W9, ∀ y ∈ M ∪ W9, G.Adj x y →
        (tag x = 0 ∧ tag y = 0 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 0 ∧ tag y = 1 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 1 ∧ tag y = 0 ∧ (idx y = idx x + 1 ∨ idx y = idx x + 4)) ∨
        (tag x = 1 ∧ tag y = 2) ∨ (tag x = 2 ∧ tag y = 1) ∨
        (tag x = 3 ∧ tag y = 0 ∧ idx y = idx x) ∨ (tag x = 0 ∧ tag y = 3 ∧ idx y = idx x) ∨
        (tag x = 3 ∧ tag y = 1 ∧ (idx y = idx x ∨ idx y = idx x + 2 ∨ idx y = idx x + 3)) ∨
        (tag x = 1 ∧ tag y = 3 ∧ (idx x = idx y ∨ idx x = idx y + 2 ∨ idx x = idx y + 3))) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R2_H2_R1_H2_R1_H2_R1
