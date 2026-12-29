import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 9 ≤ G.maxDegree → G.maxDegree < 10 ^ 14 → G.maxDegree + 2 ≤ Fintype.card V →
    G.cliqueNum ≤ G.maxDegree - 1 → ¬ G.Colorable 2 →
    (∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, G.maxDegree - 1 ≤ (S.filter (G.Adj v)).card) →
      G.chromaticNumber ≤ ((G.maxDegree - 1 : ℕ) : ℕ∞)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 9 ≤ G.maxDegree → G.maxDegree < 10 ^ 14 → G.maxDegree + 2 ≤ Fintype.card V →
    G.cliqueNum ≤ G.maxDegree - 1 → ¬ G.Colorable 2 →
    (∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, G.maxDegree - 1 ≤ (S.filter (G.Adj v)).card) →
      G.chromaticNumber ≤ ((G.maxDegree - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1_H2_R1
