import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H4_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (n Δ : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) →
    (¬ ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : Fin n, v ∉ I → (G.neighborFinset v \ I).card ≤ 3) →
    G.totalChromaticNumber ≤ Δ + 2

def H2 : Prop :=
  ∀ (n Δ : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) →
    (¬ ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : Fin n, v ∉ I → (G.neighborFinset v \ I).card ≤ 3) →
    G.totalChromaticNumber ≤ Δ + 2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 n Δ
  by_cases h : n ≤ 300
  · exact h1 n Δ h
  · exact h2 n Δ (Nat.lt_of_not_ge h)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H4_R1
