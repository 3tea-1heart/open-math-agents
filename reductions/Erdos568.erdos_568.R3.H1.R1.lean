import OMAReductions.R_Erdos568_erdos_568_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos568_erdos_568_R3_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ a : ℕ, ∃ c : ℕ, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card U + ∑ x, H.degree x ≤ p →
      (∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
        Fintype.card U * (S.filter (H.Adj x)).card ≤ a * p) →
      c * p ≤ Fintype.card W → ¬ G.IsContained R → H.IsContained Rᶜ

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ a : ℕ, ∃ c : ℕ, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card U + ∑ x, H.degree x ≤ p →
      (∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
        Fintype.card U * (S.filter (H.Adj x)).card ≤ a * p) →
      c * p ≤ Fintype.card W → ¬ G.IsContained R → H.IsContained Rᶜ

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R3.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos568_erdos_568_R3_H1_R1
