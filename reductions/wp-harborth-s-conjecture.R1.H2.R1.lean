import OMAReductions.R_wp_harborth_s_conjecture_R1

/-!
Split H2 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_wp_harborth_s_conjecture_R1_H2_R1

open OMA.S_wp_harborth_s_conjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≤ 10 → (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ u v, G.Adj u v → ∃ q : ℚ, dist (pos u) (pos v) = (q : ℝ)

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 10 < Nat.card V → (∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos) →
    (∀ H : SimpleGraph V, G ≤ H →
      (∃ pos : V → Plane, IsPlaneStraightLineDrawing H pos) → H = G) →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ u v, G.Adj u v → ∃ q : ℚ, dist (pos u) (pos v) = (q : ℝ)

theorem main : H1 → H2 → OMA.R_wp_harborth_s_conjecture_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_harborth_s_conjecture_R1_H2_R1
