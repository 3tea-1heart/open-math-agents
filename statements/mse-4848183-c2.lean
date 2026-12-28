-- corrects: mse-4848183
import Mathlib

/-!
# Minimum number of edges for a tree that joins the 27 nodes of a 3 × 3 × 3 regular grid

Source: https://math.stackexchange.com/questions/4848183
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox (original statement).

What is the minimum number of line segments in a tree in `ℝ³` that covers the 27 points of
`{0,1,2}³`? Is the 12-segment tree given in the question optimal, or is a tree with at most 11
segments possible?

Correction (second reading): the previous version only checked that the twelve listed segments
contain the 27 grid points, which the question already shows; there was no tree condition and
no optimality. Here a covering tree is a finite family of closed segments (endpoints anywhere in
`ℝ³`, so segments may leave the box) whose union is connected, contains no cycle (no injective
continuous image of the circle), and contains every point of `{0,1,2}³`; the number of segments is
the size of the family (segments meeting at interior points are not split, as in the question).
For a finite union of segments, "no embedded circle" is the usual notion of a tree. `main` says
every covering tree has at least 12 segments: a proof shows the 12-segment tree is optimal, a
disproof is a covering tree with at most 11 segments.
-/

namespace OMA.S_mse_4848183_c2

/-- Points of `ℝ³`. -/
abbrev Point := Fin 3 → ℝ

/-- The union of the segments of a finite family. -/
def union {k : ℕ} (s : Fin k → Point × Point) : Set Point :=
  ⋃ i, segment ℝ (s i).1 (s i).2

/-- A covering tree of the grid `{0,1,2}³` made of the segments `s`. -/
def IsCoveringTree {k : ℕ} (s : Fin k → Point × Point) : Prop :=
  IsConnected (union s) ∧
    (¬ ∃ f : Circle → Point, Continuous f ∧ Function.Injective f ∧ Set.range f ⊆ union s) ∧
    ∀ x y z : Fin 3, (![((x : ℕ) : ℝ), ((y : ℕ) : ℝ), ((z : ℕ) : ℝ)] : Point) ∈ union s

theorem main : ∀ (k : ℕ) (s : Fin k → Point × Point), IsCoveringTree s → 12 ≤ k := by
  sorry

end OMA.S_mse_4848183_c2
