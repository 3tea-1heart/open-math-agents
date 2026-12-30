-- corrects: mo-218884
import Mathlib

/-!
# Bang's problem on relative widths of planks

Source: https://mathoverflow.net/questions/218884

A plank in `ℝ^n` is the closed region between two parallel hyperplanes. For a convex body `C` and a
plank whose bounding hyperplanes are orthogonal to a direction `u`, the relative width of the plank
is its width divided by the width of `C` in the direction `u`. Bang's question: if a convex body
`C ⊆ ℝ^n` is covered by finitely many planks, must the sum of their relative widths be at least 1?

The statement on main only treats parallel planks covering a disk, where relative width equals
width divided by the diameter, i.e. a special case of Tarski's plank problem.

Stated here for `n ≥ 1` and a convex body (compact, convex, nonempty interior). A plank is given by
a normal `u ≠ 0` and bounds `a ≤ ⟪u, x⟫ ≤ b`; its width is `(b - a) / ‖u‖` and the width of `C` in
the direction `u` is `(sup_C ⟪u, ·⟫ - inf_C ⟪u, ·⟫) / ‖u‖`, so the relative width is
`(b - a) / (sup_C ⟪u, ·⟫ - inf_C ⟪u, ·⟫)`, independent of the scaling of `u`. The denominator is
positive because `C` has nonempty interior and `u ≠ 0`.
-/

namespace OMA.S_mo_218884_c2

open scoped RealInnerProductSpace

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → Convex ℝ C → (interior C).Nonempty →
    ∀ m : ℕ, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ∀ a b : Fin m → ℝ,
    (∀ i, u i ≠ 0) → (∀ i, a i ≤ b i) →
    (∀ x ∈ C, ∃ i, a i ≤ ⟪u i, x⟫ ∧ ⟪u i, x⟫ ≤ b i) →
    1 ≤ ∑ i, (b i - a i) /
      (sSup ((fun x => ⟪u i, x⟫) '' C) - sInf ((fun x => ⟪u i, x⟫) '' C)) := by
  sorry

end OMA.S_mo_218884_c2
