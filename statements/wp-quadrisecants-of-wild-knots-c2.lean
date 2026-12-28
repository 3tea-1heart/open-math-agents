-- corrects: wp-quadrisecants-of-wild-knots
import Mathlib

/-!
# Quadrisecants of wild knots

Source: https://en.wikipedia.org/wiki/Quadrisecant ("It has been conjectured that every wild knot
has an infinite number of quadrisecants"), after G. Kuperberg, *Quadrisecants of knots and links*,
https://arxiv.org/abs/math/9712205, Conjecture 6.4 (stated there for wild arcs).

Correction (second reading): the previous version counted the sets of four collinear points of the
knot. One line with infinitely many points of the knot, for example a line along a straight segment
of it, gives infinitely many such sets, so every wild knot containing a segment satisfied it for no
reason. The question asks for infinitely many quadrisecant lines: here a quadrisecant is a line of
`ℝ³` (an affine subspace of dimension 1) that meets the knot in at least four distinct points. The
rest is unchanged (the previous file names no author).
-/

namespace OMA.S_wp_quadrisecants_of_wild_knots_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A tame knot admits an ambient homeomorphism taking it to a polygonal knot. -/
def IsTame (K : Set Space) : Prop :=
  ∃ (h : Space ≃ₜ Space) (n : ℕ) (a b : Fin n → Space),
    h '' K = ⋃ i, segment ℝ (a i) (b i)

/-- The quadrisecants of `K`: the straight lines that meet `K` in at least four distinct points. -/
def quadrisecants (K : Set Space) : Set (AffineSubspace ℝ Space) :=
  {l | Module.finrank ℝ l.direction = 1 ∧ 4 ≤ ((l : Set Space) ∩ K).encard}

/-- Kuperberg's conjecture on quadrisecants of wild knots. -/
theorem main :
    ∀ k : Circle → Space, Topology.IsEmbedding k →
      ¬ IsTame (Set.range k) → (quadrisecants (Set.range k)).Infinite := by
  sorry

end OMA.S_wp_quadrisecants_of_wild_knots_c2
