-- corrects: mo-394192
import Mathlib

/-!
# Harmonic interpolation of an analytic function on a compact analytic submanifold

Source: https://mathoverflow.net/questions/394192
Credit: @yhay81

The question. Let `n > 1`, let `M ⊆ ℝⁿ` be a (sufficiently low dimensional) compact analytic
submanifold, and let `f : ℝⁿ → ℝ` be analytic. Is there a harmonic function `u : ℝⁿ → ℝ` with
`u = f` on `M`?

The source does not say which dimensions are sufficiently low. The statement below answers the
question for every dimension: for each `n ≥ 2` and each nonempty compact analytic submanifold
`M ⊆ ℝⁿ` of dimension `d`, every analytic `f` has such a `u` if and only if `d = 0`. So the answer
is yes for finite sets of points and no for every `M` of positive dimension, in particular for
every analytic knot in space (the example the asker gives in a comment).

What is corrected. The former edition treated only `n = 2` and only curves given as regular zero
sets, so the role of the dimension of `M` did not appear.

Idea of the proof. A harmonic function on `ℝⁿ` extends to an entire function on `ℂⁿ`, but for
`p ∈ M` and suitable small `ε > 0` the function `f(x) = 1 / (ε + |x - p|²)` has a singularity on the
complexification of an analytic arc in `M` through `p`. On a finite set one interpolates by real
parts of complex polynomials in `⟨a, x⟩ + i ⟨b, x⟩`, with `a`, `b` orthogonal of equal length.

Conventions. `f` is real analytic on all of `ℝⁿ`, and `u` is harmonic on all of `ℝⁿ`. `M` is an
embedded submanifold of one dimension `d`, described by analytic slice charts. The empty set is
excluded because it has no dimension.

Not treated: the variants the asker mentions in comments, where `f` is given only as an analytic
function on `M`, or where `M` is replaced by a compact set of low dimension such as a Cantor set.
-/

namespace OMA.S_mo_394192_c2

/-- `M` is an (embedded, real) analytic submanifold of `ℝⁿ` of dimension `d`: around every point of
`M` there is an analytic change of coordinates `Φ`, with analytic inverse, that carries `M` to the
coordinate plane where all coordinates from the `d`-th on (counted from `0`) vanish. -/
def IsAnalyticSubmanifold {n : ℕ} (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  d ≤ n ∧ ∀ p ∈ M, ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
    p ∈ Φ.source ∧ AnalyticOnNhd ℝ Φ Φ.source ∧ AnalyticOnNhd ℝ Φ.symm Φ.target ∧
    ∀ x ∈ Φ.source, x ∈ M ↔ ∀ i : Fin n, d ≤ (i : ℕ) → Φ x i = 0

theorem main : ∀ (n d : ℕ), 2 ≤ n → ∀ M : Set (EuclideanSpace ℝ (Fin n)),
    M.Nonempty → IsCompact M → IsAnalyticSubmanifold d M →
    ((∀ f : EuclideanSpace ℝ (Fin n) → ℝ, AnalyticOnNhd ℝ f Set.univ →
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          InnerProductSpace.HarmonicOnNhd u Set.univ ∧ Set.EqOn u f M) ↔ d = 0) := by
  sorry

end OMA.S_mo_394192_c2
