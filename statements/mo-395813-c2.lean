-- corrects: mo-395813
import Mathlib

/-!
# Spherical completeness: the Archimedean versus the non-Archimedean case

Source: https://mathoverflow.net/questions/395813
Credit: @yhay81

A normed field is called spherically complete if every decreasing sequence of closed balls has
nonempty intersection. The question asks why this definition is routinely restricted to
non-Archimedean fields: "Is there some crucial distinction between the Archimedean and
non-Archimedean case vis-à-vis the spherical completeness property?" The asker already observes
that `ℝ` and `ℂ` have the property and that `ℚ` does not.

The former edition stated only these three observations, not the question. The present edition
states the distinction:

* for every Archimedean normed field, spherical completeness is equivalent to ordinary
  completeness, so that the notion gives nothing new there;
* among the non-Archimedean normed fields this fails: there is one that is complete but not
  spherically complete.

This is the answer that Wojowu gives in a comment on the question: "all complete fields are
automatically spherically complete in the Archimedean world, but not in the non-Archimedean
world", and otherwise the notion "is equivalent to regular completeness".

Conventions.
* A normed field is Mathlib's `NormedField`: a field with a multiplicative norm satisfying the
  triangle inequality, and the metric `dist x y = ‖x - y‖`.
* Non-Archimedean means that the strong triangle inequality `‖x + y‖ ≤ max ‖x‖ ‖y‖` holds, which
  is Mathlib's `IsUltrametricDist K`. Archimedean means that it fails. (Equivalently, the norms
  of the natural numbers in `K` are unbounded.) The first part thus covers every Archimedean
  normed field, for example `ℚ`, `ℝ`, `ℂ` and their subfields, also with a power `|x| ^ s`,
  `0 < s ≤ 1`, of the usual absolute value.
* A closed ball is `closedBall c r` with real radius `r ≥ 0`, so it is nonempty, and a sequence of
  balls is decreasing if each ball contains the next one as a set. The radii are not required to
  tend to `0`, nor even to decrease.
-/

namespace OMA.S_mo_395813_c2

open Metric

/-- Spherical completeness: every decreasing sequence of (nonempty) closed balls of `K` has
nonempty intersection. -/
def SphericallyComplete (K : Type) [NormedField K] : Prop :=
  ∀ (c : ℕ → K) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
    (∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) →
      (⋂ n, closedBall (c n) (r n)).Nonempty

/-- For Archimedean normed fields spherical completeness is the same as completeness, while there
is a complete non-Archimedean normed field that is not spherically complete. -/
theorem main :
    (∀ (K : Type) [NormedField K], ¬ IsUltrametricDist K →
      (SphericallyComplete K ↔ CompleteSpace K)) ∧
    ∃ (K : Type) (_ : NormedField K),
      IsUltrametricDist K ∧ CompleteSpace K ∧ ¬ SphericallyComplete K := by
  sorry

end OMA.S_mo_395813_c2
