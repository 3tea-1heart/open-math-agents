-- corrects: mo-216280
import Mathlib

/-!
# Does every smooth Fano polytope have a sphere-like image under SL(n, ℤ)?

Source: https://mathoverflow.net/questions/216280
Credit: @yhay81

The source considers a full-dimensional convex lattice polytope `P ⊂ ℝⁿ` containing the origin,
such that the vertices of every facet of `P` form a `ℤ`-basis of `ℤⁿ` (a smooth Fano polytope). It
calls `P` sphere-like if, for every face `F` of `P` of dimension `1 ≤ k ≤ n - 1`, the perpendicular
foot from `0` to the affine hull of `F` (the point of the affine hull closest to `0`) lies in `F`.
The question is:

"For each smooth fano polytope `P ⊂ ℝⁿ`, is it possible to find a `φ ∈ SL(n, ℤ)`, such that `φ(P)`
is sphere-like?"

The statement below is the affirmative answer, for all `n` and all `P`. It is false, and the
accompanying proof file refutes it: there is a counterexample in dimension `4`, the convex hull of
`(1,0,0,0)`, `(0,1,0,0)`, `(0,0,1,0)`, `(-1,-1,-1,3)`, `(0,0,0,1)` and `(0,0,0,-1)`.

What was wrong with the former edition: it stated only the two planar examples which the source
gives as an illustration (one triangle that is sphere-like and one that is not), with the edges
listed by hand, and not the question about `SL(n, ℤ)`-images of arbitrary smooth Fano polytopes.

Conventions:
* a lattice polytope is the convex hull of a finite set of integer vectors;
* the faces of a polytope are its exposed faces (the sets where a linear functional attains its
  maximum over the polytope), and the dimension of a face is that of its affine hull;
* the vertices of a face are its extreme points;
* the origin is required to lie in the interior of `P`, as usual for Fano polytopes; this also
  gives the full dimension. The counterexample satisfies this stronger reading of `containing the
  origin`, so it answers the question under the weaker reading as well;
* the inner product is the standard one on `ℝⁿ`, written as the dot product `x ⬝ᵥ x = |x|²`.

The counterexample and the argument are our own; the source has no answers.
-/

namespace OMA.S_mo_216280_c2

open Matrix

/-- The integer vector `v` as a point of `ℝⁿ`. -/
def toReal {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i => (v i : ℝ)

/-- The dimension of a set `F ⊆ ℝⁿ`: the dimension of its affine hull. -/
noncomputable def dim {n : ℕ} (F : Set (Fin n → ℝ)) : ℕ := Module.finrank ℝ (vectorSpan ℝ F)

/-- `P` is a smooth Fano polytope: a lattice polytope with the origin in its interior, such that
the vertices of every facet (face of dimension `n - 1`) form a `ℤ`-basis of `ℤⁿ`. -/
def IsSmoothFano {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  (∃ V : Finset (Fin n → ℤ), P = convexHull ℝ (toReal '' (V : Set (Fin n → ℤ)))) ∧
  (0 : Fin n → ℝ) ∈ interior P ∧
  ∀ F : Set (Fin n → ℝ), IsExposed ℝ P F → F.Nonempty → dim F + 1 = n →
    ∃ b : Module.Basis (Fin n) ℤ (Fin n → ℤ), F.extremePoints ℝ = Set.range (fun i => toReal (b i))

/-- `P` is sphere-like: for every face `F` of dimension `1 ≤ k ≤ n - 1`, the point of the affine
hull of `F` closest to the origin lies in `F`. -/
def IsSphereLike {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∀ F : Set (Fin n → ℝ), IsExposed ℝ P F → 1 ≤ dim F → dim F + 1 ≤ n →
    ∃ p ∈ F, ∀ q ∈ affineSpan ℝ F, p ⬝ᵥ p ≤ q ⬝ᵥ q

/-- Every smooth Fano polytope in `ℝⁿ` has a sphere-like image under some `φ ∈ SL(n, ℤ)`. -/
theorem main : ∀ (n : ℕ) (P : Set (Fin n → ℝ)), IsSmoothFano P →
    ∃ φ : SpecialLinearGroup (Fin n) ℤ,
      IsSphereLike ((fun x => (φ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x) '' P) := by
  sorry

end OMA.S_mo_216280_c2
