-- corrects: mo-450033
import Mathlib

/-!
# The infinite jet at a point does not determine a point-stabilizing diffeomorphism

Source: https://mathoverflow.net/questions/450033
Credit: @yhay81

The source asks whether the jet groups at a point `x` of a manifold `M` approximate the group of
diffeomorphisms of `M` fixing `x` as the order increases: `In other words does the infinite jet
group here coincide with the stabilizer`. It adds that this would require `Diff_x^n → 1` as
`n → ∞`, with the notation of the Wikipedia article on representations of diffeomorphism groups.

`main` states the negative answer for every manifold of positive dimension and every point `p`:
the map from the stabilizer of `p` to infinite jets at `p` is not injective, and the intersection
of all `Diff_p^n` contains a diffeomorphism that is not the identity on any neighbourhood of `p`.
So no further condition on `M`, such as compactness, makes the two coincide through the jet map,
and passing to germs at `p` does not help.

The former edition negated a claim about all manifolds at once, dimension zero included, so a
diffeomorphism of a discrete space with three points was enough to settle it. Here the dimension is
positive and the statement is made for each manifold separately.

Conventions. `M` is a Hausdorff smooth manifold without boundary modelled on a finite-dimensional
real normed space `E ≠ 0`; second countability and connectedness are not assumed. The metric
mentioned in the source plays no role, since the source speaks of all diffeomorphisms fixing the
point. Jets are recorded by the derivatives of all orders in the preferred chart at `p`.
In the Wikipedia article `Diff_x^n`, for `n > 0`, consists of the diffeomorphisms fixing `x` that act
trivially on the functions vanishing at `x` modulo those whose derivatives of order less than `n`
vanish at `x`; here this is expressed by requiring that the derivatives of order less than `n` in
the chart are those of the identity. The article works with orientation-preserving diffeomorphisms;
the source speaks of diffeomorphisms, and so does this statement.

Not treated: whether every invertible infinite jet comes from a diffeomorphism (a comment by Igor
Khavkine discusses this), the search for a tower of bundles over `M` or another jet construction
approximating the diffeomorphism group, the question about higher order frame bundles in the
addendum, and the physical motivation.
-/

open scoped Manifold ContDiff Topology

namespace OMA.S_mo_450033_c2

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- The derivative of order `k` at `p` of `f`, read in the preferred chart at `p`
(used for `f` with `f p = p`). -/
noncomputable def jetCoeff (p : M) (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E :=
  iteratedFDeriv ℝ k
    (extChartAt 𝓘(ℝ, E) p ∘ f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p)

/-- The infinite jet of `f` at `p`: all derivatives at `p`, in the preferred chart at `p`. -/
noncomputable def infiniteJet (p : M) (f : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E :=
  fun k => jetCoeff p f k

/-- The diffeomorphisms of `M` that fix `p`. -/
def pointStabilizer (p : M) : Set (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
  {f | f p = p}

/-- `Diff_p^n`: the diffeomorphisms fixing `p` whose derivatives of order less than `n` at `p`
are those of the identity. -/
def diffFixingJet (p : M) (n : ℕ) : Set (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
  {f | f ∈ pointStabilizer p ∧
    ∀ k < n, jetCoeff p f k = jetCoeff p (Diffeomorph.refl 𝓘(ℝ, E) M ∞) k}

theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (M : Type v) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (p : M),
    ¬ Set.InjOn (infiniteJet (E := E) p) (pointStabilizer p) ∧
    ∃ f ∈ ⋂ n : ℕ, diffFixingJet (E := E) p n, ¬ ∀ᶠ x in 𝓝 p, f x = x := by
  sorry

end OMA.S_mo_450033_c2
