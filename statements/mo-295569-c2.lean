-- corrects: mo-295569
import Mathlib

/-!
# Relative version of Whitney's embedding theorem

Source: https://mathoverflow.net/questions/295569
Credit: @yhay81

The source quotes, from Milnor's lectures on the h-cobordism theorem, a theorem without proof:
if `f : M → N` is a smooth map which is an embedding on a closed subset `A` of `M`, and
`dim N > 2 dim M`, then there is a smooth embedding `g : M → N` homotopic to `f` with `g = f` on
`A`. It asks whether this theorem can be proved by hand, without function spaces. `main` is the
quoted theorem, for every closed `A`, compact or not.

Conventions. Manifolds are smooth, finite dimensional, Hausdorff, second countable and without
boundary. A smooth embedding is Mathlib's `Manifold.IsSmoothEmbedding`: an immersion that is a
homeomorphism onto its image. `f` is an embedding on `A` when some open neighbourhood `U` of `A`
exists on which `f` is a smooth embedding. This is a strong reading of the hypothesis: it implies
that `f` restricted to `A` is a topological embedding and that `f` is an immersion at the points
of `A`.

What was wrong in the former edition: it only assumed that `f` restricted to `A` is a topological
embedding, while `g` has to be an immersion. It therefore failed already for `A = M = ℝ` and
`f t = (t ^ 3, 0, 0)`, which is not a smooth embedding on `A` and says nothing about the theorem.

The accompanying proof refutes `main`, so the theorem as quoted has no proof, by hand or
otherwise. In the example `M = ℝ`, `N = ℝ ^ 3`, `A` is the set of integers, and the points `f n`
lie on both sides of a plane, off the plane, and accumulate at every point of it. An embedding `g`
that agrees with `f` on `A` would have to cross the plane at a point `g t` which is a limit of
points of `g '' A`; then `t` lies in `A`, which is impossible. In the comments Matthew Kvalheim
asked how the usual argument could work when `A` is noncompact and `f` restricted to `A` is not
proper; the example is of this kind. The edition does not treat the theorem under an added
hypothesis such as `A` compact or `f` restricted to `A` proper.
-/

namespace OMA.S_mo_295569_c2

open scoped Manifold ContDiff

/-- `f` is a smooth embedding on some open neighbourhood of `A`. -/
def IsSmoothEmbeddingNear {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (A : Set M) : Prop :=
  ∃ U : TopologicalSpace.Opens M, A ⊆ U ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun x : U => f x)

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
      [T2Space N] [SecondCountableTopology N],
      2 * Module.finrank ℝ E < Module.finrank ℝ F →
      ∀ (A : Set M), IsClosed A →
      ∀ (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f),
      IsSmoothEmbeddingNear (E := E) (F := F) f A →
      ∃ (g : M → N) (hg : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g),
        ContinuousMap.Homotopic ⟨f, hf.continuous⟩ ⟨g, hg.isEmbedding.continuous⟩ ∧
        Set.EqOn g f A := by
  sorry

end OMA.S_mo_295569_c2
