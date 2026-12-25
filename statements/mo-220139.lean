import Mathlib

/-!
# Equivariant isometric embedding of manifolds in a Hilbert space under a noncompact group action

Source: https://mathoverflow.net/questions/220139
Credit: @SirMacke

The source: given a Riemannian manifold `M` and a group of isometries `G` of `M`, when does there
exist an isometric embedding `ι : M → H` into a (sufficiently large) Hilbert space `H` and a
representation `ρ : G → B(H)` with `ι (g x) = ρ g (ι x)` for all `g ∈ G` and `x ∈ M`? It recalls
that this is always possible for `G` a compact Lie group (Moore and Schlafly) and asks what happens
when `G` is no longer compact.

The statement below is the answer "always": every group of isometries of every Riemannian manifold,
with no compactness assumption on `G` or on `M`, has such an equivariant isometric embedding. A
refutation would be a Riemannian manifold and a group of isometries without one. The source does
not itself propose an answer to its "when"; "always" is the reading chosen here.

Conventions.
* `M` is a smooth `n`-dimensional manifold without boundary with a smooth Riemannian metric, and its
  (extended) distance is the Riemannian one. This is Mathlib's `IsRiemannianManifold`. Points in
  different components are at distance `∞`.
* `G` is any subgroup of the group `M ≃ᵢ M` of isometries of `M`.
* As usual in Riemannian geometry (and in Nash's theorem and in Moore and Schlafly), an isometric
  embedding is a smooth topological embedding whose derivative preserves the norm of every tangent
  vector. It does not mean that chord distances in `H` equal distances in `M`. The norm on the
  tangent spaces of `H` is the norm of `H`.
* `H` is a real Hilbert space of any dimension and `ρ` is a group homomorphism into the bounded
  linear operators on `H`. As in the source, `ρ` is not required to be orthogonal or continuous.
-/

namespace OMA.S_mo_220139

open scoped Manifold ContDiff Bundle

theorem main :
    ∀ (n : ℕ) (M : Type) [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M]
      (G : Subgroup (M ≃ᵢ M)),
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (ι : M → H) (ρ : G →* (H →L[ℝ] H)),
        ContMDiff (𝓡 n) 𝓘(ℝ, H) ∞ ι ∧
        Topology.IsEmbedding ι ∧
        (∀ (x : M) (v : TangentSpace (𝓡 n) x), ‖mfderiv (𝓡 n) 𝓘(ℝ, H) ι x v‖ = ‖v‖) ∧
        ∀ (g : G) (x : M), ι ((g : M ≃ᵢ M) x) = ρ g (ι x) := by
  sorry

end OMA.S_mo_220139
