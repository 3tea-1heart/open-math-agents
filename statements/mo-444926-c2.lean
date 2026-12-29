-- corrects: mo-444926
import Mathlib

/-!
# A bounded domain with simple Dirichlet spectrum and no eigenfunction vanishing at the origin

Source: https://mathoverflow.net/questions/444926
Credit: @yhay81

The source asks, for `n ≥ 2`: does there exist a bounded domain `Ω ⊂ ℝⁿ` with Lipschitz boundary that
contains the origin and such that (i) all Dirichlet eigenvalues of `-Δ` on `Ω` are simple and
(ii) every Dirichlet eigenfunction is nonzero at the origin? The statement below answers yes, for
every `n ≥ 2`. The source asks no other question.

The former edition stated only that `m² + α n² = p² + α q²` with `α` irrational forces `m = p` and
`n = q`; it contained no domain and no eigenfunction, and condition (ii) did not occur in it.

Conventions.
* The domain is a bounded, convex, open set containing `0`. Such a set is connected and has a
  Lipschitz boundary, and convexity is the stronger property.
* A Dirichlet eigenfunction is meant in the classical sense: real valued, not identically zero on
  `Ω`, twice continuously differentiable in `Ω`, continuous on the closure, zero on the boundary,
  with `-Δ u = μ u` in `Ω`. `Δ` is Mathlib's Laplacian on `EuclideanSpace ℝ (Fin n)`.
* The sequence `(lam k, φ k)` lists eigenvalues with eigenfunctions. The `lam k` are pairwise
  different, and every eigenpair `(μ, u)` is `(lam k, c • φ k)` on `Ω` for some `k` and some `c`.
  So the list is complete and each eigenspace is one-dimensional, which is (i). The list is not
  claimed to be in increasing order.

In the comments Christian Remling suggested a suitable rectangle for `n = 2`, and choosing the origin
at a point where no eigenfunction vanishes. The proof does this with a box in every dimension.
-/

namespace OMA.S_mo_444926_c2

open scoped Laplacian

/-- `u` is a (classical, real valued) Dirichlet eigenfunction of `-Δ` on `Ω` with eigenvalue `μ`. -/
structure IsDirichletEigenfunction {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 u Ω
  continuousOn : ContinuousOn u (closure Ω)
  eq_zero_of_mem_frontier : ∀ x ∈ frontier Ω, u x = 0
  neg_laplacian_eq : ∀ x ∈ Ω, -(Δ u x) = μ * u x
  exists_ne_zero : ∃ x ∈ Ω, u x ≠ 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ 0 ∈ Ω ∧
      ∃ (lam : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, IsDirichletEigenfunction Ω (lam k) (φ k)) ∧
        (∀ (μ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), IsDirichletEigenfunction Ω μ u →
          ∃ (k : ℕ) (c : ℝ), μ = lam k ∧ ∀ x ∈ Ω, u x = c * φ k x) ∧
        Function.Injective lam ∧
        (∀ k, φ k 0 ≠ 0) := by
  sorry

end OMA.S_mo_444926_c2
