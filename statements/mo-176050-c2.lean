-- corrects: mo-176050
import Mathlib

/-!
# Leibniz rule and double commutator for the square root of the Dirichlet Laplacian

Source: https://mathoverflow.net/questions/176050 (asked in July 2014).
Credit: @yhay81

The source takes `T = √(-Δ)` for the Dirichlet Laplacian `Δ` on a compact Riemannian manifold with
boundary, and asks
(1) whether `T(uv) = u T(v) + v T(u)` for all `u, v ∈ C₀^∞`;
(2) otherwise, whether there is a "nice" estimate on the commutator `[u, T]`;
(3) whether `[u, [v, T]] = 0`, as it would be if `T` were a first order differential operator.

The former edition did not mention `T`. It stated only a side remark from a comment, that a product
of two Dirichlet eigenfunctions of `d²/dx²` on `(0,1)` need not be an eigenfunction.

This edition answers (1) and (3), for the operator `T` itself. Both identities fail on every
nonempty bounded open set `Ω` of `ℝ^d`, for every `d ≥ 1`. So neither identity is a property of the
Dirichlet Laplacian on compact manifolds with boundary: the closed ball, whose interior is such an `Ω`, is a
counterexample to both, and no bounded open set is an exception.

Not stated here: (2), which the source does not make precise, and anything about curved manifolds.

Conventions.
* `C₀^∞(Ω)` is the set of real smooth functions on `ℝ^d` with compact support inside `Ω`
  (`IsTest`).
* `T` is given by the spectral theorem. For a bounded open `Ω`, the space `L²(Ω)` has an orthonormal
  basis `b k` of Dirichlet eigenfunctions, `-Δ (b k) = lam k • b k` with `lam k ≥ 0` (classical), and
  `T φ = ∑ k, √(lam k) ⟨b k, φ⟩ b k`. The theorem holds for every such basis; the operator does not
  depend on the choice. That `b k` satisfies the Dirichlet condition means that it lies in
  `H¹₀(Ω)`, written here as: it is an `L²` limit of test functions with bounded Dirichlet energy.
  The eigenvalue equation is the weak one, tested against `C₀^∞(Ω)`.
* The existence of the basis is not part of the statement. It is the classical fact that makes the
  statement non-vacuous, and the reason why `Ω` is taken bounded.
* For `φ ∈ C₀^∞(Ω)` the series for `T φ` converges in `L²(Ω)`, so the `tsum` below is its sum.
* `T φ` is an element of `L²(Ω)`, so identities between functions are meant almost everywhere on `Ω`.
* `[v, T] w = v T(w) - T(v w)`, and `[u, [v, T]]` is applied to `w ∈ C₀^∞(Ω)`. That it is not zero
  means that `[u, [v, T]] w ≠ 0` in `L²(Ω)` for some `u, v, w ∈ C₀^∞(Ω)`.
* `d = 0` is excluded: there `ℝ^d` is a point.

The comments and the answer at the source expect that the exact identities fail, without a full proof.
The argument in the accompanying proof is our own. It uses only that `T` is symmetric and that
`⟨T φ, T ψ⟩ = ⟨-Δ φ, ψ⟩`: the double commutator identity would force `T`, hence also `Δ`, to commute
with multiplication by test functions; and the Leibniz rule implies the double commutator identity.
-/

namespace OMA.S_mo_176050_c2

open MeasureTheory Filter Topology
open scoped ContDiff

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `φ ∈ C₀^∞(Ω)`: `φ` is smooth, with compact support contained in `Ω`. -/
def IsTest {d : ℕ} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `b` is an orthonormal basis of `L²(Ω)` that consists of eigenfunctions of the Dirichlet
Laplacian: `-Δ (b k) = lam k • b k`. -/
structure IsDirichletEigenbasis {d : ℕ} (Ω : Set (E d))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (lam : ℕ → ℝ) : Prop where
  /-- The eigenvalues of `-Δ` are nonnegative. -/
  nonneg : ∀ k, 0 ≤ lam k
  /-- Dirichlet condition: `b k ∈ H¹₀(Ω)`, as an `L²` limit of test functions with bounded
  Dirichlet energy. -/
  boundary : ∀ k, ∃ (φ : ℕ → E d → ℝ) (C : ℝ), (∀ j, IsTest Ω (φ j)) ∧
    Tendsto (fun j => ∫ x in Ω, (φ j x - b k x) ^ 2) atTop (𝓝 0) ∧
    ∀ j, ∫ x in Ω, ‖fderiv ℝ (φ j) x‖ ^ 2 ≤ C
  /-- Weak eigenvalue equation: `Δ (b k) = - lam k • b k` on `Ω`. -/
  eigen : ∀ k, ∀ φ : E d → ℝ, IsTest Ω φ →
    ∫ x in Ω, b k x * Laplacian.laplacian φ x = - lam k * ∫ x in Ω, b k x * φ x

/-- `T φ = √(-Δ) φ = ∑ k, √(lam k) ⟨b k, φ⟩ b k`, an element of `L²(Ω)`. -/
noncomputable def sqrtLap {d : ℕ} {Ω : Set (E d)}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (lam : ℕ → ℝ) (φ : E d → ℝ) :
    Lp ℝ 2 (volume.restrict Ω) :=
  ∑' k, (Real.sqrt (lam k) * ∫ x in Ω, b k x * φ x) • b k

/-- `[v, T] w = v T(w) - T(v w)`, as a function on `Ω`. -/
noncomputable def comm {d : ℕ} {Ω : Set (E d)}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (lam : ℕ → ℝ) (v w : E d → ℝ) :
    E d → ℝ :=
  fun x => v x * sqrtLap b lam w x - sqrtLap b lam (fun y => v y * w y) x

/-- On every nonempty bounded open subset of `ℝ^d`, `d ≥ 1`, the operator `T = √(-Δ)` with Dirichlet
conditions satisfies neither the Leibniz rule `T(uv) = u T(v) + v T(u)` nor the identity
`[u, [v, T]] = 0`. -/
theorem main : ∀ (d : ℕ), 0 < d →
    ∀ Ω : Set (E d), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    ∀ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (lam : ℕ → ℝ),
      IsDirichletEigenbasis Ω b lam →
      (¬ ∀ u v : E d → ℝ, IsTest Ω u → IsTest Ω v →
        ∀ᵐ x ∂(volume.restrict Ω), sqrtLap b lam (fun y => u y * v y) x =
          u x * sqrtLap b lam v x + v x * sqrtLap b lam u x) ∧
      (¬ ∀ u v w : E d → ℝ, IsTest Ω u → IsTest Ω v → IsTest Ω w →
        ∀ᵐ x ∂(volume.restrict Ω),
          u x * comm b lam v w x - comm b lam v (fun y => u y * w y) x = 0) := by
  sorry

end OMA.S_mo_176050_c2
