-- corrects: mo-482122
import Mathlib

/-!
# Laplace spectrum on `U(n)`

Source: https://mathoverflow.net/questions/482122
Credit: @yhay81

For `ψ : SU(n) × U(1) → U(n)`, `(w, z) ↦ z̄ · w`, the source asks two things.

1. Given a bi-invariant metric `g` on `SU(n)` and the metric `dθ²` on `U(1)`, how does the product
   metric `g ⊕ dθ²` induce a bi-invariant metric `G` on `U(n)` for which `ψ` is a local isometry?
2. If `f ∈ C^∞(U(n))` satisfies `Δ f = μ f` on `U(n)` for some `μ > 0`, does the pullback satisfy
   `Δ (ψ^* f) = μ ψ^* f` on `SU(n) × U(1)`?

The former edition stated only the setup (`ψ` is a surjective homomorphism with kernel `ℤ/n`), with
no metric and no Laplacian. This edition states both questions, for every `n ≥ 1`:

1. `inducedMetric g` is an explicit bi-invariant metric on `U(n)`, `ψ` is a local isometry for it,
   and it is the only metric with that property;
2. the pullback by `ψ` of an eigenfunction on `U(n)` is an eigenfunction with the same eigenvalue.

Conventions. `U(n)` and `SU(n)` are groups of complex matrices and `U(1)` is the unit circle in `ℂ`.
The tangent space of `K = U(n)` or `SU(n)` at `p ∈ K` is the space of the matrices `X` with `pᴴ X`
in the Lie algebra of `K`, and the tangent space of `U(1)` at `z` is the space of the `ζ : ℂ` with
`Re (z̄ ζ) = 0`. Only the values of a metric on tangent vectors matter, and uniqueness refers to
these values. The Laplacian is the positive one, `Δ = - div grad`. The geodesics of a
bi-invariant metric are the curves `t ↦ p exp(t A)`, so `Δ f (p)` is minus the sum of the second
derivatives at `t = 0` of `f (p exp(t A_i))`, where `(A_i)` is an orthonormal basis of the Lie
algebra. The equation is required for every orthonormal basis. Both `U(n)` and `SU(n) × U(1)` have
dimension `n ^ 2`, so an orthonormal family indexed by `Fin (n ^ 2)` is a basis. A smooth function
on the compact submanifold `U(n)` is given as the restriction of a smooth function of matrices.

A comment under the question gives the idea: `ψ` is a surjective homomorphism with discrete kernel,
so it induces an isomorphism of the Lie algebras and a bijection of the invariant metrics.
-/

namespace OMA.S_mo_482122_c2

open scoped Matrix ContDiff Matrix.Norms.Elementwise

/-- Complex `n × n` matrices. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

/-- The group `U(n)`. -/
abbrev U (n : ℕ) : Submonoid (Mat n) := Matrix.unitaryGroup (Fin n) ℂ

/-- The group `SU(n)`. -/
abbrev SU (n : ℕ) : Submonoid (Mat n) := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The Lie algebra of `U(n)`: skew-Hermitian matrices. -/
def lieU (n : ℕ) : Set (Mat n) := {A | Aᴴ = -A}

/-- The Lie algebra of `SU(n)`: skew-Hermitian matrices of trace zero. -/
def lieSU (n : ℕ) : Set (Mat n) := {A | Aᴴ = -A ∧ A.trace = 0}

/-- The tangent space at `p` of `U(n)` (for `𝔨 = lieU n`) or of `SU(n)` (for `𝔨 = lieSU n`). -/
def tangent {n : ℕ} (𝔨 : Set (Mat n)) (p : Mat n) : Set (Mat n) := {X | pᴴ * X ∈ 𝔨}

/-- The tangent space at `z` of the unit circle `U(1)`. -/
def tangentCircle (z : ℂ) : Set ℂ := {ζ | (star z * ζ).re = 0}

/-- `g p X Y` is a bi-invariant Riemannian metric on the matrix group `K` with Lie algebra `𝔨`:
an inner product on each tangent space, preserved by left and right translations. (It is then
smooth in `p`, by invariance.) Used for `U(n)` and `SU(n)`. -/
structure IsBiInvMetric {n : ℕ} (K : Submonoid (Mat n)) (𝔨 : Set (Mat n))
    (g : Mat n → Mat n → Mat n → ℝ) : Prop where
  symm : ∀ p ∈ K, ∀ X ∈ tangent 𝔨 p, ∀ Y ∈ tangent 𝔨 p, g p X Y = g p Y X
  add : ∀ p ∈ K, ∀ X ∈ tangent 𝔨 p, ∀ X' ∈ tangent 𝔨 p, ∀ Y ∈ tangent 𝔨 p,
    g p (X + X') Y = g p X Y + g p X' Y
  smul : ∀ p ∈ K, ∀ c : ℝ, ∀ X ∈ tangent 𝔨 p, ∀ Y ∈ tangent 𝔨 p, g p (c • X) Y = c * g p X Y
  pos : ∀ p ∈ K, ∀ X ∈ tangent 𝔨 p, X ≠ 0 → 0 < g p X X
  inv : ∀ a ∈ K, ∀ b ∈ K, ∀ p ∈ K, ∀ X ∈ tangent 𝔨 p, ∀ Y ∈ tangent 𝔨 p,
    g (a * p * b) (a * X * b) (a * Y * b) = g p X Y

/-- `ψ(w, z) = z̄ · w`. -/
def psi {n : ℕ} (q : Mat n × ℂ) : Mat n := star q.2 • q.1

/-- The differential at `q` of `ψ`, extended to all pairs of a matrix and a complex number. It is
used only on pairs of vectors tangent to `SU(n)` and to `U(1)`. -/
noncomputable def dpsi {n : ℕ} (q : Mat n × ℂ) : Mat n × ℂ → Mat n := fderiv ℝ psi q

/-- The product metric `g ⊕ dθ²` on `SU(n) × U(1)` at `(w, z)`. -/
def prodMetric {n : ℕ} (g : Mat n → Mat n → Mat n → ℝ) (q v v' : Mat n × ℂ) : ℝ :=
  g q.1 v.1 v'.1 + (star v.2 * v'.2).re

/-- `ψ` is a local isometry from `(SU(n) × U(1), g ⊕ dθ²)` to `(U(n), G)`: at every point its
differential is a bijection of the tangent spaces which preserves the metrics. -/
def IsLocalIsometry {n : ℕ} (g G : Mat n → Mat n → Mat n → ℝ) : Prop :=
  ∀ w ∈ SU n, ∀ z : ℂ, ‖z‖ = 1 → psi (w, z) ∈ U n ∧
    Set.BijOn (dpsi (w, z)) (tangent (lieSU n) w ×ˢ tangentCircle z)
      (tangent (lieU n) (psi (w, z))) ∧
    ∀ v ∈ tangent (lieSU n) w ×ˢ tangentCircle z, ∀ v' ∈ tangent (lieSU n) w ×ˢ tangentCircle z,
      G (psi (w, z)) (dpsi (w, z) v) (dpsi (w, z) v') = prodMetric g (w, z) v v'

/-- `tr A / n`, the scalar part of `A`. -/
noncomputable def scalarPart {n : ℕ} (A : Mat n) : ℂ := A.trace / n

/-- `A - (tr A / n) 1`, the trace-free part of `A`. -/
noncomputable def traceFreePart {n : ℕ} (A : Mat n) : Mat n := A - scalarPart A • (1 : Mat n)

/-- The metric on `U(n)` induced by `g`: translate `X`, `Y` to the identity, apply `g` to the
trace-free parts and the metric of `ℂ` to the scalar parts, and add. -/
noncomputable def inducedMetric {n : ℕ} (g : Mat n → Mat n → Mat n → ℝ) (p X Y : Mat n) : ℝ :=
  g 1 (traceFreePart (pᴴ * X)) (traceFreePart (pᴴ * Y)) +
    (star (scalarPart (pᴴ * X)) * scalarPart (pᴴ * Y)).re

/-- `Δ f = μ f` on `U(n)` with the bi-invariant metric `G`. -/
def IsEigenU {n : ℕ} (G : Mat n → Mat n → Mat n → ℝ) (f : Mat n → ℂ) (μ : ℝ) : Prop :=
  ∀ A : Fin (n ^ 2) → Mat n, (∀ i, A i ∈ lieU n) →
    (∀ i j, G 1 (A i) (A j) = if i = j then 1 else 0) →
    ∀ p ∈ U n,
      -∑ i, iteratedDeriv 2 (fun t : ℝ => f (p * NormedSpace.exp (t • A i))) 0 = μ * f p

/-- `Δ F = μ F` on `SU(n) × U(1)` with the metric `g ⊕ dθ²`. An element of the Lie algebra is a
pair `(A, θ)`, with one-parameter group `t ↦ (exp(t A), exp(i t θ))`. -/
def IsEigenProd {n : ℕ} (g : Mat n → Mat n → Mat n → ℝ) (F : Mat n × ℂ → ℂ) (μ : ℝ) : Prop :=
  ∀ (A : Fin (n ^ 2) → Mat n) (θ : Fin (n ^ 2) → ℝ), (∀ i, A i ∈ lieSU n) →
    (∀ i j, g 1 (A i) (A j) + θ i * θ j = if i = j then 1 else 0) →
    ∀ w ∈ SU n, ∀ z : ℂ, ‖z‖ = 1 →
      -∑ i, iteratedDeriv 2 (fun t : ℝ =>
        F (w * NormedSpace.exp (t • A i), z * Complex.exp (Complex.I * t * θ i))) 0 = μ * F (w, z)

/-- For every `n ≥ 1` and every bi-invariant metric `g` on `SU(n)`: `inducedMetric g` is a
bi-invariant metric on `U(n)` that makes `ψ` a local isometry, it is the only one, and `ψ` pulls
back smooth eigenfunctions of its Laplacian to eigenfunctions with the same eigenvalue. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ g : Mat n → Mat n → Mat n → ℝ,
    IsBiInvMetric (SU n) (lieSU n) g →
      IsBiInvMetric (U n) (lieU n) (inducedMetric g) ∧
      IsLocalIsometry g (inducedMetric g) ∧
      (∀ G : Mat n → Mat n → Mat n → ℝ, IsLocalIsometry g G →
        ∀ p ∈ U n, ∀ X ∈ tangent (lieU n) p, ∀ Y ∈ tangent (lieU n) p,
          G p X Y = inducedMetric g p X Y) ∧
      ∀ f : Mat n → ℂ, ContDiff ℝ ∞ f → ∀ μ : ℝ, 0 < μ →
        IsEigenU (inducedMetric g) f μ → IsEigenProd g (fun q => f (psi q)) μ := by
  sorry

end OMA.S_mo_482122_c2
