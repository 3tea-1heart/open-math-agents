-- corrects: mo-182682
import Mathlib

/-!
# Connections with the Rolle property live on line bundles, trivial or not

Source: https://mathoverflow.net/questions/182682
Credit: @yhay81

Question 1 of the source: let `E → M` be a smooth real vector bundle with a connection `∇`. Assume
that for every vector field `X` on `M` with a periodic orbit `γ` and every smooth section `s` of
`E`, the section `∇_X s` vanishes at some point of `γ`. Must `E` be a (trivial) line bundle?

The answer stated here has two parts.
* `E` must be a line bundle: if the condition holds and the rank is positive, the rank is one.
  The answer by jxnh asserts this for bundles over the circle and reduces the general case to it.
* `E` need not be trivial: some connection on a nontrivial real line bundle over the circle
  satisfies the condition. This is the Moebius bundle, the counterexample given in a comment by
  Peter Michor.

Conventions. Manifolds are smooth, Hausdorff, without boundary and of finite dimension `n`.
Connections are Mathlib's `CovariantDerivative`, assumed smooth; `∇_X s` at `x` is `D s x (X x)`.
A periodic orbit is a nonconstant periodic integral curve. The first part assumes that some smooth
vector field on `M` has a periodic orbit: otherwise the condition is empty, as for `M = ℝ`. The
zero bundle is excluded.

The former edition stated the classical Rolle theorem for functions on an interval, with no
bundle and no connection. Question 2 of the source, about the canonical complex line bundle on
the complex projective line, is not stated here.
-/

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace OMA.S_mo_182682_c2

/-- `γ` is a periodic orbit of the vector field `X`: a nonconstant periodic integral curve. -/
def IsPeriodicOrbit {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (X : ∀ x : M, TangentSpace (𝓡 n) x) (γ : ℝ → M) : Prop :=
  IsMIntegralCurve γ X ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ t, γ t ≠ γ 0

/-- `X` is a smooth vector field on `M`. -/
def SmoothField {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : ∀ x : M, TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M))

/-- The condition of the source: for every smooth vector field `X`, every periodic orbit `γ` of
`X` and every smooth section `s`, the section `∇_X s` vanishes at some point of `γ`. -/
def RolleProperty {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
    (D : CovariantDerivative (𝓡 n) F V) : Prop :=
  ∀ X : (∀ x : M, TangentSpace (𝓡 n) x), SmoothField X →
    ∀ γ : ℝ → M, IsPeriodicOrbit X γ →
      ∀ s : (∀ x : M, V x),
        ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V)) →
          ∃ t : ℝ, D s (γ t) (X (γ t)) = 0

/-- The bundle `V` with fibre `F` is trivial: it has a linear trivialization over the whole
base. -/
def IsTrivialBundle {M : Type*} [TopologicalSpace M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] : Prop :=
  ∃ e : Trivialization F (π F V), e.baseSet = Set.univ ∧ e.IsLinear ℝ

theorem main :
    (∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
        [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
        [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
        [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
        (D : CovariantDerivative (𝓡 n) F V) [ContMDiffCovariantDerivative D ∞],
        (∃ (X : ∀ x : M, TangentSpace (𝓡 n) x) (γ : ℝ → M), SmoothField X ∧ IsPeriodicOrbit X γ) →
        RolleProperty D → 0 < Module.finrank ℝ F → Module.finrank ℝ F = 1) ∧
    (∃ (V : Circle → Type) (_ : TopologicalSpace (TotalSpace ℝ V))
        (_ : ∀ x, AddCommGroup (V x)) (_ : ∀ x, Module ℝ (V x)) (_ : ∀ x, TopologicalSpace (V x))
        (_ : ∀ x, IsTopologicalAddGroup (V x)) (_ : ∀ x, ContinuousSMul ℝ (V x))
        (_ : FiberBundle ℝ V) (_ : VectorBundle ℝ ℝ V) (_ : ContMDiffVectorBundle ∞ ℝ V (𝓡 1))
        (D : CovariantDerivative (𝓡 1) ℝ V),
        ContMDiffCovariantDerivative D ∞ ∧ RolleProperty D ∧ ¬ IsTrivialBundle ℝ V) := by
  sorry

end OMA.S_mo_182682_c2
