import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Almost complex manifolds with a U(1) action fixing any point (MathOverflow 504715)

Source: https://mathoverflow.net/questions/504715 (posed by John C. Baez, Dec 2025).

Given a connected compact smooth almost complex manifold `(M, J)` of real dimension `2 * n`,
suppose that for every point `p ∈ M` there is a smooth action `φ : U(1) × M → M` by
`J`-preserving diffeomorphisms such that for each `z ∈ U(1)`, `φ z` fixes `p` and its
differential at `p` acts on `(T_p M, J_p)` as scalar multiplication by `z`.

The source asks to classify all such manifolds `(M, J)`, noting that products of complex
projective spaces (and in fact all compact Hermitian symmetric spaces of compact type) have
this property, and asking whether the condition implies that `(M, J)` is a compact Hermitian
symmetric space (of compact type, i.e. simply connected compact Hermitian symmetric space,
excluding flat complex tori which admit only finite isotropy groups).
-/

open scoped Manifold ContDiff Bundle

namespace OMA.S_mo_504715

/-- A smooth almost complex structure on a `2 * n`-dimensional smooth real manifold `M`:
a smooth section `J` of `End(TM)` satisfying `J_x ∘ J_x = -id` on every tangent space `T_x M`. -/
structure AlmostComplexStructure (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M]
    [IsManifold (𝓡 (2 * n)) ∞ M] where
  J : ∀ x : M, TangentSpace (𝓡 (2 * n)) x →L[ℝ] TangentSpace (𝓡 (2 * n)) x
  J_sq : ∀ (x : M) (v : TangentSpace (𝓡 (2 * n)) x), J x (J x v) = -v
  contMDiff :
    ContMDiff (𝓡 (2 * n))
      ((𝓡 (2 * n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)))) ∞
      (fun x : M ↦ Bundle.TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n))) x (J x))

/-- A `C^∞` diffeomorphism of `M` preserves the almost complex structure `J`. -/
def PreservesAlmostComplex {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    (J : AlmostComplexStructure n M) (f : M ≃ₘ⟮𝓡 (2 * n), 𝓡 (2 * n)⟯ M) : Prop :=
  ∀ (x : M) (v : TangentSpace (𝓡 (2 * n)) x),
    mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) f x (J.J x v) =
      J.J (f x) (mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) f x v)

/-- The pointwise `U(1)`-action property of MathOverflow 504715:
for every point `p ∈ M`, there is a smooth `U(1)`-action `φ : Circle → M → M` by
`J`-preserving diffeomorphisms fixing `p` whose differential at `p` acts on `(T_p M, J_p)`
as complex scalar multiplication by `z ∈ Circle ⊂ ℂ`. -/
def HasPointwiseU1Action (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    (J : AlmostComplexStructure n M) : Prop :=
  ∀ p : M, ∃ φ : Circle → M → M,
    ContMDiff ((𝓡 1).prod (𝓡 (2 * n))) (𝓡 (2 * n)) ∞ (Function.uncurry φ) ∧
    (∀ x : M, φ 1 x = x) ∧
    (∀ (z w : Circle) (x : M), φ (z * w) x = φ z (φ w x)) ∧
    (∀ (z : Circle) (x : M) (v : TangentSpace (𝓡 (2 * n)) x),
      mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (φ z) x (J.J x v) =
        J.J (φ z x) (mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (φ z) x v)) ∧
    (∀ z : Circle, φ z p = p) ∧
    (∀ (z : Circle) (v : TangentSpace (𝓡 (2 * n)) p),
      mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (φ z) p v =
        (z : ℂ).re • v + (z : ℂ).im • J.J p v)

/-- An almost complex manifold `(M, J)` admits a Hermitian symmetric space structure if there
exists a smooth `J`-invariant Riemannian metric `g` on `M` such that for every `p ∈ M`, there is
a `J`-preserving `g`-isometric involution `s : M ≃ₘ⟮𝓡 (2 * n), 𝓡 (2 * n)⟯ M` fixing `p` with
differential `-id` on `T_p M`. -/
def IsHermitianSymmetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    (J : AlmostComplexStructure n M) : Prop :=
  ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * n)) ∞ (EuclideanSpace ℝ (Fin (2 * n)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * n)) x),
    (∀ (x : M) (u v : TangentSpace (𝓡 (2 * n)) x),
      g.inner x (J.J x u) (J.J x v) = g.inner x u v) ∧
    (∀ p : M, ∃ s : M ≃ₘ⟮𝓡 (2 * n), 𝓡 (2 * n)⟯ M,
      PreservesAlmostComplex J s ∧
      (∀ (x : M) (u v : TangentSpace (𝓡 (2 * n)) x),
        g.inner (s x) (mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) s x u)
          (mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) s x v) = g.inner x u v) ∧
      s p = p ∧
      (∀ x : M, s (s x) = x) ∧
      (∀ v : TangentSpace (𝓡 (2 * n)) p,
        mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) s p v = -v))

/-- Conjectured classification from MathOverflow 504715: a connected compact smooth almost
complex manifold `(M, J)` has the pointwise `U(1)`-action property if and only if it is a
compact Hermitian symmetric space of compact type (equivalently, simply connected and
admitting a compatible Hermitian symmetric space structure). -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
      (J : AlmostComplexStructure n M),
      HasPointwiseU1Action n M J ↔ (SimplyConnectedSpace M ∧ IsHermitianSymmetric n M J) := by
  sorry

end OMA.S_mo_504715
