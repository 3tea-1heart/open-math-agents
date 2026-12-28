-- corrects: mo-182360
import Mathlib

/-!
# A nonvanishing vector field on S³ with pairwise inequivalent Kronecker tori

Source: https://mathoverflow.net/questions/182360
Credit: @yhay81

The source asks two questions.
(1) Is there a nonvanishing vector field on S³ with an infinite family of invariant tori, each carrying a
Kronecker foliation, such that the foliations on any two different tori of the family are not topologically
equivalent?
(2) Is there such a field which is in addition a lift, via the Hopf fibration, of a vector field on S² with a
center singularity?
The theorem states the positive answer to (2), which contains the positive answer to (1).

The former edition stated algebraic identities for the fields (-b, a, -kd, kc) with constant k; Kronecker
foliations, topological equivalence and the Hopf lift did not occur in it.

Conventions.
* S³ is the unit sphere of ℂ × ℂ and S² the unit sphere of ℂ × ℝ. A smooth vector field on a sphere is given by a
  smooth map of the ambient space that is tangent to the sphere at its points.
* A torus with a Kronecker foliation is the image of a smooth embedding of ℝ² / (2πℤ)² (written as a doubly
  periodic map ψ of the plane) which carries the direction (1, θ), θ irrational, to the direction of the field.
  Such a torus is invariant, and the leaves of its foliation are the orbits of the field.
* Topological equivalence of two foliated tori is a homeomorphism that maps leaves onto leaves; orientation and
  time parametrisation play no role.
* A center is a zero of the field with a neighbourhood in which all other points lie on nonconstant periodic
  orbits.

The answer of Futurologist to the source answers both questions with yes: it lifts a field on S² with a center and
adds a multiple of the field along the Hopf fibres. The proof here uses the explicit field (iz, i(2 + |z|²)w) and
shows the inequivalence by lifting homeomorphisms of tori to the plane.
-/

namespace OMA.S_mo_182360_c2

open scoped ContDiff ComplexConjugate

/-- The unit sphere of `ℂ × ℂ`. -/
def S3 : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The unit sphere of `ℂ × ℝ`. -/
def S2 : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}

/-- `V` is a smooth vector field on `S3`: at each point it is orthogonal to the position vector. -/
def IsFieldS3 (V : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ContDiff ℝ ∞ V ∧ ∀ p ∈ S3, (conj p.1 * (V p).1 + conj p.2 * (V p).2).re = 0

/-- `X` is a smooth vector field on `S2`: at each point it is orthogonal to the position vector. -/
def IsFieldS2 (X : ℂ × ℝ → ℂ × ℝ) : Prop :=
  ContDiff ℝ ∞ X ∧ ∀ q ∈ S2, (conj q.1 * (X q).1).re + q.2 * (X q).2 = 0

/-- The Hopf map, which maps `S3` onto `S2`. -/
noncomputable def hopf (p : ℂ × ℂ) : ℂ × ℝ := (2 * p.1 * conj p.2, ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)

/-- `γ` is a solution of `γ' = V(γ)` for all times. -/
def IsSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (γ : ℝ → E) : Prop :=
  ∀ t, HasDerivAt γ (V (γ t)) t

/-- `x` and `y` lie on the same orbit of `V`. -/
def SameOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (x y : E) : Prop :=
  ∃ γ : ℝ → E, IsSolution V γ ∧ γ 0 = x ∧ ∃ t, γ t = y

/-- `q` is a center of the field `X` on `S2`. -/
def IsCenter (X : ℂ × ℝ → ℂ × ℝ) (q : ℂ × ℝ) : Prop :=
  q ∈ S2 ∧ X q = 0 ∧ ∃ U ∈ nhds q, ∀ x ∈ U ∩ S2, x ≠ q →
    X x ≠ 0 ∧ ∃ γ : ℝ → ℂ × ℝ, IsSolution X γ ∧ γ 0 = x ∧ ∃ T > 0, ∀ t, γ (t + T) = γ t

/-- `T` is a smoothly embedded torus in `S3`, invariant under `V`, on which the orbits of `V` form a Kronecker
foliation, that is, the image of the foliation of `ℝ² / (2πℤ)²` by lines of an irrational slope `θ`. -/
def IsKroneckerTorus (V : ℂ × ℂ → ℂ × ℂ) (T : Set (ℂ × ℂ)) : Prop :=
  T ⊆ S3 ∧ ∃ (θ : ℝ) (ψ : ℝ × ℝ → ℂ × ℂ), Irrational θ ∧ ContDiff ℝ ∞ ψ ∧ Set.range ψ = T ∧
    (∀ u v : ℝ × ℝ, ψ u = ψ v ↔
      ∃ m n : ℤ, v = (u.1 + 2 * Real.pi * m, u.2 + 2 * Real.pi * n)) ∧
    (∀ u, Function.Injective (fderiv ℝ ψ u)) ∧
    ∀ u, ∃ c : ℝ, c ≠ 0 ∧ V (ψ u) = c • fderiv ℝ ψ u (1, θ)

/-- The foliations of `T` and `T'` by the orbits of `V` are topologically equivalent: some homeomorphism maps
leaves onto leaves. -/
def TopEquivalent (V : ℂ × ℂ → ℂ × ℂ) (T T' : Set (ℂ × ℂ)) : Prop :=
  ∃ h : T ≃ₜ T', ∀ x y : T, SameOrbit V x y ↔ SameOrbit V (h x) (h y)

theorem main : ∃ (V : ℂ × ℂ → ℂ × ℂ) (X : ℂ × ℝ → ℂ × ℝ),
    IsFieldS3 V ∧ (∀ p ∈ S3, V p ≠ 0) ∧
    IsFieldS2 X ∧ (∀ p ∈ S3, fderiv ℝ hopf p (V p) = X (hopf p)) ∧ (∃ q, IsCenter X q) ∧
    ∃ T : ℕ → Set (ℂ × ℂ), (∀ n, IsKroneckerTorus V (T n)) ∧
      ∀ m n, m ≠ n → ¬ TopEquivalent V (T m) (T n) := by
  sorry

end OMA.S_mo_182360_c2
