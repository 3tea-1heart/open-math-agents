-- corrects: mo-211839
import Mathlib

/-!
# Torus orbits of the Plücker space intersected with the Grassmannian

Source: https://mathoverflow.net/questions/211839
Credit: @yhay81

The source views the projective space of the Plücker embedding as a toric variety whose boundary is
the union of the coordinate hyperplanes, intersects each torus orbit (not its closure) with the
Grassmannian, and asks:
(1) is the intersection of a codimension `k` orbit of codimension `k` in the Grassmannian?
(2) is each intersection irreducible?
(3) when is it smooth?
It adds that the cases G(2,n) and G(3,n) would already be of interest.

The theorem answers (1) and (2) over the complex numbers (the source names no field).
(1) No, already in G(2,4): some orbit meets G(2,4) in a nonempty set whose codimension is smaller
than that of the orbit. The proof takes the orbit of codimension 3 on which `p₁₂ = p₁₃ = p₂₃ = 0`
and the other three coordinates are nonzero.
(2) Yes for G(2,n), for every `n`; no for G(3,8).
Not treated: question (3), the other Grassmannians G(3,n), the general description of the
intersections, and the follow-up in the comments about components of various dimensions.

The former edition stated only that the points of one orbit lie on G(2,4), which is none of these
questions.

Conventions. Plücker coordinates are the maximal minors of a `d × n` matrix, indexed by the
increasing maps `Fin d ↪o Fin n`. A torus orbit is the set of points with a prescribed set `M` of
nonzero coordinates; its codimension in the projective space is the number of indices outside `M`.
All topological notions refer to the Zariski topology. The codimension of a subset is the least
codimension of an irreducible closed subset of its closure. Empty intersections are excluded.

Alexander Woo's comment under the question identifies these intersections with the matroid strata of
the Grassmannian. The example used in the proof for G(3,8) is the stratum of the MacLane matroid
(the affine plane over the field with three elements with one point removed).
-/

namespace OMA.S_mo_211839_c2

/-- The complex projective space with homogeneous coordinates indexed by `ι`. -/
def ProjSpace (ι : Type) : Type := Projectivization ℂ (ι → ℂ)

/-- The Zariski topology: the sets where a homogeneous polynomial does not vanish are a base. -/
instance (ι : Type) : TopologicalSpace (ProjSpace ι) :=
  TopologicalSpace.generateFrom
    {U | ∃ (k : ℕ) (F : MvPolynomial ι ℂ), F.IsHomogeneous k ∧
      U = {p : ProjSpace ι | MvPolynomial.eval (Projectivization.rep p) F ≠ 0}}

/-- The vector of maximal minors of a `d × n` matrix. -/
def plucker {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℂ) : (Fin d ↪o Fin n) → ℂ :=
  fun e => (A.submatrix id e).det

/-- The Grassmannian G(d,n) in its Plücker embedding: the points given by the maximal minors of the
`d × n` matrices of rank `d` (those with a nonzero maximal minor). -/
def grassmannian (d n : ℕ) : Set (ProjSpace (Fin d ↪o Fin n)) :=
  {p | ∃ (A : Matrix (Fin d) (Fin n) ℂ) (h : plucker A ≠ 0), p = Projectivization.mk ℂ (plucker A) h}

/-- The torus orbit of the points whose nonzero coordinates are exactly those indexed by `M`. -/
def torusOrbit {ι : Type} (M : Set ι) : Set (ProjSpace ι) :=
  {p | ∀ i, Projectivization.rep p i ≠ 0 ↔ i ∈ M}

/-- The intersection of a torus orbit with the Grassmannian, as a subset of the Grassmannian. -/
def stratum {d n : ℕ} (M : Set (Fin d ↪o Fin n)) : Set (grassmannian d n) :=
  {p | (p : ProjSpace (Fin d ↪o Fin n)) ∈ torusOrbit M}

/-- The codimension of a subset `Z` of a topological space: the least codimension (supremum of the
lengths of chains going up) of an irreducible closed set contained in the closure of `Z`. -/
noncomputable def codim {X : Type} [TopologicalSpace X] (Z : Set X) : ℕ∞ :=
  ⨅ (Y : TopologicalSpace.IrreducibleCloseds X) (_ : (Y : Set X) ⊆ closure Z), Order.coheight Y

theorem main :
    (∃ M : Set (Fin 2 ↪o Fin 4), (stratum M).Nonempty ∧ codim (stratum M) < (Mᶜ.ncard : ℕ∞)) ∧
    (∀ (n : ℕ) (M : Set (Fin 2 ↪o Fin n)), (stratum M).Nonempty → IsIrreducible (stratum M)) ∧
    (∃ M : Set (Fin 3 ↪o Fin 8), (stratum M).Nonempty ∧ ¬ IsIrreducible (stratum M)) := by
  sorry

end OMA.S_mo_211839_c2
