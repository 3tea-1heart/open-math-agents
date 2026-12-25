import Mathlib

/-!
# Image of the evaluation map of family rational curves

Source: https://mathoverflow.net/questions/492282
Credit: @SirMacke

The source: `X` is a smooth projective Fano variety of dimension `N`, `Y` a component of
`Mor^d(P^1, X)`, `V` an irreducible component of the closed subset of non-free curves of `Y`, and
`F : P^1 × V → X` is the evaluation map. For general `f` in `V`, `f^*TX` is a sum of `N - 1` line
bundles of degree `≥ 0` and one `O(-1)`.
(1) What is the dimension of the image of `F`? Is it of codimension one?
(2) If `V₁`, `V₂` are two such subsets, are the ranks of the differential of `F` at a general point
of `V₁` and at a general point of `V₂` the same?

Both questions are yes/no questions about all such data. `main` states the answer:
the image always has dimension at most `N - 1`; it is not always of codimension one; and the two
ranks can differ, even for `V₁`, `V₂` in the same `Y`.

Conventions. The ground field is `ℂ`. `X` is embedded in `P^n` with homogeneous prime ideal `I`, and
`d` is the degree for this embedding. Everything is written on affine cones: a morphism of degree `d`
is a vector of `n + 1` binary forms of degree `d` without common zero, up to a scalar. Subsets of
`Mor^d` are represented by their cones of coefficient vectors, with the Zariski topology
(this does not change irreducible components). Cone dimensions are one more than projective ones.
-/

namespace OMA.S_mo_492282

open MvPolynomial
open scoped TensorProduct

noncomputable section

/-- Affine space with coordinates indexed by `σ`. -/
abbrev Aff (σ : Type) : Type := σ → ℂ

/-- The Zariski topology on the points of affine space. -/
abbrev zariski (σ : Type) : TopologicalSpace (Aff σ) :=
  TopologicalSpace.induced (pointToPoint (σ := σ) (k := ℂ) (K := ℂ)) inferInstance

/-- `Z` is an irreducible component of the subset `S` of affine space (Zariski topology). -/
def IsComponent {σ : Type} (Z S : Set (Aff σ)) : Prop :=
  Maximal (fun T : Set (Aff σ) => T ⊆ S ∧ @IsIrreducible (Aff σ) (zariski σ) T) Z

/-- Krull dimension of the Zariski closure of a subset of affine space. -/
def zdim {σ : Type} (Z : Set (Aff σ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ ℂ ⧸ (vanishingIdeal ℂ Z : Ideal (MvPolynomial σ ℂ)))

/-- The property `P` holds at a general point of the (irreducible) set `Z`: on a nonempty
relatively open subset. -/
def ForGeneral {σ : Type} (Z : Set (Aff σ)) (P : Aff σ → Prop) : Prop :=
  ∃ G : MvPolynomial σ ℂ, (∃ z ∈ Z, eval z G ≠ 0) ∧ ∀ z ∈ Z, eval z G ≠ 0 → P z

/-- The Zariski tangent space at `p` of the subscheme of affine space with ideal `I`. -/
def tangent {σ : Type} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ)) (p : Aff σ) :
    Submodule ℂ (Aff σ) :=
  ⨅ G ∈ I, LinearMap.ker (∑ i, eval p (pderiv i G) • (LinearMap.proj i : Aff σ →ₗ[ℂ] ℂ))

/-- The punctured affine cone over the projective variety with homogeneous ideal `I`. -/
def cone {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Set (Aff (Fin (n + 1))) :=
  {p | p ≠ 0 ∧ ∀ G ∈ I, eval p G = 0}

/-- `I` is the homogeneous ideal of a smooth projective variety of dimension `N` in `P^n`
(Jacobian criterion on the punctured cone). -/
def IsSmoothVariety {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N : ℕ) : Prop :=
  I.IsPrime ∧ (∀ G ∈ I, ∀ k : ℕ, homogeneousComponent k G ∈ I) ∧
  ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I) = ((N + 1 : ℕ) : WithBot ℕ∞) ∧
  ∀ p ∈ cone I, Module.finrank ℂ (tangent I p) = N + 1

/-- A regular function on the punctured cone: locally a quotient of polynomials. -/
def IsRegularOn {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (g : Aff (Fin (n + 1)) → ℂ) : Prop :=
  ∀ p ∈ cone I, ∃ A B : MvPolynomial (Fin (n + 1)) ℂ, eval p B ≠ 0 ∧
    ∀ q ∈ cone I, eval q B ≠ 0 → eval q B * g q = eval q A

/-- `s` is a global section of `(-K_X)^{⊗ b} ⊗ O_X(-1)`. By the Euler sequence, `-K_X = det T_X` is
the line bundle of homogeneous functions of degree `N + 1` on the punctured cone with values in the
top exterior power of the tangent space of the cone. -/
def IsAnticanonicalSection {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N b : ℕ)
    (s : Aff (Fin (n + 1)) → ⨂[ℂ] _i : Fin b, ⋀[ℂ]^(N + 1) (Aff (Fin (n + 1)))) : Prop :=
  (∀ l : Module.Dual ℂ (⨂[ℂ] _i : Fin b, ⋀[ℂ]^(N + 1) (Aff (Fin (n + 1)))),
    IsRegularOn I (fun p => l (s p))) ∧
  (∀ p ∈ cone I, s p ∈ Submodule.span ℂ
    {x | ∃ v : Fin (N + 1) → Aff (Fin (n + 1)), (∀ j, v j ∈ tangent I p) ∧
      x = PiTensorProduct.tprod ℂ (fun _ : Fin b => exteriorPower.ιMulti ℂ (N + 1) v)}) ∧
  (∀ p ∈ cone I, ∀ c : ℂ, c ≠ 0 → s (c • p) = c ^ (b * (N + 1) - 1) • s p)

/-- `-K_X` is ample: some `(-K_X)^{⊗ b} ⊗ O_X(-1)` with `b > 0` is globally generated. As `O_X(1)` is
ample, this is equivalent to ampleness of `-K_X`. -/
def IsFano {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ p ∈ cone I, ∃ s, IsAnticanonicalSection I N b s ∧ s p ≠ 0

/-- Coefficient vectors of `(n + 1)`-tuples of binary forms of degree `d`. -/
abbrev Coeff (n d : ℕ) : Type := Fin (n + 1) × Fin (d + 1)

/-- The `i`-th binary form with coefficient vector `c`. -/
def form {n d : ℕ} (c : Aff (Coeff n d)) (i : Fin (n + 1)) : MvPolynomial (Fin 2) ℂ :=
  ∑ j : Fin (d + 1), C (c (i, j)) * X 0 ^ (j : ℕ) * X 1 ^ (d - (j : ℕ))

/-- The value at `u` of the map `ℂ² → ℂ^(n+1)` with coefficient vector `c`. -/
def curve {n d : ℕ} (c : Aff (Coeff n d)) (u : Aff (Fin 2)) : Aff (Fin (n + 1)) :=
  fun i => eval u (form c i)

/-- (The cone over) `Mor^d(P^1, X)`. -/
def Mor {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (d : ℕ) : Set (Aff (Coeff n d)) :=
  {c | ∀ u : Aff (Fin 2), u ≠ 0 → curve c u ∈ cone I}

/-- `f^*TX ≅ O(a 0) ⊕ ... ⊕ O(a (N-1))` for the curve `f` with coefficient vector `c`.
By the Euler sequence, the fibre of `f^*TX(-a)` at `u` consists of the vectors of degree `d - a` in the
tangent space of the cone at `f u`, modulo `f u`. An isomorphism is a pair of frames
`P / u₀^m` on `u₀ ≠ 0` and `Q / u₁^m` on `u₁ ≠ 0` which agree modulo `f`. -/
def HasSplitting {n d N : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (c : Aff (Coeff n d))
    (a : Fin N → ℤ) : Prop :=
  ∃ (m : ℕ) (e : Fin N → ℕ) (P Q : Fin N → Fin (n + 1) → MvPolynomial (Fin 2) ℂ),
    (∀ i, (e i : ℤ) = d - a i + m) ∧
    (∀ i k, (P i k).IsHomogeneous (e i) ∧ (Q i k).IsHomogeneous (e i)) ∧
    (∀ u : Aff (Fin 2), u 0 ≠ 0 →
      (∀ i, (fun k => eval u (P i k)) ∈ tangent I (curve c u)) ∧
      LinearIndependent ℂ
        (Fin.cons (curve c u) (fun i k => eval u (P i k)) : Fin (N + 1) → Aff (Fin (n + 1)))) ∧
    (∀ u : Aff (Fin 2), u 1 ≠ 0 →
      (∀ i, (fun k => eval u (Q i k)) ∈ tangent I (curve c u)) ∧
      LinearIndependent ℂ
        (Fin.cons (curve c u) (fun i k => eval u (Q i k)) : Fin (N + 1) → Aff (Fin (n + 1)))) ∧
    (∀ u : Aff (Fin 2), u 0 ≠ 0 → u 1 ≠ 0 → ∀ i, ∃ r : ℂ, ∀ k,
      u 1 ^ m * eval u (P i k) - u 0 ^ m * eval u (Q i k) = r * curve c u k)

/-- The curve is free: all summands of `f^*TX` have degree `≥ 0`. -/
def IsFree {n d : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N : ℕ)
    (c : Aff (Coeff n d)) : Prop :=
  ∃ a : Fin N → ℤ, (∀ i, 0 ≤ a i) ∧ HasSplitting I c a

/-- `f^*TX` is a sum of `N - 1` line bundles of degree `≥ 0` and one `O(-1)`. -/
def HasOneMinusOne {n d : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N : ℕ)
    (c : Aff (Coeff n d)) : Prop :=
  ∃ a : Fin N → ℤ, (∃ j, a j = -1 ∧ ∀ i, i ≠ j → 0 ≤ a i) ∧ HasSplitting I c a

/-- `V` is one of the subsets of the question: an irreducible component of the set of non-free curves
in `Y`, whose general member has the prescribed splitting type. -/
def IsNonfreeFamily {n d : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (N : ℕ)
    (Y V : Set (Aff (Coeff n d))) : Prop :=
  IsComponent V {c ∈ Y | ¬ IsFree I N c} ∧ ForGeneral V (HasOneMinusOne I N)

/-- The (punctured cone over the) image of the evaluation map `F : P^1 × V → X`. -/
def evImage {n d : ℕ} (V : Set (Aff (Coeff n d))) : Set (Aff (Fin (n + 1))) :=
  {p | ∃ c ∈ V, ∃ u : Aff (Fin 2), u ≠ 0 ∧ p = curve c u}

/-- The rank of the differential of `F : P^1 × V → X` at `(u, c)`: the rank of the differential of the
map of cones `(u, c) ↦ curve c u`, minus one for the radial direction. -/
def evRank {n d : ℕ} (V : Set (Aff (Coeff n d))) (u : Aff (Fin 2)) (c : Aff (Coeff n d)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ
    {y : Aff (Fin (n + 1)) | ∃ w ∈ tangent (vanishingIdeal ℂ V) c, ∃ t : Aff (Fin 2),
      ∀ i, y i = curve w u i + ∑ k, eval u (pderiv k (form c i)) * t k}) - 1

/-- `r` is the rank of the differential of `F` at a general point of `P^1 × V`. -/
def IsGeneralRank {n d : ℕ} (V : Set (Aff (Coeff n d))) (r : ℕ) : Prop :=
  ForGeneral {z : Aff (Fin 2 ⊕ Coeff n d) | z ∘ Sum.inl ≠ 0 ∧ z ∘ Sum.inr ∈ V}
    (fun z => evRank V (z ∘ Sum.inl) (z ∘ Sum.inr) = r)

end

theorem main :
    -- the image of `F` has dimension at most `N - 1`
    (∀ (n N d : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (Y V : Set (Aff (Coeff n d))),
      IsSmoothVariety I N → IsFano I N → IsComponent Y (Mor I d) → IsNonfreeFamily I N Y V →
      zdim (evImage V) ≤ (N : WithBot ℕ∞)) ∧
    -- (1) it is not always of codimension one
    (¬ ∀ (n N d : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (Y V : Set (Aff (Coeff n d))),
      IsSmoothVariety I N → IsFano I N → IsComponent Y (Mor I d) → IsNonfreeFamily I N Y V →
      zdim (evImage V) = (N : WithBot ℕ∞)) ∧
    -- (2) the general ranks of the differential of `F` for two such subsets are not always equal
    (¬ ∀ (n N d : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (Y V₁ V₂ : Set (Aff (Coeff n d))),
      IsSmoothVariety I N → IsFano I N → IsComponent Y (Mor I d) →
      IsNonfreeFamily I N Y V₁ → IsNonfreeFamily I N Y V₂ →
      ∀ r₁ r₂ : ℕ, IsGeneralRank V₁ r₁ → IsGeneralRank V₂ r₂ → r₁ = r₂) := by
  sorry

end OMA.S_mo_492282
