-- corrects: mo-106256
import Mathlib

/-!
# About the strength of representation-theoretic obstructions for orbit closure problems

Source: https://mathoverflow.net/questions/106256
Credit: @yhay81

The question. Let `G` be a reductive affine algebraic group over `ℂ` and `X` a `G`-variety. A point
`x ∈ X` is characterized by its stabilizer if `X^{G_x} = {x}`. If `x` lies in the closure of the
orbit `G.y`, then every irreducible `G`-module `V_λ` occurs in `ℂ[closure (G.x)]` at most as often
as in `ℂ[closure (G.y)]`. The asker's question is whether the converse holds when `x` and `y` are
both characterized by their stabilizers: does
`mult_λ ℂ[closure (G.x)] ≤ mult_λ ℂ[closure (G.y)]` for all `λ` imply `x ∈ closure (G.y)`?

Stated here: that converse, for all reductive linear algebraic groups `G` over `ℂ` and all affine
`G`-varieties `X`. The former edition only stated that two computations about `𝔰𝔩₂(ℂ)` in a
comment under the question are wrong, and not the question.

Conventions.
* `G` is a Zariski closed subgroup of `GL_n(ℂ)`. As in the source, it is not assumed connected, so
  finite groups are allowed. Reductive is expressed as linearly reductive: every stable subspace of
  a rational representation has a stable complement. In characteristic `0` this is equivalent to
  the usual definition by the unipotent radical.
* `X` is a Zariski closed, `G`-stable subset of a rational representation `ℂ^m` of `G`. Every affine
  `G`-variety has this form up to isomorphism. As in the source, `X` need not be irreducible.
  Restricting to affine `X` only makes the claim weaker, so a refutation of it also answers the
  question for arbitrary `G`-varieties.
* Closures are Zariski closures. For an orbit this is the same as the closure in the usual topology.
* `ℂ[Z]` is the space of restrictions to `Z` of polynomials on `ℂ^m`, with the action
  `(g f)(z) = f (g⁻¹ z)`. The multiplicity of an irreducible `V` in it is the dimension of the space
  of `G`-equivariant linear maps `V → ℂ[Z]`, taken as a cardinal.

The claim is false. The refutation given with this edition is our own argument, using a Gassmann
triple: `G` is the group of order `168` of collineations of the Fano plane, `X` consists of the
`7` points and the `7` lines, `x` is a point and `y` is a line. Each of these `14` objects is the
only one fixed by its stabilizer, the two orbits are disjoint and closed, and
`f ↦ (ℓ ↦ ∑ p ∈ ℓ, f p)` is an equivariant isomorphism between the functions on the points and the
functions on the lines, so that all multiplicities are equal. The group in this example is finite;
the example does not decide the question for connected `G`.
-/

namespace OMA.S_mo_106256_c2

open MvPolynomial

/-- The Zariski closure of a set of points of `ℂ^ι`. -/
def zcl {ι : Type} (S : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {z | ∀ p : MvPolynomial ι ℂ, (∀ s ∈ S, eval s p = 0) → eval z p = 0}

/-- `G` is a Zariski closed subgroup of `GL_n(ℂ)`. -/
def IsAlgebraicGroup {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ), ∀ g : GL (Fin n) ℂ,
    g ∈ G ↔ ∀ p ∈ S, eval (fun ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p = 0

/-- `ρ` is a rational representation: the entries of `ρ g` are given by polynomials in the entries
of `g` and of `g⁻¹`. -/
def IsRational {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) : Prop :=
  ∀ i j, ∃ p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, ∀ g : G,
    (ρ g : Matrix (Fin m) (Fin m) ℂ) i j =
      eval (Sum.elim (fun ij => (g : GL (Fin n) ℂ).1 ij.1 ij.2)
        (fun ij => ((g : GL (Fin n) ℂ)⁻¹).1 ij.1 ij.2)) p

/-- The action of `g` on `ℂ^m` through the representation `ρ`. -/
def act {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (g : G)
    (v : Fin m → ℂ) : Fin m → ℂ :=
  (ρ g : Matrix (Fin m) (Fin m) ℂ).mulVec v

/-- `W` is stable under the action of `G`. -/
def Stable {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ)
    (W : Set (Fin m → ℂ)) : Prop :=
  ∀ g : G, ∀ w ∈ W, act ρ g w ∈ W

/-- `G` is (linearly) reductive: stable subspaces of rational representations have stable
complements. -/
def IsReductive {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∀ (m : ℕ) (ρ : G →* GL (Fin m) ℂ), IsRational ρ → ∀ W : Submodule ℂ (Fin m → ℂ),
    Stable ρ W → ∃ W' : Submodule ℂ (Fin m → ℂ), Stable ρ W' ∧ IsCompl W W'

/-- `ρ` is irreducible: it is nonzero and has no stable subspace except `0` and the whole space. -/
def IsIrred {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) : Prop :=
  0 < m ∧ ∀ W : Submodule ℂ (Fin m → ℂ), Stable ρ W → W = ⊥ ∨ W = ⊤

/-- The orbit `G.x`. -/
def orbit {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (x : Fin m → ℂ) :
    Set (Fin m → ℂ) :=
  Set.range fun g => act ρ g x

/-- The space `Hom_G(V, ℂ[closure (G.x)])`, where `V = ℂ^d` with the action `σ`: the linear maps `φ`
from `V` to functions on `closure (G.x)` such that every `φ v` is the restriction of a polynomial
and `φ (g v) (g z) = φ v z`. -/
def homs {n m d : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (σ : G →* GL (Fin d) ℂ)
    (ρ : G →* GL (Fin m) ℂ) (x : Fin m → ℂ) :
    Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] (zcl (orbit ρ x) → ℂ)) where
  carrier := {φ | (∀ v, ∃ p : MvPolynomial (Fin m) ℂ, ∀ z, φ v z = eval z.1 p) ∧
    ∀ (g : G) v (z z' : zcl (orbit ρ x)), z'.1 = act ρ g z.1 → φ (act σ g v) z' = φ v z}
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun v => ?_, fun g v z z' h => ?_⟩
    · obtain ⟨p, hp⟩ := h1 v
      obtain ⟨q, hq⟩ := h3 v
      exact ⟨p + q, fun z => by simp [hp, hq]⟩
    · simp [h2 g v z z' h, h4 g v z z' h]
  zero_mem' := ⟨fun v => ⟨0, by simp⟩, by simp⟩
  smul_mem' := by
    rintro c φ ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun g v z z' h => ?_⟩
    · obtain ⟨p, hp⟩ := h1 v
      exact ⟨C c * p, fun z => by simp [hp]⟩
    · simp [h2 g v z z' h]

/-- The multiplicity of `(ℂ^d, σ)` in the coordinate ring `ℂ[closure (G.x)]`. -/
noncomputable def mult {n m d : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (σ : G →* GL (Fin d) ℂ)
    (ρ : G →* GL (Fin m) ℂ) (x : Fin m → ℂ) : Cardinal :=
  Module.rank ℂ (homs σ ρ x)

/-- `x` is characterized by its stabilizer: `X^{G_x} = {x}`. -/
def Characterized {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ)
    (X : Set (Fin m → ℂ)) (x : Fin m → ℂ) : Prop :=
  {z ∈ X | ∀ g : G, act ρ g x = x → act ρ g z = z} = {x}

/-- If `x` and `y` are characterized by their stabilizers and every irreducible `G`-module has at
most the multiplicity in `ℂ[closure (G.x)]` that it has in `ℂ[closure (G.y)]`, then `x` lies in the
closure of the orbit of `y`. -/
theorem main : ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), IsAlgebraicGroup G → IsReductive G →
    ∀ (m : ℕ) (ρ : G →* GL (Fin m) ℂ), IsRational ρ →
    ∀ X : Set (Fin m → ℂ), zcl X = X → Stable ρ X → ∀ x ∈ X, ∀ y ∈ X,
    Characterized ρ X x → Characterized ρ X y →
    (∀ (d : ℕ) (σ : G →* GL (Fin d) ℂ), IsRational σ → IsIrred σ → mult σ ρ x ≤ mult σ ρ y) →
    x ∈ zcl (orbit ρ y) := by
  sorry

end OMA.S_mo_106256_c2
