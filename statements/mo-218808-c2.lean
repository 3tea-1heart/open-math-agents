-- corrects: mo-218808
import Mathlib

/-!
# The Stiefel-Whitney class of the bundle O(n) ×_{S_{n+1}} ℝ^{n+1} → O(n)/S_{n+1}

Source: https://mathoverflow.net/questions/218808 (asked by Shi Q.)
Credit: @yhay81

Question. Let `n ≥ 1`. Permuting the vertices of a regular `n`-simplex with centre `0`, inscribed
in the unit sphere of `ℝ^n`, embeds `S_{n+1}` into `O(n)`. Let `η` be the vector bundle
`O(n) ×_{S_{n+1}} ℝ^{n+1} → O(n)/S_{n+1}`, where `S_{n+1}` permutes the coordinates of `ℝ^{n+1}`.
What is the Stiefel-Whitney class `w(η)`, and how can it be computed?

Answer stated here: `w(η) = 1`, that is, `w_0(η) = 1` and `w_k(η) = 0` for all `k ≥ 1`, because `η`
is a trivial vector bundle. This is for every `n ≥ 1` and every such simplex. The statement also
contains that the embedding exists and is unique, and that `η` exists as a vector bundle.

The former edition stated only a bijection of sets `G ×_H V ≃ G/H × V` for abstract groups. It had
no topology, no vector bundle and no Stiefel-Whitney class.

Conventions. The source writes `S^n` for the sphere that contains the vertices; the unit sphere of
`ℝ^n` is meant, which the source calls `S^{n-1}` in (1). `O(n)` is the group of orthogonal matrices,
and `O(n)/S_{n+1}` is the space of left cosets of the image of `S_{n+1}`. Cohomology is singular
cohomology with coefficients `ℤ/2`. The Stiefel-Whitney classes are given by the axioms of Milnor
and Stasheff, and the result is stated for every family of classes that satisfies them; the
existence of such a family is not part of the statement. Axiom 4 is stated as: some line bundle over
the circle has `w_1 ≠ 0`. By naturality this is the same as `w_1 ≠ 0` for the Möbius bundle, since
every other line bundle over the circle is trivial and so has `w_1 = 0`.

The argument is the one outlined in the answer of Andreas Cap: the permutation representation on `ℝ^{n+1}`
extends to a representation of `O(n)`, so `(g, x) ↦ ([g], g x)` trivializes `η`.
-/

namespace OMA.S_mo_218808_c2

open Bundle Module

/-! ### Singular cohomology with coefficients in `ZMod 2` -/

/-- Singular `k`-cochains of `X` modulo 2: functions on the singular `k`-simplices. -/
abbrev Cochain (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  C(stdSimplex ℝ (Fin (k + 1)), X) → ZMod 2

/-- The affine map of standard simplices given by a map `u` of the vertices. -/
noncomputable def simplexMap {j k : ℕ} (u : Fin (j + 1) → Fin (k + 1)) :
    C(stdSimplex ℝ (Fin (j + 1)), stdSimplex ℝ (Fin (k + 1))) :=
  ⟨stdSimplex.map u, stdSimplex.continuous_map u⟩

/-- The coboundary: the sum of the values on the faces (modulo 2 there are no signs). -/
noncomputable def delta (k : ℕ) (X : Type) [TopologicalSpace X] :
    Cochain k X →ₗ[ZMod 2] Cochain (k + 1) X where
  toFun a s := ∑ i : Fin (k + 2), a (s.comp (simplexMap i.succAbove))
  map_add' a b := by ext s; simp [Finset.sum_add_distrib]
  map_smul' c a := by ext s; simp [Finset.mul_sum]

/-- The singular cocycles. -/
noncomputable abbrev cocycles (k : ℕ) (X : Type) [TopologicalSpace X] : Submodule (ZMod 2) (Cochain k X) :=
  LinearMap.ker (delta k X)

/-- The singular coboundaries. -/
noncomputable def coboundaries : (k : ℕ) → (X : Type) → [TopologicalSpace X] →
    Submodule (ZMod 2) (Cochain k X)
  | 0, _, _ => ⊥
  | k + 1, X, _ => LinearMap.range (delta k X)

/-- The singular cohomology group `H^k(X; ℤ/2)`. -/
noncomputable abbrev Cohomology (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  cocycles k X ⧸ (coboundaries k X).comap (cocycles k X).subtype

/-- The cohomology class of a cocycle. -/
noncomputable abbrev cls {k : ℕ} {X : Type} [TopologicalSpace X] (a : cocycles k X) : Cohomology k X :=
  Submodule.Quotient.mk a

/-- The unit `1 ∈ H^0(X; ℤ/2)`, the class of the constant cochain `1`. -/
noncomputable def unitClass (X : Type) [TopologicalSpace X] : Cohomology 0 X :=
  cls ⟨fun _ => 1, LinearMap.mem_ker.2
    (funext fun _ => (by decide : ∑ _i : Fin 2, (1 : ZMod 2) = 0))⟩

/-- The pullback of cochains along a continuous map. -/
noncomputable def pullCochain (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Cochain k Y →ₗ[ZMod 2] Cochain k X :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun s => f.comp s)

/-- The pullback `f^* : H^k(Y; ℤ/2) → H^k(X; ℤ/2)`. -/
noncomputable def pull (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Cohomology k Y →ₗ[ZMod 2] Cohomology k X :=
  Submodule.mapQ _ _
    ((pullCochain k f).restrict (p := cocycles k Y) (q := cocycles k X) (fun a ha => by
      ext s
      exact congrFun (LinearMap.mem_ker.1 ha) (f.comp s)))
    (by
      rintro ⟨a, ha⟩ h
      cases k with
      | zero =>
        have h' : a = 0 := h
        subst h'
        exact Submodule.zero_mem _
      | succ k =>
        obtain ⟨b, hb⟩ : ∃ b, delta k Y b = a := h
        subst hb
        exact ⟨pullCochain k f b, rfl⟩)

/-- The cup product of cochains: front `p`-face times back `q`-face, where `p + q = k`. -/
noncomputable def cup {p q k : ℕ} (h : p + q = k) {X : Type} [TopologicalSpace X]
    (a : Cochain p X) (b : Cochain q X) : Cochain k X := fun s =>
  a (s.comp (simplexMap fun j : Fin (p + 1) => ⟨j, by omega⟩)) *
    b (s.comp (simplexMap fun j : Fin (q + 1) => ⟨p + j, by omega⟩))

/-! ### Real vector bundles and Stiefel-Whitney classes -/

/-- A real vector bundle of finite rank over `B` (Mathlib's `VectorBundle`, bundled):
`F` is the model fibre and `E b` is the fibre over `b`. -/
structure RealVectorBundle (B : Type) [TopologicalSpace B] where
  F : Type
  E : B → Type
  [normedF : NormedAddCommGroup F]
  [spaceF : NormedSpace ℝ F]
  [finF : FiniteDimensional ℝ F]
  [addE : ∀ b, AddCommGroup (E b)]
  [modE : ∀ b, Module ℝ (E b)]
  [topE : ∀ b, TopologicalSpace (E b)]
  [topTotal : TopologicalSpace (TotalSpace F E)]
  [fib : FiberBundle F E]
  [vec : VectorBundle ℝ F E]

namespace RealVectorBundle

variable {B : Type} [TopologicalSpace B] (ξ : RealVectorBundle B)

instance : NormedAddCommGroup ξ.F := ξ.normedF
instance : NormedSpace ℝ ξ.F := ξ.spaceF
instance : FiniteDimensional ℝ ξ.F := ξ.finF
instance (b : B) : AddCommGroup (ξ.E b) := ξ.addE b
instance (b : B) : Module ℝ (ξ.E b) := ξ.modE b
instance (b : B) : TopologicalSpace (ξ.E b) := ξ.topE b
instance : TopologicalSpace (TotalSpace ξ.F ξ.E) := ξ.topTotal
instance : FiberBundle ξ.F ξ.E := ξ.fib
instance : VectorBundle ℝ ξ.F ξ.E := ξ.vec

/-- The rank of the bundle. -/
noncomputable def rank : ℕ := finrank ℝ ξ.F

/-- The Whitney sum. -/
noncomputable def sum (ξ ζ : RealVectorBundle B) : RealVectorBundle B where
  F := ξ.F × ζ.F
  E := ξ.E ×ᵇ ζ.E

/-- The bundle is trivial: it has a linear trivialization over the whole base. -/
def IsTrivial : Prop :=
  ∃ e : Trivialization ξ.F (π ξ.F ξ.E), e.IsLinear ℝ ∧ e.baseSet = Set.univ

end RealVectorBundle

/-- Stiefel-Whitney classes, by the four axioms of Milnor and Stasheff. -/
structure StiefelWhitney where
  /-- the class `w_k(ξ) ∈ H^k(B; ℤ/2)` -/
  w : ∀ {B : Type} [TopologicalSpace B], RealVectorBundle B → ∀ k : ℕ, Cohomology k B
  /-- axiom 1: `w_0 = 1`, and `w_k = 0` above the rank -/
  w_zero : ∀ {B : Type} [TopologicalSpace B] (ξ : RealVectorBundle B), w ξ 0 = unitClass B
  w_large : ∀ {B : Type} [TopologicalSpace B] (ξ : RealVectorBundle B) (k : ℕ),
    ξ.rank < k → w ξ k = 0
  /-- axiom 2: naturality for a continuous map `f` covered by a bundle map `φ` -/
  natural : ∀ {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (ξ : RealVectorBundle B) (ζ : RealVectorBundle B') (f : C(B, B'))
    (φ : ∀ b, ξ.E b ≃ₗ[ℝ] ζ.E (f b)),
    Continuous (fun p : TotalSpace ξ.F ξ.E => (⟨f p.1, φ p.1 p.2⟩ : TotalSpace ζ.F ζ.E)) →
    ∀ k, w ξ k = pull k f (w ζ k)
  /-- axiom 3: the Whitney product formula `w_k(ξ ⊕ ζ) = ∑ w_p(ξ) ∪ w_{k-p}(ζ)`, stated with
  arbitrary representing cocycles `a p` of `w_p(ξ)` and `b q` of `w_q(ζ)` -/
  whitney : ∀ {B : Type} [TopologicalSpace B] (ξ ζ : RealVectorBundle B)
    (a b : ∀ p, cocycles p B), (∀ p, cls (a p) = w ξ p) → (∀ q, cls (b q) = w ζ q) →
    ∀ k, ∃ c : cocycles k B, cls c = w (ξ.sum ζ) k ∧
      (c : Cochain k B) = ∑ p : Fin (k + 1),
        cup (p := p) (q := k - p) (by omega) (a p : Cochain p B) (b (k - p) : Cochain (k - p) B)
  /-- axiom 4: `w_1` does not vanish on all line bundles over the circle -/
  normalized : ∃ ξ : RealVectorBundle Circle, ξ.rank = 1 ∧ w ξ 1 ≠ 0

/-! ### The bundle of the question -/

/-- The group `O(n)`, with the topology of the space of matrices. -/
abbrev O (n : ℕ) : Type := Matrix.orthogonalGroup (Fin n) ℝ

/-- `v` lists the vertices of a regular `n`-simplex in `ℝ^n` with centre `0`, inscribed in the
unit sphere. -/
def IsRegularSimplex {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  AffineIndependent ℝ v ∧ (∃ l : ℝ, ∀ i j, i ≠ j → dist (v i) (v j) = l) ∧
    (∀ i, ‖v i‖ = 1) ∧ ∑ i, v i = 0

/-- `ρ σ` is an isometry that extends the permutation `σ` of the vertices. -/
def Extends {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (ρ : Equiv.Perm (Fin (n + 1)) →* O n) : Prop :=
  ∀ σ i, Matrix.toEuclideanLin (ρ σ : Matrix (Fin n) (Fin n) ℝ) (v i) = v (σ i)

/-- The space `O(n) ×_{S_{n+1}} ℝ^{n+1}`: the quotient of `O(n) × ℝ^{n+1}` by
`(g, x) ∼ (g ρ(σ), σ⁻¹ x)`, where `σ⁻¹ x = x ∘ σ` permutes the coordinates. -/
abbrev Total {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1)) →* O n) : Type :=
  Quot fun p q : O n × (Fin (n + 1) → ℝ) =>
    ∃ σ : Equiv.Perm (Fin (n + 1)), q = (p.1 * ρ σ, fun i => p.2 (σ i))

/-- `η` is the vector bundle `O(n) ×_{S_{n+1}} ℝ^{n+1} → O(n)/S_{n+1}`: its total space is
`Total ρ`, the class of `(g, x)` lies over the coset of `g`, and it depends linearly on `x`. -/
def IsEta {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1)) →* O n)
    (η : RealVectorBundle (O n ⧸ ρ.range)) : Prop :=
  ∃ Φ : Total ρ ≃ₜ TotalSpace η.F η.E, ∀ g : O n,
    ∃ L : (Fin (n + 1) → ℝ) →ₗ[ℝ] η.E (g : O n ⧸ ρ.range),
      ∀ x, Φ (Quot.mk _ (g, x)) = ⟨(g : O n ⧸ ρ.range), L x⟩

theorem main : ∀ (n : ℕ), 1 ≤ n →
    ∀ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n), IsRegularSimplex v →
    (∃! ρ : Equiv.Perm (Fin (n + 1)) →* O n, Extends v ρ) ∧
    ∀ ρ : Equiv.Perm (Fin (n + 1)) →* O n, Extends v ρ →
      Function.Injective ρ ∧
      (∃ η : RealVectorBundle (O n ⧸ ρ.range), IsEta ρ η) ∧
      ∀ η : RealVectorBundle (O n ⧸ ρ.range), IsEta ρ η →
        η.IsTrivial ∧
        ∀ W : StiefelWhitney, W.w η 0 = unitClass (O n ⧸ ρ.range) ∧ ∀ k, 1 ≤ k → W.w η k = 0 := by
  sorry

end OMA.S_mo_218808_c2
