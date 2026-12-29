import Mathlib

/-!
# Are there only finitely many maximal irreducible amenable subfactors at fixed finite index?

Source: https://mathoverflow.net/questions/132875
Credit: @SirMacke

The source asks two questions about inclusions `N ⊂ M` of II₁ factors of finite Jones index:

* (Q1) are there only finitely many maximal irreducible amenable subfactors of a given finite
  index, up to isomorphism of inclusions?
* (Q2) if `α` is the index of some irreducible amenable subfactor, is there a *maximal*
  irreducible amenable subfactor of index `α`?

`main` is the conjunction of the two affirmative answers, `Question1 ∧ Question2`. (Written from the
Left to Solve transcription of the question, which includes its definitions.)

## Conventions

*Standard form.* A II₁ factor `M` with its trace `τ` acts on `H = L²(M, τ)`, with the unit vector
`Ω = 1̂`, which is cyclic for `M` and satisfies `⟪Ω, x y Ω⟫ = ⟪Ω, y x Ω⟫` on `M`. Every II₁ factor
has such a representation, so up to isomorphism of inclusions every subfactor `N ⊂ M` is one of the
inclusions below. All notions are then expressed on this one Hilbert space.

*Index.* `[M : N] = dim_N L²(M) = τ'(e_N)⁻¹`, where `τ'` is the tracial state of the commutant `N'`
on `L²(M)` and `e_N` is the projection onto the closure of `N Ω` (Jones, Index for subfactors,
Invent. Math. 72 (1983), §2). The index is finite exactly when `N'` has a tracial state, which is
then unique since `N'` is a factor.

*Tunnel.* For `N ⊂ M` of index `α`, a tunnel `M = P₀ ⊃ N = P₁ ⊃ P₂ ⊃ ⋯` is given by projections
`eₖ ∈ Pₖ` with `E_{Pₖ₊₁}(eₖ) = α⁻¹ 1` and `Pₖ₊₂ = {eₖ}' ∩ Pₖ₊₁` (Pimsner-Popa, Entropy and index for
subfactors, 1986, §1; Popa, Classification of amenable subfactors of type II, Acta Math. 172
(1994), 1.3.2). It always exists, and the dimensions of the higher relative commutants `Pₙ' ∩ M` do
not depend on its choice and are those of `M' ∩ Mₙ` in the Jones tower (loc. cit., 1.3.4).

*Amenable.* Popa's amenability (loc. cit., 3.1.1) is, for an extremal inclusion, equivalent to:
`M` is hyperfinite and the standard graph `Γ` satisfies `‖Γ‖² = [M : N]` (loc. cit., 4.4.1 for one
direction, the converse is announced in 4.4 and 5.4; see also Popa, Some properties of the
symmetric enveloping algebra of a subfactor, Doc. Math. 4 (1999)). II₁ factors have separable
predual, as usual in this theory, so "amenable" for `M` means "isomorphic to the hyperfinite factor".
Irreducible inclusions are extremal, and `amenable` is only used below for irreducible ones.
Finally `‖Γ‖² = limₙ (dim (M' ∩ Mₙ))^(1/n)` (loc. cit., proposition in 1.3.5).

*Maximal.* As in the source: no intermediate `N ⊊ P ⊊ M`. When `N' ∩ M = ℂ`, every intermediate von
Neumann algebra is a factor, since `P' ∩ P ⊆ N' ∩ M`.

*Isomorphism.* A `*`-isomorphism `M₁ ≃ M₂` carrying `N₁` onto `N₂` (normality is automatic).
-/

namespace OMA.S_mo_132875

open Filter Topology
open scoped ComplexOrder

noncomputable section

/-- The data of two von Neumann algebras `N`, `M` on a Hilbert space `H` and a vector `Ω`.
The conditions are in `IsSubfactor`. -/
structure Inclusion where
  /-- the Hilbert space -/
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the smaller algebra -/
  N : VonNeumannAlgebra H
  /-- the larger algebra -/
  M : VonNeumannAlgebra H
  /-- the trace vector -/
  Ω : H

instance (S : Inclusion) : NormedAddCommGroup S.H := S.normed
instance (S : Inclusion) : InnerProductSpace ℂ S.H := S.inner
instance (S : Inclusion) : CompleteSpace S.H := S.complete

section Algebras

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The relative commutant `A' ∩ B`, as a complex vector space of operators. -/
def relCommutant (A B : VonNeumannAlgebra H) : Submodule ℂ (H →L[ℂ] H) :=
  Subalgebra.toSubmodule (A.commutant.toSubalgebra ⊓ B.toSubalgebra)

/-- `A' ∩ B = ℂ 1`. -/
def TrivialRelCommutant (A B : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ relCommutant A B, ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- `φ` restricts to a tracial state on `A`: it is positive and unital, and `φ (x y) = φ (y x)`. -/
def IsTracialState (A : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  φ 1 = 1 ∧ (∀ x ∈ A, 0 ≤ φ (star x * x)) ∧ ∀ x ∈ A, ∀ y ∈ A, φ (x * y) = φ (y * x)

/-- `A` is a II₁ factor: it has trivial centre, is infinite-dimensional and has a tracial state.
(In a factor a tracial state is automatically faithful, normal and unique.) -/
def IsIIOneFactor (A : VonNeumannAlgebra H) : Prop :=
  TrivialRelCommutant A A ∧
    ¬ FiniteDimensional ℂ (Subalgebra.toSubmodule A.toSubalgebra) ∧
    ∃ φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ, IsTracialState A φ

/-- The vector functional `x ↦ ⟪Ω, x Ω⟫`. -/
def vectorState (Ω : H) (x : H →L[ℂ] H) : ℂ := inner ℂ Ω (x Ω)

/-- The closed subspace `L²(A)`, the closure of `A Ω` in `H`. -/
def l2 (A : VonNeumannAlgebra H) (Ω : H) : Submodule ℂ H :=
  ((Subalgebra.toSubmodule A.toSubalgebra).map
    (ContinuousLinearMap.apply ℂ H Ω).toLinearMap).topologicalClosure

instance (A : VonNeumannAlgebra H) (Ω : H) : (l2 A Ω).HasOrthogonalProjection :=
  haveI : CompleteSpace (l2 A Ω) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  inferInstance

/-- `A` is hyperfinite: it is generated as a von Neumann algebra by an increasing sequence of
finite-dimensional `*`-subalgebras. -/
def IsHyperfinite (A : VonNeumannAlgebra H) : Prop :=
  ∃ F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone F ∧
    (∀ n, FiniteDimensional ℂ (F n)) ∧
    Set.centralizer (Set.centralizer (⋃ n, (F n : Set (H →L[ℂ] H)))) = (A : Set (H →L[ℂ] H))

end Algebras

namespace Inclusion

/-- `N ⊂ M` is an inclusion of II₁ factors, with `M` in standard form: `Ω` is a unit vector, cyclic
for `M`, whose vector state is a trace on `M`. -/
def IsSubfactor (S : Inclusion) : Prop :=
  S.N ≤ S.M ∧ IsIIOneFactor S.N ∧ IsIIOneFactor S.M ∧
    ‖S.Ω‖ = 1 ∧ l2 S.M S.Ω = ⊤ ∧
    ∀ x ∈ S.M, ∀ y ∈ S.M, vectorState S.Ω (x * y) = vectorState S.Ω (y * x)

/-- The Jones index `[M : N]` is finite and equal to `α`: the commutant `N'` on `L²(M)` has a
tracial state `φ`, and `φ (e_N)⁻¹ = α`. -/
def HasIndex (S : Inclusion) (α : ℝ) : Prop :=
  ∃ φ : (S.H →L[ℂ] S.H) →ₗ[ℂ] ℂ, IsTracialState S.N.commutant φ ∧
    φ (l2 S.N S.Ω).starProjection * (α : ℂ) = 1

/-- `N' ∩ M = ℂ`. -/
def IsIrreducible (S : Inclusion) : Prop :=
  TrivialRelCommutant S.N S.M

/-- There is no intermediate `N ⊊ P ⊊ M`. -/
def IsMaximal (S : Inclusion) : Prop :=
  ∀ P : VonNeumannAlgebra S.H, S.N ≤ P → P ≤ S.M → P = S.N ∨ P = S.M

/-- `P₀ = M ⊃ P₁ = N ⊃ P₂ ⊃ ⋯` is a Jones tunnel for `N ⊂ M`, where `[M : N] = α`. The condition
`τ (e y) = α⁻¹ τ (y)` for `y ∈ Pₖ₊₁` says that `E_{Pₖ₊₁}(e) = α⁻¹ 1`. -/
def IsTunnel (S : Inclusion) (α : ℝ) (P : ℕ → VonNeumannAlgebra S.H) : Prop :=
  P 0 = S.M ∧ P 1 = S.N ∧
    ∀ k, ∃ e ∈ P k, IsStarProjection e ∧
      (∀ y ∈ P (k + 1), vectorState S.Ω (e * y) = (α : ℂ)⁻¹ * vectorState S.Ω y) ∧
      ∀ x, x ∈ P (k + 2) ↔ x ∈ P (k + 1) ∧ x * e = e * x

/-- Popa's amenability for an irreducible (more generally, extremal) inclusion of index `α`: `M` is
hyperfinite and `‖Γ‖² = α`, where `‖Γ‖² = limₙ (dim (Pₙ' ∩ M))^(1/n)` along a tunnel. -/
def IsAmenable (S : Inclusion) (α : ℝ) : Prop :=
  IsHyperfinite S.M ∧
    ∃ P : ℕ → VonNeumannAlgebra S.H, S.IsTunnel α P ∧
      Tendsto (fun n : ℕ => (Module.finrank ℂ (relCommutant (P n) S.M) : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 α)

/-- `N ⊂ M` is an irreducible amenable subfactor of finite index `α`. -/
def IsIrreducibleAmenable (S : Inclusion) (α : ℝ) : Prop :=
  S.IsSubfactor ∧ S.HasIndex α ∧ S.IsIrreducible ∧ S.IsAmenable α

/-- Isomorphism of inclusions: a `*`-isomorphism `M₁ ≃ M₂` carrying `N₁` onto `N₂`. -/
def Iso (S T : Inclusion) : Prop :=
  ∃ θ : S.M.toStarSubalgebra ≃⋆ₐ[ℂ] T.M.toStarSubalgebra,
    ∀ x : S.M.toStarSubalgebra, (x : S.H →L[ℂ] S.H) ∈ S.N ↔ (θ x : T.H →L[ℂ] T.H) ∈ T.N

end Inclusion

/-- (Q1) For every `α` there are, up to isomorphism, only finitely many maximal irreducible
amenable subfactors of index `α`. -/
def Question1 : Prop :=
  ∀ α : ℝ, ∃ F : Set Inclusion, F.Finite ∧
    ∀ S : Inclusion, S.IsIrreducibleAmenable α → S.IsMaximal → ∃ T ∈ F, S.Iso T

/-- (Q2) If `α` is the index of an irreducible amenable subfactor, then it is the index of a
maximal one. -/
def Question2 : Prop :=
  ∀ α : ℝ, (∃ S : Inclusion, S.IsIrreducibleAmenable α) →
    ∃ S : Inclusion, S.IsIrreducibleAmenable α ∧ S.IsMaximal

theorem main : Question1 ∧ Question2 := by
  sorry

end

end OMA.S_mo_132875
