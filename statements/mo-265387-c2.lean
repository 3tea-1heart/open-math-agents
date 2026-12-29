-- corrects: mo-265387
import Mathlib

/-!
# The completed bornological tensor product of V and its dual need not have enough functionals

Source: https://mathoverflow.net/questions/265387
Credit: @yhay81

Question: let `V` be a bornological vector space with dual `V'` (the bounded linear functionals),
and let `z` be an element of the completed bornological tensor product of `V` and `V'` such that
`⟨A, z⟩ = 0` for all bounded linear functionals `A` on that tensor product. Can we conclude `z = 0`?

The former edition stated only the opening remark of the source (with the power set as bornology
the dual is zero), not this question.

The statement below is the negative answer, over `ℝ` and over `ℂ`: there are a bornological vector
space `V` and a nonzero `z` in the completed tensor product of `V` and `V'` that is killed by every
bounded linear functional. The space `V` in the statement is itself a complete convex bornological
space, so the failure does not come from a non-separated `V` such as one with the power set bornology.

Conventions.
* A bornology is given by its family `β` of bounded sets. Bornologies are convex vector space
  bornologies: every bounded set lies in a bounded absolutely convex set (a disk).
* A bornology is complete if every bounded set lies in a bounded disk `D` whose gauge is a complete
  norm on the linear span of `D`.
* `V'` carries the bornology of equibounded sets: `F` is bounded if it is uniformly bounded on each
  bounded subset of `V`.
* The completed tensor product is described by its universal property: a complete space `Z` with a
  bounded bilinear map `τ : V × V' → Z` through which every bounded bilinear map from `V × V'` to a
  complete space factors by exactly one bounded linear map. This determines `Z` and `τ` up to a unique
  isomorphism.
-/

namespace OMA.S_mo_265387_c2

variable (𝕜 : Type) [RCLike 𝕜] {V W X : Type} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup X] [Module 𝕜 X]

/-- `D` is a disk, that is, an absolutely convex set. -/
def IsDisk (D : Set V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ a b : 𝕜, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ D

/-- `β` is the family of bounded sets of a convex vector space bornology on `V`. -/
structure IsConvexBornology (β : Set (Set V)) : Prop where
  singleton : ∀ v, {v} ∈ β
  mono : ∀ S ∈ β, ∀ S' ⊆ S, S' ∈ β
  union : ∀ S ∈ β, ∀ S' ∈ β, S ∪ S' ∈ β
  smul : ∀ S ∈ β, ∀ c : 𝕜, (fun v => c • v) '' S ∈ β
  disk : ∀ S ∈ β, ∃ D ∈ β, S ⊆ D ∧ IsDisk 𝕜 D

/-- `D` is a disk whose gauge is a complete norm on the linear span of `D`: the gauge vanishes only
at `0`, and every sequence in the span that is Cauchy for the gauge converges for the gauge to an
element of the span. -/
def IsBanachDisk (D : Set V) : Prop :=
  IsDisk 𝕜 D ∧
  (∀ x : V, (∀ ε : ℝ, 0 < ε → ∃ d ∈ D, x = (ε : 𝕜) • d) → x = 0) ∧
  ∀ u : ℕ → V, (∀ n, u n ∈ Submodule.span 𝕜 D) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∃ d ∈ D, u m - u n = (ε : 𝕜) • d) →
    ∃ x ∈ Submodule.span 𝕜 D, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∃ d ∈ D, u n - x = (ε : 𝕜) • d

/-- `β` is a complete convex bornology: every bounded set lies in a bounded Banach disk. -/
structure IsCompleteBornology (β : Set (Set V)) : Prop extends IsConvexBornology 𝕜 β where
  complete : ∀ S ∈ β, ∃ D ∈ β, S ⊆ D ∧ IsBanachDisk 𝕜 D

/-- A linear map is bounded if it maps bounded sets to bounded sets. -/
def BddMap (β : Set (Set V)) (γ : Set (Set W)) (f : V →ₗ[𝕜] W) : Prop :=
  ∀ S ∈ β, f '' S ∈ γ

/-- A bilinear map is bounded if it maps products of bounded sets to bounded sets. -/
def BddBilin (β : Set (Set V)) (γ : Set (Set W)) (δ : Set (Set X))
    (b : V →ₗ[𝕜] W →ₗ[𝕜] X) : Prop :=
  ∀ S ∈ β, ∀ S' ∈ γ, Set.image2 (fun v w => b v w) S S' ∈ δ

/-- The dual `V'`: the linear functionals that are bounded on every bounded set. -/
def Dual (β : Set (Set V)) : Submodule 𝕜 (V →ₗ[𝕜] 𝕜) where
  carrier := {f | ∀ S ∈ β, ∃ C : ℝ, ∀ v ∈ S, ‖f v‖ ≤ C}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := fun {f g} hf hg S hS => by
    obtain ⟨C, hC⟩ := hf S hS
    obtain ⟨C', hC'⟩ := hg S hS
    exact ⟨C + C', fun v hv => (norm_add_le _ _).trans (add_le_add (hC v hv) (hC' v hv))⟩
  smul_mem' := fun c f hf S hS => by
    obtain ⟨C, hC⟩ := hf S hS
    exact ⟨‖c‖ * C, fun v hv => by
      simpa using mul_le_mul_of_nonneg_left (hC v hv) (norm_nonneg c)⟩

/-- The bornology of the dual: the equibounded sets of functionals. -/
def dualBorn (β : Set (Set V)) : Set (Set (Dual 𝕜 β)) :=
  {F | ∀ S ∈ β, ∃ C : ℝ, ∀ f ∈ F, ∀ v ∈ S, ‖f.1 v‖ ≤ C}

/-- `(Z, δ)` with the bilinear map `τ` is the completed bornological tensor product of `(V, β)` and
`(W, γ)`: it is complete, `τ` is bounded, and every bounded bilinear map to a complete space factors
through `τ` by exactly one bounded linear map. -/
def IsCompletedTensor {Z : Type} [AddCommGroup Z] [Module 𝕜 Z] (β : Set (Set V))
    (γ : Set (Set W)) (δ : Set (Set Z)) (τ : V →ₗ[𝕜] W →ₗ[𝕜] Z) : Prop :=
  IsCompleteBornology 𝕜 δ ∧ BddBilin 𝕜 β γ δ τ ∧
  ∀ (Y : Type) [AddCommGroup Y] [Module 𝕜 Y] (η : Set (Set Y)), IsCompleteBornology 𝕜 η →
    ∀ b : V →ₗ[𝕜] W →ₗ[𝕜] Y, BddBilin 𝕜 β γ η b →
      ∃! φ : Z →ₗ[𝕜] Y, BddMap 𝕜 δ η φ ∧ ∀ v w, φ (τ v w) = b v w

/-- Over `𝕜 = ℝ` or `ℂ` there is a (complete convex) bornological vector space `V` such that the
completed bornological tensor product `Z` of `V` and `V'` contains some `z ≠ 0` with `A z = 0` for
all bounded linear functionals `A` on `Z`. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜],
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V) (β : Set (Set V)),
      IsCompleteBornology 𝕜 β ∧
      ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module 𝕜 Z) (δ : Set (Set Z))
        (τ : V →ₗ[𝕜] Dual 𝕜 β →ₗ[𝕜] Z),
        IsCompletedTensor 𝕜 β (dualBorn 𝕜 β) δ τ ∧
        ∃ z : Z, z ≠ 0 ∧ ∀ A ∈ Dual 𝕜 δ, A z = 0 := by
  sorry

end OMA.S_mo_265387_c2
