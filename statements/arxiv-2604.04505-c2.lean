-- corrects: arxiv-2604.04505
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bicompact torsion classes are the functorially finite ones

Source: https://arxiv.org/abs/2604.04505, Conjecture 1.2 (S. Asai): "Let A be a finite dimensional
algebra over a field K, and T ∈ tors A. Then T is bicompact if and only if T is functorially
finite."
Credit: corrects the first edition of this statement (no author named in it); `RightModule` and
`Intertwines` are taken from it.

What was wrong with the former edition. It stated Enomoto's Infinite Semibrick Conjecture
(Conjecture 1.6 of the source), which is another conjecture; no torsion class appeared in it.

Conventions.
* `RightModule K A` runs over the finite-dimensional right modules in coordinates, so every
  finitely generated module occurs up to isomorphism. A full subcategory closed under isomorphism
  is a set of such modules. Closure under quotients includes closure under isomorphism.
* A torsion class is nonempty and closed under quotients and extensions; it then contains the zero
  module. Dually for torsion-free classes, with submodules. The empty set is excluded by hand,
  since it satisfies the closure conditions.
* The direction "functorially finite implies bicompact" is known (Smalø, Proposition 2.3 of the
  source); the equivalence is stated as in the question.
-/

namespace OMA.S_arxiv_2604_04505_c2

/-- A finite-dimensional right A-module in coordinates. -/
abbrev RightModule (K A : Type) [Field K] [Ring A] [Algebra K A] :=
  Σ n : ℕ, Aᵐᵒᵖ →ₐ[K] Module.End K (Fin n → K)

def Intertwines {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : RightModule K A) (f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)) : Prop :=
  ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), f (M.2 a x) = N.2 a (f x)

/-- `N` is an extension of `Q` by `L`: there is a short exact sequence `0 → L → N → Q → 0`. -/
def IsExtension {K A : Type} [Field K] [Ring A] [Algebra K A]
    (L N Q : RightModule K A) : Prop :=
  ∃ (f : (Fin L.1 → K) →ₗ[K] (Fin N.1 → K)) (g : (Fin N.1 → K) →ₗ[K] (Fin Q.1 → K)),
    Intertwines L N f ∧ Intertwines N Q g ∧ Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g

def IsTorsionClass {K A : Type} [Field K] [Ring A] [Algebra K A]
    (T : Set (RightModule K A)) : Prop :=
  T.Nonempty ∧
  (∀ M ∈ T, ∀ (N : RightModule K A) (f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)),
    Intertwines M N f → Function.Surjective f → N ∈ T) ∧
  ∀ L N Q : RightModule K A, L ∈ T → Q ∈ T → IsExtension L N Q → N ∈ T

def IsTorsionFreeClass {K A : Type} [Field K] [Ring A] [Algebra K A]
    (F : Set (RightModule K A)) : Prop :=
  F.Nonempty ∧
  (∀ M ∈ F, ∀ (N : RightModule K A) (f : (Fin N.1 → K) →ₗ[K] (Fin M.1 → K)),
    Intertwines N M f → Function.Injective f → N ∈ F) ∧
  ∀ L N Q : RightModule K A, L ∈ F → Q ∈ F → IsExtension L N Q → N ∈ F

/-- The torsion-free class `T^⊥` of the modules `X` with `Hom(M, X) = 0` for all `M ∈ T`. -/
def perp {K A : Type} [Field K] [Ring A] [Algebra K A]
    (T : Set (RightModule K A)) : Set (RightModule K A) :=
  {X : RightModule K A | ∀ M ∈ T, ∀ f : (Fin M.1 → K) →ₗ[K] (Fin X.1 → K),
    Intertwines M X f → f = 0}

/-- `T` is the smallest torsion class containing some module, and `T^⊥` is the smallest
torsion-free class containing some module. -/
def IsBicompact {K A : Type} [Field K] [Ring A] [Algebra K A]
    (T : Set (RightModule K A)) : Prop :=
  (∃ M ∈ T, ∀ T' : Set (RightModule K A), IsTorsionClass T' → M ∈ T' → T ⊆ T') ∧
  ∃ N ∈ perp T, ∀ F' : Set (RightModule K A), IsTorsionFreeClass F' → N ∈ F' → perp T ⊆ F'

/-- Every module `X` has a left `T`-approximation `X → M` and a right `T`-approximation `M → X`:
every map from `X` to a module of `T`, respectively from a module of `T` to `X`, factors
through it. -/
def IsFunctoriallyFinite {K A : Type} [Field K] [Ring A] [Algebra K A]
    (T : Set (RightModule K A)) : Prop :=
  ∀ X : RightModule K A,
    (∃ M ∈ T, ∃ f : (Fin X.1 → K) →ₗ[K] (Fin M.1 → K), Intertwines X M f ∧
      ∀ N ∈ T, ∀ g : (Fin X.1 → K) →ₗ[K] (Fin N.1 → K), Intertwines X N g →
        ∃ h : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K), Intertwines M N h ∧ ∀ x, h (f x) = g x) ∧
    ∃ M ∈ T, ∃ f : (Fin M.1 → K) →ₗ[K] (Fin X.1 → K), Intertwines M X f ∧
      ∀ N ∈ T, ∀ g : (Fin N.1 → K) →ₗ[K] (Fin X.1 → K), Intertwines N X g →
        ∃ h : (Fin N.1 → K) →ₗ[K] (Fin M.1 → K), Intertwines N M h ∧ ∀ x, f (h x) = g x

/-- Asai, Conjecture 1.2. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
      (T : Set (RightModule K A)), IsTorsionClass T →
        (IsBicompact T ↔ IsFunctoriallyFinite T) := by
  sorry

end OMA.S_arxiv_2604_04505_c2
