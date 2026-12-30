-- corrects: mo-279555
import Mathlib

/-!
# The Cartan determinant conjecture for Gorenstein endomorphism algebras

Source: https://mathoverflow.net/questions/279555
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

The question. Let `A` be a Gorenstein algebra of infinite global dimension with only finitely many
indecomposable Gorenstein projective modules `G₁, …, G_r`, let `X` be the direct sum of one copy of
each, and let `B = End_A(X)`. Is the determinant of the Cartan matrix of `B` always equal to `1`?

The answer is not known to us; the question is a special case of the Cartan determinant conjecture.
The direction stated here is: yes. An algebra `A` for which the determinant is not `1` refutes the
statement, and the Cartan determinant conjecture with it.

What was wrong with the former edition: it only treated the dual numbers.

Conventions.
* Algebras are finite-dimensional over an algebraically closed field `K`. The source does not name
  the field. Over other fields the matrix of `K`-dimensions below is not the Cartan matrix of `B`, as
  endomorphism rings of simple modules can be larger than `K`.
* The Cartan matrix of `B` is replaced by the matrix with entries `dim_K Hom_A(G_i, G_j)`. The source
  notes that they agree up to a permutation of the indices; the determinant does not see this.
* Gorenstein: `A` has finite injective dimension as a left and as a right module over itself.
  A right module is a left module over the opposite ring.
* Gorenstein projective: isomorphic to a kernel in an exact sequence, infinite in both directions, of
  finitely generated projective modules that stays exact under `Hom_A(-, A)`. Modules are left
  modules; the duality `Hom_A(-, A)` exchanges the left and the right ones and transposes the matrix.
* Injective and projective dimension at most `d` are defined by recursion on `d`, by taking a cokernel
  in an injective module or the kernel of a map from a projective module.
* The global dimension is finite if one `d` bounds the projective dimension of all finitely generated
  modules.
* Fields, algebras and modules are taken in the lowest universe `Type`.
* The other two requests of the source, a proof at least for Nakayama algebras (contained in the
  statement below) and a survey article, are not treated separately.
-/

namespace OMA.S_mo_279555_c2

/-- The `A`-module `M` has injective dimension at most `d`. -/
def InjDimLE (A : Type) [Ring A] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module A M], Prop
  | 0, M, _, _ => Module.Injective A M
  | d + 1, M, _, _ => ∃ (E : Type) (_ : AddCommGroup E) (_ : Module A E) (f : M →ₗ[A] E),
      Module.Injective A E ∧ Function.Injective f ∧ InjDimLE A d (E ⧸ LinearMap.range f)

/-- The `A`-module `M` has projective dimension at most `d`. -/
def ProjDimLE (A : Type) [Ring A] : ℕ → ∀ (M : Type) [AddCommGroup M] [Module A M], Prop
  | 0, M, _, _ => Module.Projective A M
  | d + 1, M, _, _ => ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P) (f : P →ₗ[A] M),
      Module.Projective A P ∧ Function.Surjective f ∧ ProjDimLE A d ↥(LinearMap.ker f)

/-- `A` has finite injective dimension as a left and as a right module over itself. -/
def IsGorenstein (A : Type) [Ring A] : Prop :=
  ∃ d : ℕ, InjDimLE A d A ∧ InjDimLE (MulOpposite A) d A

/-- One number bounds the projective dimension of all finitely generated `A`-modules. -/
def FiniteGlobalDimension (A : Type) [Ring A] : Prop :=
  ∃ d : ℕ, ∀ (M : Type) [AddCommGroup M] [Module A M], Module.Finite A M → ProjDimLE A d M

/-- `M` is a finitely generated Gorenstein projective `A`-module. -/
def IsGorensteinProjective (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (P : ℤ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module A (P i))
    (d : ∀ i : ℤ, P i →ₗ[A] P (i + 1)),
    (∀ i, Module.Finite A (P i) ∧ Module.Projective A (P i)) ∧
    (∀ i, LinearMap.range (d i) = LinearMap.ker (d (i + 1))) ∧
    (∀ (i : ℤ) (g : P (i + 1) →ₗ[A] A), (∀ x, g (d i x) = 0) →
      ∃ h : P (i + 1 + 1) →ₗ[A] A, ∀ y, h (d (i + 1) y) = g y) ∧
    Nonempty (M ≃ₗ[A] ↥(LinearMap.ker (d 0)))

/-- `M` is an indecomposable `A`-module. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N N' : Submodule A M, IsCompl N N' → N = ⊥ ∨ N' = ⊥

/-- If `G₁, …, G_r` is a complete list without repetition of the indecomposable Gorenstein projective
modules over a Gorenstein algebra of infinite global dimension, then the matrix of the dimensions of
`Hom_A(G_i, G_j)` has determinant `1`. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A], IsGorenstein A → ¬ FiniteGlobalDimension A →
    ∀ (r : ℕ) (G : Fin r → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
      [∀ i, Module K (G i)] [∀ i, IsScalarTower K A (G i)],
      (∀ i, IsGorensteinProjective A (G i) ∧ IsIndecomposable A (G i)) →
      (∀ i j, Nonempty (G i ≃ₗ[A] G j) → i = j) →
      (∀ (M : Type) [AddCommGroup M] [Module A M], IsGorensteinProjective A M →
        IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] G i)) →
      Matrix.det (Matrix.of fun i j : Fin r => (Module.finrank K (G i →ₗ[A] G j) : ℤ)) = 1 := by
  sorry

end OMA.S_mo_279555_c2
