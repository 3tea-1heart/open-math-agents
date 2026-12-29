-- corrects: mo-144206
import Mathlib

/-!
# Generalized Koszul algebras need not have finite global dimension

Source: https://mathoverflow.net/questions/144206
Credit: @yhay81

The question: let `A` be a positively graded algebra such that `A_0` has finite global dimension.
If `A` is a generalized Koszul algebra in the sense of D. O. Madsen, On a common generalization of
Koszul duality and tilting equivalence (arXiv:1007.3282), is the global dimension of `A` finite?

The answer stated here is no. The first part of `main` is the negation of the claim asked about.
The second part says what happens for a prescribed degree zero part: for every nonzero
finite dimensional algebra `B` of finite global dimension there is a generalized Koszul algebra `A`
with `A_0 ≅ B` and infinite global dimension. Here `B = k` belongs to the classical case, and `B` need
not be semisimple.

The Lean statement of the former edition was about zero divisors in the dual numbers over `ℚ`; it
contained no graded algebra, no Koszul condition and no global dimension.

Conventions. The definition of a `T`-Koszul algebra is the one of the paper: `A` is locally finite
dimensional over a field `k`, `gldim A_0` is finite, `T` is a graded module concentrated in degree
zero which is a tilting `A_0`-module, and `Ext^i(T, T⟨j⟩) = 0` in the category of graded
modules whenever `i ≠ j`, where `T⟨j⟩_i = T_{i-j}`. This Ext is computed from a graded projective
resolution of `T`. Modules are left modules. The paper also assumes throughout that `A_0` and `T` are
basic; this is not imposed here.

The proof uses `A = B[ε]/(ε^2)` with `ε` central of degree one, and `T = B`. For `B = k` this is the
exterior algebra of a one-dimensional space, and `A_0 = T = k` is basic.

In a comment under the question Madsen answers that the global dimension of `A` need not be finite,
neither in the classical nor in the generalized case, and names exterior algebras as examples.
Not treated: the later questions in the comments, whether finiteness holds under
additional noetherian assumptions, and whether it is equivalent to finite dimension of the dual.
-/

namespace OMA.S_mo_144206_c2

open CategoryTheory

universe v u

/-- The (left) global dimension of `R` is finite: some `n` bounds the projective dimension of
every `R`-module. -/
def FiniteGlobalDimension (R : Type u) [Ring R] : Prop :=
  ∃ n : ℕ, ∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M n

/-- `X` is in `add T`: it is a direct summand of a finite direct sum of copies of `T`. -/
def InAdd {R : Type u} [Ring R] (T X : ModuleCat.{u} R) : Prop :=
  ∃ (m : ℕ) (i : X →ₗ[R] (Fin m → T)) (p : (Fin m → T) →ₗ[R] X), p ∘ₗ i = LinearMap.id

/-- Tilting modules: finitely generated, of finite projective dimension, without
self-extensions, and with a coresolution `0 → R → X 0 → X 1 → ... → X n → 0` in `add T`. -/
structure IsTilting {R : Type u} [Ring R] (T : ModuleCat.{u} R) : Prop where
  finite : Module.Finite R T
  projDim : ∃ n : ℕ, HasProjectiveDimensionLE T n
  ext : ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext T T i)
  cores : ∃ (n : ℕ) (X : ℕ → ModuleCat.{u} R) (η : R →ₗ[R] X 0)
    (d : ∀ i, X i →ₗ[R] X (i + 1)),
    (∀ i, InAdd T (X i)) ∧ (∀ i, n < i → Subsingleton (X i)) ∧
    Function.Injective η ∧ Function.Exact η (d 0) ∧ ∀ i, Function.Exact (d i) (d (i + 1))

section Graded

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- Graded modules over the graded algebra `A = ⨁ 𝒜 i`. -/
structure GrMod (𝒜 : ℤ → Submodule k A) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module A carrier]
  gr : ℤ → AddSubgroup carrier
  isInternal : DirectSum.IsInternal gr
  smul_mem : ∀ {i j : ℤ} {a : A} {m : carrier}, a ∈ 𝒜 i → m ∈ gr j → a • m ∈ gr (i + j)

variable {𝒜 : ℤ → Submodule k A}

instance (M : GrMod 𝒜) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GrMod 𝒜) : Module A M.carrier := M.module

/-- `f` is a degree zero homomorphism of graded modules `M → N⟨j⟩`, where `N⟨j⟩_i = N_{i-j}`. -/
def IsGrHom {M N : GrMod 𝒜} (j : ℤ) (f : M.carrier →ₗ[A] N.carrier) : Prop :=
  ∀ i : ℤ, ∀ m ∈ M.gr i, f m ∈ N.gr (i - j)

/-- A graded projective resolution `... → P 1 → P 0 → T → 0` of the graded module `T`. -/
structure GrRes (T : GrMod 𝒜) where
  P : ℕ → GrMod 𝒜
  projective : ∀ n, Module.Projective A (P n).carrier
  d : ∀ n, (P (n + 1)).carrier →ₗ[A] (P n).carrier
  ε : (P 0).carrier →ₗ[A] T.carrier
  d_gr : ∀ n, IsGrHom 0 (d n)
  ε_gr : IsGrHom 0 ε
  surjective : Function.Surjective ε
  exact_zero : Function.Exact (d 0) ε
  exact_succ : ∀ n, Function.Exact (d (n + 1)) (d n)

/-- `Ext^i(T, N⟨j⟩) = 0` in the category of graded modules, computed from the resolution `R` of
`T`: every cocycle `P i → N⟨j⟩` is a coboundary. -/
def GrRes.ExtVanishes {T : GrMod 𝒜} (R : GrRes T) (N : GrMod 𝒜) (j : ℤ) : ℕ → Prop
  | 0 => ∀ f : (R.P 0).carrier →ₗ[A] N.carrier, IsGrHom j f → f ∘ₗ R.d 0 = 0 → f = 0
  | i + 1 => ∀ f : (R.P (i + 1)).carrier →ₗ[A] N.carrier, IsGrHom j f →
      f ∘ₗ R.d (i + 1) = 0 →
      ∃ g : (R.P i).carrier →ₗ[A] N.carrier, IsGrHom j g ∧ f = g ∘ₗ R.d i

/-- `T` as a module over the subring `A_0` of `A`. -/
noncomputable def GrMod.overZero [GradedAlgebra 𝒜] (T : GrMod 𝒜) : ModuleCat.{u} (𝒜 0) :=
  letI : Module (𝒜 0) T.carrier := Module.compHom T.carrier (SetLike.GradeZero.subring 𝒜).subtype
  ModuleCat.of (𝒜 0) T.carrier

/-- The positively graded algebra `A = ⨁_{i ≥ 0} A_i` is Koszul with respect to `T`. -/
structure IsKoszul (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (T : GrMod 𝒜) : Prop where
  positive : ∀ i < 0, 𝒜 i = ⊥
  locallyFinite : ∀ i, Module.Finite k (𝒜 i)
  gldim_zero : FiniteGlobalDimension (𝒜 0)
  concentrated : ∀ i ≠ 0, T.gr i = ⊥
  tilting : IsTilting T.overZero
  selfOrthogonal : ∃ R : GrRes T, ∀ (i : ℕ) (j : ℤ), (i : ℤ) ≠ j → R.ExtVanishes T j i

end Graded

theorem main :
    (¬ ∀ (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
        (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (T : GrMod 𝒜),
        IsKoszul 𝒜 T → FiniteGlobalDimension A) ∧
    (∀ (k : Type v) [Field k] (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B]
        [Nontrivial B], FiniteGlobalDimension B →
        ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (𝒜 : ℤ → Submodule k A)
          (_ : GradedAlgebra 𝒜) (T : GrMod 𝒜),
          Nonempty (𝒜 0 ≃ₐ[k] B) ∧ IsKoszul 𝒜 T ∧ ¬ FiniteGlobalDimension A) := by
  sorry

end OMA.S_mo_144206_c2
