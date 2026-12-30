-- corrects: mo-448220
import Mathlib

/-!
# Is there a strictly coassociative resolution of polynomial growth, for a finite group?

Source: https://mathoverflow.net/questions/448220
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

Let `G` be a finite group and `k` a field of characteristic `p`. Does the trivial `kG`-module `k`
have a projective resolution `P` of polynomial growth (`dim_k P_n` bounded by a polynomial in `n`)
that supports a strictly coassociative comultiplication `Δ : P → P ⊗_k P` lifting the identity of
`k`? An answer is such a resolution for every `G` and `k`, or a `G` and `k` for which none exists
(the case `G = ℤ/3`, `p = 3` is already open).

What changed. The original demanded Quillen's minimal growth `dim_k P_n ≤ C n^{r-1}`, `r` the
`p`-rank of `G`; the question asks for a bound by any polynomial, so a disproof of the original
would leave the question open. The growth condition is now `dim_k P_n ≤ C (n+1)^d` for some
natural numbers `C`, `d`. The `p`-rank, no longer used, is removed, and `augMap` is moved inside
the namespace (in the original it is declared at the root, which would clash). Everything else is unchanged:
`Δ` is a map of complexes of representations (diagonal action on `P ⊗ P`), strictly coassociative
up to the associator, and in degree `0` it lifts the canonical isomorphism `k ≅ k ⊗ k`.
-/

open CategoryTheory MonoidalCategory HomologicalComplex

namespace OMA.S_mo_448220_c2

/-- The degree-zero augmentation `P₀ ⟶ k` of a projective resolution of
the trivial representation. -/
noncomputable def augMap {k G : Type} [Field k] [Group G]
    (P : ProjectiveResolution (𝟙_ (Rep k G))) :
    P.complex.X 0 ⟶ 𝟙_ (Rep k G) :=
  P.π.f 0 ≫ eqToHom (ChainComplex.single₀_obj_zero _)

theorem main :
    ∀ (G k : Type) [Group G] [Finite G] [Field k] (p : ℕ) [Fact p.Prime]
      [CharP k p],
      ∃ (P : ProjectiveResolution (𝟙_ (Rep k G)))
        (Δ : P.complex ⟶ P.complex ⊗ P.complex),
        (∀ n : ℕ, FiniteDimensional k (P.complex.X n)) ∧
          (∃ C d : ℕ, ∀ n : ℕ,
            Module.finrank k (P.complex.X n) ≤ C * (n + 1) ^ d) ∧
            Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
                Δ ≫ P.complex ◁ Δ ∧
              ∀ (_ : IsIso (ιTensorObj P.complex P.complex 0 0 0 rfl)),
                (Δ.f 0 ≫ inv (ιTensorObj P.complex P.complex 0 0 0 rfl)) ≫
                    MonoidalCategory.tensorHom (augMap P) (augMap P) =
                  augMap P ≫ (λ_ (𝟙_ (Rep k G))).inv := by
  sorry

end OMA.S_mo_448220_c2
