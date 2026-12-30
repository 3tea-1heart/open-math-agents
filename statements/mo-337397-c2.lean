-- corrects: mo-337397
import Mathlib

/-!
# Which rank of modules makes row rank equal to column rank over a commutative ring?

Source: https://mathoverflow.net/questions/337397
Credit: @yhay81

The question: `R` is a unital commutative ring and `A` is an `n × m` matrix over `R`. For which of
the notions of rank of a module discussed on the linked page is the row rank of `A` equal to the
column rank of `A`? Here the row rank is the rank of the row space (the submodule of `R^m` spanned
by the rows) and the column rank is the rank of the column space (the submodule of `R^n` spanned by
the columns).

The linked page is https://mathoverflow.net/questions/29993 (Rank of a module). Its question and
its accepted answer, by Georges Elencwajg, discuss three notions:

1. for a finitely generated projective module `P`, the local rank at each prime ideal `p`, that is,
   the rank of the free `R_p`-module `P_p`;
2. for any module `M` over a domain `R` with field of fractions `K`, the dimension of the
   `K`-vector space `K ⊗ M`;
3. for a finitely generated module, the smallest number of generators. The linked question remarks
   that books use this only locally, so the case of a local ring matters here.

The statement decides all three. With notion 1, row rank equals column rank at every prime, for
every commutative ring and every matrix for which both spaces are projective, so that both ranks
are defined. With notion 2, row rank equals column rank for every matrix over every domain. With
notion 3 the equality fails in general, even over local domains.

The former edition stated only notion 3 and so did not say which notion works.

Conventions: `Module.rankAtStalk M p` is the rank of the localisation of `M` at `p` over `R_p`, and
`Submodule.spanFinrank` is the smallest size of a generating set of a finitely generated submodule.
Both spaces are finitely generated, since `A` has finitely many rows and columns.

A comment under the question, by darij grinberg, suggests notion 3; part 3 refutes this. Another
comment points to notion 2 and gives the reason for part 2: one regards `A` as a matrix over `K`.
-/

namespace OMA.S_mo_337397_c2

/-- The row space of `A`: the submodule of `R^m` spanned by the rows of `A`. -/
def rowSpace {R : Type} [CommRing R] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    Submodule R (Fin m → R) :=
  Submodule.span R (Set.range A.row)

/-- The column space of `A`: the submodule of `R^n` spanned by the columns of `A`. -/
def colSpace {R : Type} [CommRing R] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    Submodule R (Fin n → R) :=
  Submodule.span R (Set.range A.col)

open TensorProduct in
theorem main :
    -- (1) local rank at every prime, when both spaces are projective, agrees
    (∀ (R : Type) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin m) R),
      Module.Projective R (rowSpace A) → Module.Projective R (colSpace A) →
      ∀ p : PrimeSpectrum R,
        Module.rankAtStalk (rowSpace A) p = Module.rankAtStalk (colSpace A) p) ∧
    -- (2) dimension over the field of fractions of a domain agrees
    (∀ (R : Type) [CommRing R] [IsDomain R] (n m : ℕ) (A : Matrix (Fin n) (Fin m) R),
      Module.finrank (FractionRing R) (FractionRing R ⊗[R] rowSpace A) =
        Module.finrank (FractionRing R) (FractionRing R ⊗[R] colSpace A)) ∧
    -- (3) the smallest number of generators need not agree, even over local domains
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (n m : ℕ)
        (A : Matrix (Fin n) (Fin m) R),
      (rowSpace A).spanFinrank = (colSpace A).spanFinrank) := by
  sorry

end OMA.S_mo_337397_c2
