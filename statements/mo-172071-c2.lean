-- corrects: mo-172071
import Mathlib

/-!
# The discriminantal polynomial as a characteristic polynomial

Source: https://mathoverflow.net/questions/172071
Credit: @yhay81

For a monic polynomial `P` of degree `N` with roots `z_1, ..., z_N`, the source defines the
discriminantal polynomial `Q` of degree `N(N-1)/2`, whose roots are the squares `(z_i - z_j)^2`.
It asks for a reasonable way to calculate `Q`, for example as the characteristic polynomial of
some appropriate matrix.

The statement gives such a matrix, for every `N`. Let `A` be the companion matrix of `P`. The matrix
`discMatrix N P` has size `N(N-1)/2`, is built from the coefficients of `P` only, and describes
the action of `(A ⊗ 1 - 1 ⊗ A)^2` on the exterior square, in the basis `e_k ∧ e_l` with `k < l`.
The first part says that its characteristic polynomial is the product of `X - (z_i - z_j)^2` over
the pairs `i < j`, so roots are counted with multiplicity. The source does not fix the leading
coefficient of `Q`; here `Q` is monic. The second part treats the source's observation about the
constant term: with `Q` monic it is `(-1)^(N(N-1)/2)` times the usual discriminant of `P`.

The coefficients of `P` lie in any commutative ring `R`, and the roots in any commutative
`R`-algebra `S` over which `P` is the product of the `X - z_i`; for complex polynomials
take `R = S = ℂ`.

The former edition only treated the single polynomial `z^2 - z` and contained no matrix.
A comment by Felipe Voloch describes another way to calculate `Q`, from the resultant in `y` of
`P(x+y)` and `P(y)`.
The other question of the source, whether `Q` has appeared in the literature, is not treated.
-/

namespace OMA.S_mo_172071_c2

open Polynomial
open scoped Kronecker

/-- The companion matrix of a monic polynomial `P` of degree `N`: the matrix of multiplication
by `X` on `R[X]/(P)` in the basis `1, X, ..., X^(N-1)`. -/
def companion {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) : Matrix (Fin N) (Fin N) R :=
  fun i j => if (j : ℕ) + 1 = N then -P.coeff i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The pairs `(i, j)` with `i < j`. There are `N(N-1)/2` of them. -/
abbrev Pairs (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- The matrix `(A ⊗ 1 - 1 ⊗ A)^2`, where `A` is the companion matrix of `P`. -/
def kronSq {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  (companion N P ⊗ₖ (1 : Matrix (Fin N) (Fin N) R) -
    (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ companion N P) ^ 2

/-- The action of `(A ⊗ 1 - 1 ⊗ A)^2` on the exterior square: the entry at `(k, l), (r, s)` is the
coefficient of `e_k ∧ e_l` in the image of `e_r ∧ e_s`. -/
def discMatrix {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) : Matrix (Pairs N) (Pairs N) R :=
  fun p q => kronSq N P p.1 q.1 - kronSq N P p.1.swap q.1

theorem main : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) (P : R[X])
    (z : Fin N → S), P.Monic → P.natDegree = N →
    P.map (algebraMap R S) = ∏ i, (X - C (z i)) →
    (discMatrix N P).charpoly.map (algebraMap R S) =
        ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) ∧
      algebraMap R S ((discMatrix N P).charpoly.coeff 0) =
        (-1) ^ (N * (N - 1) / 2) * algebraMap R S P.discr := by
  sorry

end OMA.S_mo_172071_c2
