-- corrects: mo-416877
import Mathlib

/-!
# Recovering the p-th powers of the eigenvalues from the p-th compound matrix

Source: https://mathoverflow.net/questions/416877 (asked by Richard Stanley)
Credit: @yhay81

Question. Let `A` be an `n × n` matrix over a field, and suppose that its `p`-th compound matrix
`C_p(A)` is given, together with the indexing of its rows and columns by the `p`-element subsets
of `{1, …, n}`. Assume that `C_p(A)` is nonsingular. Can the `p`-th powers of the eigenvalues of
`A` be recovered from this information?

Statement. Yes for `1 ≤ p < n`, over every field: two matrices with the same nonsingular `p`-th
compound matrix have the same `p`-th powers of eigenvalues, counted with multiplicity. The second
part records why `p = n` is kept apart: `C_n(A)` has the single entry `det A`, and for every
`n ≥ 2` this entry does not determine the `n`-th powers, already over the rational numbers.

The former edition asserted only that the answer is not always yes when `p = n` is allowed, which
follows from the case `p = n = 2` and says nothing about `1 ≤ p < n`.

Conventions. The index set is `Set.powersetCard (Fin n) p`, the type of `p`-element subsets of
`Fin n`; the rows and columns of each minor are taken in increasing order. Eigenvalues are the
roots of the characteristic polynomial in an algebraic closure, with multiplicity.

The answer by orangeskid concludes that `A` is determined by `C_p(A)` up to a factor that is a
`p`-th root of 1. For `p < n` this is correct and gives the first part.
-/

namespace OMA.S_mo_416877_c2

/-- The `p`-th compound matrix: its entry at `(s, t)` is the determinant of the submatrix of `A`
with rows in `s` and columns in `t`, where `s` and `t` are `p`-element subsets of `Fin n`. -/
def compound {K : Type*} [Field K] {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Set.powersetCard (Fin n) p) (Set.powersetCard (Fin n) p) K :=
  fun s t => (A.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

/-- The multiset of `p`-th powers of the eigenvalues of `A` in an algebraic closure. -/
noncomputable def eigenvaluePowers {K : Type*} [Field K] {n : ℕ} (p : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : Multiset (AlgebraicClosure K) :=
  (A.map (algebraMap K (AlgebraicClosure K))).charpoly.roots.map (fun x => x ^ p)

theorem main :
    (∀ (K : Type*) [Field K] (n p : ℕ), 1 ≤ p → p < n →
      ∀ A B : Matrix (Fin n) (Fin n) K,
        (compound p A).det ≠ 0 → compound p A = compound p B →
          eigenvaluePowers p A = eigenvaluePowers p B) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ A B : Matrix (Fin n) (Fin n) ℚ,
      (compound n A).det ≠ 0 ∧ compound n A = compound n B ∧
        eigenvaluePowers n A ≠ eigenvaluePowers n B) := by
  sorry

end OMA.S_mo_416877_c2
