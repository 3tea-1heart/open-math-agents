-- corrects: mo-265360
import Mathlib

/-!
# The number of solutions of a matrix congruence

Source: https://mathoverflow.net/questions/265360
Credit: @yhay81

The question: let A be an n × n integer matrix and let d₁, ..., dₙ be divisors of q. How many
solutions x₁, ..., xₙ modulo q does the system A x ≡ 0 mod (d) have, that is,
(A x)ᵢ ≡ 0 mod dᵢ for every i?

The answer stated here: the number of solutions is

  (q / d₁) ⋯ (q / dₙ) · g,

where g is the greatest common divisor of all n × n minors of the n × 2n block matrix
(A | diag(d₁, ..., dₙ)).

The former edition treated only n = 1, d₁ = q and an entry coprime to q. This edition covers every
n, every integer matrix A, every q > 0 and all divisors dᵢ of q; q need not be a prime power.

Conventions: a solution modulo q is counted by its representatives xⱼ in {0, ..., q - 1}. The
modulus q = 0 is excluded. In `minorGcd` the index f chooses n columns of the block matrix, in any
order and possibly with repetition; a repetition gives the minor 0 and the order changes only the
sign, so the greatest common divisor is that of the usual minors.

The answer by David Loeffler on the source page gives the count in another form, as a product of
gcd(cᵢ, q), where the cᵢ come from the Smith normal form of A with its i-th row multiplied by q / dᵢ.
In a comment the asker, tomos, is not sure how to disentangle the dependence on the dᵢ there. The formula here is written directly in terms of A, d and q.
-/

namespace OMA.S_mo_265360_c2

/-- The greatest common divisor of the `n × n` minors of the `n × 2n` matrix `(A | diag d)`. -/
def minorGcd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd fun f : Fin n → Fin n ⊕ Fin n =>
    ((Matrix.fromCols A (Matrix.diagonal fun i => (d i : ℤ))).submatrix id f).det.natAbs

theorem main : ∀ (n q : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ),
    0 < q → (∀ i, d i ∣ q) →
    Nat.card {x : Fin n → Fin q // ∀ i, ∑ j, A i j * ((x j : ℕ) : ℤ) ≡ 0 [ZMOD (d i : ℤ)]} =
      (∏ i, q / d i) * minorGcd A d := by
  sorry

end OMA.S_mo_265360_c2
