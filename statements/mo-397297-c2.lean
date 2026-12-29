-- corrects: mo-397297
import Mathlib

/-!
# The characteristic polynomial of the generic Vandermonde matrix is irreducible

Source: https://mathoverflow.net/questions/397297
Credit: @yhay81

Question 1 of the source: let `A` be the `n × n` Vandermonde matrix in the variables `x_1, ..., x_n`,
viewed as a matrix over the fraction field of `K[x_1, ..., x_n]`, where `K` is a field. Is the
characteristic polynomial of `A` irreducible (at least for `K = ℚ`)?

The statement below says yes, for every field `K` and every `n ≥ 1`. The case `n = 0`, where the
characteristic polynomial is the constant `1`, is excluded. The matrix is Mathlib's
`Matrix.vandermonde`, whose entry in row `i` and column `j` is `x_i ^ j` with `j = 0, ..., n - 1`;
irreducibility is meant in the ring of polynomials in one variable over the fraction field.

The proof is by induction on `n`: for `n ≥ 2`, as a polynomial in `x_n`, the characteristic polynomial
has leading coefficient minus the characteristic polynomial for `n - 1`. In a comment to the source,
Richard Stanley reports that for `x_i = i` it is irreducible over `ℚ` for `1 ≤ n ≤ 100`.

The former edition only computed the characteristic polynomial for `n = 2` at rational numbers and
did not mention irreducibility.

Not treated here: Question 2 (are the other coefficients of the characteristic polynomial, apart
from the determinant, irreducible in `K[x_1, ..., x_n]`?) and Question 3 (what is the Galois group,
and is there a nice expression of the roots?).
-/

namespace OMA.S_mo_397297_c2

open MvPolynomial in
theorem main : ∀ (K : Type*) [Field K] (n : ℕ), 1 ≤ n →
    Irreducible (Matrix.vandermonde (fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i))).charpoly := by
  sorry

end OMA.S_mo_397297_c2
