-- corrects: arxiv-2510.00020
import Mathlib

/-!
# Irreducibility of `x^n + (1-x)^n + a^n` (Karapetyan and Hambardzumyan, Question 1.2)

**Correction (second reading).** The previous version stated Mirimanoff's conjecture on the
Cauchy polynomials `E_p`. That belongs to the case `a = ±1`, which the question excludes. This
version states Question 1.2 itself: for a rational `a ∉ {0, ±1}` and an integer `n > 1`, is
`K_{a,n}(x) = x^n + (1-x)^n + a^n` irreducible over `ℚ`? The definition of the multiplicity of
the cyclotomic factor is no longer needed and is removed.

Source: Hayk Karapetyan and Ruben Hambardzumyan, *Irreducibility and locus of complex roots of
polynomials related to Fermat's Last Theorem*, https://arxiv.org/abs/2510.00020v4, Question 1.2.

Notes.
* The paper asks a question and states no expected answer; `main` is the affirmative answer, and
  its negation is the existence of a pair `(a, n)` with `K_{a,n}` reducible.
* `K_{a,n}` has degree `n` for even `n` and `n - 1` for odd `n`, so it is never constant for
  `n ≥ 2`. Over the field `ℚ`, `Irreducible` therefore means: not a product of two polynomials of
  positive degree.
* `a` may be negative, as in the paper (`a = ±p/q`). The paper reports a computer check for
  `0 < p, q < 200` and `n < 100`, and proves some infinite families (Theorem 1.3).
-/

namespace OMA.S_arxiv_2510_00020_c2

/-- Question 1.2 of Karapetyan and Hambardzumyan (arXiv:2510.00020), affirmative form: for every
rational `a` other than `0`, `1`, `-1` and every `n ≥ 2`, the polynomial
`x^n + (1-x)^n + a^n` is irreducible over `ℚ`. -/
theorem main :
    ∀ a : ℚ, a ≠ 0 → a ≠ 1 → a ≠ -1 → ∀ n : ℕ, 2 ≤ n →
      Irreducible ((Polynomial.X : Polynomial ℚ) ^ n + (1 - Polynomial.X) ^ n +
        Polynomial.C (a ^ n)) := by
  sorry

end OMA.S_arxiv_2510_00020_c2
