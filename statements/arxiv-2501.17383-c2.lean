-- corrects: arxiv-2501.17383
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A lexicographic analogue of the Moreno-Socías conjecture

Source: Koichiro Tani, *Initial ideals of generic ideals and variations of Moreno-Socías conjecture*,
https://arxiv.org/abs/2501.17383, Definition 3.1 and Question 3.12 ("In particular, Question 3.12
can be considered as lexicographic analogue of Moreno-Socías conjecture").
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

What changed: the original file states the Moreno-Socías conjecture itself (degree reverse
lexicographic order, weakly reverse lexicographic initial ideal). The question asks for its
lexicographic analogue; the paper proposes one, Question 3.12, which is stated here: if `n - s ≤ 1`,
the initial ideal of a generic ideal for the lexicographic order is a lexsegment ideal, for all
degrees. (Question 3.11, the negative counterpart for `n - s ≥ 2`, is not stated.)

Modelling notes, as in the original file.
* `x 0 > x 1 > ⋯ > x (n-1)`. In the lexicographic order a larger exponent at the first index where
  two exponents differ gives the larger monomial.
* A monomial ideal is lexsegment (Definition 3.1) if with each of its monomials it contains every
  larger monomial of the same degree.
* Generic: the coefficients avoid the zero set of a nonzero polynomial in them, over an infinite field.
* The paper verifies the statement for `n = 3, 4` and small degrees (Corollary 3.6), in characteristic
  zero; `main` asks it over every infinite field.
-/

namespace OMA.S_arxiv_2501_17383_c2

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

abbrev Parameter (n s : ℕ) (d : Fin s → ℕ) :=
  Σ i : Fin s, {a : Exponent n // a.degree = d i}

/-- `a` is smaller than `b` in the lexicographic order. -/
def lexLT {n : ℕ} (a b : Exponent n) : Prop :=
  ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, j < i → a j = b j

/-- The exponents of the monomials of the lexicographic initial ideal of `I`. -/
def initialExponents {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Exponent n) :=
  {a | ∃ f ∈ I, ∃ b ∈ f.support,
    (∀ c ∈ f.support, c = b ∨ lexLT c b) ∧ b ≤ a}

/-- Definition 3.1: with each monomial, every larger monomial of the same degree. -/
def IsLexsegment {n : ℕ} (S : Set (Exponent n)) : Prop :=
  ∀ a ∈ S, ∀ b, a.degree = b.degree → lexLT a b → b ∈ S

/-- Question 3.12 of Tani, positive form. -/
theorem main :
    ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 0 < n → 0 < s → n ≤ s + 1 →
      ∀ d : Fin s → ℕ,
        ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
          ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
            MvPolynomial.eval a P ≠ 0 →
            (∀ i, (f i).IsHomogeneous (d i)) →
            (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) →
            IsLexsegment (initialExponents (Ideal.span (Set.range f))) := by
  sorry

end OMA.S_arxiv_2501_17383_c2
