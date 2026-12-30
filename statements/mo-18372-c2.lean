-- corrects: mo-18372
import Mathlib

/-!
# Algebraic Kneser conjecture?

Source: https://mathoverflow.net/questions/18372
Credit: @yhay81

For d ≥ 1 the source rewrites the Kneser conjecture (Lovasz theorem) as a statement on the
component of degree k of an algebra with generators g_1, ..., g_{2k+d}: not every element of
degree k is a sum of d+1 square roots of 0. It asks whether this statement still holds for some
factors of that algebra with a nicer structure, for example for the commutative algebra with the
relations g_i^2 = 0, or for the exterior algebra.

The answer stated here is no for both examples. In the exterior algebra the statement fails for
all k ≥ 1 and d ≥ 1 (the source notes that only even k matter). In the commutative algebra it
fails for all k ≥ 4 and d ≥ 1; so it does not hold for all k and d, as the Kneser conjecture does.
The commutative algebra with k ≤ 3, and other factors of the original algebra, are not treated.

Conventions: the coefficients are complex, as in the source. The square roots of 0 are taken in
the component of degree k itself, which makes the negative answer stronger. The case k = 0 is
left out.

The proof is by linear algebra (dimension counts) and does not use Lovasz's theorem.

The former edition stated only the remark in brackets in the first sentence of the source: for
the colouring with d+2 colours given there, disjoint k-subsets get different colours.
-/

namespace OMA.S_mo_18372_c2

/-- The commutative algebra with generators g_1, ..., g_n and relations g_i ^ 2 = 0. -/
abbrev SqZeroAlg (n : ℕ) : Type :=
  MvPolynomial (Fin n) ℂ ⧸
    Ideal.span (Set.range fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ 2)

/-- Its component of degree k: the image of the homogeneous polynomials of degree k. -/
noncomputable def SqZeroAlg.component (n k : ℕ) : Submodule ℂ (SqZeroAlg n) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).map
    (Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range fun i : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ 2))).toLinearMap

/-- Every element of the component `C` is a sum of `m` square roots of 0 lying in `C`. This is
the negation of the statement of the source for `C` and `m`. -/
def AllSums {A : Type} [Ring A] [Algebra ℂ A] (C : Submodule ℂ A) (m : ℕ) : Prop :=
  ∀ x ∈ C, ∃ u : Fin m → A, (∀ j, u j ∈ C ∧ u j ^ 2 = 0) ∧ x = ∑ j, u j

theorem main :
    (∀ k d : ℕ, 4 ≤ k → 1 ≤ d →
      AllSums (SqZeroAlg.component (2 * k + d) k) (d + 1)) ∧
    (∀ k d : ℕ, 1 ≤ k → 1 ≤ d →
      AllSums (⋀[ℂ]^k (Fin (2 * k + d) → ℂ)) (d + 1)) := by
  sorry

end OMA.S_mo_18372_c2
