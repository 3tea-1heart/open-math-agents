-- corrects: mo-91250
import Mathlib

/-!
# A nonnegative matrix dominated by a second one, and large minors of the sum

Source: https://mathoverflow.net/questions/91250 (question by Sasho Nikolov)
Credit: @yhay81

The source takes real n × n matrices A, B with nonnegative entries such that the smallest nonzero
entry of B is at least K times the largest entry of A, and is interested in this statement: for K
large enough, A + B has a k × k submatrix C with |det C|^(1/k) ≥ |det A|^(1/n). It asks for related
facts and possible counterexamples, and names the special case where A has entries in {0, 1} and
B has entries in 2ℤ.

`Claim K` is the statement for one constant K and all sizes n ≥ 1. The theorem says that it fails for
every K > 0, so no K that is independent of n is large enough, and that it also fails in the special
case (where nonnegativity of B is kept from the general setting).

The former edition let K depend on n, and then K = n suffices because a single nonzero entry of B,
or A itself if B = 0, is already a witness. Here K is chosen before n.

In the counterexamples of the proof, A is the 0/1 matrix obtained from a normalized Hadamard matrix of
order n + 1 = 2^m by deleting the first row and column and replacing 1, -1 by 0, 1, and B has a single
nonzero entry.

Conventions: a k × k submatrix is given by injective choices of k rows and k columns, k ≥ 1; the
order of rows and columns does not matter for |det C|. The powers are real powers of nonnegative
numbers. If B = 0 the domination condition is empty. The request for related facts and intuition is not treated, nor are variants of the
inequality with an additional constant factor.
-/

namespace OMA.S_mo_91250_c2

/-- Every nonzero entry of `B` is at least `K` times every entry of `A`. -/
def Dominates {n : ℕ} (K : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, B i j ≠ 0 → ∀ r s, K * A r s ≤ B i j

/-- Some `k × k` submatrix `C` of `A + B`, `k ≥ 1`, has `|det C|^(1/k) ≥ |det A|^(1/n)`. -/
def HasLargeSubmatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ r c : Fin k → Fin n, Function.Injective r ∧ Function.Injective c ∧
    |A.det| ^ (1 / (n : ℝ)) ≤ |((A + B).submatrix r c).det| ^ (1 / (k : ℝ))

/-- The statement of the source for the constant `K`, in all dimensions. -/
def Claim (K : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) → Dominates K A B → HasLargeSubmatrix A B

/-- The special case of the source: `A` has entries in `{0, 1}`, `B` has even integer entries. -/
def SpecialClaim : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i j, 0 ≤ B i j ∧ ∃ z : ℤ, B i j = 2 * (z : ℝ)) →
      HasLargeSubmatrix A B

theorem main : (∀ K : ℝ, 0 < K → ¬ Claim K) ∧ ¬ SpecialClaim := by
  sorry

end OMA.S_mo_91250_c2
