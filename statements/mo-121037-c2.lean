-- corrects: mo-121037
import Mathlib

/-!
# Power bounds for difference sets of sets of intermediate density

Source: https://mathoverflow.net/questions/121037
Credit: @yhay81

For A ⊆ {1, ..., n} the source asks whether there is a general bound |A - A| = O(n^β) with
some β < 1, possibly under the extra assumption |A| ≤ n^γ with γ < 1; in a comment the asker
suggests |A| between n^α and n^γ. It also asks about 2A - A or similar sets.

The former edition only computes A - A for the full interval A = {1, ..., n}.

This edition determines, for all 0 ≤ α < γ ≤ 1, exactly which real exponents β are possible when
n^α ≤ |A| ≤ n^γ (α = 0 only excludes the empty set, and γ = 1 means no upper restriction):
* for A - A, exactly the β ≥ min(1, 2γ);
* for 2A - A with 2A = A + A, exactly the β ≥ min(1, 3γ);
* for 2A - A read as the set of all 2a - b with a, b in A, exactly the β ≥ min(1, 2γ).
In particular no β < 1 works for A - A as soon as γ ≥ 1/2.

Both readings of 2A are included because the source does not define it. The constant C in O(n^β)
may depend on α, γ, β, but not on n or A.

Proof idea: the upper bounds are the trivial ones (number of pairs or triples, and length of the
range). For the lower bounds take {1, ..., m} together with its multiples by m (and by m^2 for
A + A - A), and add further elements of {1, ..., n} until |A| ≥ n^α.

Not treated: the question about a generic (random) A, and sets similar to 2A - A other than
the ones above.
-/

open scoped Pointwise

namespace OMA.S_mo_121037_c2

/-- `|F A| = O(n ^ β)`, uniformly over all `A ⊆ {1, ..., n}` with `n ^ α ≤ |A| ≤ n ^ γ`. -/
def PowerBound (F : Finset ℤ → Finset ℤ) (α γ β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) →
    (n : ℝ) ^ α ≤ (A.card : ℝ) → (A.card : ℝ) ≤ (n : ℝ) ^ γ →
      ((F A).card : ℝ) ≤ C * (n : ℝ) ^ β

theorem main : ∀ α γ β : ℝ, 0 ≤ α → α < γ → γ ≤ 1 →
    (PowerBound (fun A => A - A) α γ β ↔ min 1 (2 * γ) ≤ β) ∧
    (PowerBound (fun A => (A + A) - A) α γ β ↔ min 1 (3 * γ) ≤ β) ∧
    (PowerBound (fun A => A.image (fun a => 2 * a) - A) α γ β ↔ min 1 (2 * γ) ≤ β) := by
  sorry

end OMA.S_mo_121037_c2
