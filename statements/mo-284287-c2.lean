-- corrects: mo-284287
import Mathlib

/-!
# Maximum size of the upper shadow minus the original family

Source: https://mathoverflow.net/questions/284287
Credit: @yhay81

For a family F of subsets of [n], the source defines the upper shadow of F as the family of all
sets A ∪ {x} with A in F and x in [n] outside A. It asks for the maximum of the number of members
of the upper shadow that are not in F, and whether it can be as high as (1 - O(1/n)) 2^n.

The statement: yes, and this is the right order. There is a constant C such that for every n ≥ 1
the maximum lies between (1 - C/n) 2^n and (1 - 1/(n+1)) 2^n.

The former edition checked, for n = 3 only, the bound for union-closed families that the source
quotes in its closing note. The present edition is about arbitrary families and all n ≥ 1.

Relation to known work: families F such that every subset of [n] is in F or in its upper shadow are,
up to exchanging the roles of 0 and 1, the asymmetric binary covering codes of radius 1. The order
2^n/n for their minimum size is due to Cooper, Ellis and Kahng (Asymmetric binary covering codes,
J. Combin. Theory Ser. A 100 (2002), 232-249, arXiv:math/0309081).

Conventions: [n] is `Fin n`, the upper shadow is Mathlib's `Finset.upShadow`, and `maxNew n` is the
maximum over all families. The case n = 0 is left out because 1/n has no meaning there.
Not treated: the exact value of the maximum for each n.
-/

namespace OMA.S_mo_284287_c2

/-- The maximum of `|∂⁺F \ F|` over all families `F` of subsets of `[n]`. -/
def maxNew (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Finset (Finset (Fin n)))).sup
    fun F => (Finset.upShadow F \ F).card

theorem main : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (1 - C / n) * 2 ^ n ≤ (maxNew n : ℝ) ∧
    (maxNew n : ℝ) ≤ (1 - 1 / ((n : ℝ) + 1)) * 2 ^ n := by
  sorry

end OMA.S_mo_284287_c2
