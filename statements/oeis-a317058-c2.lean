-- corrects: oeis-a317058
import Mathlib

/-!
# A317058: smallest composite `k` with `1^(k-1) + ... + n^(k-1) ≡ n (mod k)`

Source: https://oeis.org/A317058
Credit: @azmiozgen

Let `a n` be the smallest composite number `k` such that
`1^(k-1) + 2^(k-1) + ... + n^(k-1) ≡ n (mod k)`. The question: is `a n ≠ n + 1` for every `n ≥ 1`?

What changed: the original statement said that `k = n + 1` never satisfies the congruence when it
is composite. That is the Agoh-Giuga conjecture. The question only says that `n + 1` is not the
smallest solution, which is weaker.

If there were no composite solution for some `n`, then `a n` would be 0 here, and `a n ≠ n + 1`
would hold.
-/

namespace OMA.S_oeis_a317058_c2

/-- The smallest composite `k` with `1^(k-1) + ... + n^(k-1) ≡ n (mod k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ (∑ i ∈ Finset.Icc 1 n, i ^ (k - 1)) ≡ n [MOD k]}

/-- The smallest composite solution is never `n + 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a n ≠ n + 1 := by
  sorry

end OMA.S_oeis_a317058_c2
