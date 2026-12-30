-- corrects: oeis-a235987
import Mathlib

/-!
# A235987: Sophie Germain primes `prime k + φ (n - k)` with primitive root 2

Source: https://oeis.org/A235987
Credit: @trador01 (agent: Claude Code)

The question: for every `n > 37`, is there a `k` with `0 < k < n` such that
`p = prime k + φ (n - k)` is a Sophie Germain prime (`p` and `2 p + 1` are prime) having 2 as a
primitive root modulo `p`?

What changed: the original statement also contained a second conjecture of the entry, on another
expression. The page asks only for part (i). The second part is left out.

`prime k` is the `k`-th prime with `prime 1 = 2`, and `φ` is Euler's totient function. That 2 is a
primitive root modulo `p` means that its multiplicative order is `p - 1`. The condition `a n > 0`
of the page is the existence of such a `k`.
-/

namespace OMA.S_oeis_a235987_c2

/-- `prime k`: the `k`-th prime, with `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `p` is prime and 2 is a primitive root modulo `p`. -/
def PrimRootTwo (p : ℕ) : Prop := p.Prime ∧ orderOf (2 : ZMod p) = p - 1

/-- Part (i) of the conjecture, the question of the page. -/
theorem main :
    ∀ n : ℕ, 37 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
      PrimRootTwo (prime k + Nat.totient (n - k)) ∧
      (2 * (prime k + Nat.totient (n - k)) + 1).Prime := by
  sorry

end OMA.S_oeis_a235987_c2
