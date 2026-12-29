-- corrects: oeis-a235728
import Mathlib

/-!
# A235728: a(n) = |{0 < k < n - 2: 2*m + 1, m*(m+1) - prime(m) and m*(m+1) + prime(m) are all prime with m = phi(k) + phi(n-k)/2}|, where phi(.) is Euler's totient function.

Source: https://oeis.org/A235728
Credit: @luciusacarr

The two questions of the page (Zhi-Wei Sun):
1. is a(n) > 0 for all n > 5?
2. is n = 191 the only n with a(n) = 1?

What changed: the original statement also contained a claim on `m = sigma(k) + phi(n-k)/2`, which
the page does not ask. That claim is left out.

Each question can be answered separately: they are the two conjuncts of `main`, in this order.

Reading of the source:
* `prime(m)` is the m-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (m - 1)`; `phi` is
  `Nat.totient`.
* `k < n - 2` makes `n - k > 2`, so `phi(n-k)` is even and `phi(n-k)/2` is exact.
* The difference `m(m+1) - prime(m)` is taken in ℕ: when the true difference is negative the
  ℕ value is 0, which is not prime, just as a negative integer is not.
* The second question is stated, for every `n ≥ 1`, as: a(n) = 1 if and only if n = 191.
-/

namespace OMA.S_oeis_a235728_c2

/-- The m-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1)

/-- The three numbers attached to `m` are prime. -/
def Good (m : ℕ) : Prop :=
  (2 * m + 1).Prime ∧ (m * (m + 1) - prime m).Prime ∧ (m * (m + 1) + prime m).Prime

/-- A235728(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in
  ((Finset.Ioo 0 (n - 2)).filter (fun k => Good (Nat.totient k + Nat.totient (n - k) / 2))).card

theorem main :
    -- a(n) > 0 for all n > 5,
    (∀ n : ℕ, 5 < n → 0 < a n) ∧
    -- and a(n) = 1 only for n = 191.
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n = 191)) := by
  sorry

end OMA.S_oeis_a235728_c2
