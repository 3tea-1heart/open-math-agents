-- corrects: mo-260740
import Mathlib

/-!
# A formula for the dominant dimension of n-CNaks, its parity, and the counts

Source: https://mathoverflow.net/questions/260740
Credit: @yhay81

The source defines the `n`-CNak `[a, i]` (`2 ≤ a ≤ n + 1`, `1 ≤ i ≤ n - 1`), its modules, their
syzygies and their dominant dimension, and asks two questions: 1. Is there a nice closed formula for
the dominant dimension of `[a, i]` in terms of `a`, `i` and `n`? 2. Is there a nice way to see when it
is even or odd? Below the questions it lists the number of `n`-CNaks with odd dominant dimension, with
dominant dimension at least 2 and with dominant dimension at least 3.

The former edition stated only the count for dominant dimension at least 2.

First part of the statement (questions 1 and 2). Put `T = (n - 1) a + 1 - i` and
`S(t) = ⌊t⌋ + ⌊2t⌋ + ... + ⌊(n - 1)t⌋`. There is a least rational number `θ` with `2 S(θ) ≥ T`.
Let `q` be its denominator, `K = ⌊(n - 1) / q⌋` and `D = 2 S(θ) - T`. Then `0 ≤ D < 2 K`, and the
dominant dimension is
* `2 (n - (D + 1) q)` if `D < K`,
* `2 (n - (2 K - D) q) - 1` if `D ≥ K`;
so it is even exactly when `D < K`. The formula does not use the sequence of syzygies; it does use
the number `θ`, which `a`, `i` and `n` determine through the inequality above. Whether this is `nice`
is a matter of taste.

Second part (the counts). For `n ≥ 2` and `k ≥ 1` the number of `n`-CNaks with dominant dimension
exactly `k` is `max (n - ⌈k / 2⌉, 0)`. This is the count that Mare, who asked the question, gives in a
comment as `max(n - [k/2], 0)`; the tables in the question show that `[k/2]` has to be rounded up
(for `n = 2` they list one CNak of dominant dimension 1 and one of dominant dimension 2). The three
counts listed in the question follow by adding over `k`.

Conventions: positions are elements of `ZMod n`; the second entry of a module is kept as an integer,
so that no subtraction is truncated; the dominant dimension is an infimum in `ℕ∞`. The subtractions
of natural numbers in the first formula are never truncated, because `K q ≤ n - 1`; in the second
part the truncated subtraction is the maximum with 0.
-/

namespace OMA.S_mo_260740_c2

/-- The entry `c_x` of the `n`-CNak `[a, i]`: it is `a` at the positions `0, ..., i - 1` and `a + 1` at
the positions `i, ..., n - 1`; indices are read modulo `n`. -/
def entry (n a i : ℕ) (x : ZMod n) : ℕ := if x.val < i then a else a + 1

/-- The first syzygy `O^1(x, y) = (x + y, c_x - y)`. -/
def syzygy (n a i : ℕ) (m : ZMod n × ℤ) : ZMod n × ℤ :=
  (m.1 + (m.2 : ZMod n), (entry n a i m.1 : ℤ) - m.2)

/-- The dominant dimension of `(x, y)`: the infimum of all `k ≥ 0` such that `O^k(x, y) = (0, z)` for
some `z` (it would be `⊤` if there were no such `k`). -/
noncomputable def moduleDomDim (n a i : ℕ) (m : ZMod n × ℤ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ((syzygy n a i)^[k] m).1 = 0), (k : ℕ∞)

/-- The dominant dimension of the `n`-CNak `[a, i]` is that of the module `(i, a)`. -/
noncomputable def domDim (n a i : ℕ) : ℕ∞ := moduleDomDim n a i ((i : ZMod n), (a : ℤ))

/-- The sum `⌊t⌋ + ⌊2t⌋ + ... + ⌊(n - 1)t⌋`. -/
def floorSum (n : ℕ) (t : ℚ) : ℤ := ∑ x ∈ Finset.Icc 1 (n - 1), ⌊t * x⌋

theorem main :
    (∀ n a i : ℕ, 2 ≤ a → a ≤ n + 1 → 1 ≤ i → i ≤ n - 1 →
      ∃ (θ : ℚ) (D : ℕ),
        IsLeast {t : ℚ | ((n : ℤ) - 1) * a + 1 - i ≤ 2 * floorSum n t} θ ∧
        2 * floorSum n θ = ((n : ℤ) - 1) * a + 1 - i + D ∧
        D < 2 * ((n - 1) / θ.den) ∧
        (D < (n - 1) / θ.den →
          domDim n a i = ((2 * (n - (D + 1) * θ.den) : ℕ) : ℕ∞)) ∧
        ((n - 1) / θ.den ≤ D →
          domDim n a i = ((2 * (n - (2 * ((n - 1) / θ.den) - D) * θ.den) - 1 : ℕ) : ℕ∞)) ∧
        (∀ d : ℕ, domDim n a i = (d : ℕ∞) → (Even d ↔ D < (n - 1) / θ.den))) ∧
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
      {p : ℕ × ℕ | 2 ≤ p.1 ∧ p.1 ≤ n + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 1 ∧
        domDim n p.1 p.2 = (k : ℕ∞)}.ncard = n - (k + 1) / 2) := by
  sorry

end OMA.S_mo_260740_c2
