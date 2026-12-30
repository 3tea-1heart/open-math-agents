-- corrects: mo-428490
import Mathlib

/-!
# A Chebyshev-polynomial primality test for Mersenne and Wagstaff numbers

Source: https://mathoverflow.net/questions/428490
Credit: Sudharsan Rajendiran

Let `a = 2` or `a = -2`, `ε = |a|/a`, `p` an odd exponent and `N = (-a^p - 1)/(-a - 1)`, so that `N`
is the Wagstaff number `(2^p + 1)/3` for `a = 2` and the Mersenne number `2^p - 1` for `a = -2`. Let
`S_0 = 7` and `S_i = 2 T_|a|(S_(i-1)/2)`, where `T_n` is the Chebyshev polynomial of the first kind.
The question: is `N` prime whenever `S_(p-1) ≡ 2 T_e(3/2) (mod N)`, with
`e = |a| + ε - (-1)^((p - ε)/2)`?

What changed: the original statement joined the claim with its extension to `a = 3` and `a = -3`,
which the question gives as context only, and it was limited to prime `p`. Here only `a = 2` and
`a = -2` are kept, for every odd `p ≥ 3`.

## Conventions

* `V k x = 2 T_k(x/2)`: `V 0 x = 2`, `V 1 x = x`, `V (k+2) x = x V (k+1) x - V k x`. So
  `2 T_|a|(S/2) = V |a| S` and `2 T_e(3/2) = V e 3`.
* `p = 1` is left out: there `N = 1`, so the congruence always holds.
* All divisions are exact.

## Not covered

The converse (`N` prime implies the congruence) and the extension to `a = 3` and `a = -3`.
-/

namespace OMA.S_mo_428490_c2

/-- `V k x = 2 T_k(x/2)` for the Chebyshev polynomial `T_k` of the first kind. -/
def V : ℕ → ℤ → ℤ
  | 0, _ => 2
  | 1, x => x
  | (k + 2), x => x * V (k + 1) x - V k x

/-- `N = (-a^p - 1)/(-a - 1)`. -/
def N (a : ℤ) (p : ℕ) : ℤ := (-(a ^ p) - 1) / (-a - 1)

/-- `S_0 = s0` and `S_i = 2 T_{|a|}(S_{i-1}/2)`. -/
def S (a s0 : ℤ) : ℕ → ℤ
  | 0 => s0
  | (i + 1) => V a.natAbs (S a s0 i)

/-- The index `e = |a| + ε - (-1)^((m - ε)/2)`, where `ε = |a|/a` and `m` is the exponent `p`. -/
def idx (a m : ℤ) : ℕ :=
  (|a| - (-|a| / a) - (-1) ^ ((m - |a| / a) / 2).toNat).toNat

/-- The test: `S_{p-1} ≡ 2 T_e(c/2) (mod N)`. -/
def test (a s0 c m : ℤ) (p : ℕ) : Prop :=
  S a s0 (p - 1) ≡ V (idx a m) c [ZMOD N a p]

/-- For every odd `p ≥ 3`, the congruence implies that `(2^p + 1)/3`, respectively `2^p - 1`, is
prime. -/
theorem main :
    ∀ p : ℕ, Odd p → 3 ≤ p →
      (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
      (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) := by
  sorry

end OMA.S_mo_428490_c2
