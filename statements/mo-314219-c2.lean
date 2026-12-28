-- corrects: mo-314219
import Mathlib

/-!
# Asymptotics for a sum involving Euler numbers

Source: https://mathoverflow.net/questions/314219
Credit: @yhay81

With `E_{2j}` the Euler numbers, the source considers
`(1)  ∑_{j=0}^{n-1} 2^{2m(n-j)} E_{2j} C(2n,2j) = 2 ∑_{j=1}^{2^{m-1}} (-1)^j (2j-1)^{2n}` for `m ≥ 2`, and
`(2)  ∑_{j=0}^{n-1} r^{2m(n-j)} E_{2j} C(2n,2j) ~ 2 (-1)^r ∑_{j=1}^{r^{m-1}} (-1)^j (rj-1)^{2n}` for `m, r ≥ 2`.
It asks whether (2) can be proven and, if that is not possible, whether (1) can be proven without
an induction.

The source does not say which variable tends to infinity in (2), so the statement settles each of
the three readings. For all `m, r ≥ 2`:
* as `n → ∞`, (2) holds exactly when `r` is even;
* as `m → ∞` with `r` and `n ≥ 1` fixed, (2) holds;
* as `r → ∞` with `m` and `n ≥ 1` fixed, (2) holds.
The case `n = 0`, where the left side is an empty sum, is left out of the last two readings.
The first part of the statement is the identity (1), for all `m ≥ 2` and all `n`. The style of
proof wanted for (1), without induction, is not something the statement expresses.

The former edition states only (1), and only for `m ∈ {2, 3, 4}` and `n ≤ 7`; it leaves out (2).

Conventions: `euler j` is `E_{2j}`, defined by the recurrence `E_0 = 1`,
`∑_{k=0}^{n} C(2n,2k) E_{2k} = 0` for `n ≥ 1`, so `E_2 = -1`, `E_4 = 5`, `E_6 = -61`. The relation `~` is
Mathlib's `Asymptotics.IsEquivalent`. An answer by Ira Gessel derives a generalization of (1) from
a formula of F. T. Howard for alternating power sums, and does not settle (2).
-/

namespace OMA.S_mo_314219_c2

open Filter Asymptotics

/-- `euler n` is the Euler number `E_{2n}`. -/
def euler : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), ((2 * (n + 1)).choose (2 * k.val) : ℤ) * euler k.val

/-- The left side of (2); for `r = 2` it is the left side of (1). -/
def lhs (r m n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (r : ℤ) ^ (2 * m * (n - j)) * euler j * ((2 * n).choose (2 * j) : ℤ)

/-- The right side of (2). -/
def rhs (r m n : ℕ) : ℤ :=
  2 * (-1) ^ r * ∑ j ∈ Finset.Icc (1 : ℕ) (r ^ (m - 1)), (-1) ^ j * ((r : ℤ) * (j : ℤ) - 1) ^ (2 * n)

theorem main :
    (∀ m n : ℕ, 2 ≤ m →
      lhs 2 m n = 2 * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m - 1)), (-1) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n)) ∧
    (∀ m r : ℕ, 2 ≤ m → 2 ≤ r →
      ((fun n : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun n : ℕ => (rhs r m n : ℝ)) ↔ Even r)) ∧
    (∀ r n : ℕ, 2 ≤ r → 1 ≤ n →
      (fun m : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun m : ℕ => (rhs r m n : ℝ))) ∧
    (∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
      (fun r : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun r : ℕ => (rhs r m n : ℝ))) := by
  sorry

end OMA.S_mo_314219_c2
