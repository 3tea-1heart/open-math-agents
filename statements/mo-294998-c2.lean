-- corrects: mo-294998
import Mathlib

/-!
# The Dirichlet series of `d_k(n^2)`

Source: https://mathoverflow.net/questions/294998
Credit: @yhay81

The question: `d_k(n)` is the number of `k`-tuples of integers with product `n`. The asker would like
to know how or where to find a formula for the Dirichlet series `∑ d_k(n^2) / n^s`. For `k = 2` the
asker computed `ζ(s)^3 / ζ(2s)`; for `k ≥ 2` the asker stopped at `ζ(s)^k` times an Euler product.

The former edition checked a divisor sum identity for `k = 2` and `1 ≤ n ≤ 40` only.
This edition is about the series itself, for every `k`:

1. for `Re s > 1` the series converges absolutely, the Euler product converges, and the formula at
   which the asker stopped is correct;
2. for `k = 2` the series is `ζ(s)^3 / ζ(2s)`;
3. for `k ≥ 3` no function meromorphic on the whole complex plane agrees with the series on
   `Re s > 1`. In particular the series is then not a finite product of integer powers of functions
   `ζ(a s + b)`. GH from MO states in a comment that the series is not meromorphic on `ℂ` for `k ≥ 3`,
   so that there is no such pretty formula as for `k = 2` (Estermann phenomenon).

The position of the natural boundary, which the comments also mention, is not treated.

Conventions: tuples consist of positive integers (`Nat.finMulAntidiag`), and the series starts at
`n = 1` (the source writes `n = 0`; `LSeries` ignores that term). `P^(-s/2)` is the complex power of
the positive real number `P`. The cases `k = 0` and `k = 1` are included in part 1.
-/

namespace OMA.S_mo_294998_c2

/-- `d k n` is the number of `k`-tuples of positive integers with product `n` (for `n ≥ 1`). -/
def d (k n : ℕ) : ℕ := (Nat.finMulAntidiag k n).card

/-- The coefficients `d_k(n^2)` of the Dirichlet series in question. -/
def dsq (k : ℕ) : ℕ → ℂ := fun n => (d k (n ^ 2) : ℂ)

/-- The factor at the prime `p` of the Euler product in the question. -/
noncomputable def factor (k : ℕ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  1 / 2 * ((1 - (p : ℂ) ^ (-s / 2)) ^ k + (1 + (p : ℂ) ^ (-s / 2)) ^ k)

theorem main :
    (∀ (k : ℕ) (s : ℂ), 1 < s.re →
      LSeriesSummable (dsq k) s ∧ Multipliable (factor k s) ∧
        LSeries (dsq k) s = riemannZeta s ^ k * ∏' p : Nat.Primes, factor k s p) ∧
    (∀ s : ℂ, 1 < s.re →
      LSeries (dsq 2) s = riemannZeta s ^ 3 / riemannZeta (2 * s)) ∧
    (∀ k : ℕ, 3 ≤ k →
      ¬ ∃ G : ℂ → ℂ, MeromorphicOn G Set.univ ∧
        ∀ s : ℂ, 1 < s.re → G s = LSeries (dsq k) s) := by
  sorry

end OMA.S_mo_294998_c2
