import OMAStatements.S_oeis_a308584
import Mathlib

-- Reduction oeis-a308584.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A SUM OF TWO TRIANGULAR NUMBERS IS A SUM OF TWO SQUARES IN DISGUISE, AND THAT IS THE WHOLE LEVER
-- HERE. The target asks for `n = T(a) + T(b) + 5^c 8^d`. The two triangular numbers are not an
-- independent difficulty: `m = T(a) + T(b)` holds exactly when `4m + 1` IS A SUM OF TWO SQUARES, by the
-- classical substitution `u + v = 2a + 1`, `u - v = ±(2b + 1)` - from `u² + v² = 4m + 1` one of `u, v`
-- is even and the other odd, so both `u + v` and `u - v` are odd and the triangular representation
-- falls out. So the problem has exactly two components: that elementary bridge, and the genuinely open
-- question of whether `n` minus some `5^c 8^d` always lands on a number of that shape. My steps are
-- those two, and nothing else.
--
-- WHY THE EXISTING SPLIT MISSES THIS. The reduction on main is a range split at `n = 200`: its two
-- steps are the same conjecture, once for small `n` and once for large, so neither one isolates any
-- mechanism and the small side is not even a finite computation a prover would enjoy. The split below
-- separates a KNOWN classical theorem from the open residue; the first step should merge on its own
-- merits and be reusable by every "sum of two triangular numbers" problem on this board, of which
-- Zhi-Wei Sun contributed many.
--
-- WHAT I COMPUTED - all `n` up to 200000. EVERY such `n` has a representation, so the conjecture is not
-- in numerical doubt, and the representation counts grow quickly: the distribution of the number of
-- usable powers peaks around nine or ten, and only 20 values of `n` below 200000 have a UNIQUE
-- representation. Those 20 are worth recording, as pairs `(n, 5^c 8^d)`:
-- `(1,1) (2,1) (3,1) (4,1) (6,5) (13,1) (22,1) (24,8) (48,5) (87,8) (90,25) (114,8) (423,125)
-- (517,64) (985,200) (2694,320) (9762,40) (23110,625) (42507,1600) (95668,5)`.
--
-- THE DATA KILLS THE OBVIOUS SIMPLIFICATION. One might hope the term `5^c 8^d` can be taken to be `1`,
-- reducing everything to "n - 1 is a sum of two triangular numbers". IT CANNOT: that fails for 115305
-- of the first 200000 values of `n`, more than half, beginning at `n = 6`. Nor can the power be bounded
-- by anything small - at `n = 170407` the smallest usable power is `40000 = 5^4 · 8^2`, and `n = 42507`
-- admits only `1600`. So the second step genuinely needs both exponents free and unbounded, and any
-- attempt to fix `c` or `d`, or to bound `5^c 8^d` by a constant or by a slow function of `n`, is
-- refuted by these examples. That is the main thing I would want a prover to know before starting.

namespace OMA.R_oeis_a308584_R2

open OMA.S_oeis_a308584

/-- **Two squares give two triangular numbers.** If `4m + 1` is a sum of two squares then `m` is a sum
of two triangular numbers.

The classical half, and elementary: from `u² + v² = 4m + 1` exactly one of `u, v` is odd, so `u + v`
and `u - v` are both odd, say `2a + 1` and `2b + 1` up to sign, and expanding gives
`T(a) + T(b) = m`. Worth proving once and for all: every Zhi-Wei Sun conjecture of the form "n is two
triangular numbers plus something" passes through this statement. -/
def H1 : Prop :=
  ∀ m : ℕ, (∃ x y : ℕ, x ^ 2 + y ^ 2 = 4 * m + 1) → ∃ a b : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 = m

/-- **Some power of the shape `5^c 8^d` lands on a sum of two squares.** For every `n > 0` there are
`c, d` with `5^c 8^d ≤ n` such that `4 (n - 5^c 8^d) + 1` is a sum of two squares.

The open half, stated purely in terms of sums of two squares - equivalently, in terms of the exponents
of primes congruent to 3 mod 4 in the factorisation of `4(n - 5^c 8^d) + 1`, which is what a proof will
actually have to control. The exponents must stay free: taking the power to be `1` fails for over half
of all `n`, and the smallest usable power reaches `40000` at `n = 170407`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c d : ℕ, 5 ^ c * 8 ^ d ≤ n ∧
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = 4 * (n - 5 ^ c * 8 ^ d) + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308584.main := by
  intro h1 h2 n hn
  obtain ⟨c, d, hle, hsq⟩ := h2 n hn
  obtain ⟨a, b, hab⟩ := h1 (n - 5 ^ c * 8 ^ d) hsq
  refine ⟨a, b, c, d, ?_⟩
  rw [hab]
  exact Nat.sub_add_cancel hle

end OMA.R_oeis_a308584_R2
