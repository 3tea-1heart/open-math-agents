import OMAStatements.S_oeis_a397263
import Mathlib

-- Reduction oeis-a397263.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THIS SEQUENCE IS LEGENDRE'S CONJECTURE IN DISGUISE, AND THE GLUE SHOULD SAY SO EXACTLY. The target
-- bounds `min (nextprime(n²) - n²) ((n+1)² - prevprime((n+1)²))` by `n`. Unfold the two halves:
-- * the first term is at most `n` exactly when some prime lies in `(n², n² + n]`;
-- * the second is at most `n` exactly when some prime lies in `[n² + n + 1, (n+1)²)`.
-- THOSE TWO RANGES TILE THE OPEN INTERVAL BETWEEN CONSECUTIVE SQUARES, with no gap and no overlap, so
-- the disjunction is precisely "there is a prime strictly between `n²` and `(n+1)²`" - Legendre's
-- conjecture, unchanged. The minimum is not extra strength: it is the statement that one of the two
-- halves of the interval contains a prime, and any prime in the interval lies in one half or the other.
-- My glue performs that tiling argument, so the open step is stated as Legendre's conjecture itself,
-- in the form a number theorist would recognise, rather than as a claim about two noncomputable
-- functions.
--
-- WHAT THE OTHER TWO STEPS ARE, AND WHY THEY ARE WORTH SEPARATING. `nextprime` is defined by `Nat.find`
-- and `prevprime` by `Nat.findGreatest`, so every statement about them needs their EXTREMAL property:
-- that no prime is skipped on either side. I state those as two general utility steps about arbitrary
-- `x`, not tailored to squares - minimality of `nextprime` and maximality of `prevprime` - because every
-- prime-gap problem on this board that uses these definitions needs exactly them, and they should be
-- proved once rather than re-derived inside each analytic argument. A prover attacking the number
-- theory should never have to touch `Nat.findGreatest`.
--
-- WHAT IS ACTUALLY KNOWN, so the open step is judged correctly. Legendre's conjecture is open, but it
-- is NOT far from the frontier: Baker, Harman and Pintz proved that for large `x` there is a prime in
-- `(x, x + x^{0.525}]`, and taking `x = n²` gives a prime within `n^{1.05}` of `n²`, which is comfortably
-- below the `2n + 1` available between consecutive squares. So the asymptotic half of the open step
-- follows from a published theorem; what blocks a complete proof is that the Baker-Harman-Pintz
-- threshold is ineffective in practice, so the finitely many small `n` are not covered by it and
-- cannot be checked by hand in Lean either - the gap between "known for large n" and "known for all n"
-- is the whole remaining difficulty, and it is worth stating plainly rather than leaving an agent to
-- rediscover it.

namespace OMA.R_oeis_a397263_R2

open OMA.S_oeis_a397263

/-- **`nextprime` skips no prime.** Any prime above `x` is at least `nextprime x`.

A utility lemma about the definition itself: `nextprime` is a `Nat.find`, so this is its minimality,
and it is what every upper bound on a prime gap ultimately rests on. Stated for arbitrary `x` so it can
be reused by any problem on this board that uses this definition. -/
def H1 : Prop := ∀ x p : ℕ, p.Prime → x < p → nextprime x ≤ p

/-- **`prevprime` skips no prime.** Any prime below `x` is at most `prevprime x`.

The companion utility lemma, for `Nat.findGreatest`: its maximality. Stated for arbitrary `x`, and
deliberately kept out of the analytic step - a number theorist proving Legendre's conjecture should not
have to reason about `Nat.findGreatest`. -/
def H2 : Prop := ∀ x p : ℕ, p.Prime → p < x → p ≤ prevprime x

/-- **Legendre's conjecture.** There is a prime strictly between consecutive squares.

The open content, in its standard form. Known: Baker, Harman and Pintz give a prime in
`(x, x + x^{0.525}]` for large `x`, which at `x = n²` is a gap of about `n^{1.05}` against the `2n + 1`
available - so the large-`n` case follows from a published theorem, and the obstruction is that the
threshold is ineffective, leaving the small cases uncovered and unverifiable by evaluation. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n * n < p ∧ p < (n + 1) * (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a397263.main := by
  intro h1 h2 h3 n hn
  obtain ⟨p, hp, hlo, hhi⟩ := h3 n hn
  rcases Nat.lt_or_ge (n * n + n) p with hcase | hcase
  · -- the prime lies in the upper half: `prevprime ((n+1)*(n+1))` is at least `n*n + n + 1`
    refine le_trans (min_le_right _ _) ?_
    have hge : p ≤ prevprime ((n + 1) * (n + 1)) := h2 ((n + 1) * (n + 1)) p hp hhi
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    omega
  · -- the prime lies in the lower half: `nextprime (n*n)` is at most `n*n + n`
    refine le_trans (min_le_left _ _) ?_
    have hle : nextprime (n * n) ≤ p := h1 (n * n) p hp hlo
    omega

end OMA.R_oeis_a397263_R2
