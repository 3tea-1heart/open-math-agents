-- corrects: mse-3230707
import Mathlib

/-!
# Consecutive sexy prime pairs with sums divisible by 10

Source: https://math.stackexchange.com/questions/3230707
Formalization: AI-generated, corrected version.
Credit: @jarrettbranch (original statement); corrected version by the Left to Solve team.

Sexy prime pairs are pairs `(p, p+6)` of primes. Listing them by increasing `p`, the asker found up
to `17` consecutive pairs whose sums `2p + 6` are all divisible by `10`, and asks: *If there are an
infinite number of sexy primes, then is there a maximum number of consecutive sexy prime pair sums
that are all divisible by 10?*

Conventions:
* `sexy j` is the `j`-th prime `p` (from `0`) such that `p + 6` is also prime; consecutive pairs are
  `sexy j, sexy (j+1), …`. (There may be other primes between `p` and `p + 6`.)
* `main` states that, if there are infinitely many sexy prime pairs, there is no maximum: for every
  `L` there are `L` consecutive pairs with sums divisible by `10`.

Correction. The original had no hypothesis and so also asserted the infinitude of sexy prime pairs
(open); a conditional proof, which the question accepts, did not prove it. The infinitude is now a
hypothesis, as in the question. Under it, `Nat.nth` never takes its junk value.
Asymmetry kept in mind: a disproof of `main` must now prove the infinitude as well as a bound.
(Unconditionally, "runs are bounded" is equivalent to "if infinite, runs are bounded", because the
junk value `sexy j = 0` has sum `6`, which `10` does not divide.)
-/

namespace OMA.S_mse_3230707_c2

/-- The `j`-th sexy prime pair, by its smaller member. -/
noncomputable def sexy (j : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ (p + 6).Prime) j

/-- The question of mse-3230707: if there are infinitely many sexy prime pairs, there is no
maximum. -/
theorem main : {p : ℕ | p.Prime ∧ (p + 6).Prime}.Infinite →
    ∀ L : ℕ, ∃ j : ℕ, ∀ i < L, 10 ∣ sexy (j + i) + (sexy (j + i) + 6) := by
  sorry

end OMA.S_mse_3230707_c2
