-- corrects: mo-90464
import Mathlib

/-!
# Uniqueness of the pure equilibrium in Winkler's larger-or-smaller game

Source: https://mathoverflow.net/questions/90464
Credit: @yhay81

Two numbers are drawn independently and uniformly from [0,1]. Player A sees both and shows one of them
to player B, who guesses whether it is the larger or the smaller of the two. B wins if the guess is
right, otherwise A wins, and the payoff of a player is the winning probability. The source describes
this pure equilibrium: A shows the number closer to 1/2, and B guesses `larger` iff the number he sees
exceeds 1/2. It asks whether this pure strategy Nash equilibrium is unique, or whether others can be
constructed.

In a comment below the answer of Steven Landsburg, who notes that changing a strategy on a set of
measure zero gives another equilibrium, the asker (Eric) agrees and asks whether a more essential
change is possible. The theorem says that it is not. The displayed pair is an equilibrium, and a pair
of pure strategies is an equilibrium if and only if both strategies agree with the displayed ones
outside a set of measure zero.

The former edition asserted that some equilibrium differs from the displayed one at some point. A
change of B's guess at the single number 1/2 already proves that, so it did not address the question
up to measure zero.

Conventions:
* A strategy of A is a function of the unordered pair, written as a symmetric function on ordered
  pairs. A strategy of B is a function from [0,1] to `Bool`, where `true` means `larger`.
* Strategies are measurable, as in the answer of Eric.
* Equilibrium is Definition 1 in the answer of Steven Landsburg, which Eric confirms in the comment:
  no player can raise their payoff by changing only their own strategy.
* If the two numbers are equal, every guess counts as right. If they are at the same distance from
  1/2, the displayed strategy of A shows the larger one. Both events have probability zero.

The answer of Eric argues that B's strategy is determined up to measure zero, and calls A's choice
irrelevant when the two numbers lie on different sides of 1/2. The theorem determines A's choice there
as well, because B must have no better reply to it. As in that answer, the part about B uses that A
has a reply winning with probability above 1/2 against every strategy of B that differs from the
displayed one on a set of positive measure. Mixed strategies are not treated.
-/

namespace OMA.S_mo_90464_c2

open MeasureTheory
open scoped unitInterval

/-- A pure strategy of player A: from every unordered pair of numbers she picks one of the two. -/
def IsStrategyA (a : I × I → I) : Prop :=
  Measurable a ∧ (∀ x y, a (x, y) = x ∨ a (x, y) = y) ∧ ∀ x y, a (x, y) = a (y, x)

/-- A pure strategy of player B: a guess (`true` is `larger`) for every number he may see. -/
def IsStrategyB (b : I → Bool) : Prop := Measurable b

/-- The probability that B guesses right. -/
noncomputable def payoffB (a : I × I → I) (b : I → Bool) : ℝ :=
  (volume : Measure (I × I)).real
    {p | if b (a p) = true then a p = max p.1 p.2 else a p = min p.1 p.2}

/-- The probability that A wins. -/
noncomputable def payoffA (a : I × I → I) (b : I → Bool) : ℝ := 1 - payoffB a b

/-- A Nash equilibrium in pure strategies. -/
def IsPureEquilibrium (a : I × I → I) (b : I → Bool) : Prop :=
  IsStrategyA a ∧ IsStrategyB b ∧
    (∀ a', IsStrategyA a' → payoffA a' b ≤ payoffA a b) ∧
    (∀ b', IsStrategyB b' → payoffB a b' ≤ payoffB a b)

/-- A shows the number that is closer to 1/2. -/
noncomputable def showCloser (p : I × I) : I :=
  if |(p.1 : ℝ) - 1 / 2| < |(p.2 : ℝ) - 1 / 2| then p.1
  else if |(p.2 : ℝ) - 1 / 2| < |(p.1 : ℝ) - 1 / 2| then p.2
  else max p.1 p.2

/-- B guesses `larger` iff the number he sees exceeds 1/2. -/
noncomputable def guessAboveHalf (x : I) : Bool := decide ((1 / 2 : ℝ) < x)

theorem main :
    IsPureEquilibrium showCloser guessAboveHalf ∧
    ∀ (a : I × I → I) (b : I → Bool), IsStrategyA a → IsStrategyB b →
      (IsPureEquilibrium a b ↔
        (∀ᵐ p : I × I, a p = showCloser p) ∧ (∀ᵐ x : I, b x = guessAboveHalf x)) := by
  sorry

end OMA.S_mo_90464_c2
