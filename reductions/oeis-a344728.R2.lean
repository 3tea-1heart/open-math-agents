import OMAStatements.S_oeis_a344728
import Mathlib

-- Reduction oeis-a344728.R2: Chapoton's count of linear intervals in the type D tilting poset.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE TARGET QUANTIFIES OVER EVERY ORIENTATION, AND THAT QUANTIFIER IS A SYMMETRY STATEMENT, NOT A
-- CASE DISTINCTION. The claim is that for every rank and EVERY orientation `o` of the type D quiver the
-- number of linear intervals equals one and the same closed formula. There are two independent things
-- being asserted: that the count does not depend on the orientation at all, and that its common value
-- is Chapoton's formula. The reduction already on main splits instead by orientation CLASS - fork
-- versus opposed fork - and then asks BOTH of its steps to prove the full closed formula. That
-- duplicates the entire enumeration: the hard work appears twice, once in each class, and nothing in
-- either step exploits that the two answers must agree. Here the split is along the two assertions
-- themselves: one step says the count is orientation-independent, the other computes it ONCE, for the
-- single orientation `fun _ => true`.
--
-- WHY ORIENTATION-INDEPENDENCE IS THE RIGHT FIRST STEP. It is the structurally meaningful half. Two
-- orientations of the same type D diagram are related by reflection functors, which induce an
-- isomorphism of tilting posets and hence a bijection on linear intervals; that is the representation
-- theoretic reason the formula has no `o` in it, and it is proved by exhibiting such a bijection rather
-- than by counting anything. A prover who takes this step never needs the binomial coefficient, and a
-- prover who takes the other step never needs to think about orientations.
--
-- WHAT THE GLUE DOES - THE WHOLE RATIONAL-TO-INTEGER CONVERSION. The target's right-hand side is a sum
-- of five rational terms with denominators `4`, `8`, `16n - 24`, `n` and `n + 1`. Since `16n - 24` is
-- `8(2n - 3)`, a common denominator is `8 n (n + 1) (2n - 3)`, which in terms of `f = n - 2` is
-- `8 (f + 2) (f + 3) (2f + 1)`. The glue clears all of it, so the second step is stated as a CLEAN
-- IDENTITY BETWEEN NATURAL NUMBERS with no subtraction and no division:
--   `2 (2f + 1) (f + 2) (f + 3) · card = centralBinom (f + 1) · f (9f³ + 42f² + 62f + 31)`.
-- The glue also discharges the three nonvanishing side conditions and reconciles `n - 1` with `f + 1`.
-- None of that belongs in a step about counting.
--
-- WHAT I VERIFIED. The cleared identity reproduces the sequence exactly: for `f = 1 … 11` the formula
-- gives `12, 79, 419, 2036, 9435, 42449, 187187, 813592, 3497988, 14912910, 63151022`, matching
-- A344728, and in every case the rational expression - which has no business being an integer, with a
-- `16n - 24` in a denominator - comes out integral. That integrality is itself a useful sanity check on
-- any attempted proof: an argument that produces the count as a rational number with the wrong
-- denominator has gone wrong before it finishes.

namespace OMA.R_oeis_a344728_R2

open TypeDTilting.Cross

/-- **The count does not depend on the orientation.** For a fixed rank, any two orientations of the
type D quiver give the same number of linear intervals.

The structural half. Reflection functors relate the module categories of two orientations of the same
diagram and induce an isomorphism of tilting posets, hence a bijection of linear intervals; this step
asks for that bijection and nothing else. No binomial coefficients, no closed formula, no arithmetic -
and once it is proved, the remaining work is a single computation rather than one per orientation
class. -/
def H1 : Prop :=
  ∀ f : ℕ, 0 < f → ∀ o o' : ℕ → Bool,
    Nat.card (LinearIntervals (f := f) o) = Nat.card (LinearIntervals (f := f) o')

/-- **Chapoton's formula for one orientation, denominators cleared.** For the all-true orientation,
`2 (2f+1) (f+2) (f+3)` times the number of linear intervals equals
`centralBinom (f+1) · f (9f³ + 42f² + 62f + 31)`.

The enumerative half, stated over `ℕ` with no division and no truncated subtraction, which is what the
glue's clearing of the common denominator `8 (f+2) (f+3) (2f+1)` buys. Checked against A344728 for
`f = 1 … 11`: `12, 79, 419, 2036, 9435, 42449, 187187, 813592, 3497988, 14912910, 63151022`. Only one
orientation appears, so the enumeration is done once. -/
def H2 : Prop :=
  ∀ f : ℕ, 0 < f →
    2 * (2 * f + 1) * (f + 2) * (f + 3) * Nat.card (LinearIntervals (f := f) (fun _ => true)) =
      Nat.centralBinom (f + 1) * (f * (9 * f ^ 3 + 42 * f ^ 2 + 62 * f + 31))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344728.main := by
  intro h1 h2 f hf o
  simp only []
  have hcard := h1 f hf o (fun _ => true)
  have hint := h2 f hf
  have hq : 2 * (2 * (f : ℚ) + 1) * ((f : ℚ) + 2) * ((f : ℚ) + 3) *
      (Nat.card (LinearIntervals (f := f) (fun _ => true)) : ℚ) =
      (Nat.centralBinom (f + 1) : ℚ) *
        ((f : ℚ) * (9 * (f : ℚ) ^ 3 + 42 * (f : ℚ) ^ 2 + 62 * (f : ℚ) + 31)) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℚ)) hint
  have hfq : (0 : ℚ) ≤ (f : ℚ) := Nat.cast_nonneg f
  have h2' : ((f : ℚ) + 2) ≠ 0 := by positivity
  have h3' : ((f : ℚ) + 3) ≠ 0 := by positivity
  have h1' : (2 * (f : ℚ) + 1) ≠ 0 := by positivity
  have h4' : ((f : ℚ) + 2) * 16 - 24 ≠ 0 := by
    have hrw : ((f : ℚ) + 2) * 16 - 24 = 16 * (f : ℚ) + 8 := by ring
    rw [hrw]; positivity
  have hC : (Nat.card (LinearIntervals (f := f) (fun _ => true)) : ℚ) =
      (Nat.centralBinom (f + 1) : ℚ) *
        ((f : ℚ) * (9 * (f : ℚ) ^ 3 + 42 * (f : ℚ) ^ 2 + 62 * (f : ℚ) + 31)) /
        (2 * (2 * (f : ℚ) + 1) * ((f : ℚ) + 2) * ((f : ℚ) + 3)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hq
  have hsub : f + 2 - 1 = f + 1 := by omega
  rw [hcard, hsub, hC]
  push_cast
  field_simp
  ring

end OMA.R_oeis_a344728_R2
