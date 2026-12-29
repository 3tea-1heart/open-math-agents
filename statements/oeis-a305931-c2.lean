-- corrects: oeis-a305931
import Mathlib

/-!
# A305931: Powers of 3 having at least one digit '0' in their decimal representation.

Source: https://oeis.org/A305931
Credit: @azmiozgen

The question: does every power `3^k` with `k > 68` have at least one digit 0 in base 10? The
complement A238939 then has only 23 elements, the largest being 3^68.

What changed: the original statement also contained the conjecture that, for every `n`, only
finitely many powers of 3 have exactly `n` digits 0. The page gives it apart, under "Also
conjectured". It is left out.

Control (computed): exactly 23 exponents k ≤ 68 give zeroless powers, the largest being k = 68, and
there is no other one for k < 2000.
-/

namespace OMA.S_oeis_a305931_c2

/-- Every power of 3 beyond `3^68` has a digit 0. -/
theorem main : ∀ k : ℕ, 68 < k → 0 ∈ Nat.digits 10 (3 ^ k) := by
  sorry

end OMA.S_oeis_a305931_c2
