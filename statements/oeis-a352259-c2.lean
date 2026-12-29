-- corrects: oeis-a352259
import Mathlib

/-!
# A352259: Number of ways to write n as w^6 + x^2 + 2*y^2 + 3*z^2 + x*y*z, where w,x,y,z are nonnegative integers.

Source: https://oeis.org/A352259
Credit: @azmiozgen

The three conjectures of the page (Zhi-Wei Sun), with all variables nonnegative integers:
1. every n can be written as w^6 + x^2 + 2*y^2 + 3*z^2 + x*y*z, that is, a(n) > 0;
2. 106, 744, 5469 and 331269 are the only nonnegative integers not of the form
   w + x^2 + 2*y^2 + 3*z^2 + x*y*z with w = 0 or 1;
3. every n can be written as 2*w^4 + 3*x^2 + y^2 + z^2 + x*y*z.

What changed: the third conjecture of the page was missing. The original statement contained instead
the parts (ii) and (iii) of Conjecture 1 of the entry, on `10*w^k` and `c*w^k`, which the page does
not ask. They are left out.

Each conjecture can be answered separately: they are the three conjuncts of `main`, in this order.

Control (computed): the three claims hold for n ≤ 8000, with the exceptions 106, 744, 5469 of the
second one in that range.
-/

namespace OMA.S_oeis_a352259_c2

/-- The three conjectures of the page. -/
theorem main :
    (∀ n : ℕ, ∃ w x y z : ℕ, w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n) ∧
      (∀ n : ℕ, (∃ w x y z : ℕ, w ≤ 1 ∧ w + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n) ↔
        n ∉ ({106, 744, 5469, 331269} : Finset ℕ)) ∧
      ∀ n : ℕ, ∃ w x y z : ℕ, 2 * w ^ 4 + 3 * x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = n := by
  sorry

end OMA.S_oeis_a352259_c2
