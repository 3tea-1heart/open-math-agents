-- corrects: oeis-a006991
import Mathlib

/-!
# A006991: primitive congruent numbers and Tunnell's criterion

Source: https://oeis.org/A006991
Credit: @markbentzjr

A positive squarefree integer `n` is a term of A006991 when it is the area of a right triangle with
rational sides. The question: is `n` a term exactly when the numbers of solutions of the pair of
equations attached to `n` satisfy Tunnell's condition? For odd `n` the condition is
`A072068 = 2 * A072069`, for even `n` it is `A072070 = 2 * A072071`.

What changed: the original statement was missing parentheses. It read `(0 < n → Squarefree n → n is
congruent) ↔ condition`, which is false at `n = 0`. Here the equivalence is stated for each positive
squarefree `n`, as intended.

## Conventions

* The source assumes the Birch and Swinnerton-Dyer conjecture. `main` states the equivalence that
  follows from it, without this hypothesis. One direction (a congruent number satisfies the
  condition) is Tunnell's theorem; the other direction is open.
* `quadraticCount a b c m` is the number of integer triples `(x, y, z)` with
  `a*x^2 + b*y^2 + c*z^2 = m`. For positive coefficients every solution lies in the cube
  `[-m, m]^3`, in which the solutions are counted.
* For odd `n` the equations are `2*x^2 + y^2 + 8*z^2 = n` and `2*x^2 + y^2 + 32*z^2 = n`. For even
  `n` they are `4*x^2 + y^2 + 8*z^2 = n / 2` and `4*x^2 + y^2 + 32*z^2 = n / 2`.
-/

namespace OMA.S_oeis_a006991_c2

/-- A positive rational-sided right triangle with area `n`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y / 2 = (n : ℚ)

/-- The finite integer cube `[-m, m]` used as a search box. -/
noncomputable def integerBox (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- The number of integer triples in the exact finite search box solving
`a*x^2 + b*y^2 + c*z^2 = m`. -/
noncomputable def quadraticCount (a b c m : ℕ) : ℕ :=
  let cube := (integerBox m).product ((integerBox m).product (integerBox m))
  (cube.filter fun t =>
    (a : ℤ) * t.1 ^ 2 + (b : ℤ) * t.2.1 ^ 2 + (c : ℤ) * t.2.2 ^ 2 = (m : ℤ)).card

/-- Tunnell's count criterion for odd `n`. -/
def OddTunnellCriterion (n : ℕ) : Prop :=
  quadraticCount 2 1 8 n = 2 * quadraticCount 2 1 32 n

/-- Tunnell's count criterion for even `n`, with the linked equations evaluated at `n / 2`. -/
def EvenTunnellCriterion (n : ℕ) : Prop :=
  quadraticCount 4 1 8 (n / 2) = 2 * quadraticCount 4 1 32 (n / 2)

/-- The parity-dependent pair of solution-count equations. -/
def TunnellCriterion (n : ℕ) : Prop :=
  if n % 2 = 0 then EvenTunnellCriterion n else OddTunnellCriterion n

/-- A positive squarefree `n` is a congruent number if and only if it satisfies Tunnell's
counting condition. -/
theorem main : ∀ n : ℕ, 0 < n → Squarefree n →
    (IsCongruentNumber n ↔ TunnellCriterion n) := by
  sorry

end OMA.S_oeis_a006991_c2
