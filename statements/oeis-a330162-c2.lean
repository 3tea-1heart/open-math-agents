-- corrects: oeis-a330162
import Mathlib

/-!
# A330162: smallest split prime of an imaginary quadratic field

Source: https://oeis.org/A330162
Credit: Sudharsan Rajendiran

For a fundamental discriminant `-d < 0` let `b d` be the smallest prime `p` with Kronecker symbol
`(-d / p) = 1`. The two questions: is `b d < √(d / 4)` for all `d > 5460`, and is
`b d < (d / 4) ^ (1 / 3)` for all `d > 1154008`?

What changed: the original statement gave the number and the largest element of the set of the `d`
between the two bounds. It says nothing about a `d` that violates the first bound.

Each question can be answered separately: the first conjunct is the first bound, the second one is
the second bound.

## Conventions

* `-d` is a fundamental discriminant when `d ≡ 3 (mod 4)` is squarefree, or `d = 4 m` with `m`
  squarefree and `m ≡ 1` or `2 (mod 4)`.
* The bounds are written without roots: `4 * b ^ 2 < d` and `4 * b ^ 3 < d`.
-/

namespace OMA.S_oeis_a330162_c2

/-- `-d` is an (imaginary) fundamental discriminant. -/
def IsFundNeg (d : ℕ) : Prop :=
  (d % 4 = 3 ∧ Squarefree d) ∨ (d % 4 = 0 ∧ ((d / 4) % 4 = 1 ∨ (d / 4) % 4 = 2) ∧ Squarefree (d / 4))

/-- The prime `p` splits for the discriminant `D`: Kronecker symbol `(D/p) = 1`. -/
def Splits (D : ℤ) (p : ℕ) : Prop :=
  if p = 2 then D % 8 = 1 else jacobiSym D p = 1

/-- `b(-d)`: the smallest prime `p` with Kronecker symbol `(-d/p) = 1`. -/
noncomputable def b (d : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ Splits (-(d : ℤ)) p}

/-- The two bounds of the page. -/
theorem main :
    (∀ d : ℕ, 5460 < d → IsFundNeg d → 4 * b d ^ 2 < d) ∧
    (∀ d : ℕ, 1154008 < d → IsFundNeg d → 4 * b d ^ 3 < d) := by
  sorry

end OMA.S_oeis_a330162_c2
