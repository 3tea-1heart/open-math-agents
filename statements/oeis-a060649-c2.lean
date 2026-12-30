-- corrects: oeis-a060649
import Mathlib

/-!
# A060649: the least k ≡ 3 (mod 4) such that Q(sqrt(-k)) has class number n

Source: https://oeis.org/A060649
Credit: @jsnider3

Let `a(n)` be the least squarefree `k ≡ 3 (mod 4)` such that `Q(sqrt(-k))` has class number `n`, or
0 if there is none. The question is the two conjectures of Jianing Song: `a(n) > 0` for every
`n ≥ 1`, and `a(n) = o(n^2)`.

What changed: the original statement joined them with two further conjectures of the source, which
do not follow from them. Here only the two conjectures of the question are stated.

## Conventions

* `Q(sqrt(-k))` is `AdjoinRoot (X^2 + k)` over `ℚ`, and `h k` is its class number. For `k ≥ 1` the
  polynomial `X^2 + k` is irreducible.
* `a n` is a minimum of natural numbers. It is 0 when there is no such `k`, as in the source, since
  `0 % 4 ≠ 3`.

## Not covered

The comparison with the even discriminants (A344072), and the claim that `a(n) ≡ 7 (mod 8)` for
`n ≥ 2`.
-/

namespace OMA.S_oeis_a060649_c2

open Polynomial

open Classical in
/-- The class number of Q(sqrt(-k)) (and 0 if X^2 + k were reducible, which does not happen for
k >= 1). -/
noncomputable def h (k : ℕ) : ℕ :=
  if hk : Irreducible (X ^ 2 + C (k : ℚ)) then
    have := Fact.mk hk
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ)))
  else 0

/-- A060649 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ h k = n}

/-- `a(n) > 0` for every `n ≥ 1`, and `a(n) = o(n^2)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a060649_c2
