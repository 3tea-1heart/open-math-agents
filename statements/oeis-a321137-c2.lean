-- corrects: oeis-a321137
import Mathlib

/-!
# A321137: reduced numbers with multiplicative persistence 11 in base 14

Source: https://oeis.org/A321137

The multiplicative persistence of a number in base 14 is the number of times it must be replaced
by the product of its digits until a single digit remains. The question: are there only finitely
many reduced numbers with persistence 11?

What changed: the original statement claimed the finiteness for every persistence except 2. The
page mentions this only as context. Here the persistence is 11.

A number is reduced when it is the smallest one with its product of base-14 digits.
-/

namespace OMA.S_oeis_a321137_c2

open Function

def digitProduct (n : ℕ) : ℕ :=
  if n = 0 then 0 else (Nat.digits 14 n).prod

/-- A reduced number is the smallest integer with its base-14 digit product. -/
def Reduced (n : ℕ) : Prop :=
  ∀ m : ℕ, digitProduct m = digitProduct n → n ≤ m

def Persistence (n k : ℕ) : Prop :=
  IsLeast {i : ℕ | (digitProduct^[i]) n < 14} k

/-- There are finitely many reduced numbers with persistence 11 in base 14. -/
theorem main :
    {n : ℕ | Reduced n ∧ Persistence n 11}.Finite := by
  sorry

end OMA.S_oeis_a321137_c2
