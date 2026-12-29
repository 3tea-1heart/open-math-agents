-- corrects: oeis-a281409
import Mathlib

/-!
# A281409: greedy divisibility triples and eventual linearity

Source: https://oeis.org/A281409

Start from a seed `a 0`. At each step take the least unused positive integer such that in every
triple of consecutive terms one term divides the sum of the two others. The sequence with seed 5
is A281409. The question: for every seed other than 1, 2, 3, 4, 6 and 9, is the sequence not
ultimately linear?

What changed: the original statement read "ultimately linear" as "the difference of two
consecutive terms is eventually constant". The excluded seeds 4 and 9 do not have this property:
their sequences end in a repeated pattern of three steps. Here a sequence is ultimately linear
when, for some period `p ≥ 1` and some `q`, the relation `a (i + p) = a i + q` holds from some
index on. This includes the constant difference (`p = 1`).

`Greedy a seed` determines the sequence `a`, and a next term always exists.
-/

namespace OMA.S_oeis_a281409_c2

def DivisibilityTriple (a b c : ℕ) : Prop :=
  a ∣ b + c ∨ b ∣ a + c ∨ c ∣ a + b

def Admissible (a : ℕ → ℕ) (i x : ℕ) : Prop :=
  0 < x ∧ (∀ j < i, a j ≠ x) ∧
    (2 ≤ i → DivisibilityTriple (a (i - 2)) (a (i - 1)) x)

def Greedy (a : ℕ → ℕ) (seed : ℕ) : Prop :=
  a 0 = seed ∧ ∀ i : ℕ, 0 < i → IsLeast {x | Admissible a i x} (a i)

/-- Outside the six listed seeds the sequence is not ultimately linear, periodic patterns
included. -/
theorem main :
    ∀ seed : ℕ, 0 < seed → seed ∉ ({1, 2, 3, 4, 6, 9} : Finset ℕ) →
      ∃ a : ℕ → ℕ, Greedy a seed ∧
        ¬ ∃ start p q : ℕ, 0 < p ∧ ∀ i ≥ start, a (i + p) = a i + q := by
  sorry

end OMA.S_oeis_a281409_c2
