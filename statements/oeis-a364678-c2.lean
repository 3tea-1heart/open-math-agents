-- corrects: oeis-a364678
import Mathlib

/-!
# A364678: does every nonnegative integer appear?

Source: https://oeis.org/A364678
Credit: Sudharsan Rajendiran

`a n` is the largest number of primes that can lie between two consecutive multiples of `n`, as
permitted by divisibility: the largest size of a set of integers strictly between 0 and `n`, all
coprime to `n`, that misses a residue class modulo every prime.

The first question of the page: does every nonnegative integer appear in the sequence
`a 1, a 2, ...`?

What changed: the original statement joined the two questions of the page. The page accepts an
answer to either of them, so this file states the first one alone.

Not covered: the second question, whether for every `n` there are infinitely many `k` with exactly
`a n` primes between `n * k` and `n * (k + 1)`.
-/

namespace OMA.S_oeis_a364678_c2

/-- A finite set of naturals is admissible if it misses some residue class modulo every prime. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ S, x % p ≠ r

/-- A364678(n): the largest size of an admissible set inside (0, n) of residues coprime to n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Ioo 0 n ∧ (∀ x ∈ S, Nat.Coprime x n) ∧
    Admissible S ∧ S.card = k}

/-- Every nonnegative integer appears in the sequence. -/
theorem main :
    ∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a364678_c2
