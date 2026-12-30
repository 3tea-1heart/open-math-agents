-- corrects: oeis-a023189
import Mathlib

/-!
# A023189: every admissible prime pattern occurs infinitely often

Source: https://oeis.org/A023189
Credit: @SantaDemolisher

A pattern of width `w = 2 n - 1` is a word in the letters p (prime) and c (composite) that begins
and ends with p. It is stored as the set of the zero-based positions of its letters p. All other
positions are letters c. The pattern is admissible when, for every prime `q`, the positions of its
letters p leave out at least one residue class modulo `q`. The question: for every `n ≥ 1`, does
every admissible pattern of width `2 n - 1` occur infinitely often?

What changed: the original statement covered only the table of the source, for `n` from 1 to 7. The
page asks for every `n ≥ 1`.

Starting at an integer at least 2 makes every nonprime position composite. The converse, that a
pattern which is not admissible occurs only finitely often, is known.
-/

namespace OMA.S_oeis_a023189_c2

/-- `p` is a pattern of width `w`: it begins and ends with a prime. -/
def IsPattern (w : ℕ) (p : Finset ℕ) : Prop :=
  p ⊆ Finset.range w ∧ 0 ∈ p ∧ w - 1 ∈ p

/-- For every prime `q` the positions in `p` leave out a residue class modulo `q`. -/
def Admissible (p : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℕ, r < q ∧ ∀ i ∈ p, i % q ≠ r

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : Finset ℕ,
    IsPattern (2 * n - 1) p → Admissible p →
      {a : ℕ | 2 ≤ a ∧ ∀ i < 2 * n - 1, (a + i).Prime ↔ i ∈ p}.Infinite := by
  sorry

end OMA.S_oeis_a023189_c2
