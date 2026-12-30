-- corrects: mo-259824
import Mathlib

/-!
# nilpotent permutation groups

Source: https://mathoverflow.net/questions/259824
Credit: @yhay81

The question: `G` is a transitive nilpotent subgroup of the symmetric group `S_n`. What can be said
about the cycle types of elements of `G`? A comment by the asker makes the aim precise: presumably
certain cycle types mean that the group is definitely not nilpotent.

The former edition stated only a side remark of the question (that `G` contains no transposition),
which is false for `S_2`. This edition answers the question about cycle types: it says exactly
which cycle types occur in transitive nilpotent subgroups of `S_n`. All other cycle types show that
a transitive group is not nilpotent.

The answer: a permutation `g` of `n` points lies in some transitive nilpotent subgroup of `S_n` if
and only if there are numbers `c p j`, for each prime `p` dividing `n` and each `j` from `0` to
`a_p`, where `p ^ a_p` is the exact power of `p` dividing `n`, such that
* for each such `p`, the sum over `j` of `c p j * p ^ j` is `p ^ a_p` (so `c p j` is the number of
  cycles of length `p ^ j` of some permutation of `p ^ a_p` points), and
* for each divisor `d` of `n`, the number of cycles of `g` of length `d` is the product over the
  primes `p` dividing `n` of `c p j`, where `p ^ j` is the exact power of `p` dividing `d`.

These conditions leave no room for a cycle whose length does not divide `n`: by the two conditions,
the cycles whose length divides `n` already contain `n` points.

Conventions: `S_n` is the group of permutations of `Fin n`, with `n` positive. Transitive means that
every point is sent to every point by some element of the subgroup. `g.partition.parts` is the
multiset of the lengths of all cycles of `g`, where a fixed point is a cycle of length `1`.
`n.factorization p` is the exponent of `p` in `n`.

Not stated here: what the cycle types of several elements show together, and how many random
elements a test for nilpotency needs (both come up only in the comments).
-/

namespace OMA.S_mo_259824_c2

/-- The cycle types of the elements of transitive nilpotent subgroups of `S_n`. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin n),
      (∃ G : Subgroup (Equiv.Perm (Fin n)),
          (∀ a b : Fin n, ∃ h ∈ G, h a = b) ∧ Group.IsNilpotent G ∧ g ∈ G) ↔
      ∃ c : ℕ → ℕ → ℕ,
        (∀ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p) ∧
        (∀ d ∈ n.divisors,
          g.partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p)) := by
  sorry

end OMA.S_mo_259824_c2
