-- corrects: oeis-a102842
import Mathlib

/-!
# A102842: infinitely many runs of six non-insipid degrees

Source: https://oeis.org/A102842

An integer `n` is insipid if the only primitive subgroups of the symmetric group `S_n` are `A_n` and
`S_n`. The question: are there infinitely many runs of 6 consecutive positive integers none of which
is insipid?

What changed: the original statement was about runs of 5, a weaker claim that the source calls
plausible. The question asks for runs of 6.

`NonInsipid n` says that some subgroup of the permutations of `n` points, other than the alternating
group and the full group, acts primitively.

## Not covered

Runs of 5, and the search for long runs.
-/

namespace OMA.S_oeis_a102842_c2

/-- Some subgroup of `S_n` other than `A_n` and `S_n` is primitive. -/
def NonInsipid (n : ℕ) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin n)),
    MulAction.IsPreprimitive G (Fin n) ∧
      G ≠ alternatingGroup (Fin n) ∧ G ≠ ⊤

/-- For infinitely many `n`, none of `n, n + 1, ..., n + 5` is insipid. -/
theorem main :
    {n : ℕ | 0 < n ∧ ∀ j : Fin 6, NonInsipid (n + j.val)}.Infinite := by
  sorry

end OMA.S_oeis_a102842_c2
