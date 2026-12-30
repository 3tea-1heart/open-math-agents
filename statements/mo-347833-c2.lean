-- corrects: mo-347833
import Mathlib

/-!
# Partitions of unity with arbitrary Lip-constants

Source: https://mathoverflow.net/questions/347833
Credit: @yhay81

The question: `X` is a compact metric space, `f` is a Lipschitz partition of unity subordinate
to an open cover `U`, and the maximum Lipschitz constant in `f` is `L > 0`. Given `c > 0`, can
`f` be altered to a partition of unity which is still subordinate to `U` but has Lipschitz
constant `L / c`?

The former edition stated only a slope bound for two functions on `[-1, 1]`. This edition states
the question for all compact metric spaces and all open covers, and answers it for every `c`:

* for a given `c > 0`, this is possible for all `X`, `U` and `f` if and only if `c ≤ 1`;
* for a single finite open cover `U` (with any `f` as above), it is possible for all `c > 0` if
  and only if some member of `U` is the whole space.

Conventions. `PartitionOfUnity ι X` is Mathlib's locally finite partition of unity on all of `X`,
and `IsSubordinate` means that the closed support of the `i`-th function lies in `U i`; the new
partition uses the same index set, one function for each member of the cover. `IsMaxLip f L` says
that `L` is the least constant which is a Lipschitz constant of every `f i`. The new partition
has Lipschitz constant `K` when each of its functions is `K`-Lipschitz, so `K` is an upper bound.
The index set is arbitrary in the first part and finite in the second.

The posted answer gives a two-set cover of `[-1, 1]` for which the Lipschitz constant cannot be
made arbitrarily small; covers of this kind refute every `c > 1`. The answer also remarks that splitting a function into `N` equal copies lowers the
constant if several functions may belong to one member of the cover; that is not allowed here.
-/

namespace OMA.S_mo_347833_c2

/-- `L` is the maximum Lipschitz constant in the family `f`: every `f i` is `L`-Lipschitz, and no
smaller constant works for all of them. -/
def IsMaxLip {X ι : Type} [MetricSpace X] (f : PartitionOfUnity ι X) (L : NNReal) : Prop :=
  (∀ i, LipschitzWith L (f i)) ∧ ∀ K : NNReal, (∀ i, LipschitzWith K (f i)) → L ≤ K

/-- Some partition of unity subordinate to `U` consists of `K`-Lipschitz functions. -/
def CanAlter {X ι : Type} [MetricSpace X] (U : ι → Set X) (K : NNReal) : Prop :=
  ∃ g : PartitionOfUnity ι X, g.IsSubordinate U ∧ ∀ i, LipschitzWith K (g i)

theorem main :
    (∀ c : NNReal, 0 < c →
      ((∀ (X ι : Type) [MetricSpace X] [CompactSpace X] (U : ι → Set X),
          (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
          ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
            CanAlter U (L / c)) ↔ c ≤ 1)) ∧
    (∀ (X ι : Type) [MetricSpace X] [CompactSpace X] [Finite ι] (U : ι → Set X),
        (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
        ∀ (f : PartitionOfUnity ι X) (L : NNReal), f.IsSubordinate U → IsMaxLip f L → 0 < L →
          ((∀ c : NNReal, 0 < c → CanAlter U (L / c)) ↔ ∃ i, U i = Set.univ)) := by
  sorry

end OMA.S_mo_347833_c2
