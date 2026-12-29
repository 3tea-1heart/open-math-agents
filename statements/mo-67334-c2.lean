-- corrects: mo-67334
import Mathlib

/-!
# An optimal lottery wheel that is not partitioned

Source: https://mathoverflow.net/questions/67334
Credit: @yhay81

The source defines a `(v, k, [j, 2])` lottery wheel as a set of `v` points with a family of blocks,
each with at most `k` points, such that out of every `j` points at least one pair lies in a common
block. A wheel is optimal if no `(v, k, [j, 2])` wheel has fewer blocks and no point can be deleted
from a single block so that the reduced family is still such a wheel. A wheel is partitioned if its
points can be split into at most `j - 1` (but at least `2`) classes such that, for each class,
(1) every pair of points of the class is covered by a block, and
(2) the blocks restricted to the class form an optimal `(v_i, k, 2)` covering design, up to merging
deficient blocks.

The source then poses two questions:
(a) are there non-trivial `v, k, j` with an optimal `(v, k, [j, 2])` wheel that is not partitioned?
(b) are there non-trivial `v, k, j` such that no optimal `(v, k, [j, 2])` wheel is partitioned?

The theorem below answers question (a): yes, for `v = 19`, `k = 7`, `j = 3`. It gives an optimal
wheel whose points cannot even be split into at most `j - 1 = 2` classes satisfying requirement (1).
Requirement (2), which the source words loosely, is therefore not needed: whatever its exact
reading, a partitioned wheel satisfies (1), so the wheel here is not partitioned. The same holds for
the source's alternate description of partitioned wheels, since the modifications allowed there keep
all pairs inside a class covered. The number of classes is only bounded above here (a single class
is allowed too), which again makes the negation stronger.

The source does not define `non-trivial`. The parameters here are not in an evidently degenerate
range: `2 < j < v`, `2 < k < v`, and `v > (j - 1) k`, so that `j - 1` disjoint blocks do not suffice.

Question (b), which asks for more, is not stated or answered here; the theorem does not say whether
some other optimal `(19, 7, [3, 2])` wheel is partitioned.

The former edition stated only the source's introductory illustration, an `(8, 5, 2)` covering
design one of whose blocks can be shrunk; its theorem did not involve lottery wheels, and it said
that the question about them was not stated. The example used in the proof of the present edition
and the proof of its optimality are our own.
-/

namespace OMA.S_mo_67334_c2

/-- `B` is a `(v, k, [j, 2])` lottery wheel on the points `Fin v`: every block has at most `k`
points, and every set of `j` points has at least two points in a common block. -/
def IsWheel (v k j : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card ≤ k) ∧
    ∀ J : Finset (Fin v), J.card = j → ∃ b ∈ B, 2 ≤ (J ∩ b).card

/-- `B` is an optimal wheel: it is a wheel, no wheel with the same parameters has fewer blocks, and
deleting any point `p` from any single block `b` of `B` leaves a family that is not a wheel. -/
def IsOptimal (v k j : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  IsWheel v k j B ∧
    (∀ B' : Finset (Finset (Fin v)), IsWheel v k j B' → B.card ≤ B'.card) ∧
    ∀ b ∈ B, ∀ p ∈ b, ¬ IsWheel v k j (insert (b.erase p) (B.erase b))

/-- The first requirement for a partitioned wheel: the points can be split into at most `j - 1`
classes (the fibres of `c`) such that any two points of the same class lie in a common block. -/
def ClassesCovered (v j : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  ∃ c : Fin v → Fin (j - 1), ∀ x y : Fin v, x ≠ y → c x = c y → ∃ b ∈ B, x ∈ b ∧ y ∈ b

/-- There is an optimal `(19, 7, [3, 2])` lottery wheel that is not partitioned: its points cannot
be split into at most two classes with all pairs inside each class covered. -/
theorem main :
    ∃ B : Finset (Finset (Fin 19)), IsOptimal 19 7 3 B ∧ ¬ ClassesCovered 19 3 B := by
  sorry

end OMA.S_mo_67334_c2
