-- corrects: oeis-a331921
import Mathlib

/-!
# OEIS A331921: iterated automorphism groups of cyclic groups stabilize

Source: https://oeis.org/A331921
Credit: Sudharsan Rajendiran

A331921(n) is the number of iterations of the map `G ↦ Aut(G)`, starting from the cyclic group
`C_n`, needed to reach stability, or `-1` if the iteration never stabilizes. The question (conjecture
of Sébastien Palcoux, Feb 2020): for every `n ≥ 1`, does the sequence reach a group `G` with
`Aut(G)` isomorphic to `G`?

What changed: the original statement was that the sequence is eventually periodic up to isomorphism,
with any period. The page asks for a group isomorphic to its own automorphism group, that is, for
period 1.

Conventions: offset 1; `C_n` is `Multiplicative (ZMod n)` for `n ≥ 1`; `Aut(G)` is Mathlib's
`MulAut G`. The tower is a sequence of groups packaged as `Σ G : Type, Group G`.
-/

namespace OMA.S_oeis_a331921_c2

/-- The iterated automorphism groups `Aut^k(C_n)`, `k = 0, 1, 2, ...`. -/
def tower (n : ℕ) : ℕ → Σ G : Type, Group G
  | 0 => ⟨Multiplicative (ZMod n), inferInstance⟩
  | k + 1 =>
    letI := (tower n k).2
    ⟨MulAut (tower n k).1, inferInstance⟩

/-- Two packaged groups are isomorphic. -/
def Iso (X Y : Σ G : Type, Group G) : Prop :=
  letI := X.2
  letI := Y.2
  Nonempty (X.1 ≃* Y.1)

/-- The iteration reaches a group isomorphic to its automorphism group. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, Iso (tower n (m + 1)) (tower n m) := by
  sorry

end OMA.S_oeis_a331921_c2
