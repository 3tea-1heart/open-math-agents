-- corrects: mo-234939
import Mathlib

/-!
# Finding an "optimal" quotient in a free group: an index bound in the free group case

Source: https://mathoverflow.net/questions/234939 (2016).
Credit: @yhay81

For a free nonabelian group `G` and a finite set `A` of nontrivial elements of `G`, the source
asks: "Is there at least an upper bound for the index of a normal subgroup `H` such that
`A ∩ H = ∅`?" The statement below answers this with an explicit bound: if `L` is the sum of the
reduced word lengths of the elements of `A`, then some normal subgroup of index at most `8 L³`
avoids `A`.

Not treated here: the question whether an efficient algorithm computes a subgroup of minimal index
avoiding `A`, neither for `ℤⁿ` nor for nonabelian free groups. Nor is the bound claimed to be
optimal.

The former edition stated only a remark on `ℤ` from a comment, not a question of the source.

Conventions. The free group is `FreeGroup α`, of any rank (ranks `0` and `1` are included), and
`FreeGroup.norm` is the length of the reduced word. `H.FiniteIndex` is stated because Mathlib gives
infinite index the value `0`. The empty set `A` is excluded; it is avoided by `H = G`, of index `1`.

Argument. An answer on the page gives the bound `n³` for a single word of length `n`, because
`SL(2, p)` has about `p³` elements and satisfies no law of length shorter than `p`. The proof uses
the same groups `SL(2, p)`, with a prime `L < p ≤ 2 L` and one homomorphism for all of `A`.
-/

namespace OMA.S_mo_234939_c2

/-- Every finite nonempty set `A` of nontrivial elements of a free group is avoided by a normal
subgroup of finite index at most `8 L³`, where `L` is the sum of the reduced word lengths of the
elements of `A`. -/
theorem main :
    ∀ (α : Type) [DecidableEq α] (A : Finset (FreeGroup α)), A.Nonempty → (1 : FreeGroup α) ∉ A →
      ∃ H : Subgroup (FreeGroup α), H.Normal ∧ (∀ w ∈ A, w ∉ H) ∧ H.FiniteIndex ∧
        H.index ≤ 8 * (∑ w ∈ A, w.norm) ^ 3 := by
  sorry

end OMA.S_mo_234939_c2
