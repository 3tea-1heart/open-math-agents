-- corrects: mo-71022
import Mathlib

/-!
# The number of entangled permutations of a multiset

Source: https://mathoverflow.net/questions/71022 (asked by Gejza Jenča)
Credit: @yhay81

Let `M` be a finite multiset. An `M`-word is a permutation of `M`, and it is entangled if it is not a
concatenation `u.v` of two nonempty words with disjoint sets of letters. The question: given `M`, how
many entangled `M`-words are there? The asker knows a `horrible-looking formula` and hopes for a nice
answer, `maybe in a form of a generating function of some sort`.

The former edition only stated which of the four example words of the question are entangled. This
edition states the count, for every nonempty multiset `M`, in two forms.

1. Generating function. Take one variable `x_i` for each letter `i` and put
   `T = ∑_S t(S) ∏_{i ∈ S} x_i`, where `S` runs over all sets of letters of `M` and `t(S)` is the
   multinomial coefficient that counts all words on the part of `M` with letters in `S`. For every
   nonempty set `S` of letters of `M`, the number of entangled words on that part is the coefficient of
   `∏_{i ∈ S} x_i` in the power series `1 - 1 / T`. For `S` the set of all letters this is the
   number for `M` itself. Only these squarefree coefficients are described.
2. Closed formula. With `m` distinct letters in `M`, the number is the sum over `k = 1, ..., m` of
   `(-1)^(k+1)` times the sum, over all surjections `f` from the letters onto `k` blocks, of the product
   over the blocks of the multinomial coefficients of the multiplicities in the block.

Conventions: words are lists, and the letters may come from any type. The empty multiset is excluded.
The constant coefficient of `T` is `1`, so `1 / T` is a true inverse.
Not stated separately: the reformulation by lattice paths at the end of the question, and the question
of mhum in a comment whether the formula simplifies when all multiplicities are equal.
In the comments Gejza Jenča says that the formula known to him comes from Moebius inversion over set
partitions, and Tony Huynh suggests inclusion/exclusion; form 2 is a formula of this kind.
-/

namespace OMA.S_mo_71022_c2

/-- `w` is entangled: it is not a concatenation of two nonempty words with disjoint letter sets. -/
def Entangled {α : Type} (w : List α) : Prop :=
  ¬ ∃ u v : List α, u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧ List.Disjoint u v

/-- The number of entangled `M`-words, that is, of entangled lists that are permutations of `M`. -/
noncomputable def numEntangled {α : Type} (M : Multiset α) : ℕ :=
  Set.ncard {w : List α | (w : Multiset α) = M ∧ Entangled w}

/-- The series `T`: the sum over all sets `S` of letters of `M` of the multinomial coefficient of the
multiplicities of the letters in `S`, times the product of the variables of the letters in `S`. -/
noncomputable def wordSeries {α : Type} [DecidableEq α] (M : Multiset α) : MvPowerSeries α ℚ :=
  ∑ S ∈ M.toFinset.powerset,
    (Nat.multinomial S (fun i => M.count i) : ℚ) • ∏ i ∈ S, MvPowerSeries.X i

theorem main : ∀ (α : Type) [DecidableEq α] (M : Multiset α), M ≠ 0 →
    (∀ S ⊆ M.toFinset, S.Nonempty →
      (numEntangled (M.filter (fun i => i ∈ S)) : ℚ) =
        MvPowerSeries.coeff (∑ i ∈ S, Finsupp.single i 1) (1 - (wordSeries M)⁻¹)) ∧
    (numEntangled M : ℤ) =
      ∑ k ∈ Finset.Icc 1 M.toFinset.card, (-1 : ℤ) ^ (k + 1) *
        ∑ f : M.toFinset → Fin k with Function.Surjective f,
          ∏ j : Fin k, (Nat.multinomial {i | f i = j} (fun i => M.count (i : α)) : ℤ) := by
  sorry

end OMA.S_mo_71022_c2
