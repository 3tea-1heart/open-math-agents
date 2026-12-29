-- corrects: mo-504530
import Mathlib

/-!
# An explicit "easily" computable-and-invertible mapping between permutations?

Source: https://mathoverflow.net/questions/504530
Credit: @yhay81

The trick: a spectator selects `m = 27` cards from a deck of `n = 52` and arranges them face-up in
a row. The assistant turns one of them face-down in place. The magician sees the row with its
`k = m - 1 = 26` face-up cards and announces the face-down card. The question says that a counting
argument shows the trick to be feasible, and asks how the magician and the assistant perform it:
for an actual explicit construction, a formula suitable for a computer version of the trick.

The former edition only asserted that some strategy exists, which the question already knows.
This edition gives a strategy as two short executable definitions, and asserts that it works.

Conventions. The cards are numbered `0, ..., n - 1`, the positions `0, ..., k`, and `m = k + 1`.
A row is an injective map `a : Fin (k + 1) → Fin n`. If the card at position `i` is turned over,
the face-up cards from left to right are `j ↦ a (i.succAbove j)` for `j : Fin k`.

* Assistant: add up the row, reduce modulo `m`, and call the result `r`. Turn over the card that is
  larger than exactly `r` of the other cards in the row.
* Magician: add up the face-up cards and let `q` be the residue modulo `m` of minus this sum. Run
  through the cards that are not on view in increasing order, counting from `0`, and announce
  number `q`.

The statement has three parts.
1. The rule works for the deck of the question, `n = 52` and `m = 27`.
2. The rule works for every `m = k + 1` and every deck with `n ≤ 2 * m - 1` cards (`2 * k + 1`).
3. For every larger deck there is no strategy at all, even if the magician also uses the position
   of the face-down card (as the question allows). So the explicit rule covers every feasible case
   of the trick with one face-down card; for `m = 27` it works up to 53 cards.

The magician of the rule does not need the position of the face-down card.

The argument is our own. It adapts the residue rules known for Fitch Cheney's trick, and for the
digit trick at the end of the question, to the cards lying in the row.
-/

namespace OMA.S_mo_504530_c2

/-- The position of the card to turn over: the card in the row for which the number of smaller
cards in the row is the sum of the row modulo `k + 1`. (For a row of distinct cards there is
always exactly one such position, so the default value `0` is never used.) -/
def assistant {n k : ℕ} (a : Fin (k + 1) → Fin n) : Fin (k + 1) :=
  ((List.finRange (k + 1)).find? fun j =>
    (Finset.univ.filter fun i => a i < a j).card = (∑ i, (a i : ℕ)) % (k + 1)).getD 0

/-- The card to announce when the face-up cards are `v`: the card `c` that is not on view and for
which the number of smaller cards not on view is minus the sum of `v` modulo `k + 1`. The value is
`none` if there is no such card. -/
def magician {n k : ℕ} (v : Fin k → Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun c =>
    (∀ j, v j ≠ c) ∧
      (Finset.univ.filter fun d : Fin n => d < c ∧ ∀ j, v j ≠ d).card =
        (k + 1 - (∑ j, (v j : ℕ)) % (k + 1)) % (k + 1)

/-- The explicit rule performs the trick with 27 of 52 cards, and in general with `k + 1` of `n`
cards whenever `n ≤ 2 * k + 1`; for `n > 2 * k + 1` the trick cannot be performed. -/
theorem main :
    (∀ a : Fin 27 → Fin 52, Function.Injective a →
      magician (fun j : Fin 26 => a ((assistant a).succAbove j)) = some (a (assistant a))) ∧
    (∀ n k : ℕ, n ≤ 2 * k + 1 → ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
      magician (fun j => a ((assistant a).succAbove j)) = some (a (assistant a))) ∧
    (∀ n k : ℕ, 2 * k + 1 < n →
      ¬ ∃ (A : (Fin (k + 1) → Fin n) → Fin (k + 1)) (M : Fin (k + 1) → (Fin k → Fin n) → Fin n),
        ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
          M (A a) (fun j => a ((A a).succAbove j)) = a (A a)) := by
  sorry

end OMA.S_mo_504530_c2
