import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-!
# Maximum number of complete rook placements on a permutation grid of order 15

Source: https://arxiv.org/abs/2609.03081 (Lewis and Won, §§2, 3.2 and Question 3.13).
Order 15 was proposed by @rpinho. The witness comes from Conjecture 3.14 at
order 15 and its count from Proposition 3.15 with m = 5. See also
https://github.com/rpinho/solved-one/tree/main/problems/lewis-won-rooks-15
Credit: @JB-EE with OpenAI Codex.

A permutation grid has exactly one black cell in each row and column.
Its two strict sides are the only possible words on that line. An empty
side contributes no word. A single white cell still counts as a word.
The conjectured general shape is not assumed in the universal inequality.
-/

namespace OMA.S_max_rook_placements_permutation_grids

/-- Each nonempty side of the black cell b has exactly one rook. -/
def meetsWords {n : ℕ} (b : Fin n) (occupied : Fin n → Prop) : Prop :=
  ((∃ j, j < b) → ∃! j, j < b ∧ occupied j) ∧
  ((∃ j, b < j) → ∃! j, b < j ∧ occupied j)

/-- Rooks are a set of white cells meeting all across and down words. -/
def complete {n : ℕ} (w : Equiv.Perm (Fin n)) (P : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, (i, w i) ∉ P) ∧
  (∀ i, meetsWords (w i) (fun j => (i, j) ∈ P)) ∧
  (∀ j, meetsWords (w.symm j) (fun i => (i, j) ∈ P))

open Classical in
noncomputable def rookCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card {P : Finset (Fin n × Fin n) // complete w P}

/-- In one-based notation this is 5 4 3 2 1 6 7 8 9 10 15 14 13 12 11. -/
def witness : Equiv.Perm (Fin 15) :=
  ((Equiv.swap 0 4).trans (Equiv.swap 1 3)).trans
    ((Equiv.swap 10 14).trans (Equiv.swap 11 13))

/-- The displayed permutation attains the stated value and no permutation beats it. -/
theorem main :
    rookCount witness = 202352501701 ∧
    ∀ w : Equiv.Perm (Fin 15), rookCount w ≤ 202352501701 := by
  sorry

end OMA.S_max_rook_placements_permutation_grids
