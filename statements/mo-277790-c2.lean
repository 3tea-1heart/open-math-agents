-- corrects: mo-277790
import Mathlib

/-!
# Longest string with all substrings of length m distinct

Source: https://mathoverflow.net/questions/277790
Credit: @yhay81

The source asks two questions about an alphabet `A` with `|A| = n` and a substring length `m`: what is
the longest string in which all (contiguous) substrings of length `m` are different, and is there an
algorithm to get such a longest string? The former edition covers only binary examples with
`m = 2` and `m = 3` and says that the general question is not formalized.

This edition treats both questions, for every nonempty finite alphabet and every `m ≥ 1`.
1. The greatest length is `n ^ m + m - 1`. A comment by Emil Jeřábek gives this value, derives it from
   the existence of De Bruijn sequences, and remarks that the bound `n ^ m + 1` in the question is
   apparently a miscount.
2. The function `greedy` computes a string of that length with the wanted property, over the alphabet
   `0, ..., n - 1`. It starts with `m - 1` zeros and then, `n ^ m` times, writes in front of the string
   the largest letter for which the new first `m` letters do not yet occur as a substring (it would
   leave the string unchanged if there were no such letter). Greedy constructions of this
   kind are known for De Bruijn sequences.
The remark in the source that this looks related to cyclic Gray codes is not treated.
-/

namespace OMA.S_mo_277790_c2

/-- All contiguous substrings of length `m` of `s` are different: if the substrings of length `m` that
start at the positions `i` and `j` are equal, then `i = j`. -/
def UniqueSubstrings {A : Type*} (m : ℕ) (s : List A) : Prop :=
  ∀ i j : ℕ, i + m ≤ s.length → j + m ≤ s.length →
    (s.drop i).take m = (s.drop j).take m → i = j

/-- One step of the algorithm: write in front of `s` the largest letter `a` such that the first `m`
letters of `a :: s` do not occur as a contiguous substring (`<:+:`) of `s`, if there is one. -/
def greedyStep {n : ℕ} (m : ℕ) (s : List (Fin n)) : List (Fin n) :=
  match (List.finRange n).reverse.find? (fun a => ¬ (a :: s).take m <:+: s) with
  | some a => a :: s
  | none => s

/-- The algorithm: start with `m - 1` zeros and perform `n ^ m` steps. -/
def greedy (n m : ℕ) [NeZero n] : List (Fin n) :=
  (greedyStep m)^[n ^ m] (List.replicate (m - 1) 0)

theorem main :
    (∀ (A : Type) [Fintype A] [Nonempty A] (m : ℕ), 1 ≤ m →
      IsGreatest {l : ℕ | ∃ s : List A, s.length = l ∧ UniqueSubstrings m s}
        (Fintype.card A ^ m + m - 1)) ∧
    (∀ (n m : ℕ) [NeZero n], 1 ≤ m →
      UniqueSubstrings m (greedy n m) ∧ (greedy n m).length = n ^ m + m - 1) := by
  sorry

end OMA.S_mo_277790_c2
