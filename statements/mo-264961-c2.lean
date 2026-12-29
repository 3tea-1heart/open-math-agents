-- corrects: mo-264961
import Mathlib

/-!
# Sequence with upper-bounded distance between same element

Source: https://mathoverflow.net/questions/264961
Credit: @yhay81

For a set `S` of positive integers the source wants an infinite sequence `C` in which each element
of `S` appears infinitely often and in which there are at most `s` elements between two consecutive
occurrences of `s`. It asks: 1) given `S`, how to verify whether such a `C` exists? 2) if such a `C`
exists, does one with a finite period `T` always exist, and what is the minimum period?

The former edition states only the two examples of the source, `{2, 4, 5, 6}` and `{2, 3, 4, 5}`.
This edition treats both questions for every finite `S`.

1) The function `minPeriod` below decides the existence. It is a finite search: it tries the lengths
`T = 1, 2, ..., ∏ (s + 1)` (product over `s` in `S`) and, for each, all words of length `T` over `S`,
read cyclically. The theorem says that a sequence exists if and only if the search succeeds.
2) Yes: if a sequence exists, then a periodic one exists, and the minimum period is the number
returned by `minPeriod`; it is at most `∏ (s + 1)`. No closed formula for it is claimed.

Conventions: `S` is finite, as in the examples (a periodic sequence has only finitely many values);
the terms of `C` are elements of `S`; the sequence is indexed by the natural numbers; a period is a
positive `T` with `C (i + T) = C i` for all `i`.

The answer of Gerhard Paseman to the source proposes a brute force search that ends with a repeated
pattern, which gives a periodic sequence. The proof here also looks for a repetition, that of the
waiting times until the next occurrence of each element of `S`.

The last question of the source, whether this relates to a known problem, is not treated. The answer
of Kevin P. Costello names the pinwheel problem.
-/

namespace OMA.S_mo_264961_c2

/-- `c` is a sequence of elements of `S` in which each element of `S` appears infinitely often and
in which at most `c i` elements lie between two consecutive occurrences `i < j` of the value `c i`. -/
def Feasible (S : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ i, c i ∈ S) ∧ (∀ s ∈ S, {i | c i = s}.Infinite) ∧
    ∀ i j, i < j → c i = c j → (∀ k, i < k → k < j → c k ≠ c i) → (Finset.Ioo i j).card ≤ c i

/-- The word `w` of length `n + 1`, read cyclically, has each `s` in `S` among any `s + 1`
cyclically consecutive letters. -/
def CyclicTest (S : Finset ℕ) (n : ℕ) (w : Fin (n + 1) → ℕ) : Prop :=
  ∀ s ∈ S, ∀ i : Fin (n + 1), ∃ j ∈ Finset.range (s + 1), w (Fin.ofNat (n + 1) (i + j)) = s

instance (S : Finset ℕ) (n : ℕ) (w : Fin (n + 1) → ℕ) : Decidable (CyclicTest S n w) := by
  unfold CyclicTest; infer_instance

/-- The finite search: the first `T` in `1, 2, ..., ∏ (s + 1)` such that some word of length `T` with
letters in `S` passes the cyclic test, and `none` if there is no such `T`. -/
def minPeriod (S : Finset ℕ) : Option ℕ :=
  ((List.range (∏ s ∈ S, (s + 1))).find? fun n =>
    decide (∃ w ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), CyclicTest S n w)).map (· + 1)

theorem main : ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s) →
    ((∃ c, Feasible S c) ↔ (minPeriod S).isSome) ∧
    ((∃ c, Feasible S c) → ∃ T, minPeriod S = some T ∧ T ≤ ∏ s ∈ S, (s + 1) ∧
      IsLeast {T | 0 < T ∧ ∃ c, Feasible S c ∧ Function.Periodic c T} T) := by
  sorry

end OMA.S_mo_264961_c2
