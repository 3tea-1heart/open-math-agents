-- corrects: mo-219521
import Mathlib

/-!
# De Bruijn sequence inside De Bruijn sequence

Source: https://mathoverflow.net/questions/219521
Credit: @yhay81

The source asks for the slowest growing sequence `n₁, n₂, …` for which there is a binary sequence
`b₁ b₂ …` such that, for every `i`, the prefix `b₁ … b_{2 ^ nᵢ}` is a binary De Bruijn sequence of
index `nᵢ`, that is, a circular word in which each binary `nᵢ`-tuple occurs exactly once.

The former edition only treated the indices `1, 2, 3` and `1, 2, 4`. Here the whole sequence is
determined: the answer is `1, 2, 4, 6, 8, …`. It is admissible, and every admissible sequence is
at least as large in every term.

That a binary De Bruijn sequence of index `n` extends to one of index `n + 2` is a theorem of
V. Becher and P. A. Heiber (On extending de Bruijn sequences, Inform. Process. Lett. 111 (2011),
930–932). Consecutive indices `n, n + 1` can occur (`01` and `0110`), but at most once in a sequence.

Conventions: `b` and `n` are indexed from `0`, so the answer is `n 0 = 1` and `n i = 2 * i` for
`i ≥ 1`. The indices are positive and strictly increasing (a constant sequence of indices is not
meant). `IsLeast` refers to the termwise order on `ℕ → ℕ`.
-/

namespace OMA.S_mo_219521_c2

/-- The first `2 ^ n` terms of `b`, read as a circular word, form a binary De Bruijn sequence of
index `n`: each binary `n`-tuple `u` occurs at exactly one of the `2 ^ n` cyclic positions. -/
def IsDeBruijn (n : ℕ) (b : ℕ → Bool) : Prop :=
  ∀ u : Fin n → Bool, ∃! i : Fin (2 ^ n), ∀ j : Fin n, b ((i.val + j.val) % 2 ^ n) = u j

/-- The strictly increasing sequences of positive indices for which one infinite binary sequence
has a De Bruijn prefix of each index. -/
def Admissible : Set (ℕ → ℕ) :=
  {n | StrictMono n ∧ (∀ i, 0 < n i) ∧ ∃ b : ℕ → Bool, ∀ i, IsDeBruijn (n i) b}

theorem main : IsLeast Admissible (fun i => if i = 0 then 1 else 2 * i) := by
  sorry

end OMA.S_mo_219521_c2
