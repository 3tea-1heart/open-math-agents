-- corrects: mo-391668
import Mathlib

/-!
# A guessed variant of the KKM lemma with one set for each permutation

Source: https://mathoverflow.net/questions/391668
Credit: @yhay81

The source asks whether the KKM lemma has an extension with `n!` sets, one for each permutation of
the `n` vertices, and gives a guess in square brackets: if each face is covered by the sets
corresponding to permutations in which its corners appear first, then the sets of some collection
corresponding to a cyclic permutation have a common point. For `n = 3` these collections are
`(123, 231, 312)` and `(132, 321, 213)`. The statement below is this guess, for every `n ≥ 1`.

The former edition did not require the sets to be closed, and its refutation used sets that are not
closed. The KKM lemma, which the source wants to extend, is about closed sets, so closedness is a
hypothesis here.

Conventions. The vertices are the elements of `Fin n`. A permutation `σ` is read as the word
`σ 0, σ 1, ..., σ (n - 1)`. Faces are given by nonempty sets of vertices; the whole simplex is one
of them. A collection corresponding to a cyclic permutation consists of all cyclic shifts of one
word. In the source's list for `n = 3`, the vertices 2 and 3 have the same two sets (123), (132) as
the vertex 1; this is read as a slip, and the general rule quoted above is used for them.

The statement is refuted in the accompanying proof, by six nonempty closed sets for `n = 3`. In that
example the set of the word 123 is the whole triangle, so the vertex conditions as literally printed
in the source hold too.

Not treated: the open-ended question whether some other extension with `n!` sets exists.
-/

namespace OMA.S_mo_391668_c2

/-- The face of the simplex whose corners are the vertices in `s`. -/
def face {n : ℕ} (s : Finset (Fin n)) : Set (stdSimplex ℝ (Fin n)) :=
  {x | ∀ j, j ∉ s → x.val j = 0}

/-- The elements of `s` are the first `s.card` letters of the word `σ 0, σ 1, ...`. -/
def AppearFirst {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ i ∈ s ↔ i.val < s.card

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ A : Equiv.Perm (Fin n) → Set (stdSimplex ℝ (Fin n)),
        (∀ σ, IsClosed (A σ)) →
        (∀ s : Finset (Fin n), s.Nonempty →
          face s ⊆ ⋃ σ ∈ {σ : Equiv.Perm (Fin n) | AppearFirst s σ}, A σ) →
        ∃ σ : Equiv.Perm (Fin n), (⋂ k : ℕ, A (σ * finRotate n ^ k)).Nonempty := by
  sorry

end OMA.S_mo_391668_c2
