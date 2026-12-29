import Mathlib

/-!
# Is a neural code that splits into two convex parts always convex?

Source: https://arxiv.org/abs/2108.04995
Credit: @Qwert-ly

A. Ruys de Perez, L. F. Matusevich and A. Shiu, "Wheels: A new criterion for non-convexity of neural codes"
(arXiv:2108.04995v2), Definition 6.4, Theorem 6.6 and the sentence before it.

Conventions:
* neurons are `Fin n` (the source uses `1, ..., n`);
* a code is a set of subsets of `Fin n`; the empty set is assumed to be a codeword;
* convex open sets realize a code when membership patterns agree with the codewords in every subset;
* a restricted code stays a code on the same `n` neurons, with the neurons outside the subset in no codeword
  (their receptive field is empty), which does not change convexity.
-/

namespace OMA.S_neural_code_decomposable_convexity

/-- The open sets `U 0, ..., U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when
some point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- The restricted code: the codewords of `C` cut down to the neurons of `χ`. -/
def restrict {n : ℕ} (C : Set (Finset (Fin n))) (χ : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {σ | ∃ c ∈ C, σ = c ∩ χ}

/-- A code decomposable by `φ` and the ambient codeword `ψ` is convex when its embedded and ambient codes are. -/
theorem main :
    ∀ (n : ℕ) (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C) (φ ψ : Finset (Fin n)),
      Disjoint φ ψ → φ.Nonempty → φ ≠ Finset.univ → ψ ≠ Finset.univ → ψ ∈ C →
      (∀ c ∈ C, (c ∩ φ).Nonempty → ∃ e ⊆ φ, c = e ∪ ψ) →
      IsConvexCode (restrict C φ) → IsConvexCode (restrict C φᶜ) →
      IsConvexCode C := by
  sorry

end OMA.S_neural_code_decomposable_convexity
