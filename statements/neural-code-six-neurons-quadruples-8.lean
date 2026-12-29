import Mathlib

/-!
# Is this six-neuron code convex? Code B.2 (8) of the wheels paper

Source: https://arxiv.org/abs/2108.04995
Credit: @eltociear

A. Ruys de Perez, L. F. Matusevich and A. Shiu, "Wheels: A new criterion for non-convexity of neural codes"
(arXiv:2108.04995 v2), Appendix B, Section B.2, code (8); still undecided per arXiv:2510.20323 (Remark 2.33).

Conventions, following Section 2 of the source:
* the neurons 1, ..., 6 of the source are `0, ..., 5` here;
* a realization is a family of open sets `U i` of `ℝ^d` such that a set `σ` of neurons is a codeword exactly when its
  atom `(⋂ i ∈ σ, U i) \ (⋃ j ∉ σ, U j)` is nonempty; the stimulus space is all of `ℝ^d`, which the source allows
  because every code contains the empty codeword (Assumption 2.1 and the remark after the definition);
* a code is convex when it has a realization by convex open sets in some dimension `d`.
-/

namespace OMA.S_neural_code_six_neurons_quadruples_8

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ
/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)
/-- The code of the source: 1234, 1235, 1246, 1256, 1345, 2345, 123, 124, 125, 126, 134, 135, 234, 235, 345, 12, 13, 23, 34, 35, 3 and the empty set, each number lowered by one. -/
def code : Set (Finset (Fin 6)) :=
  ({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2}, {0, 1, 3},
     {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}, {2, 3, 4}, {0, 1}, {0, 2}, {1, 2},
     {2, 3}, {2, 4}, {2}, ∅} : Finset (Finset (Fin 6)))
/-- The code is convex. -/
theorem main : IsConvexCode code := by
  sorry
end OMA.S_neural_code_six_neurons_quadruples_8
