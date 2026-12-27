import Mathlib

/-!
# Is this six-neuron code convex? Code B.1 (7) of the wheels paper

Source: https://arxiv.org/abs/2108.04995
Credit: @fak3plastic

Problem: is code (7) of Appendix B.1 of the source, on six neurons, convex?
Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, "Wheels: A new criterion for non-convexity of neural codes",
arXiv:2108.04995 (v2, 14 February 2023), Appendix B.1, code (7).
Choices:
  * the neurons 1, ..., 6 of the source are 0, ..., 5 here;
  * the dimension is any natural number, as in the source;
  * the empty set is a codeword, as in the source (Assumption 2.1).
-/

namespace OMA.S_neural_code_six_neurons_triples_7

/-- The open sets `U 0, ..., U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a
codeword exactly when some point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- The code of the source: 123, 124, 125, 126, 134, 135, 136, 146, 156, 245, 346, 12, 13, 14, 15,
16, 24, 25, 34, 36, 46, 1, 2, 3, 4, 6 and the empty set, each number lowered by one. -/
def code : Set (Finset (Fin 6)) :=
  ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5},
     {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5},
     {0}, {1}, {2}, {3}, {5}, ∅} : Finset (Finset (Fin 6)))

/-- The code is convex. -/
theorem main : IsConvexCode code := by
  sorry

end OMA.S_neural_code_six_neurons_triples_7
