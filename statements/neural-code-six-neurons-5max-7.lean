/-
DRAFT. It compiles with Lean 4.33.1 and Mathlib 0df444a360 (checked with the imports narrowed to the modules it uses);
that it says exactly what the problem says still has to be reviewed. It is a working text for whoever sends
statements/neural-code-six-neurons-5max-7.lean, not a statement of the site.

Problem: is code (7) of Appendix A.1 of the source, on six neurons, convex?
Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, "Wheels: A new criterion for non-convexity of neural codes",
arXiv:2108.04995 (v2, 14 February 2023), Appendix A.1, code (7).
Also arXiv:2510.20323 (v1, 23 October 2025), Remark 2.33.

Choices made here:
  * the neurons 1, …, 6 of the source are 0, …, 5 here;
  * the dimension is any natural number, as in the source;
  * the empty set is a codeword, as in the source (its Assumption 2.1).
-/
import Mathlib

namespace OMA.S_neural_code_six_neurons_5max_7

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- The code of the source: 2356, 134, 135, 246, 12, 13, 26, 35, 1, 2, 4 and the empty set, each number lowered by one. -/
def code : Set (Finset (Fin 6)) :=
  ({{1, 2, 4, 5}, {0, 2, 3}, {0, 2, 4}, {1, 3, 5}, {0, 1}, {0, 2}, {1, 5}, {2, 4}, {0}, {1}, {3}, ∅} : Finset (Finset (Fin 6)))

/-- The code is convex. -/
theorem main : IsConvexCode code := by
  sorry

end OMA.S_neural_code_six_neurons_5max_7
