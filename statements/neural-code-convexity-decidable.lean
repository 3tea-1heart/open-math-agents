/-
DRAFT. It compiles with Lean 4.33.1 and Mathlib 0df444a360 (checked with the imports narrowed to the modules it uses);
that it says exactly what the problem says still has to be reviewed. It is a working text for whoever sends
statements/neural-code-convexity-decidable.lean, not a statement of the site.

Problem: is there an algorithm that decides whether a neural code is convex?
Source: A. Kunin, C. Lienkaemper and Z. Rosen, "Oriented Matroids and Combinatorial Neural Codes",
arXiv:2002.03542 (v2, 10 November 2022).

Choices made here:
  * a code is given to the algorithm as a number n and a list of lists of numbers below n; other numbers are ignored;
  * the empty codeword is always added: the problem asks only about codes that hold the empty set, while the source also
    allows codes without it;
  * "algorithm" is Mathlib's `ComputablePred`.
-/
import Mathlib

namespace OMA.S_neural_code_convexity_decidable

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a codeword exactly when some
point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code is convex: some dimension has convex open sets that realize it. -/
def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- The code on `n` neurons written as a list of lists of numbers. -/
def codeOf (n : ℕ) (L : List (List ℕ)) : Set (Finset (Fin n)) :=
  {σ | σ = ∅ ∨ ∃ l ∈ L, σ = Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ l)}

/-- Convexity of a neural code is decidable. -/
theorem main : ComputablePred (fun p : ℕ × List (List ℕ) => IsConvexCode (codeOf p.1 p.2)) := by
  sorry

end OMA.S_neural_code_convexity_decidable