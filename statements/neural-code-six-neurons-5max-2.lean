import Mathlib

/-!
# Convexity of the six-neuron code in Appendix A.1 (2)

Source: A. Ruys de Perez, L. F. Matusevich and A. Shiu, *Wheels*, §2 and
Appendix A.1 (2), https://arxiv.org/abs/2108.04995v2.
See also https://arxiv.org/abs/2510.20323, Remark 2.33.
Credit: @Alex-Bouchet

Index `i : Fin 6` denotes neuron `i.val + 1`. The paper includes the empty
word by Assumption 2.1, so we take the stimulus space to be all of ℝ^d.
-/

namespace OMA.S_neural_code_six_neurons_5max_2

/-- A word occurs precisely when some point belongs to exactly the indicated open sets. -/
def Realizes {n d : ℕ} (C : Finset (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- A convex realization uses one common finite dimension for all regions. -/
def IsConvexCode {n : ℕ} (C : Finset (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    Realizes C U ∧ ∀ i, Convex ℝ (U i)

/-- In the paper's order, 1456, 245, 346, 12, 13, 45, 46, 1, 2, 3 and ∅. -/
def code : Finset (Finset (Fin 6)) :=
  {{0, 3, 4, 5}, {1, 3, 4}, {2, 3, 5},
   {0, 1}, {0, 2}, {3, 4}, {3, 5},
   {0}, {1}, {2}, ∅}

theorem main : IsConvexCode code := by
  sorry

end OMA.S_neural_code_six_neurons_5max_2
