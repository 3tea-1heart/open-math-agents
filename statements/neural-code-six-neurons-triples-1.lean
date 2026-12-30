import Mathlib
/-! OMA: neural code six neurons triples 1 -/
namespace OMA.S_neural_code_six_neurons_triples_1

def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ (∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ)

def IsConvexCode {n : ℕ} (C : Set (Finset (Fin n))) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U ∧ ∀ i, Convex ℝ (U i)

def code : Set (Finset (Fin 6)) :=
  ({{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 4}, {3, 4, 5}, {0, 1}, {0, 2}, {3}, {4}, {5}, ∅} : Finset (Finset (Fin 6)))

theorem main : IsConvexCode code := by
  sorry

end OMA.S_neural_code_six_neurons_triples_1
