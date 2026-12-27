import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R11

/-!
Split H1 by q.natDegree ≤ 3 vs 3 < q.natDegree.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ¬ ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool), q.natDegree ≤ 3 ∧ (IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R (x, w) = true) ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → Bool),
        IsPolyTime f ∧ IsPolyTime g ∧ ∀ x w : List Bool, R (f x, w) = true → g (x, w) = L x)

def H2 : Prop :=
  ¬ ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool), 3 < q.natDegree ∧ (IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R (x, w) = true) ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → Bool),
        IsPolyTime f ∧ IsPolyTime g ∧ ∀ x w : List Bool, R (f x, w) = true → g (x, w) = L x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R11.H1 := by
  intro h1 h2 ⟨q, R, hS⟩
  by_cases hd : q.natDegree ≤ 3
  · exact h1 ⟨q, R, hd, hS⟩
  · exact h2 ⟨q, R, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R11_H1_R1
