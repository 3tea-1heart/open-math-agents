import OMAReductions.R_arxiv_2306_12713_R1_H2_R1_H2_R1

/-!
Refine H2 at v = 600.
-/

namespace OMA.R_arxiv_2306_12713_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ v : ℕ, 300 < v → v ≤ 600 → v % 2 = 0 → ∀ F : SimpleGraph (Fin v),
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    (¬ ∀ x, ∃ y, x ≠ y ∧ F.neighborSet x = F.neighborSet y) →
    ∃ (r : Fin v) (f : Fin ((v - 3) / 2) → {x : Fin v // x ≠ r} ↪ Fin v),
      ∀ x : {x : Fin v // x ≠ r},
        ({y : {x : Fin v // x ≠ r} | x ≠ y ∧ ¬ F.Adj x y ∧
          ¬ ∃ i, F.Adj (f i x) (f i y)} : Set _).ncard ≤ 1

def H2 : Prop :=
  ∀ v : ℕ, 600 < v → v % 2 = 0 → ∀ F : SimpleGraph (Fin v),
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    (¬ ∀ x, ∃ y, x ≠ y ∧ F.neighborSet x = F.neighborSet y) →
    ∃ (r : Fin v) (f : Fin ((v - 3) / 2) → {x : Fin v // x ≠ r} ↪ Fin v),
      ∀ x : {x : Fin v // x ≠ r},
        ({y : {x : Fin v // x ≠ r} | x ≠ y ∧ ¬ F.Adj x y ∧
          ¬ ∃ i, F.Adj (f i x) (f i y)} : Set _).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_arxiv_2306_12713_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 v hlo
  by_cases h : v ≤ 600
  · exact h1 v hlo h
  · exact h2 v (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2306_12713_R1_H2_R1_H2_R1_H2_R1
