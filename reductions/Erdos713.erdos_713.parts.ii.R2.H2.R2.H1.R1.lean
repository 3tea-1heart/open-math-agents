import OMAReductions.R_Erdos713_erdos_713_parts_ii_R2_H2_R2

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R2_H1_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (F : SimpleGraph (Fin r)), 4 ≤ r → F.IsBipartite → (∀ v, F.degree v = 2) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (F : SimpleGraph (Fin r)), 4 ≤ r → F.IsBipartite → (∀ v, F.degree v = 2) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R2.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R2_H1_R1
