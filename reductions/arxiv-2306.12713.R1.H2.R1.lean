import OMAReductions.R_arxiv_2306_12713_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_arxiv_2306_12713_R1_H2_R1

def H1 : Prop :=
  ∀ (v : ℕ), v ≤ 300 → ∀ (F : SimpleGraph (Fin v)), 6 ≤ v →
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    OMA.S_arxiv_2306_12713.cycleType F ∉
        ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤

def H2 : Prop :=
  ∀ (v : ℕ), 300 < v → ∀ (F : SimpleGraph (Fin v)), 6 ≤ v →
    (∀ x, (F.neighborSet x).ncard = 2) → ¬ F.Connected →
    OMA.S_arxiv_2306_12713.cycleType F ∉
        ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (v % 2 = 1 → M = ⊥) ∧ (v % 2 = 0 → ∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤

theorem main : H1 → H2 → OMA.R_arxiv_2306_12713_R1.H2 := by
  intro h1 h2 v
  by_cases h : v ≤ 300
  · exact h1 v h
  · exact h2 v (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2306_12713_R1_H2_R1
