import OMAReductions.R_arxiv_2312_15956_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_arxiv_2312_15956_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ {v m : ℕ}, v ≤ 300 → ∀ (left right : Fin m → Fin v),
    2 ≤ m → (∀ e, left e ≠ right e) →
    ∀ k : ℕ, m ≤ k →
      ¬ ((∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
          left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) ∨
        (∃ (c : Fin v) (leaf : Fin m ↪ Fin v),
          (∀ e, leaf e ≠ c) ∧
          ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))) →
      ∃ density : ℝ, IsAlgebraic ℚ density ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
              ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                  ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
              ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
          Filter.atTop (nhds density)

def H2 : Prop :=
  ∀ {v m : ℕ}, 300 < v → ∀ (left right : Fin m → Fin v),
    2 ≤ m → (∀ e, left e ≠ right e) →
    ∀ k : ℕ, m ≤ k →
      ¬ ((∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
          left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) ∨
        (∃ (c : Fin v) (leaf : Fin m ↪ Fin v),
          (∀ e, leaf e ≠ c) ∧
          ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))) →
      ∃ density : ℝ, IsAlgebraic ℚ density ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
              ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                  ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
              ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
          Filter.atTop (nhds density)

theorem main : H1 → H2 → OMA.R_arxiv_2312_15956_R1.H2 := by
  intro h1 h2 v m
  by_cases h : v ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2312_15956_R1_H2_R1
