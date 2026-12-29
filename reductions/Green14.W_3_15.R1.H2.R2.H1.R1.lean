import OMAReductions.R_Green14_W_3_15_R1_H2_R2

/-!
Split H1 by S.card ≤ 10 vs 10 < S.card.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → S ⊆ Finset.range 217 →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → S ⊆ Finset.range 217 →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ x ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d < 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R2.H1 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Green14_W_3_15_R1_H2_R2_H1_R1
