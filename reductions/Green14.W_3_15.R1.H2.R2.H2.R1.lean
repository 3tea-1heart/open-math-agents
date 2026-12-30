import OMAReductions.R_Green14_W_3_15_R1_H2_R2

/-!
Split H2 at S.card = 10.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → ∀ (x : ℕ), S ⊆ Finset.range 217 → x ∈ S →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ y ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d ≤ 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = y) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 217 → ∃ t : Fin 15, a + t.val * d ∈ S.erase x) →
    (∃ a d : ℕ, 0 < d ∧ a + 14 * d = 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    (¬ ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ (S.erase x) ∧ a + d ∈ (S.erase x) ∧ a + 2 * d ∈ (S.erase x)) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧
      (a = x ∨ a + d = x ∨ a + 2 * d = x)

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (x : ℕ), S ⊆ Finset.range 217 → x ∈ S →
    (∀ a d : ℕ, 0 < d → a + 14 * d ≤ 217 → ∃ t : Fin 15, a + t.val * d ∈ S) →
    (∀ y ∈ S, ∃ a d : ℕ, 0 < d ∧ a + 14 * d ≤ 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = y) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 217 → ∃ t : Fin 15, a + t.val * d ∈ S.erase x) →
    (∃ a d : ℕ, 0 < d ∧ a + 14 * d = 217 ∧
      ∀ t : Fin 15, a + t.val * d ∈ S → a + t.val * d = x) →
    (¬ ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧
      a ∈ (S.erase x) ∧ a + d ∈ (S.erase x) ∧ a + 2 * d ∈ (S.erase x)) →
    ∃ a d : ℕ, 0 < d ∧ a + 2 * d < 217 ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧
      (a = x ∨ a + d = x ∨ a + 2 * d = x)

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R2.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Green14_W_3_15_R1_H2_R2_H2_R1
