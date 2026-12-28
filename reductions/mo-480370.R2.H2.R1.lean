import OMAReductions.R_mo_480370_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_480370_R2_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ¬ (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    (∀ x : Fin m, ∃ A ∈ F, x ∉ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ¬ (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    (∀ x : Fin m, ∃ A ∈ F, x ∉ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card

theorem main : H1 → H2 → OMA.R_mo_480370_R2.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_480370_R2_H2_R1
