import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H2_R1

/-!
Split H2 by Fintype.card α ≤ 10 vs 10 < Fintype.card α.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), Fintype.card α ≤ 10 → M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (¬ ∃ (A : Finset α) (m : α → ℕ), (∀ a ∈ A, 0 < m a) ∧
      (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, ∑ a ∈ A, m a * Nat.card {p : σ // M.step p a = q} = ∑ a ∈ A, m a) →
    (∀ a b : α, ¬ ∃ w : List α, (∀ c ∈ w, c = a ∨ c = b) ∧ M.IsSynchronizingWord w) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), 10 < Fintype.card α → M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (¬ ∃ (A : Finset α) (m : α → ℕ), (∀ a ∈ A, 0 < m a) ∧
      (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, ∑ a ∈ A, m a * Nat.card {p : σ // M.step p a = q} = ∑ a ∈ A, m a) →
    (∀ a b : α, ¬ ∃ w : List α, (∀ c ∈ w, c = a ∨ c = b) ∧ M.IsSynchronizingWord w) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 α σ _ _ M
  by_cases h : Fintype.card α ≤ 10
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R1_H2_R1
