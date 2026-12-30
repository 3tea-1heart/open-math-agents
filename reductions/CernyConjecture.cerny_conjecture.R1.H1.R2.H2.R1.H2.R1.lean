import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1

/-!
Split H2 by Fintype.card σ ≤ 10 vs 10 < Fintype.card σ.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), Fintype.card σ ≤ 10 → 4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∀ a : α, (Set.range fun q => M.step q a).ncard + 2 ≤ Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), 10 < Fintype.card σ → 4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∀ a : α, (Set.range fun q => M.step q a).ncard + 2 ≤ Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 α σ _ M
  by_cases h : Fintype.card σ ≤ 10
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2_H2_R1_H2_R1
