import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1

/-!
Split H2 by Fintype.card Q ≤ 10 vs 10 < Fintype.card Q.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1_H2_R1

open Finset Matrix

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), Fintype.card Q ≤ 10 → 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ a : α, 6 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    (¬ ∃ b : α, ∀ x y : Q, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 10 < Fintype.card Q → 7 ≤ Fintype.card Q →
    M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (∀ a : α, 6 ≤ (Finset.univ.image (fun q => M.step q a)).card) →
    (¬ ∃ b : α, ∀ x y : Q, ∃ k : ℕ, (fun q => M.step q b)^[k] x = y) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 α Q _ _ M
  by_cases h : Fintype.card Q ≤ 10
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H2_R1_H2_R1
