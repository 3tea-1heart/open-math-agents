import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1

/-!
Split H2 by Fintype.card Q ≤ 10 vs 10 < Fintype.card Q.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), Fintype.card Q ≤ 10 → 9 ≤ Fintype.card Q →
    Fintype.card Q ≤ 10 → M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (b : α) (x y z : Q), ∀ q, M.step q b = x ∨ M.step q b = y ∨ M.step q b = z) →
    ∀ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5 →
    ¬ (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 4 →
      (Fintype.card Q-1)^2 < 7*v.length + 6*Fintype.card Q - 14) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 3 →
      (Fintype.card Q-1)^2 < (2*v.length+Fintype.card Q-2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

set_option maxHeartbeats 1000000 in

def H2 : Prop :=
  ∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q), 10 < Fintype.card Q → 9 ≤ Fintype.card Q →
    Fintype.card Q ≤ 10 → M.IsSynchronizing → (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card Q) →
    (¬ ∃ (b : α) (x y z : Q), ∀ q, M.step q b = x ∨ M.step q b = y ∨ M.step q b = z) →
    ∀ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ 5 →
    ¬ (∃ u : List α, (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2 -
        max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1 ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (u : List α) (P : Finset (Finset Q)) (d : ℕ),
      (Finset.univ.image (fun q => M.evalFrom q u)).card ≤ 4 ∧ P ⊆ Finset.univ.powersetCard 2 ∧
      (∀ S ∈ P, ∃ t : List α, t.length ≤ d ∧ (S.image (fun q => M.evalFrom q t)).card ≤ 1) ∧
      (4*u.length+3*Fintype.card Q-8) + ((Fintype.card Q).choose 2-P.card) + d ≤ (Fintype.card Q-1)^2) →
    ¬ (∃ (e : Fin 5 → Q) (g : Q → Fin 5) (p : List α), Function.Surjective g ∧
      (∀ q, M.step q a = e (g q)) ∧ (∀ i, M.evalFrom (e i) p = e (i+1)) ∧
      1+12*p.length+4*(Fintype.card Q-5+2) ≤ (Fintype.card Q-1)^2) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 4 →
      (Fintype.card Q-1)^2 < 7*v.length + 6*Fintype.card Q - 14) →
    (∀ v : List α, (Finset.univ.image (fun q => M.evalFrom q v)).card ≤ 3 →
      (Fintype.card Q-1)^2 < (2*v.length+Fintype.card Q-2) +
        ((Fintype.card Q).choose 2 - max (Fintype.card Q-5) (2*Fintype.card Q-15)) + 1) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q-1)^2

set_option maxHeartbeats 1000000 in

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 α Q _ _ M
  by_cases h : Fintype.card Q ≤ 10
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3_H1_R1_H2_R1
