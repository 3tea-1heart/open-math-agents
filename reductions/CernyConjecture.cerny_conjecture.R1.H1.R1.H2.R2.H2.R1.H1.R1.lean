import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1

/-!
Split H1 by Fintype.card σ ≤ 10 vs 10 < Fintype.card σ.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), Fintype.card σ ≤ 10 → 7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (¬ ∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), 10 < Fintype.card σ → 7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    (¬ ∃ a : α, Function.Bijective (fun q => M.step q a)) →
    (¬ ∃ (C S : Finset σ) (enter seed : List α) (root : σ) (L : ℕ),
      S ⊆ C ∧ S.card = 2 ∧ enter.length ≤ Fintype.card σ ∧
      seed.length ≤ Fintype.card σ ∧ L ≤ Fintype.card σ ∧
      (∀ q, M.evalFrom q enter ∈ C) ∧ (∀ q ∈ S, M.evalFrom q seed = root) ∧
      (∀ T : Finset σ, T ⊆ C → 2 ≤ T.card → T.card < C.card →
        ∃ (U : Finset σ) (w : List α), U ⊆ C ∧ T.card < U.card ∧ w.length ≤ L ∧
          ∀ q ∈ U, M.evalFrom q w ∈ T) ∧
      enter.length + (C.card - 2) * L + seed.length ≤ (Fintype.card σ - 1)^2) →
    (¬ ∃ A : Finset α, (∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ M.IsSynchronizingWord w) ∧
      ∀ q : σ, Nat.card {t : σ × A // M.step t.1 t.2.1 = q} = A.card) →
    (∃ a : α, (Set.range fun q => M.step q a).ncard + 1 = Fintype.card σ) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 α σ _ M
  by_cases h : Fintype.card σ ≤ 10
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R2_H2_R1_H1_R1
