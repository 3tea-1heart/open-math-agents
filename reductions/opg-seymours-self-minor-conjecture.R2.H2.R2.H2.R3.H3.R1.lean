import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3

/-!
Split H3 by Nat.card A ≤ 10 vs 10 < Nat.card A.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H3_R1

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open CategoryTheory in

def H1 : Prop :=
  ∀ (V A : Type) [Countable V] [Infinite V] [Finite A] (G : SimpleGraph V), Nat.card A ≤ 10 → G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
    ∀ c : V → A, ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x, ∃ y ∈ B x, c x = c y

def H2 : Prop :=
  ∀ (V A : Type) [Countable V] [Infinite V] [Finite A] (G : SimpleGraph V), 10 < Nat.card A → G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ (K : Finset V) (C : G.ComponentCompl K), (C : Set V).Infinite →
      ∃ e : (ℕ → Bool) ↪ G.end, (∀ f, (e f).val (Opposite.op K) = C) ∧
        ∀ F : Finset V, ∃ n : ℕ, ∀ f g : ℕ → Bool, (∀ i < n, f i = g i) →
          (e f).val (Opposite.op F) = (e g).val (Opposite.op F)) →
    ∀ c : V → A, ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x, ∃ y ∈ B x, c x = c y

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3.H3 := by
  intro h1 h2 V A _ _ _ G
  by_cases h : Nat.card A ≤ 10
  · exact h1 V A G h
  · exact h2 V A G (Nat.lt_of_not_ge h)

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R3_H3_R1
