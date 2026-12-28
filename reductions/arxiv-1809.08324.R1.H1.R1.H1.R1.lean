import OMAReductions.R_arxiv_1809_08324_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_arxiv_1809_08324_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (R : V → V → Prop) [DecidableRel R], Fintype.card V ≤ 10 → (∀ a b, R a b → ¬ R b a) →
    (∀ a, (Fintype.card V : ℝ) / 3 ≤ (univ.filter (R a)).card) →
    ∃ a b c : V, R a b ∧ R b c ∧ R c a

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (R : V → V → Prop) [DecidableRel R], 10 < Fintype.card V → (∀ a b, R a b → ¬ R b a) →
    (∀ a, (Fintype.card V : ℝ) / 3 ≤ (univ.filter (R a)).card) →
    ∃ a b c : V, R a b ∧ R b c ∧ R c a

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ R _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V R h
  · exact h2 V R (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1809_08324_R1_H1_R1_H1_R1
