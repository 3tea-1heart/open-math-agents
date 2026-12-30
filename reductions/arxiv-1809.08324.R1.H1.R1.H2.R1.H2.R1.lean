import OMAReductions.R_arxiv_1809_08324_R1_H1_R1_H2_R1

/-!
Split H2 at α = 0.
-/

namespace OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ α β : ℝ, α ≤ 0 → 1 / 4 < α → α < 1 / 3 → 0 < β → α + β ≤ 1 / 2 → 1 < 3 * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

def H2 : Prop :=
  ∀ α β : ℝ, 0 < α → 1 / 4 < α → α < 1 / 3 → 0 < β → α + β ≤ 1 / 2 → 1 < 3 * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 α β
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α β hle
  · exact h2 α β hgt

end OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1_H2_R1
