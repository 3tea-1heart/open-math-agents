import OMAReductions.R_arxiv_2505_21222_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_arxiv_2505_21222_R1_H2_R1

open OMA.S_arxiv_2505_21222

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (p : Fin n → ℕ) (hn : 2 ≤ n), Nat.card G ≤ 100 → Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : (i : Fin n) → Sylow (p i) G,
      (∀ i, ¬ (P i).toSubgroup.Normal) →
      (n = 2 → ¬ ∀ g : G,
        ∃ a ∈ Subgroup.normalizer ((P ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩).toSubgroup : Set G),
        ∃ b ∈ Subgroup.normalizer ((P ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩).toSubgroup : Set G),
          g = a * b) →
      ¬ ((n ≤ 5 ∨ Group.IsSolvable G) ∧
        ∀ i g, g ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) →
          conjugateIntersection (P i).toSubgroup g = ⊥) →
      ∃ x : G, ∀ (i : Fin n) (g : G),
        ¬ conjugateIntersection (P i).toSubgroup g <
          conjugateIntersection (P i).toSubgroup x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (p : Fin n → ℕ) (hn : 2 ≤ n), 100 < Nat.card G → Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : (i : Fin n) → Sylow (p i) G,
      (∀ i, ¬ (P i).toSubgroup.Normal) →
      (n = 2 → ¬ ∀ g : G,
        ∃ a ∈ Subgroup.normalizer ((P ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩).toSubgroup : Set G),
        ∃ b ∈ Subgroup.normalizer ((P ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩).toSubgroup : Set G),
          g = a * b) →
      ¬ ((n ≤ 5 ∨ Group.IsSolvable G) ∧
        ∀ i g, g ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) →
          conjugateIntersection (P i).toSubgroup g = ⊥) →
      ∃ x : G, ∀ (i : Fin n) (g : G),
        ¬ conjugateIntersection (P i).toSubgroup g <
          conjugateIntersection (P i).toSubgroup x

theorem main : H1 → H2 → OMA.R_arxiv_2505_21222_R1.H2 := by
  intro h1 h2 G _ _ n p hn
  by_cases h : Nat.card G ≤ 100
  · exact h1 G n p hn h
  · exact h2 G n p hn (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2505_21222_R1_H2_R1
