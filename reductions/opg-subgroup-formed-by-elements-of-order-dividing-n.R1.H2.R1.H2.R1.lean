import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Fintype.card G ≤ 10 → 0 < n → n ∣ Fintype.card G →
    (¬ ∃ (L : Subgroup G) (K : Subgroup L) (p a : ℕ),
      K.Normal ∧ p.Prime ∧ n = p ^ (a + 1) * Nat.card K ∧ n ∣ Nat.card L) →
    {x : G | x ^ n = 1}.ncard = n →
    (∃ a b : G, a * b ≠ b * a) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 10 < Fintype.card G → 0 < n → n ∣ Fintype.card G →
    (¬ ∃ (L : Subgroup G) (K : Subgroup L) (p a : ℕ),
      K.Normal ∧ p.Prime ∧ n = p ^ (a + 1) * Nat.card K ∧ n ∣ Nat.card L) →
    {x : G | x ^ n = 1}.ncard = n →
    (∃ a b : G, a * b ≠ b * a) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ n
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G n h
  · exact h2 G n (Nat.lt_of_not_ge h)

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1_H2_R1
