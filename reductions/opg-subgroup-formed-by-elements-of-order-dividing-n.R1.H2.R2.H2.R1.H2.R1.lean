import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1_H2_R1

open Subgroup QuotientGroup
open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2 (card_preimage)

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (n : ℕ), Fintype.card G ≤ 10 → ¬ IsMulCommutative G → 1 < n → n < Nat.card G → n ∣ Nat.card G →
    ¬ IsPrimePow n → (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent G ∣ n) → Nat.card G ∣ Nat.factorial (n - 1) →
    n < {x : G | x ^ n = 1}.ncard

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (n : ℕ), 10 < Fintype.card G → ¬ IsMulCommutative G → 1 < n → n < Nat.card G → n ∣ Nat.card G →
    ¬ IsPrimePow n → (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent G ∣ n) → Nat.card G ∣ Nat.factorial (n - 1) →
    n < {x : G | x ^ n = 1}.ncard

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 G _ _ _ n
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G n h
  · exact h2 G n (Nat.lt_of_not_ge h)

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1_H2_R1
