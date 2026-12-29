import OMAReductions.R_mo_439695_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_mo_439695_R1_H2_R1

open OMA.S_mo_439695

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ) (S : Subgroup G), Fintype.card G ≤ 10 → S.Normal → S ≠ ⊤ → IsSimpleGroup S → ¬ IsMulCommutative S →
      Subgroup.centralizer (S : Set G) = ⊥ → (p ∣ Nat.card S ∨ q ∣ Nat.card S ∨ r ∣ Nat.card S) →
      p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
      DividesOnce G p → DividesOnce G q → DividesOnce G r →
      (∃ a : G, orderOf a = p * q ∧ IsReal a) →
      (∃ b : G, orderOf b = q * r ∧ IsReal b) →
      (∃ c : G, orderOf c = r * p ∧ IsReal c) →
      ∃ g : G, orderOf g = p * q * r

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ) (S : Subgroup G), 10 < Fintype.card G → S.Normal → S ≠ ⊤ → IsSimpleGroup S → ¬ IsMulCommutative S →
      Subgroup.centralizer (S : Set G) = ⊥ → (p ∣ Nat.card S ∨ q ∣ Nat.card S ∨ r ∣ Nat.card S) →
      p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
      DividesOnce G p → DividesOnce G q → DividesOnce G r →
      (∃ a : G, orderOf a = p * q ∧ IsReal a) →
      (∃ b : G, orderOf b = q * r ∧ IsReal b) →
      (∃ c : G, orderOf c = r * p ∧ IsReal c) →
      ∃ g : G, orderOf g = p * q * r

theorem main : H1 → H2 → OMA.R_mo_439695_R1.H2 := by
  intro h1 h2 G _ _ p q r S
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G p q r S h
  · exact h2 G p q r S (Nat.lt_of_not_ge h)

end OMA.R_mo_439695_R1_H2_R1
