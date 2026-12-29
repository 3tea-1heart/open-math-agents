import OMAReductions.R_mo_44865_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_mo_44865_R1_H2_R1_H2_R1

open OMA.S_mo_44865

def H1 : Prop :=
  ∀ a n : ℕ, a ≤ 300 → 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 2 ≤ d a → n ^ d n < a ^ d a

def H2 : Prop :=
  ∀ a n : ℕ, 300 < a → 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 2 ≤ d a → n ^ d n < a ^ d a

theorem main : H1 → H2 → OMA.R_mo_44865_R1_H2_R1.H2 := by
  intro h1 h2 a n
  by_cases h : a ≤ 300
  · exact h1 a n h
  · exact h2 a n (Nat.lt_of_not_ge h)

end OMA.R_mo_44865_R1_H2_R1_H2_R1
