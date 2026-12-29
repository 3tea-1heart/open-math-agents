import OMAReductions.R_mo_403619_R1_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_mo_403619_R1_H2_R1_H1_R1

open Classical OMA.S_mo_403619

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 150 → 16 ≤ a → 81 ≤ b → 625 ≤ c → Even a → Odd b → a + b = c → Nat.Coprime a b →
    ¬ ((rad a) ^ 4 ≤ a ∧ (rad b) ^ 4 ≤ b ∧ (rad c) ^ 4 ≤ c)

def H2 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → 16 ≤ a → 81 ≤ b → 625 ≤ c → Even a → Odd b → a + b = c → Nat.Coprime a b →
    ¬ ((rad a) ^ 4 ≤ a ∧ (rad b) ^ 4 ≤ b ∧ (rad c) ^ 4 ≤ c)

theorem main : H1 → H2 → OMA.R_mo_403619_R1_H2_R1.H1 := by
  intro h1 h2 a b c hhi
  by_cases h : a ≤ 150
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_403619_R1_H2_R1_H1_R1
