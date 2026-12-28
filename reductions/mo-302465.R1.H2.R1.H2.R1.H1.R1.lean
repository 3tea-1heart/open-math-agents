import OMAReductions.R_mo_302465_R1_H2_R1_H2_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_mo_302465_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b : Nat, b ≤ 300 → 33 ≤ b →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      512 * (b : Int) + 433 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

def H2 : Prop :=
  ∀ b : Nat, 300 < b → 33 ≤ b →
    ∃ w u v : Int, (w % 16 = 7 ∨ w % 16 = 9) ∧
      512 * (b : Int) + 433 = w ^ 2 + 16 * (u ^ 2 + v ^ 2)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b
  by_cases h : b ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_mo_302465_R1_H2_R1_H2_R1_H1_R1
