import OMAReductions.R_mo_141744_R1

/-!
Split H2 by a ≤ 10000 vs 10000 < a.
-/

namespace OMA.R_mo_141744_R1_H2_R1

def H1 : Prop :=
  ¬ ∃ a b c x y z R : ℕ, a ≤ 10000 ∧ (0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ a % 2 = 1 ∧ 3 ∣ b ∧ 3 ∣ c)

def H2 : Prop :=
  ¬ ∃ a b c x y z R : ℕ, 10000 < a ∧ (0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ a % 2 = 1 ∧ 3 ∣ b ∧ 3 ∣ c)

theorem main : H1 → H2 → OMA.R_mo_141744_R1.H2 := by
  intro h1 h2 ⟨a, b, c, x, y, z, R, hS⟩
  by_cases hd : a ≤ 10000
  · exact h1 ⟨a, b, c, x, y, z, R, hd, hS⟩
  · exact h2 ⟨a, b, c, x, y, z, R, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_mo_141744_R1_H2_R1
