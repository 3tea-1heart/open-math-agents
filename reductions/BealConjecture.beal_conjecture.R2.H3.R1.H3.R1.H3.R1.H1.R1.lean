import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1

/-!
Split H1 at x = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (x : ℕ), x ≤ 300 → ∀ (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 1 → Y % 2 = 1 → Z % 2 = 0 →
    Y % 8 = 7 → (128 : ℤ) ∣ (x : ℤ) ^ 2 + Y ^ 3 →
    Z ≠ 0 → Z ≠ 2 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

def H2 : Prop :=
  ∀ (x : ℕ), 300 < x → ∀ (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 1 → Y % 2 = 1 → Z % 2 = 0 →
    Y % 8 = 7 → (128 : ℤ) ∣ (x : ℤ) ^ 2 + Y ^ 3 →
    Z ≠ 0 → Z ≠ 2 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 x
  by_cases h : x ≤ 300
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1_H1_R1
