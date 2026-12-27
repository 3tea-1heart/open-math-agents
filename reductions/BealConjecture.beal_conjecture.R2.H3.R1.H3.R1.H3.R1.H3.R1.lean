import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1

/-!
Split H3 at x = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (x : ℕ), x ≤ 300 → ∀ (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 0 → Y % 2 = 1 → Z % 2 = 1 →
    Y % 4 = Z % 4 → (4 : ℤ) ∣ (x : ℤ) ^ 2 →
    Z ≠ -1 → (Z = 1 → 2 < Y.natAbs) → Z ≠ 17 → Z ≠ 65 → Z ≠ 113 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

def H2 : Prop :=
  ∀ (x : ℕ), 300 < x → ∀ (Y Z : ℤ),
    x.Coprime Y.natAbs → x.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    x % 2 = 0 → Y % 2 = 1 → Z % 2 = 1 →
    Y % 4 = Z % 4 → (4 : ℤ) ∣ (x : ℤ) ^ 2 →
    Z ≠ -1 → (Z = 1 → 2 < Y.natAbs) → Z ≠ 17 → Z ≠ 65 → Z ≠ 113 →
    (x : ℤ) ^ 2 + Y ^ 3 ≠ Z ^ 7

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 x
  by_cases h : x ≤ 300
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1_H3_R1
