import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1

/-!
Split H1 at u = 0.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (u v : ℤ), u ≤ 0 → ∀ (z : ℕ),
    u ≠ 0 → v ≠ 0 → 0 < z →
    u.natAbs.Coprime v.natAbs → u.natAbs.Coprime z → v.natAbs.Coprime z →
    u % 2 = 1 → v % 2 = 0 → z % 2 = 1 →
    u % 8 = (z : ℤ) % 8 → (16 : ℤ) ∣ (z : ℤ) ^ 5 - u ^ 3 →
    u ^ 3 + 2 * v ^ 3 ≠ (z : ℤ) ^ 5

def H2 : Prop :=
  ∀ (u v : ℤ), 0 < u → ∀ (z : ℕ),
    u ≠ 0 → v ≠ 0 → 0 < z →
    u.natAbs.Coprime v.natAbs → u.natAbs.Coprime z → v.natAbs.Coprime z →
    u % 2 = 1 → v % 2 = 0 → z % 2 = 1 →
    u % 8 = (z : ℤ) % 8 → (16 : ℤ) ∣ (z : ℤ) ^ 5 - u ^ 3 →
    u ^ 3 + 2 * v ^ 3 ≠ (z : ℤ) ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 u v
  rcases le_or_gt u 0 with hle | hgt
  · exact h1 u v hle
  · exact h2 u v hgt

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
