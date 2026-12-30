import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R2_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℝ, ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → Nat.Coprime W.c₄.natAbs W.Δ.natAbs →
    (W.c₄.natAbs : ℝ) ^ 3 ≤ K * (ABC.radical W.Δ.natAbs : ℝ) ^ (6 + ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ K : ℝ, ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → Nat.Coprime W.c₄.natAbs W.Δ.natAbs →
    (W.c₄.natAbs : ℝ) ^ 3 ≤ K * (ABC.radical W.Δ.natAbs : ℝ) ^ (6 + ε)

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_lt_constant_mul_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_ABC_abc_variants_lt_constant_mul_R2_H2_R1
