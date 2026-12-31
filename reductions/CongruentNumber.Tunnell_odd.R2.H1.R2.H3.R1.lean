import OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H1_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    1 ≤ Module.finrank ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      (∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)) →
      ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    1 ≤ Module.finrank ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      (∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)) →
      ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R2.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R2_H3_R1
