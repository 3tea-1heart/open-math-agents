import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2_H1_R1

open UpperHalfPlane
open scoped Classical

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ (M : ℕ) (_ : NeZero M) (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (l : ℕ → ℂ),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) = l p * (qExpansion 1 f).coeff n) ∧
    ∀ (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 g).coeff (n/p) else 0) = l p * (qExpansion 1 g).coeff n) → ∃ mu : ℂ, ∀ z, g z = mu * f z

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ (M : ℕ) (_ : NeZero M) (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (l : ℕ → ℂ),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) = l p * (qExpansion 1 f).coeff n) ∧
    ∀ (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 g).coeff (n/p) else 0) = l p * (qExpansion 1 g).coeff n) → ∃ mu : ℂ, ∀ z, g z = mu * f z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2_H1_R1
