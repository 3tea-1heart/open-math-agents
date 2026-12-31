import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
Split H1 by 0 < W.Δ vs W.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Filter Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), 0 < W.Δ → W.Δ ≠ 0 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (P : Nat.Primes → ℂ[X]),
      (∀ p, (P p).coeff 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)) n) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        P p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≤ 0 → W.Δ ≠ 0 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (P : Nat.Primes → ℂ[X]),
      (∀ p, (P p).coeff 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n =
        eulerProduct (fun p : Nat.Primes => ofPowerSeries (p : ℕ)
          (PowerSeries.invOfUnit (P p : PowerSeries ℂ) 1)) n) ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        P p = 1 - C (((p : ℕ) : ℂ) + 1 -
          (Nat.card ((W.map (Int.castRingHom (ZMod (p : ℕ)))).toAffine.Point) : ℂ)) * X
          + C (((p : ℕ) : ℂ)) * X ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 W
  by_cases h : 0 < W.Δ
  · exact h1 W h
  · exact h2 W (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
