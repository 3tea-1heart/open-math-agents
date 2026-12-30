import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H2.R1.lean

/-!
# 等特征零时的有限方程组与正特征特化
H1 保留非零系数，H2 从特化推出正则性，H3 提供幂级数正规化。
-/
namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1
open IsLocalRing Module

def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {d m n : ℕ} (ν₀ : Fin n)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
    (y : Fin n → MvPowerSeries (Fin d) k)
    (hy : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp
          (MvPolynomial.map (Int.castRingHom k)))
        y (F i) = 0)
    (hnz : y ν₀ ≠ 0),
    ∃ (kp : Type) (_ : Field kp) (p : ℕ) (_ : Fact p.Prime) (_ : CharP kp p)
      (yp : Fin n → MvPowerSeries (Fin d) kp),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.map (Int.castRingHom kp)))
          yp (F i) = 0) ∧
      yp ν₀ ≠ 0

def H2 : Prop :=
  (∀ {k : Type} [Field k] [CharZero k] {d m n : ℕ} (ν₀ : Fin n)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
    (y : Fin n → MvPowerSeries (Fin d) k)
    (hy : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp
          (MvPolynomial.map (Int.castRingHom k)))
        y (F i) = 0)
    (hnz : y ν₀ ≠ 0),
    ∃ (kp : Type) (_ : Field kp) (p : ℕ) (_ : Fact p.Prime) (_ : CharP kp p)
      (yp : Fin n → MvPowerSeries (Fin d) kp),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.map (Int.castRingHom kp)))
          yp (F i) = 0) ∧
      yp ν₀ ≠ 0) →
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)] (x : List R)
    (φ : MvPowerSeries (Fin x.length) (ResidueField R) →+* R),
    Function.Injective φ → φ.Finite → (∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]) →
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C), RingTheory.Sequence.IsRegular C x

def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)],
    ∃ (x : List R) (_ : ((x.length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList x).radical = maximalIdeal R))
      (φ : MvPowerSeries (Fin x.length) (ResidueField R) →+* R),
      Function.Injective φ ∧ φ.Finite ∧ ∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]

theorem main : H1 → H2 → H3 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4.H2 := by
  intro desc reg norm balance R _ _ _ _ _ _ hres _
  obtain ⟨x, hx, φ, hinj, hfin, hX⟩ := norm R
  obtain ⟨C, _, _, hC⟩ := reg desc R x φ hinj hfin hX
  exact balance R C x hx hC

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H2_R1
