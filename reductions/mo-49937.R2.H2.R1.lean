import OMAReductions.R_mo_49937_R2

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_mo_49937_R2_H2_R1

open OMA.S_mo_49937 Real UniqueFactorizationMonoid
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open UpperHalfPlane ModularGroup ModularForm SlashInvariantForm CongruenceSubgroup
open SlashInvariantFormClass MatrixGroups OMA.S_mo_49937

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → ¬ HasCM E →
    ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) → ∀ x : ℝ, 16 ≤ x →
      ∃ Z : ℕ, 0 < Z ∧
        log (Z:ℝ) ≤ 6 * √x * √(√x) * (log ((max E.j.num.natAbs (E.j.num - 1728 * (E.j.den:ℤ)).natAbs):ℝ) + 8 + 3*log x) ∧
        ∀ p : ℕ, p.Prime → 3 < (p:ℝ) → (p:ℝ) < x →
          E.LFunction p = 0 → p ∣ (∏ q ∈ S, q) ∨ p ∣ Z

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → ¬ HasCM E →
    ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) → ∀ x : ℝ, 16 ≤ x →
      ∃ Z : ℕ, 0 < Z ∧
        log (Z:ℝ) ≤ 6 * √x * √(√x) * (log ((max E.j.num.natAbs (E.j.num - 1728 * (E.j.den:ℤ)).natAbs):ℝ) + 8 + 3*log x) ∧
        ∀ p : ℕ, p.Prime → 3 < (p:ℝ) → (p:ℝ) < x →
          E.LFunction p = 0 → p ∣ (∏ q ∈ S, q) ∨ p ∣ Z

theorem main : H1 → H2 → OMA.R_mo_49937_R2.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_mo_49937_R2_H2_R1
