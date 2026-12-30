import OMAReductions.R_mo_49937_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_mo_49937_R1_H1_R1

open OMA.S_mo_49937
open scoped NumberField

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → ¬ HasCM E →
    ∃ S : Finset ℕ,
      (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) ∧
      ∃ (L : Type) (_ : Field L) (_ : NumberField L),
        IsGalois ℚ L ∧ Module.finrank ℚ L ≤ 24 ∧
        (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p) ^ 24 ∧
        ∃ σ : L ≃ₐ[ℚ] L, ∀ p : ℕ, p.Prime → 2 < p → p ∉ S →
          (∃ P : Ideal (𝓞 L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
            ∀ z : 𝓞 L, ∃ w ∈ P, (w : L) = σ (z : L) - (z : L) ^ p) →
          p % 4 = 3 ∧ E.LFunction p ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → ¬ HasCM E →
    ∃ S : Finset ℕ,
      (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) ∧
      ∃ (L : Type) (_ : Field L) (_ : NumberField L),
        IsGalois ℚ L ∧ Module.finrank ℚ L ≤ 24 ∧
        (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p) ^ 24 ∧
        ∃ σ : L ≃ₐ[ℚ] L, ∀ p : ℕ, p.Prime → 2 < p → p ∉ S →
          (∃ P : Ideal (𝓞 L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
            ∀ z : 𝓞 L, ∃ w ∈ P, (w : L) = σ (z : L) - (z : L) ^ p) →
          p % 4 = 3 ∧ E.LFunction p ≠ 0

theorem main : H1 → H2 → OMA.R_mo_49937_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_mo_49937_R1_H1_R1
