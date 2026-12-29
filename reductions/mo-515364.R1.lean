import OMAStatements.S_mo_515364

-- Credit: @bigdegenenergy

open MeasureTheory
open OMA.S_mo_515364

namespace OMA.R_mo_515364_R1

/-- Compactness of all smooth coefficients is the supercuspidal condition used here.
This branch needs neither square integrability nor the elliptic support condition on the measure. -/
def H1 : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    (N : ℕ) (ν : Measure (PGL F N)) [ν.IsHaarMeasure]
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (PGL F N) V),
    IsSmoothRep ρ → Nontrivial V →
    (∀ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothFunctional ρ ℓ →
      HasCompactSupport (fun g => ℓ (ρ g v))) →
    ∀ (μ : Measure (PGL F N)), IsFiniteMeasureOnCompacts μ →
      (∀ (g : PGL F N) (s : Set (PGL F N)), μ ((fun x => g * x * g⁻¹) ⁻¹' s) = μ s) →
      ∃ h : PGL F N → ℂ, IsHecke h ∧ ActsNonzero ν ρ h ∧ IsHecke (conv μ h)

/-- The open remainder: some smooth coefficient does not have compact support. -/
def H2 : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    (N : ℕ) (ν : Measure (PGL F N)) [ν.IsHaarMeasure]
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (PGL F N) V),
    IsSmoothRep ρ → IsIrreducibleRep ρ → IsSquareIntegrableRep ν ρ →
    (∃ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothFunctional ρ ℓ ∧
      ¬ HasCompactSupport (fun g => ℓ (ρ g v))) →
    ∀ (A : Matrix.GeneralLinearGroup (Fin N) F), IsRegularEllipticLift A →
    ∀ (μ : Measure (PGL F N)), IsFiniteMeasureOnCompacts μ →
      (∀ (g : PGL F N) (s : Set (PGL F N)), μ ((fun x => g * x * g⁻¹) ⁻¹' s) = μ s) →
      μ (conjClass (QuotientGroup.mk A : PGL F N))ᶜ = 0 →
      ∃ h : PGL F N → ℂ, IsHecke h ∧ ActsNonzero ν ρ h ∧ IsHecke (conv μ h)

theorem main : H1 → H2 → type_of% @OMA.S_mo_515364.main := by
  classical
  intro h₁ h₂ F _ _ _ N ν _ V _ _ ρ hs hirr hsq A hA μ hμ hinv hΩ
  by_cases hc : ∀ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothFunctional ρ ℓ →
      HasCompactSupport (fun g => ℓ (ρ g v))
  · exact h₁ F N ν V ρ hs hirr.1 hc μ hμ hinv
  · have hn : ∃ (v : V) (ℓ : Module.Dual ℂ V), IsSmoothFunctional ρ ℓ ∧
        ¬ HasCompactSupport (fun g => ℓ (ρ g v)) := by
      push_neg at hc
      exact hc
    exact h₂ F N ν V ρ hs hirr hsq hn A hA μ hμ hinv hΩ

end OMA.R_mo_515364_R1
