import OMAReductions.R_wp_consistency_R1

/-!
Split H2 by κ ≤ 10 vs 10 < κ.
-/

namespace OMA.R_wp_consistency_R1_H2_R1

open OMA.S_wp_consistency

def H1 : Prop :=
  ∀ (E : Membership) (κ omega : ℕ), κ ≤ 10 → ModelsZFC E →
    ¬ HasLargeCardinal E true →
    IsCardinal E κ → IsOmega E omega → E omega κ → κ ≠ omega →
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ ω', IsOmega E ω' → ω' = omega) →
    (∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
      ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S target) →
    (¬ ∃ S U, IsSmallPowerset E S κ κ ∧ IsCompleteUltrafilter E U S κ ∧
      IsFine E U S κ ∧ IsNormal E U S κ) →
    HasModel true

def H2 : Prop :=
  ∀ (E : Membership) (κ omega : ℕ), 10 < κ → ModelsZFC E →
    ¬ HasLargeCardinal E true →
    IsCardinal E κ → IsOmega E omega → E omega κ → κ ≠ omega →
    (∀ a, ¬ E a a) → (∀ a b, E a b → ¬ E b a) →
    (∀ ω', IsOmega E ω' → ω' = omega) →
    (∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
      ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S target) →
    (¬ ∃ S U, IsSmallPowerset E S κ κ ∧ IsCompleteUltrafilter E U S κ ∧
      IsFine E U S κ ∧ IsNormal E U S κ) →
    HasModel true

theorem main : H1 → H2 → OMA.R_wp_consistency_R1.H2 := by
  intro h1 h2 E κ omega
  by_cases h : κ ≤ 10
  · exact h1 E κ omega h
  · exact h2 E κ omega (Nat.lt_of_not_ge h)

end OMA.R_wp_consistency_R1_H2_R1
