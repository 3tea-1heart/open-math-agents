import OMAReductions.R_wp_birch_tate_conjecture_R1

/-!
Split H4 at Module.finrank ℚ F = 2.
-/

namespace OMA.R_wp_birch_tate_conjecture_R1_H4_R1

open OMA.S_wp_birch_tate_conjecture
open NumberField

def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (N : ℕ+) (z : ℂ), Module.finrank ℚ F ≤ 2 → IsGreatest (cyclotomicLevels F) N → IsDedekindValueAtMinusOne F z →
      (Nat.card (KTwo (NumberField.RingOfIntegers F)) : ℝ) = ‖((N : ℕ) : ℂ) * z‖

def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (N : ℕ+) (z : ℂ), 2 < Module.finrank ℚ F → IsGreatest (cyclotomicLevels F) N → IsDedekindValueAtMinusOne F z →
      (Nat.card (KTwo (NumberField.RingOfIntegers F)) : ℝ) = ‖((N : ℕ) : ℂ) * z‖

theorem main : H1 → H2 → OMA.R_wp_birch_tate_conjecture_R1.H4 := by
  intro h1 h2 F _ _ _ N z
  by_cases h : Module.finrank ℚ F ≤ 2
  · exact h1 F N z h
  · exact h2 F N z (Nat.lt_of_not_ge h)

end OMA.R_wp_birch_tate_conjecture_R1_H4_R1
