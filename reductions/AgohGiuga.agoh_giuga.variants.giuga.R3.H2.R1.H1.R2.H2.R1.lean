import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2

/-!
Split H2 by 5 ∈ s vs 5 ∉ s.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2_H2_R1

open Finset
open scoped BigOperators
open Finset
open scoped BigOperators
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (s : Finset ℕ), 5 ∈ s → (∀ p ∈ s, p.Prime) → 2 ∉ s → 3 ∉ s → 114 ≤ s.card →
    (∀ p ∈ s, p-1 ∣ (∏ r ∈ s, r)-1) →
    (∑ p ∈ s, (1 : ℚ)/p) ≠ 1 + 1/(↑(∏ r ∈ s, r) : ℚ)

def H2 : Prop :=
  ∀ (s : Finset ℕ), 5 ∉ s → (∀ p ∈ s, p.Prime) → 2 ∉ s → 3 ∉ s → 114 ≤ s.card →
    (∀ p ∈ s, p-1 ∣ (∏ r ∈ s, r)-1) →
    (∑ p ∈ s, (1 : ℚ)/p) ≠ 1 + 1/(↑(∏ r ∈ s, r) : ℚ)

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 s
  by_cases h : 5 ∈ s
  · exact h1 s h
  · exact h2 s (h)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R2_H2_R1
