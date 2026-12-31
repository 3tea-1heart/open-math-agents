import OMAReductions.R_oeis_a309132_R1_H2_R1

/-!
Split H3 by 2 ∈ s vs 2 ∉ s.
-/

namespace OMA.R_oeis_a309132_R1_H2_R1_H3_R1

open OMA.S_oeis_a309132 Finset

def H1 : Prop :=
  ∀ (s : Finset ℕ), 2 ∈ s → 1 < s.card → (∀ p ∈ s, p.Prime ∧ Odd p) →
    (∀ p ∈ s, (p - 1) ∣ (∏ q ∈ s.erase p, q) - 1) →
    ∃ p ∈ s, ¬ p ∣ (∏ q ∈ s.erase p, q) - 1

def H2 : Prop :=
  ∀ (s : Finset ℕ), 2 ∉ s → 1 < s.card → (∀ p ∈ s, p.Prime ∧ Odd p) →
    (∀ p ∈ s, (p - 1) ∣ (∏ q ∈ s.erase p, q) - 1) →
    ∃ p ∈ s, ¬ p ∣ (∏ q ∈ s.erase p, q) - 1

theorem main : H1 → H2 → OMA.R_oeis_a309132_R1_H2_R1.H3 := by
  intro h1 h2 s
  by_cases h : 2 ∈ s
  · exact h1 s h
  · exact h2 s (h)

end OMA.R_oeis_a309132_R1_H2_R1_H3_R1
