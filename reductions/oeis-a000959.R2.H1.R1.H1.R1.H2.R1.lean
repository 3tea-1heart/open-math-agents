import OMAReductions.R_oeis_a000959_R2_H1_R1_H1_R1

/-!
Refine H2 at t = 600.
-/

namespace OMA.R_oeis_a000959_R2_H1_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ t i : ℕ, 300 < t → t ≤ 600 → 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    i ≤ 5 * (lucky (t + i)).sqrt + 20 →
    gilbreath (b 2) t (i + 1) ≤ 2

def H2 : Prop :=
  ∀ t i : ℕ, 600 < t → 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    i ≤ 5 * (lucky (t + i)).sqrt + 20 →
    gilbreath (b 2) t (i + 1) ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 t i hlo
  by_cases h : t ≤ 600
  · exact h1 t i hlo h
  · exact h2 t i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000959_R2_H1_R1_H1_R1_H2_R1
