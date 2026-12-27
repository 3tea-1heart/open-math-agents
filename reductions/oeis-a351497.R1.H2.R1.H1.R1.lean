import OMAReductions.R_oeis_a351497_R1_H2_R1

/-!
Split H1 at c 0 = 300.
-/

namespace OMA.R_oeis_a351497_R1_H2_R1_H1_R1

open Finset Function OMA.S_oeis_a351497
open OMA.R_oeis_a351497_R1 (largest_succ largest_mem le_largest second_succ)

def H1 : Prop :=
  ∀ c : ℕ → ℕ, c 0 ≤ 300 → Valid c → LexLeast c → ∀ d p : ℕ,
    Odd d → p.Prime → p ≠ 2 → ¬p ∣ d →
      (∃ i, d ∣ c i) → (∃ j, p ∣ c j) → ∃ k, d*p ∣ c k

def H2 : Prop :=
  ∀ c : ℕ → ℕ, 300 < c 0 → Valid c → LexLeast c → ∀ d p : ℕ,
    Odd d → p.Prime → p ≠ 2 → ¬p ∣ d →
      (∃ i, d ∣ c i) → (∃ j, p ∣ c j) → ∃ k, d*p ∣ c k

theorem main : H1 → H2 → OMA.R_oeis_a351497_R1_H2_R1.H1 := by
  intro h1 h2 c
  by_cases h : c 0 ≤ 300
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351497_R1_H2_R1_H1_R1
