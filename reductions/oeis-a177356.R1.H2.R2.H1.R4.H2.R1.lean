import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R4

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R4_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ (b n s : ℕ), b ≤ 300 → 3 ≤ b → b ≤ 256 → 384 < n → 0 < s → s ≤ n →
    ∃ m : ℕ, rumorSeq b n s m = 0

def H2 : Prop :=
  ∀ (b n s : ℕ), 300 < b → 3 ≤ b → b ≤ 256 → 384 < n → 0 < s → s ≤ n →
    ∃ m : ℕ, rumorSeq b n s m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R4.H2 := by
  intro h1 h2 b n s
  by_cases h : b ≤ 300
  · exact h1 b n s h
  · exact h2 b n s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H2_R2_H1_R4_H2_R1
