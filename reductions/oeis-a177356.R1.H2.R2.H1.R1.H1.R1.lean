import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ (b n s : ℕ), b ≤ 300 → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2 * ((Finset.range N).filter fun j =>
      2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))).card

def H2 : Prop :=
  ∀ (b n s : ℕ), 300 < b → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2 * ((Finset.range N).filter fun j =>
      2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 b n s
  by_cases h : b ≤ 300
  · exact h1 b n s h
  · exact h2 b n s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1
