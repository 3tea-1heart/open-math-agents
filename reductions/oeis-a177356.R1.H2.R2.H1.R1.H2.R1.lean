import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ (b n s : ℕ), b ≤ 300 → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∃ M : ℕ, ∀ N ≥ M, ∃ L : ℕ,
      (N+L+n)+(N+n+1)*(N+(N+n)+L+n) < b^L ∧
      N < 2 * ((Finset.range N).filter fun j => ∀ i < L,
        b * rumorSeq b n s (j+(j+n)+i) / (j+(j+n)+i+1+n) ≤
        b * rumorSeq b n s (j+i) / (j+i+1+n)).card

def H2 : Prop :=
  ∀ (b n s : ℕ), 300 < b → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∃ M : ℕ, ∀ N ≥ M, ∃ L : ℕ,
      (N+L+n)+(N+n+1)*(N+(N+n)+L+n) < b^L ∧
      N < 2 * ((Finset.range N).filter fun j => ∀ i < L,
        b * rumorSeq b n s (j+(j+n)+i) / (j+(j+n)+i+1+n) ≤
        b * rumorSeq b n s (j+i) / (j+i+1+n)).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 b n s
  by_cases h : b ≤ 300
  · exact h1 b n s h
  · exact h2 b n s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H2_R1
