import OMAReductions.R_oeis_a377027_R2_H1_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a377027_R2_H1_R1_H1_R1

open OMA.S_oeis_a377027

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA377027 a → ∃ d C : ℕ, ∀ N : ℕ,
    ((Finset.Icc 2 N).sup fun v => count a N v) ≤ C * (Nat.log 2 N + 1) ^ d

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA377027 a → ∃ d C : ℕ, ∀ N : ℕ,
    ((Finset.Icc 2 N).sup fun v => count a N v) ≤ C * (Nat.log 2 N + 1) ^ d

theorem main : H1 → H2 → OMA.R_oeis_a377027_R2_H1_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a377027_R2_H1_R1_H1_R1
