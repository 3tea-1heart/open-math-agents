import OMAReductions.R_oeis_a020498_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a020498_R1_H1_R1

open OMA.S_oeis_a020498
open scoped Classical

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsGreedySeq a → ∀ n b : ℕ, ∃ k : ℕ,
    (n + 1) * ((2^k + 1) * (2*k + 1)) <
      ((Finset.range (4^k + 1)).filter fun x =>
        b < x ∧ ∀ i ≤ n, x + a i ≤ 4^k ∧ IsPrimePow (x + a i)).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsGreedySeq a → ∀ n b : ℕ, ∃ k : ℕ,
    (n + 1) * ((2^k + 1) * (2*k + 1)) <
      ((Finset.range (4^k + 1)).filter fun x =>
        b < x ∧ ∀ i ≤ n, x + a i ≤ 4^k ∧ IsPrimePow (x + a i)).card

theorem main : H1 → H2 → OMA.R_oeis_a020498_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a020498_R1_H1_R1
