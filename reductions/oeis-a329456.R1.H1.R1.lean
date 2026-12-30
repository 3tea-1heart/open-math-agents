import OMAReductions.R_oeis_a329456_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a329456_R1_H1_R1

open OMA.S_oeis_a329456
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → Valid a →
    (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) →
    ∀ k : ℕ, ∃ n : ℕ, a n = 2*k

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → Valid a →
    (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) →
    ∀ k : ℕ, ∃ n : ℕ, a n = 2*k

theorem main : H1 → H2 → OMA.R_oeis_a329456_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a329456_R1_H1_R1
