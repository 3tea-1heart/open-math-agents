import OMAReductions.R_oeis_a257330_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a257330_R2_H2_R1

open OMA.S_oeis_a257330
open Classical in
open Classical in

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ s : ℕ, 1 < s → Odd s → Squarefree s → (∃ n : ℕ, a n = s) → ∃ n : ℕ, a n = 2 * s

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ s : ℕ, 1 < s → Odd s → Squarefree s → (∃ n : ℕ, a n = s) → ∃ n : ℕ, a n = 2 * s

theorem main : H1 → H2 → OMA.R_oeis_a257330_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257330_R2_H2_R1
