import OMAReductions.R_oeis_a179406_R1

/-!
Split H2 at x = 201723352.
-/

namespace OMA.R_oeis_a179406_R1_H2_R1

open OMA.S_oeis_a179406

def H1 : Prop :=
  ∀ x : ℕ, 201723052 ≤ x → x ≤ 201723352 → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

def H2 : Prop :=
  ∀ x : ℕ, 201723352 < x → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a179406_R1.H2 := by
  intro h1 h2 x hn
  by_cases h : x ≤ 201723352
  · exact h1 x hn h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a179406_R1_H2_R1
