import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1

/-!
Split H1 at v = 300.
-/

namespace OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a136863
open OMA.R_oeis_a136863_R1

def H1 : Prop :=
  ∀ v j k t : ℕ, v ≤ 300 → v % 1000 = 1 → UsesDigits v → v / 10 ^ j = 10 →
    v / 1000 = 10 ^ k * t → ¬ 10 ∣ t → t % 100 = 17 →
    ¬ UsesDigits (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2)

def H2 : Prop :=
  ∀ v j k t : ℕ, 300 < v → v % 1000 = 1 → UsesDigits v → v / 10 ^ j = 10 →
    v / 1000 = 10 ^ k * t → ¬ 10 ∣ t → t % 100 = 17 →
    ¬ UsesDigits (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 v j k t
  by_cases h : v ≤ 300
  · exact h1 v j k t h
  · exact h2 v j k t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1_H1_R1
