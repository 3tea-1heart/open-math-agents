import OMAReductions.R_oeis_a073272_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a073272_R1_H1_R1

open OMA.S_oeis_a073272

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n ≥ 1 → n ≠ 3 → n ≠ 8 →
    prime1 (n + 2) - prime1 (n + 1) = prime1 (n + 1) - prime1 n + 2 →
    (prime1 (n + 1) - prime1 n) * (prime1 (n + 2) - prime1 (n + 1)) ≤ prime1 (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≥ 1 → n ≠ 3 → n ≠ 8 →
    prime1 (n + 2) - prime1 (n + 1) = prime1 (n + 1) - prime1 n + 2 →
    (prime1 (n + 1) - prime1 n) * (prime1 (n + 2) - prime1 (n + 1)) ≤ prime1 (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a073272_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a073272_R1_H1_R1
