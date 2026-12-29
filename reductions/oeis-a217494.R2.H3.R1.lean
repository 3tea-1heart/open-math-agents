import OMAReductions.R_oeis_a217494_R2

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a217494_R2_H3_R1

open OMA.S_oeis_a217494

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → 3 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((10 * p + 1).Prime ∧ ∃ x : ZMod (10 * p + 1), x ^ 5 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    -((2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 63 * m + 46))

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → 3 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((10 * p + 1).Prime ∧ ∃ x : ZMod (10 * p + 1), x ^ 5 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    -((2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 63 * m + 46))

theorem main : H1 → H2 → OMA.R_oeis_a217494_R2.H3 := by
  intro h1 h2 m p
  by_cases h : m ≤ 300
  · exact h1 m p h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217494_R2_H3_R1
