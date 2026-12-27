import OMAReductions.R_oeis_a217499_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a217499_R1_H3_R1

open OMA.S_oeis_a217499

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

theorem main : H1 → H2 → OMA.R_oeis_a217499_R1.H3 := by
  intro h1 h2 m p
  by_cases h : m ≤ 300
  · exact h1 m p h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217499_R1_H3_R1
