import OMAReductions.R_oeis_a163511_R2_H1_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a163511_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a163511

def H1 : Prop :=
  ∀ p u y : ℕ, p ≤ 150 → p.Prime → 7 ≤ p → 3 ≤ u → Odd u →
    (∃ r < p, u ^ p % (2 ^ p - 1) = (if r = 0 then 2 ^ (p - 1) else 3 * 2 ^ (r - 1) - 1) % (2 ^ p - 1)) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (2 ^ (p - 1) * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → p ∣ s - 1) →
    a (u ^ p) ≠ y ^ p

def H2 : Prop :=
  ∀ p u y : ℕ, 150 < p → p ≤ 300 → p.Prime → 7 ≤ p → 3 ≤ u → Odd u →
    (∃ r < p, u ^ p % (2 ^ p - 1) = (if r = 0 then 2 ^ (p - 1) else 3 * 2 ^ (r - 1) - 1) % (2 ^ p - 1)) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (2 ^ (p - 1) * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → p ∣ s - 1) →
    a (u ^ p) ≠ y ^ p

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 p u y hhi
  by_cases h : p ≤ 150
  · exact h1 p u y h
  · exact h2 p u y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a163511_R2_H1_R1_H2_R1_H1_R1
