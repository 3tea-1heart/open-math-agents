import OMAReductions.R_oeis_a335976_R1_H2_R1

/-!
# Large-Cutoff Normalization (`61 ≤ p`) and Odd-Index Reduction for oeis-a335976.R1.H2.R1.H2

Replacing `B` by `max B 41` forces `41 < p`; together with `p.Prime` and `p % 20 = 1`, this yields
`61 ≤ p` and `Odd p`.
-/

namespace OMA.R_oeis_a335976_R1_H2_R1_H2_R1

/-- Every prime `p > 41` with `p % 20 = 1` satisfies `61 ≤ p` and `Odd p`. -/
def H1 : Prop :=
  ∀ p : ℕ, 41 < p → p % 20 = 1 → 61 ≤ p ∧ Odd p

/-- Quadratic-character Fibonacci nontotient sieve restricted to cutoffs `41 ≤ B` and `61 ≤ p`. -/
def H2 : Prop :=
  ∀ B : ℕ, 41 ≤ B → ∃ p : ℕ, B < p ∧ 61 ≤ p ∧ Odd p ∧ p.Prime ∧ p % 20 = 1 ∧
    ∀ q r : ℕ, q.Prime → r.Prime → jacobiSym (-15) q = -1 → jacobiSym (-15) r = -1 →
      q * r ∣ Nat.fib (2 * p) →
      let C := (Nat.fib (6 * p) / 8) / (q * r)
      ∀ a ∈ C.divisors, q * a < r * (C / a) → (q * a) % (2 * p) = 1 →
        (r * (C / a)) % (2 * p) = 1 →
        ¬ ((2 * (q * a) + 1).Prime ∧ (2 * (r * (C / a)) + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a335976_R1_H2_R1.H2 := by
  intro h1 h2 B
  obtain ⟨p, hgt, _, _, hp, hm, hs⟩ := h2 (max B 41) (le_max_right B 41)
  have _ := h1 p ((le_max_right B 41).trans_lt hgt) hm
  exact ⟨p, (le_max_left B 41).trans_lt hgt, hp, hm, hs⟩

end OMA.R_oeis_a335976_R1_H2_R1_H2_R1
