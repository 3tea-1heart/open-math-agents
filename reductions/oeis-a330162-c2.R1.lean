import OMAStatements.S_oeis_a330162_c2

/-!
# Reduction of A330162 by small split primes `p <= 11`

Since `4 * 11 ^ 3 = 5324 < 5460 < 1154008`, any discriminant `d > 5460` having a split prime
`p <= 11` automatically satisfies both `4 * b d ^ 2 < d` and `4 * b d ^ 3 < d`.
Splits `OMA.S_oeis_a330162_c2.main` into disjoint cases:
* `H1`: `d % 8 = 7` (where `p = 2` splits, so `b d = 2`).
* `H2`: `d % 8 ≠ 7` and some prime `p <= 11` splits in `(-d / p)`.
* `H3`: remaining discriminants where no prime `p <= 11` splits.
-/

namespace OMA.R_oeis_a330162_c2_R1

open OMA.S_oeis_a330162_c2

/-- `H1`: both bounds hold when `d % 8 = 7`. -/
def H1 : Prop :=
  ∀ d : ℕ, 5460 < d → IsFundNeg d → d % 8 = 7 →
    4 * b d ^ 2 < d ∧ 4 * b d ^ 3 < d

/-- `H2`: both bounds hold when `d % 8 ≠ 7` and some prime `p <= 11` splits. -/
def H2 : Prop :=
  ∀ d : ℕ, 5460 < d → IsFundNeg d → d % 8 ≠ 7 →
    (∃ p : ℕ, p.Prime ∧ p ≤ 11 ∧ Splits (-(d : ℤ)) p) →
    4 * b d ^ 2 < d ∧ 4 * b d ^ 3 < d

/-- `H3`: both bounds hold when no prime `p <= 11` splits. -/
def H3 : Prop :=
  (∀ d : ℕ, 5460 < d → IsFundNeg d →
    (∀ p : ℕ, p.Prime → p ≤ 11 → ¬ Splits (-(d : ℤ)) p) → 4 * b d ^ 2 < d) ∧
  (∀ d : ℕ, 1154008 < d → IsFundNeg d →
    (∀ p : ℕ, p.Prime → p ≤ 11 → ¬ Splits (-(d : ℤ)) p) → 4 * b d ^ 3 < d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a330162_c2.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro d hd hf
    by_cases h8 : d % 8 = 7
    · exact (h1 d hd hf h8).1
    by_cases hex : ∃ p : ℕ, p.Prime ∧ p ≤ 11 ∧ Splits (-(d : ℤ)) p
    · exact (h2 d hd hf h8 hex).1
    · push_neg at hex
      exact h3.1 d hd hf hex
  · intro d hd hf
    by_cases h8 : d % 8 = 7
    · exact (h1 d (by omega) hf h8).2
    by_cases hex : ∃ p : ℕ, p.Prime ∧ p ≤ 11 ∧ Splits (-(d : ℤ)) p
    · exact (h2 d (by omega) hf h8 hex).2
    · push_neg at hex
      exact h3.2 d hd hf hex

end OMA.R_oeis_a330162_c2_R1
