import OMAStatements.S_oeis_a287591

-- Reduction oeis-a287591.R1 of A287591: Carmichael numbers k such that k-2 and k+2 are both primes.
-- Credit: @svengeboers
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Chernick 3-prime family reduction for Rotkiewicz's conjecture (OEIS A287591)

Reduces the existence of infinitely many Carmichael numbers `n` with `n - 2` or `n + 2` prime
to two hypotheses via Chernick's 3-prime Carmichael family `c(k) = (6k + 1)(12k + 1)(18k + 1)`:

* `H1`: Chernick's criterion — for every `k ≥ 1`, if `6k + 1`, `12k + 1`, `18k + 1` are all prime,
  then `(6k + 1) * (12k + 1) * (18k + 1)` is a Carmichael number.
* `H2`: Infinitely many `k ≥ 1` have `6k + 1`, `12k + 1`, `18k + 1`, and
  `(6k + 1) * (12k + 1) * (18k + 1) - 2` all prime (an admissible prime 4-tuple;
  first witness `k = 51`, giving `307 * 613 * 919 = 172947529` and `172947527` prime).
-/

namespace OMA.R_oeis_a287591_R1

open OMA.S_oeis_a287591

private lemma chernick_strictMono :
    StrictMono (fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  intro a b hab
  have h1 : 6 * a + 1 < 6 * b + 1 := by omega
  have h2 : 12 * a + 1 < 12 * b + 1 := by omega
  have h3 : 18 * a + 1 < 18 * b + 1 := by omega
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3

/-- Chernick's 3-prime Carmichael criterion: if `6k + 1`, `12k + 1`, and `18k + 1` are all prime
for `k ≥ 1`, then their product is a Carmichael number. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (6 * k + 1).Prime → (12 * k + 1).Prime → (18 * k + 1).Prime →
    IsCarmichael ((6 * k + 1) * (12 * k + 1) * (18 * k + 1))

/-- Infinitely many `k ≥ 1` simultaneously make `6k + 1`, `12k + 1`, `18k + 1`, and
`(6k + 1)(12k + 1)(18k + 1) - 2` prime. -/
def H2 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ (18 * k + 1).Prime ∧
    ((6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 2).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287591.main := by
  intro h1 h2
  have himg : Set.Infinite
      ((fun k : ℕ => (6 * k + 1) * (12 * k + 1) * (18 * k + 1)) ''
        {k : ℕ | 1 ≤ k ∧ (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ (18 * k + 1).Prime ∧
          ((6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 2).Prime}) :=
    h2.image chernick_strictMono.injective.injOn
  refine himg.mono ?_
  rintro n ⟨k, ⟨hk, hp1, hp2, hp3, hpm⟩, rfl⟩
  exact ⟨h1 k hk hp1 hp2 hp3, Or.inl hpm⟩

end OMA.R_oeis_a287591_R1
