import OMAReductions.R_oeis_a257716_R1

/-!
# Initial-Seed Evaluation (`n = 1, 2`) for `A` and `B` in oeis-a257716.R1.H2

For every `r, a, b` and `n`, `build r a b n` ends in `[..., b, a]`, so `term r a b 1 = a` and
`term r a b 2 = b` unconditionally without evaluating `sInf`. Hence `A 1 = 3`, `A 2 = 7`,
`B 1 = 5`, and `B 2 = 11` are all odd primes, reducing the primality clause of `H2` from `1 ≤ n`
to `3 ≤ n`.
-/

namespace OMA.R_oeis_a257716_R1_H2_R1

open OMA.S_oeis_a257716

/-- Exact initial terms `A 1 = 3, A 2 = 7, B 1 = 5, B 2 = 11` and odd-primality for `1 ≤ n ≤ 2`. -/
def H1 : Prop :=
  A 1 = 3 ∧ A 2 = 7 ∧ B 1 = 5 ∧ B 2 = 11 ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
    (A n).Prime ∧ A n ≠ 2 ∧ (B n).Prime ∧ B n ≠ 2

/-- Odd-primality of `A n, B n` for `3 ≤ n` together with coverage of all odd primes `300 < p`. -/
def H2 : Prop :=
  (∀ n, 3 ≤ n → (A n).Prime ∧ A n ≠ 2 ∧ (B n).Prime ∧ B n ≠ 2) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → 300 < p →
      (∃ n, 1 ≤ n ∧ A n = p) ∨ (∃ n, 1 ≤ n ∧ B n = p)

theorem main : H1 → H2 → OMA.R_oeis_a257716_R1.H2 := by
  rintro ⟨_, _, _, _, hinit⟩ ⟨h3, hcov⟩
  refine ⟨fun n hn => ?_, hcov⟩
  by_cases hle : n ≤ 2
  · exact hinit n hn hle
  · exact h3 n (by omega)

end OMA.R_oeis_a257716_R1_H2_R1
