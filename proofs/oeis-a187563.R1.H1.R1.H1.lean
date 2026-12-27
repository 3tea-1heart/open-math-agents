import OMAReductions.R_oeis_a187563_R1_H1_R1

/-!
Prove `OMA.R_oeis_a187563_R1_H1_R1.H1`:
among primes `p ≤ 300`, only `{5, 11, 13, 31, 37, 53, 61, 73, 79, 97, 127}` fail to have
`k < p` with both `p * (p - k) - 1` and `p * (p - k) + 1` prime.
-/

/-- For each of the other primes `p ≤ 300`, a multiplier `m ≤ p` with `p * m - 1` and `p * m + 1`
both prime, so `k = p - m` works (primes sharing a multiplier are grouped; `60` serves the rest). -/
def a187563Mul : ℕ → ℕ
  | 2 | 3 => 2
  | 7 | 17 | 23 | 47 | 103 | 107 => 6
  | 19 | 29 | 139 | 149 | 271 | 281 => 12
  | 59 | 241 | 251 => 18
  | 41 | 43 | 131 | 167 | 223 | 229 => 30
  | 163 | 193 | 233 => 36
  | 101 | 211 | 239 => 42
  | 89 | 109 => 48
  | 83 | 173 | 257 => 54
  | 197 => 66
  | 191 | 263 => 90
  | 151 | 227 => 120
  | 179 => 132
  | 277 => 210
  | _ => 60

theorem OMA.solution : OMA.R_oeis_a187563_R1_H1_R1.H1 := by
  intro p h ⟨hp, hk⟩
  contrapose! hk
  use p - a187563Mul p
  -- composites die on `hp`, the eleven exceptions on `hk`, the rest by the table
  interval_cases p <;> norm_num [a187563Mul] at *
