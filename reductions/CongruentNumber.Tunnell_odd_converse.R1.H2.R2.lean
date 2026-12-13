import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1

/-!
# Split of `CongruentNumber.Tunnell_odd_converse.R1.H2` by Residue `n mod 4` (`1` vs `3`)

Separates odd squarefree `127 ≤ n` into `n % 4 = 1` (root number `+1` / even parity) and
`n % 4 = 3` (root number `-1` / odd parity, congruent to `3` or `7 mod 8`).
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R2

/-- Tunnell odd converse for `129 ≤ n`, squarefree, `n % 4 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 129 ≤ n → Squarefree n → n % 4 = 1 →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    CongruentNumber.congruentNumber n

/-- Tunnell odd converse for `127 ≤ n`, squarefree, `n % 4 = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → n % 4 = 3 →
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    CongruentNumber.congruentNumber n

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H2 := by
  intro h1 h2 n hn hsq hodd hcard
  obtain ⟨k, hk⟩ := hodd
  by_cases hmod : n % 4 = 1
  · exact h1 n (by omega) hsq hmod hcard
  · exact h2 n hn hsq (by omega) hcard

end OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R2
