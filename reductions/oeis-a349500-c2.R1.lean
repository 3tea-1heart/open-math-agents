import OMAStatements.S_oeis_a349500_c2

/-!
# Reduction of A349500 by excluding primes and prime squares

Splits `OMA.S_oeis_a349500_c2.main` into:
* `H1`: no prime is a harmonic (Ore) number.
* `H2`: no square of a prime is a harmonic (Ore) number.
* `H3`: no two consecutive integers, neither a prime nor a prime square, are both harmonic.
-/

namespace OMA.R_oeis_a349500_c2_R1

open OMA.S_oeis_a349500_c2

/-- `H1`: no prime is an Ore harmonic number. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ IsHarmonic p

/-- `H2`: no square of a prime is an Ore harmonic number. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ IsHarmonic (p ^ 2)

/-- `H3`: remaining consecutive pairs avoiding primes and prime squares. -/
def H3 : Prop :=
  ∀ n : ℕ, ¬ n.Prime → ¬ (n + 1).Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2 ∧ n + 1 ≠ p ^ 2) →
    IsHarmonic n → ¬ IsHarmonic (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349500_c2.main := by
  intro h1 h2 h3 n hn hns
  by_cases hp1 : n.Prime
  · exact h1 n hp1 hn
  by_cases hp2 : (n + 1).Prime
  · exact h1 (n + 1) hp2 hns
  exact h3 n hp1 hp2 (fun p hp =>
    ⟨fun heq => h2 p hp (heq ▸ hn), fun heq => h2 p hp (heq ▸ hns)⟩) hn hns

end OMA.R_oeis_a349500_c2_R1
