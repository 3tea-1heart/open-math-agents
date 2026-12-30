import OMAStatements.S_oeis_a330433_c2

/-!
# Reduction of A330433 into composite, non-2p, and remaining cases

Splits `OMA.S_oeis_a330433_c2.main` into:
* `H1`: no term is prime (the unique prime partition of a prime `k` with least part `k` is `{k}`).
* `H2`: no term equals `2 * p` for a prime `p` (the unique prime partition of `2 * p` with least
  part `p` is `{p, p}`).
* `H3`: every remaining term (not of the form `2 * p`) is odd.
-/

namespace OMA.R_oeis_a330433_c2_R1

open OMA.S_oeis_a330433_c2

/-- `H1`: every term of A330433 is composite. -/
def H1 : Prop :=
  ∀ k : ℕ, IsTerm k → ¬ k.Prime

/-- `H2`: no term of A330433 is twice a prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ¬ IsTerm (2 * p)

/-- `H3`: every term not equal to `2 * p` for any prime `p` is odd. -/
def H3 : Prop :=
  ∀ k : ℕ, IsTerm k → (∀ p : ℕ, p.Prime → k ≠ 2 * p) → Odd k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a330433_c2.main := by
  intro h1 h2 h3 k hk
  refine ⟨h3 k hk ?_, h1 k hk⟩
  intro p hp hkp
  subst hkp
  exact h2 p hp hk

end OMA.R_oeis_a330433_c2_R1
