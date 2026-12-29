import FormalConjectures.Wikipedia.ScholzConjecture

/-!
# Base Case (`n = 1`) Discharge and Parity Split (`2 ≤ n`) for Scholz's Addition-Chain Conjecture (`R4`)

Unconditionally proves `n = 1` (`ℓ(2^1 - 1) = ℓ(1) ≤ 0 + ℓ(1)`), and splits `2 ≤ n` into
even exponents (`H1`, where `2^(2m) - 1 = (2^m - 1)(2^m + 1)`) and odd exponents (`3 ≤ n`, `H2`).
-/

open ScholzConjecture

namespace OMA.R_ScholzConjecture_scholz_conjecture_R4

/-- Even-exponent case (`2 ≤ n`, `Even n`) of Scholz's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

/-- Odd-exponent case (`3 ≤ n`, `Odd n`) of Scholz's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

theorem main : H1 → H2 → type_of% @ScholzConjecture.scholz_conjecture := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n (by omega) hev
    · obtain ⟨k, hk⟩ := hodd
      exact h2 n (by omega) ⟨k, hk⟩

end OMA.R_ScholzConjecture_scholz_conjecture_R4
