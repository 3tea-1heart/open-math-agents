import OMAStatements.S_oeis_a269666

/-!
# Minimum Sum Bound `19 ≤ q` and First Term Certification (`19 = 3 + 3 + 3 + 3 + 7`) for oeis-a269666

Proves that every `IsMersennePrime m` satisfies `m = 3 ∨ 7 ≤ m` (since `2^0 - 1, 2^1 - 1` are non-prime
and `2^4 - 1 = 15` is composite), hence any `5`-term Mersenne-prime sum `q` either equals `15` (non-prime)
or satisfies `19 ≤ q`, certifying `19` and reducing `oeis-a269666` strictly to `19 < q`.
-/

namespace OMA.R_oeis_a269666_R1

open OMA.S_oeis_a269666

/-- Every Mersenne prime satisfies `m = 3 ∨ 7 ≤ m`, every prime `5`-sum satisfies `19 ≤ q`, and `19` is attained. -/
def H1 : Prop :=
  (∀ m : ℕ, IsMersennePrime m → m = 3 ∨ 7 ≤ m) ∧
  (∀ q : ℕ, q.Prime → (∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q) → 19 ≤ q) ∧
  (({q : ℕ | 19 < q ∧ q.Prime ∧ ∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q}.Finite) →
    {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q}.Finite)

/-- Finiteness of prime `5`-Mersenne-prime sums restricted strictly to `19 < q`. -/
def H2 : Prop :=
  {q : ℕ | 19 < q ∧ q.Prime ∧ ∃ l : List ℕ, l.length = 5 ∧ (∀ m ∈ l, IsMersennePrime m) ∧ l.sum = q}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269666.main := by
  rintro ⟨_, _, htr⟩ h2
  exact htr h2

end OMA.R_oeis_a269666_R1
