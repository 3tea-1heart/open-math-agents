import OMAStatements.S_oeis_a330077

namespace OMA.R_oeis_a330077_R2
open OMA.S_oeis_a330077

/-- 若有最小反例，其素因数及指数均受下列界限制。 -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n →
    (∀ m < n, 5040 < m → H m < (m.divisors.card : ℚ)) →
    (n.divisors.card : ℚ) ≤ H n →
    ∃ v : Fin 7 → ℕ, (∀ i, v i ≤ ![17,7,3,2,1,1,1] i) ∧
      n = ∏ i, (![2,3,5,7,11,13,17] i : ℕ) ^ v i

def H2 : Prop :=
  ∀ v : Fin 7 → ℕ, (∀ i, v i ≤ ![17,7,3,2,1,1,1] i) →
    (v 0 ≤ 3) →
    let n := ∏ i, (![2,3,5,7,11,13,17] i : ℕ) ^ v i
    5040 < n → H n < (n.divisors.card : ℚ)

def H3 : Prop :=
  ∀ v : Fin 7 → ℕ, (∀ i, v i ≤ ![17,7,3,2,1,1,1] i) →
    (4 ≤ v 0 ∧ (v 1 ≤ 1 ∨ v 2 ≤ 1)) →
    let n := ∏ i, (![2,3,5,7,11,13,17] i : ℕ) ^ v i
    5040 < n → H n < (n.divisors.card : ℚ)

def H4 : Prop :=
  ∀ v : Fin 7 → ℕ, (∀ i, v i ≤ ![17,7,3,2,1,1,1] i) →
    (4 ≤ v 0 ∧ 2 ≤ v 1 ∧ 2 ≤ v 2) →
    let n := ∏ i, (![2,3,5,7,11,13,17] i : ℕ) ^ v i
    5040 < n → H n < (n.divisors.card : ℚ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a330077.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra! h
    obtain ⟨v,hv,rfl⟩ := h1 n hn ih h
    apply (not_lt_of_ge h)
    by_cases ha : v 0 ≤ 3
    · exact h2 v hv ha hn
    by_cases hb : v 1 ≤ 1 ∨ v 2 ≤ 1
    · exact h3 v hv ⟨by omega, hb⟩ hn
    exact h4 v hv (by omega) hn

end OMA.R_oeis_a330077_R2
