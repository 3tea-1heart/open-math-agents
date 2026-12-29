import OMAStatements.S_oeis_a338567_c2

/-!
# Reduction of A338567 via prime gap products

Proves unconditionally that `nextPrime p > p`, `(nextPrime p).Prime`, and
`(nextPrime p * nextPrime (nextPrime p)) % p = ((nextPrime p - p) * (nextPrime (nextPrime p) - p)) % p`.
Splits `OMA.S_oeis_a338567_c2.main` into:
* `H1`: whenever `p >= 3` is prime and `(q - p) * (r - p) < p`, `(q * r) % p` is composite.
* `H2`: among primes `p <= 200`, only `{3, 5, 7, 13, 19, 23, 31, 89, 199}` qualify.
* `H3`: finiteness of the remaining primes `p > 200` with `p <= (q - p) * (r - p)`.
-/

namespace OMA.R_oeis_a338567_c2_R1

open OMA.S_oeis_a338567_c2

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  unfold nextPrime
  have hne : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, hq_ge, hq_p⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq_p⟩
  exact Nat.sInf_mem hne

lemma nextPrime_mul_mod_eq (p : ℕ) :
    (nextPrime p * nextPrime (nextPrime p)) % p =
      ((nextPrime p - p) * (nextPrime (nextPrime p) - p)) % p := by
  set q := nextPrime p
  set r := nextPrime q
  have h1 : p < q := (nextPrime_spec p).1
  have h2 : q < r := (nextPrime_spec q).1
  have hq : q = (q - p) + p := by omega
  have hr : r = (r - p) + p := by omega
  rw [hq, hr, Nat.mul_mod, Nat.add_mod_right, Nat.add_mod_right, ← Nat.mul_mod]
  simp [Nat.add_sub_cancel]

/-- `H1`: for odd primes `p` with `(q - p) * (r - p) < p`, `(q * r) % p` is not prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p →
    ¬ ((nextPrime p * nextPrime (nextPrime p)) % p).Prime

/-- `H2`: every qualifying prime `p <= 200` lies in the known finite set. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 200 →
    ((nextPrime p * nextPrime (nextPrime p)) % p).Prime →
    p ∈ ({3, 5, 7, 13, 19, 23, 31, 89, 199} : Finset ℕ)

/-- `H3`: finiteness of qualifying primes `p > 200` with `p <= (q - p) * (r - p)`. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ 200 < p ∧
    p ≤ (nextPrime p - p) * (nextPrime (nextPrime p) - p) ∧
    ((nextPrime p * nextPrime (nextPrime p)) % p).Prime}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338567_c2.main := by
  intro h1 h2 h3
  have hfin : (({3, 5, 7, 13, 19, 23, 31, 89, 199} : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  refine (hfin.union h3).subset ?_
  intro p ⟨hp, hmp⟩
  by_cases hle : p ≤ 200
  · left
    exact h2 p hp hle hmp
  · right
    refine ⟨hp, by omega, ?_, hmp⟩
    by_contra hlt
    exact h1 p hp (by omega) (by omega) hmp

end OMA.R_oeis_a338567_c2_R1
