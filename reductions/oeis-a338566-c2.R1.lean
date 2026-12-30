import OMAStatements.S_oeis_a338566_c2

/-!
# Reduction of A338566 via prime gap products

Proves unconditionally that `nextPrime p > p`, `(nextPrime p).Prime`, and
`(p * nextPrime p) % nextPrime (nextPrime p) = ((r - p) * (r - q)) % r` for `q = nextPrime p`,
`r = nextPrime q`. Splits `OMA.S_oeis_a338566_c2.main` into:
* `H1`: whenever `p >= 3` is prime and `(r - p) * (r - q) < r`, `(p * q) % r` is composite.
* `H2`: among primes `p <= 200`, only `{5, 11, 19, 29, 43, 47}` qualify.
* `H3`: finiteness of the remaining primes `p > 200` with `r <= (r - p) * (r - q)`.
-/

namespace OMA.R_oeis_a338566_c2_R1

open OMA.S_oeis_a338566_c2

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  unfold nextPrime
  have hne : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, hq_ge, hq_p⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq_p⟩
  exact Nat.sInf_mem hne

lemma mul_mod_nextPrime_eq (p : ℕ) :
    (p * nextPrime p) % nextPrime (nextPrime p) =
      ((nextPrime (nextPrime p) - p) * (nextPrime (nextPrime p) - nextPrime p)) %
        nextPrime (nextPrime p) := by
  set q := nextPrime p
  set r := nextPrime q
  have h1 : p < q := (nextPrime_spec p).1
  have h2 : q < r := (nextPrime_spec q).1
  have hp_int : (p : ℤ) ≡ -((r - p : ℕ) : ℤ) [ZMOD (r : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by omega⟩
  have hq_int : (q : ℤ) ≡ -((r - q : ℕ) : ℤ) [ZMOD (r : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by omega⟩
  have hmul : (p : ℤ) * (q : ℤ) ≡ ((r - p : ℕ) : ℤ) * ((r - q : ℕ) : ℤ) [ZMOD (r : ℤ)] := by
    have := hp_int.mul hq_int
    simpa [neg_mul_neg] using this
  have hz : ((p * q : ℕ) : ℤ) % (r : ℤ) = (((r - p) * (r - q) : ℕ) : ℤ) % (r : ℤ) := by
    change (p : ℤ) * (q : ℤ) % (r : ℤ) = ((r - p : ℕ) : ℤ) * ((r - q : ℕ) : ℤ) % (r : ℤ)
    exact hmul
  exact_mod_cast hz

/-- `H1`: for odd primes `p` with `(r - p) * (r - q) < r`, `(p * q) % r` is not prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (nextPrime (nextPrime p) - p) * (nextPrime (nextPrime p) - nextPrime p) <
      nextPrime (nextPrime p) →
    ¬ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime

/-- `H2`: every qualifying prime `p <= 200` lies in the known finite set. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 200 →
    ((p * nextPrime p) % nextPrime (nextPrime p)).Prime →
    p ∈ ({5, 11, 19, 29, 43, 47} : Finset ℕ)

/-- `H3`: finiteness of qualifying primes `p > 200` with `r <= (r - p) * (r - q)`. -/
def H3 : Prop :=
  {p : ℕ | p.Prime ∧ 200 < p ∧
    nextPrime (nextPrime p) ≤
      (nextPrime (nextPrime p) - p) * (nextPrime (nextPrime p) - nextPrime p) ∧
    ((p * nextPrime p) % nextPrime (nextPrime p)).Prime}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338566_c2.main := by
  intro h1 h2 h3
  have hfin : (({5, 11, 19, 29, 43, 47} : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  refine (hfin.union h3).subset ?_
  intro p ⟨hp, hmp⟩
  by_cases hle : p ≤ 200
  · left
    exact h2 p hp hle hmp
  · right
    refine ⟨hp, by omega, ?_, hmp⟩
    by_contra hlt
    exact h1 p hp (by omega) (by omega) hmp

end OMA.R_oeis_a338566_c2_R1
