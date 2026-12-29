-- corrects: oeis-a105887
import Mathlib

/-!
# A105887: primes with primitive root -15, by residue modulo 15

Source: https://oeis.org/A105887
Credit: @Jakeybakeypants

The sequence lists the primes `p` for which `-15` is a primitive root. Let `Q(N)` be the number of
terms `p` with `2 < p ≤ N`, and `Q(N, b)` the number of those with `p ≡ b (mod 15)`. The question:
are `Q(N, 7)`, `Q(N, 11)`, `Q(N, 13)` and `Q(N, 14)` asymptotic to `10/47`, `12/47`, `10/47` and
`15/47` times `Q(N)`?

What changed: the original statement joined each of these with a second asymptotic formula, in terms
of the primes `p ≡ b (mod 15)`. The constants printed there are half of what the other formulas
give, so the whole statement contradicted itself. Only the ratios to `Q(N)` are kept, as the
question asks.

## Conventions

* `-15` is a primitive root modulo `p` when its class has multiplicative order `p - 1`.
* `f ~ g` is stated as: `f N / g N` tends to 1.

## Not covered

Artin's conjecture for the base `-15`, that is, `Q(N) ~ (94/95) C N / log N`.
-/

namespace OMA.S_oeis_a105887_c2

/-- Membership in A105887. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (-15 : ZMod p) = p - 1

/-- `Q(N)`: terms `p` of the sequence with `2 < p <= N`. -/
noncomputable def Q (N : ℕ) : ℕ :=
  Set.ncard {p : ℕ | 2 < p ∧ p ≤ N ∧ InSeq p}

/-- `Q(N, b)`: terms `p <= N` of the sequence with `p == b (mod 15)`. For `b ≠ 2` the term 2 is not
counted. -/
noncomputable def Qb (N b : ℕ) : ℕ :=
  Set.ncard {p : ℕ | p ≤ N ∧ InSeq p ∧ p % 15 = b}

/-- The asymptotic equivalence `Q(N, b) ~ r * Q(N)`. -/
def Claim (b : ℕ) (r : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Qb N b : ℝ) / (r * (Q N : ℝ))) Filter.atTop (nhds 1)

/-- The four conjectured asymptotic equivalences. -/
theorem main :
    Claim 7 (10 / 47) ∧ Claim 11 (12 / 47) ∧ Claim 13 (10 / 47) ∧ Claim 14 (15 / 47) := by
  sorry

end OMA.S_oeis_a105887_c2
