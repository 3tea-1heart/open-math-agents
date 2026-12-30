-- corrects: mo-417741
import Mathlib

/-!
# Is the number of homomorphisms from a group to `GL_n(𝔽_q)` essentially a polynomial in `q`?

Source: https://mathoverflow.net/questions/417741 (asked by Dr. Evil)
Credit: @yhay81

Fix a group `Γ` and a positive integer `n`, and let `c_n(q)` be the number of homomorphisms from
`Γ` to `GL_n(𝔽_q)`. Question A of the source asks whether `c_n(q)` is a polynomial in `q`. After
David E Speyer's comment that a cyclic group of order `k` with `n = 1` gives `gcd(k, q - 1)`, the
source says that the question should be rephrased as Question B: is `c_n(q)` essentially a
polynomial in `q`? It adds that essentially could mean, for example, excluding some primes, or
allowing quasi-polynomials.

`main` is Question B with both of these relaxations allowed at once: for every finitely generated
group `Γ` and every `n ≥ 1` there are a finite set `S` of excluded primes, a modulus `N ≥ 1` and
polynomials `P 0, ..., P (N - 1)` with rational coefficients such that `c_n(q) = P (q mod N) (q)`
for all powers `q = p ^ k`, `k ≥ 1`, of all primes `p` outside `S`. The accompanying proof refutes
`main`: it gives a finitely presented group with five generators such that, for `n = 2` and all
primes `q = p ≡ 1 (mod 4)` with `p > 3`, the number `c_2(p)` is a fixed polynomial in `p` plus
another fixed nonzero polynomial in `p` times the number of solutions of `x ^ 4 + y ^ 2 = 1` with
`x, y ≠ 0` in `𝔽_p`.

Notes:
* The former edition stated Question A for finite `Γ`, which is the case that the source calls
  known, and without a condition on the characteristic. The present one is about general `Γ`.
* The source fixes an arbitrary group. Finite generation is assumed here because then `c_n(q)` is
  finite and, as the source says, counts points on the representation variety. A counterexample
  to `main` is also a counterexample for arbitrary groups, and to Question A.
* `S`, `N` and the polynomials may depend on `Γ` and `n`. Excluding some primes is read as
  excluding finitely many primes.
* `𝔽_q` is `GaloisField p k`.
* Question C (what is known about `c_n(q)` for further groups) is open-ended and is not treated.
-/

namespace OMA.S_mo_417741_c2

/-- `c_n(q)` for `q = p ^ k`: the number of homomorphisms from `Γ` to `GL_n(𝔽_q)`. -/
noncomputable def homCount (Γ : Type) [Group Γ] (n p k : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card (Γ →* GL (Fin n) (GaloisField p k))

/-- `c_n(q)` is a quasi-polynomial in `q`, after the exclusion of finitely many primes. -/
def EssentiallyPolynomial (Γ : Type) [Group Γ] (n : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (N : ℕ) (P : ℕ → Polynomial ℚ), 0 < N ∧
    ∀ (p k : ℕ) [Fact p.Prime], p ∉ S → 0 < k →
      (homCount Γ n p k : ℚ) = (P (p ^ k % N)).eval ((p ^ k : ℕ) : ℚ)

/-- Question B: for every finitely generated group `Γ` and every `n ≥ 1`, the number of
homomorphisms from `Γ` to `GL_n(𝔽_q)` is essentially a polynomial in `q`. -/
theorem main : ∀ (Γ : Type) [Group Γ], Group.FG Γ → ∀ n : ℕ, 0 < n →
    EssentiallyPolynomial Γ n := by
  sorry

end OMA.S_mo_417741_c2
