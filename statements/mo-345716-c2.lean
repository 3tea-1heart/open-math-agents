-- corrects: mo-345716
import Mathlib

/-!
# When does a linear polynomial vanish on the zeros of x₁² + ⋯ + x_d² - c over 𝔽_p?

Source: https://mathoverflow.net/questions/345716
Credit: @yhay81

The source takes a prime `p`, `2 ≤ d ≪ p`, `M = x₁² + ⋯ + x_d² - c` and a nontrivial
`L = a₁x₁ + ⋯ + a_d x_d + a₀` over `𝔽_p`, and asks whether it is possible that `M(x) = 0`
implies `L(x) = 0` for all `x ∈ 𝔽_p^d`.

The statement gives the answer for each choice of `p`, `d`, `c` and `L`, with `p` odd and `d ≥ 2`:
this happens exactly when `d = 2`, `c = 0`, `p ≡ 3 (mod 4)` and `a₀ = 0`. In particular it never
happens for `d ≥ 3`, and for `d = 2` it never happens when `c ≠ 0`.

The former edition only stated that examples with `d = 2` exist for arbitrarily large `p`;
it did not say what happens for `d ≥ 3` or for the other values of `c`.

Conventions. `Nontrivial` means that `L` is not the zero polynomial. The source gives no precise
meaning to `d ≪ p`; the statement needs no such bound, only `p ≠ 2`.

The proof uses the idea of Fedor Petrov's comment: changing the sign of a coordinate preserves `M`,
so it is enough to find a zero of `M` at which that coordinate is not zero.
The source also asks for a more direct way than its exponential sum estimate; that is a request
for a method and is not part of the formal statement.
-/

namespace OMA.S_mo_345716_c2

open MvPolynomial

/-- `M = x₁² + ⋯ + x_d² - c`. -/
noncomputable def M {p d : ℕ} (c : ZMod p) : MvPolynomial (Fin d) (ZMod p) :=
  ∑ i, X i ^ 2 - C c

/-- `L = a₁x₁ + ⋯ + a_d x_d + a₀`. -/
noncomputable def L {p d : ℕ} (a : Fin d → ZMod p) (a₀ : ZMod p) :
    MvPolynomial (Fin d) (ZMod p) :=
  ∑ i, C (a i) * X i + C a₀

theorem main : ∀ p d : ℕ, p.Prime → p ≠ 2 → 2 ≤ d →
    ∀ (c : ZMod p) (a : Fin d → ZMod p) (a₀ : ZMod p), L a a₀ ≠ 0 →
      ((∀ x : Fin d → ZMod p, eval x (M c) = 0 → eval x (L a a₀) = 0) ↔
        d = 2 ∧ c = 0 ∧ p % 4 = 3 ∧ a₀ = 0) := by
  sorry

end OMA.S_mo_345716_c2
