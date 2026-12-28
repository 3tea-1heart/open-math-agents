-- corrects: mo-219262
import Mathlib

/-!
# Asymptotic independence of the Fourier coefficients of a random sign sequence

Source: https://mathoverflow.net/questions/219262
Credit: @yhay81

The question. Let `S = (s_0, ..., s_{N-1})` be uniformly distributed on `{-1,1}^N`, `N` prime, and let
`ŝ_q = N^(-1/2) * ∑_k ζ^(q k) s_k` with `ζ = exp(2 π i / N)`. For a map `f` from the complex plane to a
finite set (a "fixed-information" map), the source asks: "Is it true, say for particular kinds of
fixed-information maps, that `f(ŝ_q)` and `f(ŝ_q')`, `q ≠ q'`, are independent as `N → ∞`?", where
`q, q'` range over `{1, ..., (N-1)/2}`.

The statement says yes for every `f` with finite range whose level sets have boundary of Lebesgue
measure zero in the plane. This regularity condition is our choice of the "particular kinds" of maps.
It covers the example of the source, the rounded magnitude with one extra value for all magnitudes
beyond a bound, whenever the rounding cuts the magnitudes into finitely many intervals: the boundaries
of the level sets then lie in finitely many circles around `0` (possibly of radius `0`).

Independence as `N → ∞` means: the joint probability of `f(ŝ_q) = a` and `f(ŝ_q') = b` differs from
the product of the two probabilities by less than any given `ε`, once `N` is large. The threshold does
not depend on `q`, `q'`, `a`, `b`, so `q` and `q'` may vary with `N`. The source asks no other question;
its remark that each `ŝ_q` is normal in the limit is not part of the statement.

The former edition stated only the vanishing of the geometric sum `∑_k ζ^(d k)` over one period and
contained no random variables, no independence and no limit.

The approach through the Gaussian limit of the pair `(ŝ_q, ŝ_q')`, whose two components are independent
in the limit, is the one described in the answer by Veit Elser, who credits help from P. Diaconis.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_219262_c2

/-- The uniform distribution on the hypercube `{-1,1}^N`. -/
noncomputable def signLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  uniformOn (Set.univ.pi fun _ => {-1, 1})

/-- The Fourier coefficient `ŝ_q = N^(-1/2) * ∑_k ζ^(q k) s_k`, where `ζ = exp(2 π i / N)`. -/
noncomputable def sHat (N q : ℕ) (s : Fin N → ℝ) : ℂ :=
  1 / (Real.sqrt N : ℂ) *
    ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I / N) ^ (q * (k : ℕ)) * (s k : ℂ)

theorem main : ∀ (α : Type) [Finite α] (f : ℂ → α),
    (∀ a : α, volume (frontier (f ⁻¹' {a})) = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N.Prime → N₀ ≤ N →
      ∀ q ∈ Finset.Icc 1 ((N - 1) / 2), ∀ q' ∈ Finset.Icc 1 ((N - 1) / 2), q ≠ q' →
        ∀ a b : α,
          |(signLaw N).real {s | f (sHat N q s) = a ∧ f (sHat N q' s) = b} -
            (signLaw N).real {s | f (sHat N q s) = a} *
              (signLaw N).real {s | f (sHat N q' s) = b}| < ε := by
  sorry

end OMA.S_mo_219262_c2
