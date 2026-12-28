-- corrects: mo-199898
import Mathlib

/-!
# Equivalent sequences of Dirichlet series and meromorphic continuation of their products

Source: https://mathoverflow.net/questions/199898
Credit: @yhay81

Let `(f_n)` and `(g_n)` be two sequences of Dirichlet series with positive coefficients, all of which
converge on a common half plane, and suppose that they are equivalent: there is `C > 0` such that
`C^(-1-s) g_n(s) ≤ f_n(s) ≤ C^(1+s) g_n(s)` for all `n` and all real `s` at which all `f_n` and `g_n`
converge. Put `F = ∏ (1 + f_n)` and `G = ∏ (1 + g_n)`, and let `α₀` be the abscissa of convergence
of `F`. The source asks: if `F` has a meromorphic continuation to `Re s > α₀ - δ` for some `δ > 0`,
does `G` have one to `Re s > α₀ - δ'` for some `δ' > 0`? This is the only question of the source, and
the theorem below states the answer yes. The asker's intuition is that the answer is no, and the
accompanying proof is a refutation: take `f_p = p^(-s) / (1 - p^(-s))` and `g_p = (3/2) f_p` for `p`
prime, and `f_n = g_n = 0` otherwise. Then `F` is the Riemann zeta function and `α₀ = 1`, while
`(s-1)^3 G(s)^2` stays between two positive constants as `s` decreases to `1` along the real line, so
`G` would have order `-3/2` at `1`, which is impossible for a meromorphic function.

The former edition stated the Euler product of a Dirichlet L-function, which contains neither
equivalent sequences nor meromorphic continuation.

Conventions. `f n m` is the coefficient of `m^(-s)` in `f_n`, for `m ≥ 1` (`LSeries` ignores `m = 0`).
Coefficients are allowed to be zero, as in the source's own examples, where `f_n = 0` for `n` not prime.
Convergence of a series or a product is unconditional convergence (`LSeriesSummable`, `Multipliable`).
The abscissa `α₀` is a real number, so products that converge on every half plane are not considered.
-/

namespace OMA.S_mo_199898_c2

/-- The value at `s` of the product `∏ (1 + f_n(s))`. -/
noncomputable def product (f : ℕ → ℕ → ℝ) (s : ℂ) : ℂ :=
  ∏' n, (1 + LSeries (fun m => (f n m : ℂ)) s)

/-- All the series `f_n` and the product `∏ (1 + f_n)` converge on the half plane `Re s > α`. -/
def ProductConvergesOn (f : ℕ → ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ s : ℂ, α < s.re → (∀ n, LSeriesSummable (fun m => (f n m : ℂ)) s) ∧
    Multipliable (fun n => 1 + LSeries (fun m => (f n m : ℂ)) s)

/-- The equivalence of two sequences of Dirichlet series defined in the source. -/
def Equivalent (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
    (∀ n, LSeriesSummable (fun m => (f n m : ℂ)) s ∧ LSeriesSummable (fun m => (g n m : ℂ)) s) →
    ∀ n, C ^ (-1 - s) * (LSeries (fun m => (g n m : ℂ)) s).re ≤ (LSeries (fun m => (f n m : ℂ)) s).re ∧
      (LSeries (fun m => (f n m : ℂ)) s).re ≤ C ^ (1 + s) * (LSeries (fun m => (g n m : ℂ)) s).re

/-- The product, given on `Re s > α₀`, has a meromorphic continuation to `Re s > α₀ - δ` for some
`δ > 0`. -/
def ContinuesPast (f : ℕ → ℕ → ℝ) (α₀ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℂ → ℂ, MeromorphicOn H {s : ℂ | α₀ - δ < s.re} ∧
    ∀ s : ℂ, α₀ < s.re → H s = product f s

/-- The question of the source as an affirmative claim: for equivalent sequences, meromorphic continuation of
`F` past its abscissa of convergence implies meromorphic continuation of `G` past the same line. -/
theorem main : ∀ f g : ℕ → ℕ → ℝ, (∀ n m, 0 ≤ f n m) → (∀ n m, 0 ≤ g n m) →
    (∃ α : ℝ, ∀ s : ℂ, α < s.re → ∀ n,
      LSeriesSummable (fun m => (f n m : ℂ)) s ∧ LSeriesSummable (fun m => (g n m : ℂ)) s) →
    Equivalent f g →
    ∀ α₀ : ℝ, IsGLB {α : ℝ | ProductConvergesOn f α} α₀ →
      ContinuesPast f α₀ → ContinuesPast g α₀ := by
  sorry

end OMA.S_mo_199898_c2
