-- corrects: mo-279602
import Mathlib

/-!
# The size of the sum of z^H(n), n = 1, ..., N, for z on the unit circle

Source: https://mathoverflow.net/questions/279602
Credit: @yhay81

For a complex number z with |z| = 1 and the harmonic numbers H(n), the source puts
S = z^H(1) + ... + z^H(N) and asks what can be said about S and whether there is a good upper bound.

The former edition stated only the bound |S| ≤ N with equality at z = 1, which a comment by
Robert Israel under the question calls trivial. This edition states, for every z on the unit circle,
the main term of S with a bounded error, the resulting upper bound, and that, for fixed z, the factor
of N in this bound is the exact limit of |S| / N. The source words its question openly; this edition
reads it as asking for the size of S for each z on the unit circle as N grows.

Convention: write z = exp(iθ) with θ real, and z^x = exp(iθx) for real x. Every real θ is allowed, so
every choice of the logarithm of z is covered. The first clause records that θ = arg z gives
the principal power `z ^ x` of Mathlib. Here γ is the Euler-Mascheroni constant.

The main term N exp(iθ(log N + γ)) / (1 + iθ), with error o(N), is the answer of Wille Liu to the
question. The error bound 3 + θ²/4 stated here is explicit and does not depend on N.
-/

namespace OMA.S_mo_279602_c2

/-- The sum of `z ^ H(n)` over `1 ≤ n ≤ N`, where `z = exp(iθ)` and `z ^ x = exp(iθx)`. -/
noncomputable def S (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * θ * ((harmonic n : ℝ) : ℂ))

theorem main :
    (∀ z : ℂ, ‖z‖ = 1 → ∀ N : ℕ,
      S (Complex.arg z) N = ∑ n ∈ Finset.Icc 1 N, z ^ ((harmonic n : ℝ) : ℂ)) ∧
    ∀ θ : ℝ,
      (∀ N : ℕ, 1 ≤ N →
        ‖S θ N - N * Complex.exp (Complex.I * θ *
            ((Real.log N + Real.eulerMascheroniConstant : ℝ) : ℂ)) / (1 + Complex.I * θ)‖
          ≤ 3 + θ ^ 2 / 4) ∧
      (∀ N : ℕ, 1 ≤ N → ‖S θ N‖ ≤ N / √(1 + θ ^ 2) + (3 + θ ^ 2 / 4)) ∧
      Filter.Tendsto (fun N : ℕ => ‖S θ N‖ / N) Filter.atTop (nhds (1 / √(1 + θ ^ 2))) := by
  sorry

end OMA.S_mo_279602_c2
