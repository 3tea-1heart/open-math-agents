-- corrects: mo-392342
import Mathlib

/-!
# Multivariate extensions of the Ledoux--Talagrand contraction principle

Source: https://mathoverflow.net/questions/392342
Credit: @yhay81

The Ledoux--Talagrand contraction principle: for independent Rademacher signs `ε_i`, contractions
`φ_i : ℝ → ℝ` with `φ_i(0) = 0`, a nonnegative nondecreasing convex `F` on `[0, ∞)` and a bounded
`T ⊆ ℝⁿ`,
`E F(½ sup_{t ∈ T} |∑_i ε_i φ_i(t_i)|) ≤ E F(|sup_{t ∈ T} ∑_i ε_i t_i|)`.
The main question asks for extensions to maps `φ_i : ℝ^d → ℝ` and points `t_i ∈ ℝ^d` for general
`F`, hopefully with constants not exponentially dependent on `d`; the case `F(x) = e^{λx}`,
`λ > 0`, is of particular interest. The source recalls a result of Maurer for `F` the identity:
`E sup_t ∑_i ε_i φ_i(t_i) ≤ √2 E sup_t ∑_i ∑_k ε_{ik} t_{ik}`, with `φ_i` contractions for the
`ℓ₂` norm.

The former edition stated only the answer to the minor question, whether `φ_i(0) = 0` is needed.

Stated here: the answer to the main question is yes, with the constant `√3` for every `d`.
For contractions `φ_i` with respect to the `ℓ₂` norm with `φ_i(0) = 0`, and signs `ε_{ik}`:
1. for every nondecreasing convex `F : ℝ → ℝ` (so also for `F(x) = e^{λx}`),
   `E F(sup_t ∑_i ε_i φ_i(t_i)) ≤ E F(√3 sup_t ∑_i ∑_k ε_{ik} t_{ik})`;
2. for every nonnegative nondecreasing convex `F` on `[0, ∞)`,
   `E F(½ sup_t |∑_i ε_i φ_i(t_i)|) ≤ E F(√3 |sup_t ∑_i ∑_k ε_{ik} t_{ik}|)`.

Conventions: `T` is any nonempty bounded set of `n`-tuples of points of `ℝ^d`; the source takes
products `T = ∏_i T_i`, which are a special case. An expectation over independent signs is the
average over all sign patterns, a sign being `1` for `true` and `-1` for `false`. In part 2 only
the values of `F` on `[0, ∞)` matter. Nothing is claimed about the best constant.
-/

namespace OMA.S_mo_392342_c2

/-- The sign `1` or `-1` encoded by a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The process `∑_i ε_i φ_i(t_i)`. -/
noncomputable def lhs {n d : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ε : Fin n → Bool)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, sgn (ε i) * φ i (t i)

/-- The process `∑_i ∑_k ε_{ik} t_{ik}`. -/
noncomputable def rhs {n d : ℕ} (ε : Fin n → Fin d → Bool)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ k, sgn (ε i k) * t i k

/-- Multivariate contraction principle for general convex nondecreasing `F`, with a constant that
does not depend on the dimension `d`. -/
theorem main : ∀ (n d : ℕ) (T : Set (Fin n → EuclideanSpace ℝ (Fin d))),
    Bornology.IsBounded T → T.Nonempty →
    ∀ φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ, (∀ i, LipschitzWith 1 (φ i)) →
    (∀ i, φ i 0 = 0) →
    (∀ F : ℝ → ℝ, Monotone F → ConvexOn ℝ Set.univ F →
      (∑ ε : Fin n → Bool, F (⨆ t : T, lhs φ ε t)) / 2 ^ n ≤
        (∑ ε : Fin n → Fin d → Bool, F (√3 * ⨆ t : T, rhs ε t)) / 2 ^ (n * d)) ∧
    (∀ F : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ F x) → MonotoneOn F (Set.Ici 0) →
      ConvexOn ℝ (Set.Ici 0) F →
      (∑ ε : Fin n → Bool, F (1 / 2 * ⨆ t : T, |lhs φ ε t|)) / 2 ^ n ≤
        (∑ ε : Fin n → Fin d → Bool, F (√3 * |⨆ t : T, rhs ε t|)) / 2 ^ (n * d)) := by
  sorry

end OMA.S_mo_392342_c2
