-- corrects: mo-59886
import Mathlib

/-!
# Convex concentration on the hypercube under k-wise independence

Source: https://mathoverflow.net/questions/59886
Credit: @yhay81

The source recalls that for a convex `1`-Lipschitz `F : ℝⁿ → ℝ` and a uniform point `X` of the
`n`-dimensional hypercube, `Pr[|F(X) - M(F)| > t] ≤ 2 exp(-t²)`, with `M(F)` the median. It asks
whether one gets a similar concentration result when `X` is sampled from a `k`-wise independent
distribution over the hypercube. The answer stated here is no.

* First part: for no `k` is there a tail bound `g` with `g(t) → 0` as `t → ∞`, of any shape and
  possibly depending on `k`, that holds for all dimensions `n`, all `k`-wise independent
  distributions, and all convex `1`-Lipschitz `F`. In particular no bound `C exp(-c t²)` with
  `C, c > 0` depending only on `k` holds.
* Second part: this failure is quantitative and allows `k` to grow with `n`. If
  `4 k log₂ n ≤ n` (integer part of the logarithm), then for some such distribution and some such
  `F`, around every centre `M` a deviation larger than `√n / (8 log₂ n)` has probability at
  least `1/2`. For `k` growing faster than this, nothing is claimed.

The source opens by asking whether a version of the inequality for limited independence is known;
this request for literature is not treated.

The former edition tested only the exact bound `2 exp(-t²)` of the fully independent case, with
the same constants, whereas the source asks for a similar result.

Conventions: the hypercube is `{0,1}ⁿ` with the Euclidean metric of `ℝⁿ`. A distribution on it is
`k`-wise independent if any at most `k` coordinates are independent uniform bits. `M` is a median
if `Pr[F(X) ≤ M] ≥ 1/2` and `Pr[F(X) ≥ M] ≥ 1/2`.

The answer of Tom LaGatta gives a counterexample for `k = 1`, and Ori Gurel-Gurevich comments that
`k`-wise independence is not enough for exponential bounds.
-/

namespace OMA.S_mo_59886_c2

open MeasureTheory Filter Topology

/-- The point of `{0,1}ⁿ ⊆ ℝⁿ` with the given bits. -/
noncomputable def pt {n : ℕ} (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else 0)

/-- Any at most `k` coordinates are independent uniform bits. -/
def KWiseIndependent {n : ℕ} (k : ℕ) (μ : Measure (Fin n → Bool)) : Prop :=
  ∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ k →
    μ.real {x | ∀ i ∈ S, x i = b i} = (1 / 2 : ℝ) ^ S.card

/-- `M` is a median of `F(X)` for `X` distributed according to `μ`. -/
def IsMedian {n : ℕ} (μ : Measure (Fin n → Bool)) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : ℝ) : Prop :=
  1 / 2 ≤ μ.real {x | F (pt x) ≤ M} ∧ 1 / 2 ≤ μ.real {x | M ≤ F (pt x)}

theorem main :
    (∀ k : ℕ, ¬ ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ (n : ℕ) (μ : Measure (Fin n → Bool)), IsProbabilityMeasure μ → KWiseIndependent k μ →
        ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ Set.univ F → LipschitzWith 1 F →
          ∀ M : ℝ, IsMedian μ F M →
            ∀ t : ℝ, 0 < t → μ.real {x | t < |F (pt x) - M|} ≤ g t) ∧
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → 4 * k * Nat.log 2 n ≤ n →
      ∃ μ : Measure (Fin n → Bool), IsProbabilityMeasure μ ∧ KWiseIndependent k μ ∧
        ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ Set.univ F ∧ LipschitzWith 1 F ∧
          ∀ M : ℝ, 1 / 2 ≤ μ.real {x | √n / (8 * Nat.log 2 n) < |F (pt x) - M|}) := by
  sorry

end OMA.S_mo_59886_c2
