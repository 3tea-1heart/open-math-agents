-- corrects: arxiv-2002.05309
import Mathlib

/-!
# An O(1/T) duality gap for stochastic strongly convex-strongly concave min-max problems

Source: https://arxiv.org/abs/2002.05309
Yan Yan, Yi Xu, Qihang Lin, Wei Liu, Tianbao Yang,
*Optimal Epoch Stochastic Gradient Descent Ascent Methods for Min-Max Optimization*.
Credit: @yhay81

The abstract says that it is still unclear whether a fast rate of `O(1/T)` for the duality gap is
achievable for stochastic min-max optimization under strong convexity and strong concavity; the
paper answers this positively, without smoothness or structural assumptions. The former edition
stated only the inequality of the paper's key lemma, which involves no stochastic method and no
rate. This edition states that the rate is achievable.

Setting, as in the paper: `X ⊆ ℝ^d` and `Y ⊆ ℝ^n` are closed convex sets, `f` is continuous on
`X × Y`, `μ`-strongly convex in `x` and `lam`-strongly concave in `y`. At a feasible point the
oracle uses a fresh independent sample and returns a pair whose mean consists of a subgradient in
`x` and a supergradient in `y`. The paper assumes `E exp(‖G_x‖² / B₁²) ≤ e` and
`E exp(‖G_y‖² / B₂²) ≤ e`; here only the weaker second moment bounds `E ‖G_x‖² ≤ B₁²` and
`E ‖G_y‖² ≤ B₂²` are assumed, at every feasible point (which forces `X` and `Y` to be bounded).

Claim: there is an absolute constant `C` such that for all `X`, `Y`, `μ`, `lam` some first-order
method, chosen before `f`, the oracle, `B₁` and `B₂` are revealed, has after `T` oracle calls an
expected duality gap of at most `C (B₁² / μ + B₂² / lam) / T`, for every `T ≥ 1`. (The gap of the
output is also stated to be measurable, so that this is an expectation in the usual sense.)

The proof takes `C = 36` and projected stochastic gradient descent ascent with step sizes
`4 / (μ (t + 1))` and `4 / (lam (t + 1))` and averages weighted by `t + 1`; this is not the
epoch-wise method of the paper.

Not treated: whether the particular method Epoch-GDA of the paper attains the rate, the high
probability form of the paper's theorem, the optimality of the rate, and the weakly convex-strongly
concave case.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace OMA.S_arxiv_2002_05309_c2

/-- A deterministic first-order method on `X × Y`. The point `query t h` at which the oracle is
called at time `t` and the point `output T h` returned after `T` calls are feasible points that
depend only on the oracle answers `h` received so far. -/
structure Method {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (X : Set E) (Y : Set F) where
  query : (t : ℕ) → (Fin t → E × F) → E × F
  output : (T : ℕ) → (Fin T → E × F) → E × F
  query_mem : ∀ t h, query t h ∈ X ×ˢ Y
  output_mem : ∀ T h, output T h ∈ X ×ˢ Y
  measurable_query : ∀ t, Measurable (query t)
  measurable_output : ∀ T, Measurable (output T)

/-- The first `t` oracle answers when the method `M` is run with the oracle `G` and the samples
`s 0, s 1, ...`. -/
def Method.answers {E F Ξ : Type*} [MeasurableSpace E] [MeasurableSpace F] {X : Set E} {Y : Set F}
    (M : Method X Y) (G : E × F → Ξ → E × F) (s : ℕ → Ξ) : (t : ℕ) → Fin t → E × F
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (M.answers G s t) (G (M.query t (M.answers G s t)) (s t))

/-- `G` is a stochastic first-order oracle for `f` on `X × Y` with sample law `P`: its mean is a
subgradient of `f` in `x` and a supergradient in `y`, and its second moments are bounded. (The
means exist by the moment bounds.) -/
structure IsOracle {E F Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [MeasurableSpace Ξ] (X : Set E) (Y : Set F) (f : E → F → ℝ) (P : Measure Ξ)
    (G : E × F → Ξ → E × F) (B₁ B₂ : ℝ) : Prop where
  measurable : Measurable (Function.uncurry G)
  subgradient : ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X,
    f x y + ⟪∫ ξ, (G (x, y) ξ).1 ∂P, x' - x⟫_ℝ ≤ f x' y
  supergradient : ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y,
    f x y' ≤ f x y + ⟪∫ ξ, (G (x, y) ξ).2 ∂P, y' - y⟫_ℝ
  moment_fst : ∀ x ∈ X, ∀ y ∈ Y, ∫⁻ ξ, ‖(G (x, y) ξ).1‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B₁ ^ 2)
  moment_snd : ∀ x ∈ X, ∀ y ∈ Y, ∫⁻ ξ, ‖(G (x, y) ξ).2‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B₂ ^ 2)

/-- The duality gap `max_{y' ∈ Y} f(x, y') - min_{x' ∈ X} f(x', y)` at a feasible point
`z = (x, y)`, written as the supremum of `f(x, y') - f(x', y)`. (For feasible `z` this supremum is
nonnegative, so the truncation at `0` has no effect.) -/
noncomputable def dualityGap {E F : Type*} (X : Set E) (Y : Set F) (f : E → F → ℝ) (z : E × F) :
    ℝ≥0∞ :=
  ⨆ x' ∈ X, ⨆ y' ∈ Y, ENNReal.ofReal (f z.1 y' - f x' z.2)

theorem main : ∃ C : ℝ, ∀ (d n : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (Y : Set (EuclideanSpace ℝ (Fin n))) (μ lam : ℝ),
    IsClosed X → Convex ℝ X → X.Nonempty → IsClosed Y → Convex ℝ Y → Y.Nonempty →
    0 < μ → 0 < lam →
    ∃ M : Method X Y,
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn (Function.uncurry f) (X ×ˢ Y) →
      (∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ f x y)) →
      (∀ x ∈ X, StrongConcaveOn Y lam (f x)) →
      ∀ {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] (P : Measure Ξ) (Q : Measure Ω)
        [IsProbabilityMeasure Q]
        (G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) → Ξ →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) (B₁ B₂ : ℝ) (ξ : ℕ → Ω → Ξ),
      IsOracle X Y f P G B₁ B₂ →
      (∀ t, Measurable (ξ t)) → iIndepFun ξ Q → (∀ t, Q.map (ξ t) = P) →
      ∀ T : ℕ, 1 ≤ T →
        Measurable (fun ω ↦ dualityGap X Y f (M.output T (M.answers G (fun t ↦ ξ t ω) T))) ∧
        ∫⁻ ω, dualityGap X Y f (M.output T (M.answers G (fun t ↦ ξ t ω) T)) ∂Q ≤
          ENNReal.ofReal (C * (B₁ ^ 2 / μ + B₂ ^ 2 / lam) / T) := by
  sorry

end OMA.S_arxiv_2002_05309_c2
