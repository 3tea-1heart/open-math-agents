-- corrects: arxiv-2609.20196
import Mathlib

/-!
# Unconditional rigidity of symmetric holomorphic functions on null-sequence domains

Source: https://arxiv.org/abs/2609.20196
Credit: @yhay81

D. Feldman and J. Bannon, *Rigidity of symmetric holomorphic functions on infinite-dimensional
sequence spaces*. Their rigidity theorem (Theorem `thm:rigidity`) concerns a domain `X` inside
`c * (1, 1, ...) + c_0` which is locally box-open, invariant under finite permutations and
`c_00`-chain-connected, and a symmetric admissibly holomorphic `f` on `X`. It concludes that `f` is
constant, under the additional hypothesis that `Df(x)` vanishes on `c_00` at every point `x`. The
paper proves this vanishing only at coordinates `i` with `x_i = c` of an eventually constant `x`.
The abstract says that unconditional rigidity remains open, because of the finitely many
exceptional coordinates (`x_i` different from `c`), and Remark `rem:obstruction` says that it is
open whether `Df` vanishes on `c_00` at every point under a stronger analytic hypothesis, for
instance continuity of `x ↦ Df(x)`.

`main` has two parts.
1. The rigidity theorem without the additional hypothesis: `Df(x)` vanishes on `c_00` at every
   point of `X`, exceptional coordinates included, and `f` is constant. No stronger analytic
   hypothesis is assumed. Chain-connectedness is kept: the paper's Example `ex:twocosets` shows
   that constancy fails without it.
2. The vanishing question of the remark on domains that are not assumed chain-connected: there it
   fails at an exceptional coordinate of an eventually constant point, even when `x ↦ Df(x)` is
   continuous.

The former edition states the paper's Proposition `prop:tail`, the vanishing at the coordinates
with `x_i = c`, which the paper proves; it does not treat the exceptional coordinates.
Not treated here: the paper's other open problem, the lifting lemma for the zero-set map.

Conventions. The definitions follow Definitions `def:domain` and `def:holomorphic` of the paper.
`c_00` is `ℕ →₀ ℂ` with the supremum norm `supNorm`. A function on `X` is given as a function on all
sequences, and only its values on `X` matter.
-/

namespace OMA.S_arxiv_2609_20196_c2

open Filter Topology

/-- The supremum norm of a finitely supported sequence. -/
noncomputable def supNorm (h : ℕ →₀ ℂ) : ℝ := ⨆ n, ‖h n‖

/-- `σ` moves only finitely many indices. -/
def IsFinitePerm (σ : Equiv.Perm ℕ) : Prop := {n | σ n ≠ n}.Finite

/-- `X` is invariant under finite permutations of the coordinates. -/
def PermInvariant (X : Set (ℕ → ℂ)) : Prop :=
  ∀ x ∈ X, ∀ σ : Equiv.Perm ℕ, IsFinitePerm σ → x ∘ σ ∈ X

/-- `f` is invariant on `X` under finite permutations of the coordinates. -/
def SymmetricOn (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ x ∈ X, ∀ σ : Equiv.Perm ℕ, IsFinitePerm σ → f (x ∘ σ) = f x

/-- Every point of `X` has a sup-norm ball of finitely supported perturbations inside `X`. -/
def LocallyBoxOpen (X : Set (ℕ → ℂ)) : Prop :=
  ∀ x ∈ X, ∃ r > 0, ∀ h : ℕ →₀ ℂ, supNorm h < r → x + ⇑h ∈ X

/-- `z - y` is finitely supported and the segment from `y` to `z` lies in `X`. -/
def SegmentStep (X : Set (ℕ → ℂ)) (y z : ℕ → ℂ) : Prop :=
  ∃ h : ℕ →₀ ℂ, z = y + ⇑h ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, y + (t : ℂ) • ⇑h ∈ X

/-- Any two points of `X` are joined by finitely many finitely supported segments in `X`. -/
def ChainConnected (X : Set (ℕ → ℂ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (SegmentStep X) x y

/-- `f` is admissibly holomorphic on `X` with differential `D`: it is holomorphic in each
coordinate near each point, and has a bounded first-order expansion along `c_00`. -/
def AdmissiblyHolomorphic (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ)
    (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ x ∈ X,
    (∀ k : ℕ, ∀ᶠ w in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun e : ℂ => f (x + ⇑(Finsupp.single k e))) w) ∧
    (∃ C : ℝ, ∀ h : ℕ →₀ ℂ, ‖D x h‖ ≤ C * supNorm h) ∧
    (∀ η > 0, ∃ δ > 0, ∀ h : ℕ →₀ ℂ, supNorm h < δ →
      ‖f (x + ⇑h) - f x - D x h‖ ≤ η * supNorm h)

/-- `x ↦ D x` is continuous on `X`, for the supremum distance between points of `X` and the
operator norm on functionals on `c_00`. -/
def ContinuousDifferential (X : Set (ℕ → ℂ)) (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ x ∈ X, ∀ η > 0, ∃ δ > 0, ∀ y ∈ X, (∀ n, ‖y n - x n‖ ≤ δ) →
    ∀ h : ℕ →₀ ℂ, ‖D y h - D x h‖ ≤ η * supNorm h

theorem main :
    (∀ (c : ℂ) (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ),
      (∀ x ∈ X, Tendsto x atTop (𝓝 c)) →
      LocallyBoxOpen X → PermInvariant X → ChainConnected X →
      AdmissiblyHolomorphic X f D → SymmetricOn X f →
      (∀ x ∈ X, ∀ h : ℕ →₀ ℂ, D x h = 0) ∧ (∀ x ∈ X, ∀ y ∈ X, f x = f y)) ∧
    (∃ (X : Set (ℕ → ℂ)) (f : (ℕ → ℂ) → ℂ) (D : (ℕ → ℂ) → (ℕ →₀ ℂ) →ₗ[ℂ] ℂ),
      (∀ x ∈ X, Tendsto x atTop (𝓝 0)) ∧
      LocallyBoxOpen X ∧ PermInvariant X ∧
      AdmissiblyHolomorphic X f D ∧ ContinuousDifferential X D ∧ SymmetricOn X f ∧
      ∃ x ∈ X, (∀ᶠ n in atTop, x n = 0) ∧ ∃ k, x k ≠ 0 ∧ D x (Finsupp.single k 1) ≠ 0) := by
  sorry

end OMA.S_arxiv_2609_20196_c2
