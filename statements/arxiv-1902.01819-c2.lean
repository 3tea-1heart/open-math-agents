-- corrects: arxiv-1902.01819
import Mathlib

/-!
# Asymptotic normality of the ranks of the Khovanov homology of the weaving knots W(3, n)

Source: https://arxiv.org/abs/1902.01819 (Rama Mishra and Ross Staffeldt, "Polynomial Invariants,
Knot Homologies, and Higher Twist Numbers of Weaving Knots W(3,n)"). The abstract states the
authors' conjecture that, asymptotically as `n` grows large, the ranks of the Khovanov homology
groups of `W(3,n)` are normally distributed. This file states that conjecture.

What was wrong with the former edition: it stated the palindromic identities for the Hecke algebra
coefficients of `W(3,n)`, which the paper proves, and not the conjecture.

The statement: rational Khovanov homology is defined here from the diagram, with no hypothesis
taken from the literature. As in the paper's tables, `gcd(3,n) = 1`, so that `W(3,n)` is a knot. As
in its section 7, the ranks `dim H^{i,2i+1}` on the line `j - 2i = 1` are divided by their total. This gives
a probability distribution on the integers `i`. The theorem says that its distribution function,
standardised by its mean and standard deviation, tends to that of `N(0,1)` at every real `x` as
`n → ∞` through the integers prime to `3`. The same is stated for the other line `j - 2i = -1`,
which the paper calls essentially redundant; by the theorem of Lee quoted in the paper all the
homology lies on these two lines.

Conventions: `W(3,n)` is the closure of `(σ₁σ₂⁻¹)ⁿ`, with `n` positive and `n` negative crossings.
The complex is Khovanov's, in the basis of Kauffman states with a label `v₊` or `v₋` on each
circle, over `ℚ`.
The paper does not define the mode of convergence; convergence of the standardised distribution
functions is the usual meaning of asymptotic normality. The mean and the standard deviation are
those of the ranks themselves; the paper's numerical tables use instead the parameters of a
quadratic function fitted to the logarithms of the normalised ranks.

Where the argument comes from: the passage from the Jones polynomial to the ranks is that of
section 6 of the paper, which uses theorems quoted from Lee; the proof file proves the cases of
these theorems that it needs. The limit is then taken with characteristic functions.

Not treated: links `W(3,n)` with `3 ∣ n`, torsion in integral homology, the geometric significance
of the standard deviation (which the paper calls an open question), the paper's conjecture that the
`k`-th twist number of `W(3,n)` is a polynomial in `n` of degree `k`, and its questions on the volume
of the complement.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1902_01819_c2

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

/-- `W(3,n)` is the closure of the 3-braid `(σ₁σ₂⁻¹)ⁿ`, with crossings `k = 0, …, 2n-1` in braid
order: for even `k` a positive crossing of the strand positions `0, 1`, for odd `k` a negative
crossing of the positions `1, 2`. A Kauffman state `s` chooses the `0`-smoothing (`false`) or the
`1`-smoothing (`true`) at each crossing. The smoothing keeps the two strands parallel iff it is the
`0`-smoothing of a positive crossing or the `1`-smoothing of a negative one. -/
def Parallel {n : ℕ} (s : Fin (2 * n) → Bool) (k : Fin (2 * n)) : Prop :=
  if k.val % 2 = 0 then s k = false else s k = true

/-- The point `(k, p)` lies on strand position `p` just before crossing `k`; crossing `k` sits
between the levels `k` and `finRotate _ k` (which is `k + 1`, cyclically). `Joined s` relates points
joined by an arc of the diagram smoothed according to `s`. -/
def Joined {n : ℕ} (s : Fin (2 * n) → Bool) (a b : Fin (2 * n) × Fin 3) : Prop :=
  (b.1 = finRotate _ a.1 ∧ a.2 = b.2 ∧
    (Parallel s a.1 ∨ a.2.val = 2 - 2 * (a.1.val % 2))) ∨
  (a.1 = b.1 ∧ ∃ k : Fin (2 * n), ¬ Parallel s k ∧ (a.1 = k ∨ a.1 = finRotate _ k) ∧
    a.2.val = k.val % 2 ∧ b.2.val = k.val % 2 + 1)

/-- The circles of the smoothed diagram. -/
abbrev Circle {n : ℕ} (s : Fin (2 * n) → Bool) : Type := Quot (Joined s)

/-- Enhanced states: a state with a label `v₊` (`true`) or `v₋` (`false`) on each circle. They form
the standard basis of Khovanov's chain complex. -/
abbrev Enhanced (n : ℕ) : Type := Σ s : Fin (2 * n) → Bool, (Circle s → Bool)

noncomputable instance (n : ℕ) : Fintype (Enhanced n) := Fintype.ofFinite _

/-- Homological degree `i = #(1-smoothings) - n₋`, where `n₋ = n`. -/
def hdeg {n : ℕ} (e : Enhanced n) : ℤ := (Finset.univ.filter fun k => e.1 k = true).card - (n : ℤ)

/-- Quantum degree `j = #v₊ - #v₋ + i + n₊ - n₋`, where `n₊ = n₋ = n`. -/
noncomputable def qdeg {n : ℕ} (e : Enhanced n) : ℤ :=
  (∑ᶠ c : Circle e.1, if e.2 c = true then (1 : ℤ) else -1) + hdeg e

/-- `Edge e e' k`: the basis element `e'` occurs in the part of `d e` belonging to crossing `k`. The
state changes from `0` to `1` at `k`, the labels of the circles away from `k` are kept, and the
quantum degree is kept. This encodes `v₊v₊ ↦ v₊`, `v₊v₋, v₋v₊ ↦ v₋`, `v₋v₋ ↦ 0` when two circles
merge and `v₊ ↦ v₊v₋ + v₋v₊`, `v₋ ↦ v₋v₋` when a circle splits. -/
def Edge {n : ℕ} (e e' : Enhanced n) (k : Fin (2 * n)) : Prop :=
  e.1 k = false ∧ e'.1 = Function.update e.1 k true ∧ qdeg e' = qdeg e ∧
  ∀ a, (∀ b : Fin (2 * n) × Fin 3, (b.1 = k ∨ b.1 = finRotate _ k) →
      (b.2.val = k.val % 2 ∨ b.2.val = k.val % 2 + 1) →
        Quot.mk (Joined e.1) a ≠ Quot.mk (Joined e.1) b) →
    e'.2 (Quot.mk _ a) = e.2 (Quot.mk _ a)

/-- Khovanov's differential over `ℚ`, with the usual sign `(-1)^#{l < k : e.1 l = 1}`. -/
noncomputable def d (n : ℕ) : (Enhanced n → ℚ) →ₗ[ℚ] (Enhanced n → ℚ) :=
  Matrix.mulVecLin fun e' e => ∑ k, if Edge e e' k then
    (-1) ^ (Finset.univ.filter fun l => l < k ∧ e.1 l = true).card else 0

/-- The chains of bidegree `(i, j)`. -/
noncomputable def chains (n : ℕ) (i j : ℤ) : Submodule ℚ (Enhanced n → ℚ) :=
  Submodule.span ℚ ((fun e => Pi.single e 1) '' {e | hdeg e = i ∧ qdeg e = j})

/-- `kh n i j = dim H^{i,j}(W(3,n); ℚ)`: cycles of bidegree `(i, j)` modulo boundaries. -/
noncomputable def kh (n : ℕ) (i j : ℤ) : ℕ :=
  Module.finrank ℚ (↥(LinearMap.ker (d n) ⊓ chains n i j) ⧸
    ((chains n (i - 1) j).map (d n)).submoduleOf (LinearMap.ker (d n) ⊓ chains n i j))

/-- The Betti numbers on the line `j = 2i + ε`, where `ε = 1` or `ε = -1`. -/
noncomputable def betti (n : ℕ) (ε i : ℤ) : ℕ := kh n i (2 * i + ε)

/-- Total rank on the line. -/
noncomputable def total (n : ℕ) (ε : ℤ) : ℝ := ∑ᶠ i : ℤ, (betti n ε i : ℝ)

/-- Mean of the distribution giving `i` the weight `betti n ε i / total n ε`. -/
noncomputable def mean (n : ℕ) (ε : ℤ) : ℝ := (∑ᶠ i : ℤ, (i : ℝ) * betti n ε i) / total n ε

/-- Standard deviation of that distribution. -/
noncomputable def sd (n : ℕ) (ε : ℤ) : ℝ :=
  √((∑ᶠ i : ℤ, ((i : ℝ) - mean n ε) ^ 2 * betti n ε i) / total n ε)

theorem main : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ x : ℝ, Tendsto
    (fun n : ℕ => (∑ᶠ (i : ℤ) (_ : (i : ℝ) ≤ mean n ε + x * sd n ε), (betti n ε i : ℝ)) / total n ε)
    (atTop ⊓ 𝓟 {n | Nat.Coprime 3 n}) (𝓝 (cdf (gaussianReal 0 1) x)) := by
  sorry

end OMA.S_arxiv_1902_01819_c2
