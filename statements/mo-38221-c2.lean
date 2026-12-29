-- corrects: mo-38221
import Mathlib

/-!
# Weighted Hamming distance: is a D-ball a set of minimal boundary?

Source: https://mathoverflow.net/questions/38221
Credit: @yhay81

For binary strings x, y of length n let d_j(x,y) be the Hamming distance between their prefixes of
length j, and let D(x,y) be the maximum over 1 <= j <= n of d_j(x,y) / f(j). The first question of
the source is: is the minimum r-fold boundary under D realized by a D-ball? The source names two
example weights, f(j) = sqrt(j) and f(j) = j / log(j).

The statement says that the answer is no for both weights. A D-ball is compared with all sets of
the same cardinality, and some set has a strictly smaller r-fold boundary:
1. for f(j) = sqrt(j) and every n >= 4, for some real r > 0;
2. for f(j) = sqrt(j) and every integer r >= 1, for all lengths n = m^2 with m >= 2r;
3. for f(j) = j / log(j) and every n >= 6, for some real r > 0.

Conventions. As in the source, the r-fold boundary of A is the set of x with 0 < D(x,A) <= r, where
D(x,A) is the minimum of D(x,y) over y in A, and balls are centered at the zero string. The radius
p of a ball is real, since D takes real values. The logarithm has base 2, and f(1) = 1 replaces the
undefined value 1 / log(1); then 0 < f(j) <= j for all j >= 1.

The former edition stated the size of the boundary of a ball for the ordinary Hamming distance,
which the source recalls before it defines D. The community review of that edition (issue 184027)
already gave the case n = 4, r = 1 of part 2 as a counterexample.

Not treated: the other two questions of the source, whether there is a better definition of D, and
what the minimum size of the r-fold boundary under D is for sets of cardinality k. Weights f other
than the two examples, and sets that lie between two balls, are not treated either.
-/

namespace OMA.S_mo_38221_c2

/-- `d_j(x,y)`: the Hamming distance between the prefixes of length `j` of `x` and `y`. -/
def prefixDist {n : ℕ} (j : ℕ) (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.val < j ∧ x k ≠ y k)).card

/-- `D(x,y)`: the maximum of `d_j(x,y) / f(j)` over `1 ≤ j ≤ n`. -/
noncomputable def D {n : ℕ} (f : ℕ → ℝ) (x y : Fin n → Bool) : ℝ :=
  ⨆ i : Fin n, (prefixDist (i.val + 1) x y : ℝ) / f (i.val + 1)

/-- `D(x,A)`: the minimum of `D(x,y)` over `y ∈ A`. -/
noncomputable def distTo {n : ℕ} (f : ℕ → ℝ) (x : Fin n → Bool)
    (A : Finset (Fin n → Bool)) : ℝ :=
  ⨅ y : A, D f x y

open Classical in
/-- The `D`-ball of radius `p` around the zero string. -/
noncomputable def ball (n : ℕ) (f : ℕ → ℝ) (p : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => D f x (fun _ => false) ≤ p)

open Classical in
/-- The `r`-fold boundary of `A` under `D`. -/
noncomputable def boundary {n : ℕ} (f : ℕ → ℝ) (r : ℝ) (A : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => 0 < distTo f x A ∧ distTo f x A ≤ r)

/-- Every `D`-ball has the smallest `r`-fold boundary among the sets of its cardinality. -/
def BallsMinimal (n : ℕ) (f : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ (p : ℝ) (A : Finset (Fin n → Bool)), A.card = (ball n f p).card →
    (boundary f r (ball n f p)).card ≤ (boundary f r A).card

/-- The weight `f(j) = sqrt(j)`. -/
noncomputable def sqrtWeight (j : ℕ) : ℝ := Real.sqrt j

/-- The weight `f(j) = j / log(j)` for `j ≥ 2`, with `f(1) = 1`. -/
noncomputable def logWeight (j : ℕ) : ℝ := if j ≤ 1 then 1 else (j : ℝ) / Real.logb 2 j

theorem main :
    (∀ n : ℕ, 4 ≤ n → ∃ r : ℝ, 0 < r ∧ ¬ BallsMinimal n sqrtWeight r) ∧
    (∀ r m : ℕ, 1 ≤ r → 2 * r ≤ m → ¬ BallsMinimal (m ^ 2) sqrtWeight (r : ℝ)) ∧
    (∀ n : ℕ, 6 ≤ n → ∃ r : ℝ, 0 < r ∧ ¬ BallsMinimal n logWeight r) := by
  sorry

end OMA.S_mo_38221_c2
