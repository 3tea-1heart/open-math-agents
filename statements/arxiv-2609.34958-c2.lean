-- corrects: arxiv-2609.34958
import Mathlib

/-!
# The best constant in the improved Sobolev inequality on the sphere under a barycenter constraint

Source: Guofang Wang and Mingwei Zhang, *Another sharp criterion for Dirac zero modes*, https://arxiv.org/abs/2609.34958,
abstract (definition of `a_n`; "Determining the exact value of a_n remains open") and Section 7,
conjecture (7.2).
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

What changed: the original file states Theorem 1.3 of the paper, `a_n > n(n-2)/(4(n²-3n+1))` for
`n ≥ 5`, which is proved there. The open question is the exact value of `a_n`. Section 7 of the paper
conjectures it, (7.2): `a_n = c*_n := n(n-2)/4 · (2^(2/n) - 1)`, the upper bound given by even
functions with two blow-ups (stated there as easy). Dolbeault conjectured the same value in the class
of even functions. `main` states (7.2) for every `n ≥ 3`; the definitions of the original file are
unchanged.

Notes.
* `IsGLB` is used rather than `sInf` so that an empty or unbounded set gives no junk value.
* The paper states the upper bound `a_n ≤ c*_n` without proof ("it is not difficult to show"), so the
  substance of `main` is the lower bound. For `n = 3`, `c*_3 < n(n-2)/(4(n²-3n+1))`, which is why
  Theorem 1.3 fails for `n = 3`.
-/

namespace OMA.S_arxiv_2609_34958_c2

open MeasureTheory
open scoped ContDiff ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

noncomputable def surface (n : ℕ) : Measure (Sphere n) :=
  (volume : Measure (Space n)).toSphere

noncomputable def tangentialGradient {n : ℕ} (f : Space n → ℝ) (x : Sphere n) :
    Space n :=
  let g := gradient f x.val
  g - (inner ℝ g x.val) • x.val

def SobolevGraph {n : ℕ} (u : Sphere n → ℝ) (g : Sphere n → Space n) : Prop :=
  MemLp u 2 (surface n) ∧ MemLp g 2 (surface n) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧
        (∫ x : Sphere n, (f x.val - u x) ^ 2 ∂(surface n)) +
          (∫ x : Sphere n, ‖tangentialGradient f x - g x‖ ^ 2 ∂(surface n)) < ε

noncomputable def exponent (n : ℕ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) - 2)

noncomputable def defect {n : ℕ} (u : Sphere n → ℝ) : ℝ :=
  ((surface n) Set.univ).toReal ^ (2 / (n : ℝ)) *
      (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) ^ (2 / exponent n) -
    (∫ x : Sphere n, (u x) ^ 2 ∂(surface n))

noncomputable def quotients (n : ℕ) : Set ℝ :=
  {a | ∃ (u : Sphere n → ℝ) (g : Sphere n → Space n),
    SobolevGraph u g ∧ MemLp u (ENNReal.ofReal (exponent n)) (surface n) ∧
    (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 ∧
      0 < defect u ∧
      a = ((∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) -
        ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u) / defect u}

/-- Conjecture (7.2): `a_n = n(n-2)/4 · (2^(2/n) - 1)`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      IsGLB (quotients n) ((n : ℝ) * ((n : ℝ) - 2) / 4 * ((2 : ℝ) ^ (2 / (n : ℝ)) - 1)) := by
  sorry

end OMA.S_arxiv_2609_34958_c2
