-- corrects: arxiv-2211.14909
import Mathlib

/-!
# The number of polyominoes is asymptotic to `C n^(-θ) λ^n`

Source: https://arxiv.org/abs/2211.14909, Conjecture 1 (V. Bui): "There exist constants C, θ so
that P(n) ∼ C n^{-θ} λ^n", with C and θ positive (abstract).
Credit: @jarrettbranch (first edition of this statement; the definition of `P` is unchanged)

Let `P(n)` be the number of polyominoes with `n` cells and `λ` Klarner's constant, the limit of
`P(n)^(1/n)`.

What was wrong with the former edition. It stated another conjecture of the source, that
`P(n)/P(n-1)` is increasing. That one does not imply the asymptotic formula, which is the statement
to prove.

Conventions:
* Polyominoes are fixed polyominoes (Klarner's constant is defined from them): finite sets of
  cells of `ℤ × ℤ`, connected through edge-adjacent cells, counted up to translation. Each class
  is counted once through its representative whose least cell, in the order comparing second
  coordinates first and then first coordinates, is `(0, 0)`.
* `lam` is Klarner's constant: the first limit in `main` says so. That this limit exists is a
  theorem of Klarner, so the conjecture is only in the second limit.
* `P(n) ∼ C n^(-θ) λ^n` is stated as: the quotient of the two sides tends to `1`. The value at
  `n = 0`, where the power of zero is a convention, does not matter for the limits.
-/

open Filter Topology

namespace OMA.S_arxiv_2211_14909_c2

/-- The grid graph on `ℤ × ℤ`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun a b => (a.1 = b.1 ∧ (a.2 - b.2 = 1)) ∨ (a.2 = b.2 ∧ (a.1 - b.1 = 1))

/-- `S` is a normalized fixed polyomino. -/
def IsPoly (S : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ S ∧ (∀ c ∈ S, 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)) ∧
    (grid.induce (S : Set (ℤ × ℤ))).Connected

/-- `P(n)`: the number of fixed polyominoes with `n` cells. -/
noncomputable def P (n : ℕ) : ℕ := Nat.card {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S}

/-- Conjecture 1 of arXiv 2211.14909: `P(n) ∼ C n^(-θ) λ^n` with `C, θ > 0`. -/
theorem main : ∃ lam C θ : ℝ, 0 < C ∧ 0 < θ ∧
    Tendsto (fun n : ℕ => (P n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 lam) ∧
    Tendsto (fun n : ℕ => (P n : ℝ) / (C * (n : ℝ) ^ (-θ) * lam ^ n)) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2211_14909_c2
