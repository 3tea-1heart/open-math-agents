import Mathlib

/-!
# Is the closure of the real solvable numbers under real roots of trinomials real closed?

Source: https://mathoverflow.net/questions/518307
Credit: @SkylerIreland

Is `M = ℝ ∩ ℚ̄`, where `M` is the closure of the real solvable numbers under taking real roots of
trinomials?

* `L = ℝ ∩ ℚ^solv`: the real algebraic numbers whose Galois closure over `ℚ` has solvable Galois
  group.
* `M`: the smallest subfield of `ℝ` containing `L` such that whenever `a, b ∈ M`, `n ≥ 2` and
  `τ ∈ ℝ` with `τ^n + a τ + b = 0`, then `τ ∈ M`.

The Galois closure of `ℚ(x)` is the splitting field of the minimal polynomial of `x`, whose Galois
group is `(minpoly ℚ x).Gal`. `M` is the infimum of all subfields with the two properties, and
`ℝ ∩ ℚ̄` is the set of real numbers algebraic over `ℚ`.
-/

namespace OMA.S_trinomial_closure_of_real_solvable_numbers

/-- `L`: the real algebraic numbers whose Galois closure over `ℚ` has solvable Galois group. -/
def L : Set ℝ :=
  {x | IsAlgebraic ℚ x ∧ IsSolvable (minpoly ℚ x).Gal}

/-- `K` contains every real root `τ` of a trinomial `τ^n + a τ + b` with `a, b ∈ K`, `n ≥ 2`. -/
def TrinomialClosed (K : Subfield ℝ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ n : ℕ, 2 ≤ n → ∀ τ : ℝ, τ ^ n + a * τ + b = 0 → τ ∈ K

/-- `M`: the smallest trinomial-closed subfield of `ℝ` containing `L`. -/
noncomputable def M : Subfield ℝ :=
  sInf {K : Subfield ℝ | L ⊆ K ∧ TrinomialClosed K}

theorem main : (M : Set ℝ) = {x : ℝ | IsAlgebraic ℚ x} := by
  sorry

end OMA.S_trinomial_closure_of_real_solvable_numbers
