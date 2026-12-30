import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H4.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388682

/-!
# Base-scale check at generation 31 and strictly positive first-quadrant pocket for `n ≥ 6`

Separates the base scale `n = 5` (`t = 31`, where half-scale is `16 < 32`) from `n ≥ 6`
(where half-scale `2^(n-1) ≥ 32` unlocks `KnightGate`), while folding the coordinate axes
`x = 0`, `y = 0` and the negative fringes `y = -1`, `x < 0` into the strict first quadrant
`0 < x ∧ 0 < y` via `off_lines`, `gen_nx`, and `gen_ny`:
1. `H1`: Finite base-scale check at `n = 5` (`t = 2^5 - 1 = 31`).
2. `H2`: Absence of pre-dyadic births in the strict first-quadrant pocket `0 < x`, `0 < y`,
   `2*y ≤ x + 9`, `x + 2*y ≤ 2*2^n + 4`, `x < 2*2^n - 22` for `n ≥ 6`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (gen_nx gen_ny off_lines)

/-- Base-scale pre-dyadic horizontal pocket check at `n = 5` (`t = 31`). -/
def H1 : Prop :=
  ∀ x y : ℤ, -1 ≤ y → 2*y ≤ x + 5 → x + 2*y ≤ 68 → x < 42 →
    (x, y) ∉ gen (2^5 - 1) \ gen (2^5 - 2)

/-- Strict first-quadrant pre-dyadic horizontal pocket confinement for `n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ x y : ℤ, 0 < x → 0 < y → 2*y ≤ x + 9 →
    x + 2*y ≤ 2 * (2:ℤ)^n + 4 → x < 2 * (2:ℤ)^n - 22 →
    (x, y) ∉ gen (2^n - 1) \ gen (2^n - 2)

lemma sdiff_nx (a b : ℕ) (x y : ℤ) :
    (-x, y) ∈ gen a \ gen b ↔ (x, y) ∈ gen a \ gen b := by
  simp only [mem_sdiff, gen_nx]

lemma sdiff_ny (a b : ℕ) (x y : ℤ) :
    (x, -y) ∈ gen a \ gen b ↔ (x, y) ∈ gen a \ gen b := by
  simp only [mem_sdiff, gen_ny]

lemma not_axes {t : ℕ} (ht : 2 ≤ t) {x y : ℤ}
    (h : (x, y) ∈ gen (t - 1) \ gen (t - 2)) :
    y ≠ 0 ∧ x ≠ 0 ∧ x ≠ y := by
  have heq : gen (t - 1) \ gen (t - 2) = gen ((t - 2) + 1) \ gen (t - 2) := by
    congr 2; omega
  rw [heq] at h
  exact off_lines h

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 n hn x y hy h2y hsum hxlt
  by_cases hn5 : n = 5
  · subst hn5
    rw [show (2 : ℤ) * (2:ℤ)^5 + 4 = 68 by norm_num] at hsum
    rw [show (2 : ℤ) * (2:ℤ)^5 - 22 = 42 by norm_num] at hxlt
    exact h1 x y hy h2y hsum hxlt
  have hn6 : 6 ≤ n := by omega
  have hpow : 64 ≤ (2:ℤ)^n :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn6
  have hpos : 2 ≤ (2:ℕ)^n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  intro hit
  obtain ⟨hy0, hx0, _⟩ := not_axes hpos hit
  by_cases hypos : 0 < y
  · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hit' : (-x, y) ∈ gen (2^n - 1) \ gen (2^n - 2) :=
        (sdiff_nx _ _ x y).mpr hit
      exact h2 n hn6 (-x) y (by omega) hypos (by omega) (by omega) (by omega) hit'
    · exact h2 n hn6 x y hxpos hypos (by omega) hsum hxlt hit
  · have hy1 : y = -1 := by omega
    subst hy1
    have hit1 : (x, 1) ∈ gen (2^n - 1) \ gen (2^n - 2) := by
      simpa using (sdiff_ny (2^n - 1) (2^n - 2) x (-1)).mpr hit
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hit2 : (-x, 1) ∈ gen (2^n - 1) \ gen (2^n - 2) :=
        (sdiff_nx _ _ x 1).mpr hit1
      exact h2 n hn6 (-x) 1 (by omega) (by omega) (by omega) (by omega) (by omega) hit2
    · exact h2 n hn6 x 1 hxpos (by omega) (by omega) (by omega) hxlt hit1

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
