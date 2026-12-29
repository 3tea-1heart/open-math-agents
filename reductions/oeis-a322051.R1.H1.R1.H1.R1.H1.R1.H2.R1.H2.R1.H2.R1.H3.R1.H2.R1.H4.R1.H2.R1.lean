import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388737

/-!
# Base-scale check at generation 29 and strict open-octant diagonal pocket for `n ≥ 6`

Separates the base scale `n = 5` (`t = 29`, where half-scale is `16 < 32`) from `n ≥ 6`
(where half-scale `2^(n-1) ≥ 32` unlocks `KnightGate`), while folding the axes, diagonals,
and boundary fringes `y = -1` and `x < y ≤ x + 2` into the strict open octant `0 < y < x`
without widening any linear constant:
1. `H1`: Finite base-scale check at `n = 5` (`t = 2^5 - 3 = 29`).
2. `H2`: Absence of births at `2^n - 3` in the strict open-octant diagonal strip `0 < y < x`,
   `x ≤ 2*y + 14`, `4*x - 2*y ≤ 3*2^n + 30`, `x + y < 3*2^n - 39` for `n ≥ 6`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (gen_sw gen_nx gen_ny off_lines)

/-- Base-scale diagonal pocket check at `n = 5` (`t = 29`). -/
def H1 : Prop :=
  ∀ x y : ℤ, -1 ≤ y → y ≤ x + 2 → x ≤ 2*y + 14 →
    4*x - 2*y ≤ 126 → x + y < 57 →
    (x, y) ∉ gen (2^5 - 3) \ gen (2^5 - 4)

/-- Strict open-octant diagonal pocket confinement for `n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 14 →
    4*x - 2*y ≤ 3 * (2:ℤ)^n + 30 → x + y < 3 * (2:ℤ)^n - 39 →
    (x, y) ∉ gen (2^n - 3) \ gen (2^n - 4)

lemma sdiff_sw (a b : ℕ) (x y : ℤ) :
    (y, x) ∈ gen a \ gen b ↔ (x, y) ∈ gen a \ gen b := by
  simp only [mem_sdiff, gen_sw]

lemma sdiff_nx (a b : ℕ) (x y : ℤ) :
    (-x, y) ∈ gen a \ gen b ↔ (x, y) ∈ gen a \ gen b := by
  simp only [mem_sdiff, gen_nx]

lemma sdiff_ny (a b : ℕ) (x y : ℤ) :
    (x, -y) ∈ gen a \ gen b ↔ (x, y) ∈ gen a \ gen b := by
  simp only [mem_sdiff, gen_ny]

lemma not_lines4 {t : ℕ} (ht : 4 ≤ t) {x y : ℤ}
    (h : (x, y) ∈ gen (t - 3) \ gen (t - 4)) :
    y ≠ 0 ∧ x ≠ 0 ∧ x ≠ y ∧ x + y ≠ 0 := by
  have heq : gen (t - 3) \ gen (t - 4) = gen ((t - 4) + 1) \ gen (t - 4) := by
    congr 2; omega
  have h1 := h
  rw [heq] at h1
  obtain ⟨hy0, hx0, hxy⟩ := off_lines h1
  have hnx : (-x, y) ∈ gen ((t - 4) + 1) \ gen (t - 4) := by
    rw [← heq]
    exact (sdiff_nx _ _ x y).mpr h
  have hnxy := (off_lines hnx).2.2
  exact ⟨hy0, hx0, hxy, fun hsum => hnxy (by dsimp only at *; omega)⟩

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn x y hy hyx2 hx2y hw htrail
  by_cases hn5 : n = 5
  · subst hn5
    rw [show (3 : ℤ) * (2:ℤ)^5 + 30 = 126 by norm_num] at hw
    rw [show (3 : ℤ) * (2:ℤ)^5 - 39 = 57 by norm_num] at htrail
    exact h1 x y hy hyx2 hx2y hw htrail
  have hn6 : 6 ≤ n := by omega
  have hpow : 64 ≤ (2:ℤ)^n :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn6
  have hpos : 4 ≤ (2:ℕ)^n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  intro hit
  obtain ⟨hy0, hx0, hxy, hsum0⟩ := not_lines4 hpos hit
  by_cases hypos : 0 < y
  · rcases lt_or_gt_of_ne hxy with hgt | hlt
    · have hit' : (y, x) ∈ gen (2^n - 3) \ gen (2^n - 4) :=
        (sdiff_sw _ _ x y).mpr hit
      exact h2 n hn6 y x (by omega) (by omega) (by omega) (by omega) (by omega) hit'
    · exact h2 n hn6 x y (by omega) (by omega) hx2y hw htrail hit
  · have hy1 : y = -1 := by omega
    subst hy1
    have hit1 : (x, 1) ∈ gen (2^n - 3) \ gen (2^n - 4) := by
      simpa using (sdiff_ny (2^n - 3) (2^n - 4) x (-1)).mpr hit
    by_cases hx2 : 2 ≤ x
    · exact h2 n hn6 x 1 (by omega) (by omega) (by omega) (by omega) (by omega) hit1
    · have hxneg : x = -3 ∨ x = -2 := by omega
      have hit2 : (-x, 1) ∈ gen (2^n - 3) \ gen (2^n - 4) :=
        (sdiff_nx _ _ x 1).mpr hit1
      exact h2 n hn6 (-x) 1 (by omega) (by omega) (by omega) (by omega) (by omega) hit2

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
