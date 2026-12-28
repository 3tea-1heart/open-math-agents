import OMAStatements.S_mo_345681
import Mathlib

-- Credit: @t1c1

/-! The unit square has area 1, and every triangle containing it has area at least 2, the area of the triangle with vertices `(0, 0)`,
`(2, 0)`, `(0, 2)`. Since `√3 < 2` and `π > 3`, `π / (3 √3) * 2 > 1`, so the inequality fails.
Lower bound for a triangle `a b c`: write the corners of the square in barycentric coordinates `(1 - v - w, v, w)`. Let `(x, y)` and
`(z, t)` be the increments of `(v, w)` along the two sides from `(0, 0)`. Each coordinate is affine and nonnegative at the four
corners, so theorem `A` gives `|x| + |y| + |x + y| + |z| + |t| + |z + t| ≤ 2`, and theorem `Q` gives `|x t - y z| ≤ 1 / 4`. The
determinant of `b - a`, `c - a` times `x t - y z` is 1, so the area is at least 2. The counterexample is that of the previous
proof; the derivation of the lower bound is new. -/

open OMA.S_mo_345681 MeasureTheory

theorem A {a x z : ℝ} (h : 0 ≤ a) (i : 0 ≤ a + x) (j : 0 ≤ a + z) (k : 0 ≤ a + x + z) : |x| + |z| ≤ 2 * a + x + z := by grind

theorem Q {x y z t : ℝ} (h : |x| + |y| + |x + y| + (|z| + |t| + |z + t|) ≤ 2) : |x * t - y * z| ≤ 1 / 4 := by
  obtain ⟨a, b, c⟩ : 2 * |z| ≤ |z| + |t| + |z + t| ∧ 2 * |t| ≤ |z| + |t| + |z + t| ∧ 2 * |z + t| ≤ |z| + |t| + |z + t| := by grind
  generalize |z| + |t| + |z + t| = q at *
  have : |x * t - y * z| * 4 ≤ (|x| + |y| + |x + y|) * q := by
    obtain i | i | i : |x + y| = |x| + |y| ∨ |x| = |y| + |x + y| ∨ |y| = |x| + |x + y| := by grind
    · have := abs_sub (x * t) (y * z)
      rw [abs_mul, abs_mul] at this
      nlinarith [abs_nonneg x, abs_nonneg y]
    · have := abs_sub ((x + y) * t) (y * (z + t))
      rw [abs_mul, abs_mul] at this
      ring_nf at *
      nlinarith [abs_nonneg (x + y), abs_nonneg y]
    · have := abs_sub (x * (z + t)) ((x + y) * z)
      rw [abs_mul, abs_mul] at this
      ring_nf at *
      nlinarith [abs_nonneg (x + y), abs_nonneg x]
  nlinarith [sq_nonneg (|x| + |y| + |x + y| - q), mul_self_le_mul_self (by grind) h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345681.main) := by
  intro H
  have := H (0, 0) (2, 0) (0, 2) (by norm_num [triArea]) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc) (by simp [interior_prod_eq, -Set.Icc_prod_Icc]) ⟨fun x h => ?_, fun a b c h => ?_⟩
  · norm_num [triArea, Measure.volume_eq_prod, -Set.Icc_prod_Icc] at this
    field_simp at this
    linarith [Real.pi_gt_three, show √3 < 2 by norm_num [Real.sqrt_lt']]
  · obtain ⟨⟨a, b⟩, c, d⟩ := h
    exact ⟨1 - x.1 / 2 - x.2 / 2, x.1 / 2, x.2 / 2, by linarith, by linarith, by linarith, by ring, by ext <;> simp⟩
  · have f x y (i : (x, y) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) : ∃ v w, 0 ≤ v ∧ 0 ≤ w ∧ v + w ≤ 1 ∧ v * (b.1 - a.1) + w * (c.1 - a.1) = x - a.1 ∧ v * (b.2 - a.2) + w * (c.2 - a.2) = y - a.2 := by
      obtain ⟨u, v, w, u0, v0, w0, s, e⟩ := h i
      simp [Prod.ext_iff] at e
      exact ⟨v, w, v0, w0, by linarith, by linear_combination -a.1 * s - e.1, by linear_combination -a.2 * s - e.2⟩
    obtain ⟨v, w, v0, w0, s, e, e'⟩ := f 0 0 (by simp)
    obtain ⟨v1, w1, _, _, _, f1, f1'⟩ := f 1 0 (by simp)
    obtain ⟨v2, w2, _, _, _, f2, f2'⟩ := f 0 1 (by simp)
    obtain ⟨v3, w3, _, _, _, f3, f3'⟩ := f 1 1 (by simp)
    norm_num [triArea]
    generalize b.1 - a.1 = p, b.2 - a.2 = q, c.1 - a.1 = r, c.2 - a.2 = t at *
    have k : ((v1 - v) * (w2 - w) - (w1 - w) * (v2 - v)) * (p * t - r * q) = 1 := by
      linear_combination ((v2 - v) * q + (w2 - w) * t) * (f1 - e) + f2' - e' - ((v2 - v) * p + (w2 - w) * r) * (f1' - e')
    have n := right_ne_zero_of_mul_eq_one k
    have g : v3 = v1 + v2 - v := mul_right_cancel₀ n (by linear_combination t * (f3 - f1 - f2 + e) - r * (f3' - f1' - f2' + e'))
    have g' : w3 = w1 + w2 - w := mul_right_cancel₀ n (by linear_combination p * (f3' - f1' - f2' + e') - q * (f3 - f1 - f2 + e))
    have := mul_le_mul_of_nonneg_right (Q (x := v1 - v) (y := w1 - w) (z := v2 - v) (t := w2 - w) (by
      have := A (x := v1 - v) (z := v2 - v) v0 (by linarith) (by linarith) (by linarith)
      have := A (x := w1 - w) (z := w2 - w) w0 (by linarith) (by linarith) (by linarith)
      have := A (a := 1 - v - w) (x := -(v1 - v + (w1 - w))) (z := -(v2 - v + (w2 - w))) (by linarith) (by linarith) (by linarith) (by linarith)
      simp only [abs_neg] at this
      linarith)) (abs_nonneg (p * t - r * q))
    rw [← abs_mul, k, abs_one] at this
    linarith
