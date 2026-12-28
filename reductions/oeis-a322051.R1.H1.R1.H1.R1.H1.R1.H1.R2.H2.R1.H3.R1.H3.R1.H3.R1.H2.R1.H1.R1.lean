import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386828
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384210

/-!
# Terminal 7-level strip equivalence via cross-scale cone bridge and ray-axis symmetry

Splits the 7-level terminal snapshot equivalence `(x, y) ∈ gen (3*2^m) ↔ (x + 8*2^m, y) ∈ gen (7*2^m)`
around `(4*2^m, 2*2^m)` and `(12*2^m, 2*2^m)` into:
1. `H1`: Cross-scale bridge `(4*2^m + a, 2*2^m - b) ∈ gen (3*2^m) ↔ (12*2^m + a, 2*2^m + b) ∈ gen (7*2^m)`
   for `0 ≤ b < 2*2^m` and `0 ≤ 2*a - b ≤ 6` (which follows from global `y`-reflection `gen_ny` and
   single-tip full-cone copy at dyadic scale `2^(m+2)` and time `3*2^m < 4*2^m`).
2. `H2`: Vertical mirror symmetry across the tip axis `y = 2*2^m` on the 7-level strip at `3*2^m`
   and `7*2^m`.

At `y = 2*2^m` (`b = 0`), `H1` gives the equivalence directly. For `y > 2*2^m` (resp. `y < 2*2^m`),
combining `H1` with `H2` at `3*2^m` (resp. `7*2^m`) closes both halves.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a322051

/-- Cross-scale dyadic cone bridge between the lower half at `3*2^m` and the upper half at `7*2^m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ a b : ℤ, 0 ≤ b → b < 2 * (2:ℤ)^m →
    0 ≤ 2*a - b → 2*a - b ≤ 6 →
    ((4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) ∈ gen (3 * 2^m) ↔
     (12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) ∈ gen (7 * 2^m))

/-- Vertical mirror symmetry across `y = 2*2^m` on the 7-level strip at `3*2^m` and `7*2^m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ a b : ℤ, 0 < b → b < 2 * (2:ℤ)^m →
    0 ≤ 2*a - b → 2*a - b ≤ 6 →
    ((4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) ∈ gen (3 * 2^m) ↔
     (4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) ∈ gen (3 * 2^m)) ∧
    ((12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) ∈ gen (7 * 2^m) ↔
     (12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) ∈ gen (7 * 2^m))

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hm x y hy hy4 hlo hhi
  let a : ℤ := x - 4 * (2:ℤ)^m
  rcases lt_trichotomy y (2 * (2:ℤ)^m) with hlt | rfl | hgt
  · let b : ℤ := 2 * (2:ℤ)^m - y
    have habs : |y - 2 * (2:ℤ)^m| = b := by
      rw [abs_of_neg (by omega)]; ring
    rw [habs] at hlo hhi
    have hbr := h1 m hm a b (by omega) (by omega) hlo hhi
    have hmir := (h2 m hm a b (by omega) (by omega) hlo hhi).2
    have hres := hbr.trans hmir
    rwa [show (4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) = (x, y) by
          apply Prod.ext <;> simp only [a, b] <;> ring,
         show (12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) = (x + 8 * (2:ℤ)^m, y) by
          apply Prod.ext <;> simp only [a, b] <;> ring] at hres
  · rw [sub_self, abs_zero] at hlo hhi
    have hres := h1 m hm a 0 le_rfl hy hlo hhi
    rwa [show (4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - 0) = (x, 2 * (2:ℤ)^m) by
          apply Prod.ext <;> simp only [a] <;> ring,
         show (12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + 0) = (x + 8 * (2:ℤ)^m, 2 * (2:ℤ)^m) by
          apply Prod.ext <;> simp only [a] <;> ring] at hres
  · let b : ℤ := y - 2 * (2:ℤ)^m
    have habs : |y - 2 * (2:ℤ)^m| = b := abs_of_nonneg (by omega)
    rw [habs] at hlo hhi
    have hmir := (h2 m hm a b (by omega) (by omega) hlo hhi).1
    have hbr := h1 m hm a b (by omega) (by omega) hlo hhi
    have hres := hmir.trans hbr
    rwa [show (4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) = (x, y) by
          apply Prod.ext <;> simp only [a, b] <;> ring,
         show (12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) = (x + 8 * (2:ℤ)^m, y) by
          apply Prod.ext <;> simp only [a, b] <;> ring] at hres

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
