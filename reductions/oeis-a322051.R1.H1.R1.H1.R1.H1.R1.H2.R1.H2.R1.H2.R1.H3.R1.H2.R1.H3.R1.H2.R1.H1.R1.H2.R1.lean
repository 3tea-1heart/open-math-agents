import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389072

/-!
# Pointwise reverse entrance inclusion on the inner cone `2*x - y < 6*s`

Reduces the inner-cone entrance cardinality bound `|B| ≤ |A|` to pointwise reverse occupancy
inclusion `(x + 6*s, y + 6*s) ∈ gen (7*2^m) → (x, y) ∈ gen (3*2^m)` across `inner`, split between:
1. `H1`: Finite base scale `m = 4` (`s = 16`, comparing `gen 112` shifted by `(96, 96)` with `gen 48`).
2. `H2`: Scales `m ≥ 5` (where `s = 2^m ≥ 32` unlocks scale-`m` `KnightGate`).
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a322051

/-- Base-scale reverse entrance inclusion on the inner cone at `m = 4` (`s = 16`). -/
def H1 : Prop :=
  ∀ m : ℕ, m = 4 →
    let s := (2:ℤ)^m
    ∀ x y : ℤ, 7*s ≤ x + y → x + y ≤ 7*s + 2 → y < x → 2*x - y < 6*s →
      (x + 6*s, y + 6*s) ∈ gen (7 * 2^m) → (x, y) ∈ gen (3 * 2^m)

/-- Reverse entrance inclusion on the inner cone `2*x - y < 6*s` for `m ≥ 5`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let s := (2:ℤ)^m
    ∀ x y : ℤ, 7*s ≤ x + y → x + y ≤ 7*s + 2 → y < x → 2*x - y < 6*s →
      (x + 6*s, y + 6*s) ∈ gen (7 * 2^m) → (x, y) ∈ gen (3 * 2^m)

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm s inner v
  apply card_le_card
  rintro ⟨x, y⟩ hp
  rw [mem_filter] at hp ⊢
  obtain ⟨himg, hz1, hz2, hz3, hz4⟩ := hp
  rw [OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.mem_unshift] at himg
  refine ⟨?_, hz1, hz2, hz3, hz4⟩
  by_cases hm4 : m = 4
  · exact h1 m hm4 x y hz1 hz2 hz3 hz4 himg
  · exact h2 m (by omega) x y hz1 hz2 hz3 hz4 himg

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
