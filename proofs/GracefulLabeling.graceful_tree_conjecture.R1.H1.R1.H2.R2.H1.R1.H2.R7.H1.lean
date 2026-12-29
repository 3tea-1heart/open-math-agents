import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R7
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

/-
Proof of `GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2.R7.H1`.
Author: Xavier Butler (with AI research assistance).

Constructs an exact graceful labeling `g : V → {0, ..., |E(T)|}` for every four-leg spider
`S(1^a, 2^b, 3^c, 4^d)` with `Even b`, `0 < b`, and `d + 1 = 2 * c ∨ d = 2 * c + 1`
(which in particular satisfies `g v ≤ |E(T)| ≤ K - 1` whenever `|E(T)| + 2 ≤ K`):
1. Writing `b = 2 * r + 2`, we first construct an exact `0`-center graceful labeling of the
   odd-`b` sub-spider `S(1^a, 2^(2*r+1), 3^c, 4^d)` using 12 disjoint contiguous value bands:
   - Case 1 (`d + 1 = 2 * c`, i.e. `c = t + 1`, `d = 2 * t + 1`): 12-band piecewise-affine
     labeling `gMinus a r t` whose stride-2 interior edges interleave cleanly over
     `[r + 1, 3*r + 8*t + 6]` and whose root edges cover `[1, r]` and `[3*r + 8*t + 7, m']`.
   - Case 2 (`d = 2 * c + 1`, i.e. `c = t`, `d = 2 * t + 1`): 12-band piecewise-affine
     labeling `gPlus a r t` whose stride-2 interior edges interleave cleanly over
     `[r + 1, 3*r + 8*t + 4]` and whose root edges cover `[1, r]` and `[3*r + 8*t + 5, m']`.
2. A universal 2-leg attachment lemma (`liftEven`) shifts any `0`-center graceful labeling of
   `S(1^a, 2^b', 3^c, 4^d)` by `+1` (moving the root to `1`) and attaches one additional 2-leg
   `1 — (m' + 2) — 0`, yielding an exact graceful labeling on `{0, ..., m' + 2}`.
-/

namespace GracefulSpiderR7

/-- Directed parent-to-child adjacency on the BFS vertex numbering
`{0, ..., a + 2*b + 3*c + 4*d}` of the spider `S(1^a, 2^b, 3^c, 4^d)`. -/
private def Spider4Rel (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
  (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
  (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

/-
Part 1: Case `d + 1 = 2 * c` (`b = 2 * r + 1`, `c = t + 1`, `d = 2 * t + 1`).
-/

private def gMinus (a r t p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a + 2 * r + 3 * t + 3 then
    if p ≤ a then 4 * r + 11 * t + 9 + p
    else if p ≤ a + r then p - a
    else if p ≤ a + 2 * r + 1 then 2 * r + 9 * t + 7 + p - a
    else if p ≤ a + 2 * r + t + 2 then r + 8 * t + 5 + p - a
    else 2 * r + 8 * t + 6 + p - a
  else if p ≤ a + 4 * r + 6 * t + 6 then
    if p ≤ a + 3 * r + 3 * t + 3 then a + 5 * r + 11 * t + 10 - p
    else if p ≤ a + 4 * r + 3 * t + 4 then a + 5 * r + 8 * t + 8 - p
    else if p ≤ a + 4 * r + 4 * t + 5 then a + 6 * r + 11 * t + 11 - p
    else a + 5 * r + 9 * t + 9 - p
  else
    if p ≤ a + 4 * r + 7 * t + 7 then p - (a + 3 * r + 6 * t + 6)
    else if p ≤ a + 4 * r + 9 * t + 8 then p - (a + 2 * r + 2 * t + 3)
    else a + 5 * r + 12 * t + 11 - p

private def bandM (a r t p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a + 2 * r + 3 * t + 3 then
    if p ≤ a then 12
    else if p ≤ a + r then 1
    else if p ≤ a + 2 * r + 1 then 10
    else if p ≤ a + 2 * r + t + 2 then 9
    else 11
  else if p ≤ a + 4 * r + 6 * t + 6 then
    if p ≤ a + 3 * r + 3 * t + 3 then 8
    else if p ≤ a + 4 * r + 3 * t + 4 then 5
    else if p ≤ a + 4 * r + 4 * t + 5 then 7
    else 4
  else
    if p ≤ a + 4 * r + 7 * t + 7 then 2
    else if p ≤ a + 4 * r + 9 * t + 8 then 6
    else 3

private def bandMLo (r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => r + 1
  | 3 => r + t + 2
  | 4 => r + 3 * t + 3
  | 5 => r + 5 * t + 4
  | 6 => 2 * r + 5 * t + 5
  | 7 => 2 * r + 7 * t + 6
  | 8 => 2 * r + 8 * t + 7
  | 9 => 3 * r + 8 * t + 7
  | 10 => 3 * r + 9 * t + 8
  | 11 => 4 * r + 9 * t + 9
  | _ => 4 * r + 11 * t + 10

private def bandMHi (a r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => r
  | 2 => r + t + 1
  | 3 => r + 3 * t + 2
  | 4 => r + 5 * t + 3
  | 5 => 2 * r + 5 * t + 4
  | 6 => 2 * r + 7 * t + 5
  | 7 => 2 * r + 8 * t + 6
  | 8 => 3 * r + 8 * t + 6
  | 9 => 3 * r + 9 * t + 7
  | 10 => 4 * r + 9 * t + 8
  | 11 => 4 * r + 11 * t + 9
  | _ => 4 * r + 11 * t + 9 + a

private lemma bandMHi_step (a r t b : ℕ) :
    bandMHi a r t b ≤ bandMHi a r t (b + 1) := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 =>
    simp only [bandMHi]; omega

private lemma bandMHi_mono (a r t : ℕ) {b1 b2 : ℕ} (h : b1 ≤ b2) :
    bandMHi a r t b1 ≤ bandMHi a r t b2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (bandMHi_step a r t _)

private lemma bandMLo_succ_eq (a r t b : ℕ) (hb : b ≤ 11) :
    bandMLo r t (b + 1) = bandMHi a r t b + 1 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp only [bandMLo, bandMHi]

private lemma bandM_sep (a r t : ℕ) {b1 b2 : ℕ} (h : b1 < b2) (hb2 : b2 ≤ 12) :
    bandMHi a r t b1 < bandMLo r t b2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt h))
  rw [bandMLo_succ_eq a r t k (by omega)]
  have hm := bandMHi_mono a r t (b1 := b1) (b2 := k) (by omega)
  omega

private lemma gMinus_band_bounds (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 9) :
    bandM a r t p ≤ 12 ∧
    bandMLo r t (bandM a r t p) ≤ gMinus a r t p ∧
    gMinus a r t p ≤ bandMHi a r t (bandM a r t p) := by
  unfold bandM gMinus
  by_cases h0 : p = 0
  · rw [if_pos h0, if_pos h0]; simp only [bandMLo, bandMHi]; omega
  rw [if_neg h0, if_neg h0]
  by_cases hL1 : p ≤ a + 2 * r + 3 * t + 3
  · rw [if_pos hL1, if_pos hL1]
    by_cases h1 : p ≤ a
    · rw [if_pos h1, if_pos h1]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : p ≤ a + r
    · rw [if_pos h2, if_pos h2]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h3 : p ≤ a + 2 * r + 1
    · rw [if_pos h3, if_pos h3]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h3, if_neg h3]
    by_cases h4 : p ≤ a + 2 * r + t + 2
    · rw [if_pos h4, if_pos h4]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h4, if_neg h4]; simp only [bandMLo, bandMHi]; omega
  rw [if_neg hL1, if_neg hL1]
  by_cases hL2 : p ≤ a + 4 * r + 6 * t + 6
  · rw [if_pos hL2, if_pos hL2]
    by_cases h5 : p ≤ a + 3 * r + 3 * t + 3
    · rw [if_pos h5, if_pos h5]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h5, if_neg h5]
    by_cases h6 : p ≤ a + 4 * r + 3 * t + 4
    · rw [if_pos h6, if_pos h6]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h6, if_neg h6]
    by_cases h7 : p ≤ a + 4 * r + 4 * t + 5
    · rw [if_pos h7, if_pos h7]; simp only [bandMLo, bandMHi]; omega
    rw [if_neg h7, if_neg h7]; simp only [bandMLo, bandMHi]; omega
  rw [if_neg hL2, if_neg hL2]
  by_cases h8 : p ≤ a + 4 * r + 7 * t + 7
  · rw [if_pos h8, if_pos h8]; simp only [bandMLo, bandMHi]; omega
  rw [if_neg h8, if_neg h8]
  by_cases h9 : p ≤ a + 4 * r + 9 * t + 8
  · rw [if_pos h9, if_pos h9]; simp only [bandMLo, bandMHi]; omega
  rw [if_neg h9, if_neg h9]; simp only [bandMLo, bandMHi]; omega

private lemma gMinus_le (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 9) :
    gMinus a r t p ≤ a + 4 * r + 11 * t + 9 := by
  obtain ⟨hb, _, hhi⟩ := gMinus_band_bounds a r t p hp
  have hm := bandMHi_mono a r t hb
  have htop : bandMHi a r t 12 = 4 * r + 11 * t + 9 + a := rfl
  omega

private lemma gMinus_same_band (a r t p q : ℕ)
    (hp : p ≤ a + 4 * r + 11 * t + 9) (hq : q ≤ a + 4 * r + 11 * t + 9)
    (h : gMinus a r t p = gMinus a r t q) : bandM a r t p = bandM a r t q := by
  obtain ⟨hb1, hlo1, hhi1⟩ := gMinus_band_bounds a r t p hp
  obtain ⟨hb2, hlo2, hhi2⟩ := gMinus_band_bounds a r t q hq
  rcases Nat.lt_trichotomy (bandM a r t p) (bandM a r t q) with hlt | heq | hgt
  · exfalso; have := bandM_sep a r t hlt hb2; omega
  · exact heq
  · exfalso; have := bandM_sep a r t hgt hb1; omega

private lemma gMinus_piece_spec (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 9) :
    (bandM a r t p = 0 → p = 0) ∧
    (bandM a r t p = 1 → a < p ∧ p ≤ a + r ∧ gMinus a r t p = p - a) ∧
    (bandM a r t p = 2 → a + 4 * r + 6 * t + 6 < p ∧ p ≤ a + 4 * r + 7 * t + 7 ∧
      gMinus a r t p = p - (a + 3 * r + 6 * t + 6)) ∧
    (bandM a r t p = 3 → a + 4 * r + 9 * t + 8 < p ∧ p ≤ a + 4 * r + 11 * t + 9 ∧
      gMinus a r t p = a + 5 * r + 12 * t + 11 - p) ∧
    (bandM a r t p = 4 → a + 4 * r + 4 * t + 5 < p ∧ p ≤ a + 4 * r + 6 * t + 6 ∧
      gMinus a r t p = a + 5 * r + 9 * t + 9 - p) ∧
    (bandM a r t p = 5 → a + 3 * r + 3 * t + 3 < p ∧ p ≤ a + 4 * r + 3 * t + 4 ∧
      gMinus a r t p = a + 5 * r + 8 * t + 8 - p) ∧
    (bandM a r t p = 6 → a + 4 * r + 7 * t + 7 < p ∧ p ≤ a + 4 * r + 9 * t + 8 ∧
      gMinus a r t p = p - (a + 2 * r + 2 * t + 3)) ∧
    (bandM a r t p = 7 → a + 4 * r + 3 * t + 4 < p ∧ p ≤ a + 4 * r + 4 * t + 5 ∧
      gMinus a r t p = a + 6 * r + 11 * t + 11 - p) ∧
    (bandM a r t p = 8 → a + 2 * r + 3 * t + 3 < p ∧ p ≤ a + 3 * r + 3 * t + 3 ∧
      gMinus a r t p = a + 5 * r + 11 * t + 10 - p) ∧
    (bandM a r t p = 9 → a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + t + 2 ∧
      gMinus a r t p = r + 8 * t + 5 + p - a) ∧
    (bandM a r t p = 10 → a + r < p ∧ p ≤ a + 2 * r + 1 ∧
      gMinus a r t p = 2 * r + 9 * t + 7 + p - a) ∧
    (bandM a r t p = 11 → a + 2 * r + t + 2 < p ∧ p ≤ a + 2 * r + 3 * t + 3 ∧
      gMinus a r t p = 2 * r + 8 * t + 6 + p - a) ∧
    (bandM a r t p = 12 → 1 ≤ p ∧ p ≤ a ∧ gMinus a r t p = 4 * r + 11 * t + 9 + p) := by
  unfold bandM gMinus
  by_cases h0 : p = 0
  · rw [if_pos h0, if_pos h0]; omega
  rw [if_neg h0, if_neg h0]
  by_cases hL1 : p ≤ a + 2 * r + 3 * t + 3
  · rw [if_pos hL1, if_pos hL1]
    by_cases h1 : p ≤ a
    · rw [if_pos h1, if_pos h1]; omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : p ≤ a + r
    · rw [if_pos h2, if_pos h2]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h3 : p ≤ a + 2 * r + 1
    · rw [if_pos h3, if_pos h3]; omega
    rw [if_neg h3, if_neg h3]
    by_cases h4 : p ≤ a + 2 * r + t + 2
    · rw [if_pos h4, if_pos h4]; omega
    rw [if_neg h4, if_neg h4]; omega
  rw [if_neg hL1, if_neg hL1]
  by_cases hL2 : p ≤ a + 4 * r + 6 * t + 6
  · rw [if_pos hL2, if_pos hL2]
    by_cases h5 : p ≤ a + 3 * r + 3 * t + 3
    · rw [if_pos h5, if_pos h5]; omega
    rw [if_neg h5, if_neg h5]
    by_cases h6 : p ≤ a + 4 * r + 3 * t + 4
    · rw [if_pos h6, if_pos h6]; omega
    rw [if_neg h6, if_neg h6]
    by_cases h7 : p ≤ a + 4 * r + 4 * t + 5
    · rw [if_pos h7, if_pos h7]; omega
    rw [if_neg h7, if_neg h7]; omega
  rw [if_neg hL2, if_neg hL2]
  by_cases h8 : p ≤ a + 4 * r + 7 * t + 7
  · rw [if_pos h8, if_pos h8]; omega
  rw [if_neg h8, if_neg h8]
  by_cases h9 : p ≤ a + 4 * r + 9 * t + 8
  · rw [if_pos h9, if_pos h9]; omega
  rw [if_neg h9, if_neg h9]; omega

private lemma gMinus_inj (a r t p q : ℕ)
    (hp : p ≤ a + 4 * r + 11 * t + 9) (hq : q ≤ a + 4 * r + 11 * t + 9)
    (h : gMinus a r t p = gMinus a r t q) : p = q := by
  have hb := gMinus_same_band a r t p q hp hq h
  have hble := (gMinus_band_bounds a r t p hp).1
  have sp := gMinus_piece_spec a r t p hp
  have sq := gMinus_piece_spec a r t q hq
  rcases sp with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩
  rcases sq with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩
  match hbp : bandM a r t p with
  | 0 => have := p0 hbp; have := q0 (hb.symm.trans hbp); omega
  | 1 => have := p1 hbp; have := q1 (hb.symm.trans hbp); omega
  | 2 => have := p2 hbp; have := q2 (hb.symm.trans hbp); omega
  | 3 => have := p3 hbp; have := q3 (hb.symm.trans hbp); omega
  | 4 => have := p4 hbp; have := q4 (hb.symm.trans hbp); omega
  | 5 => have := p5 hbp; have := q5 (hb.symm.trans hbp); omega
  | 6 => have := p6 hbp; have := q6 (hb.symm.trans hbp); omega
  | 7 => have := p7 hbp; have := q7 (hb.symm.trans hbp); omega
  | 8 => have := p8 hbp; have := q8 (hb.symm.trans hbp); omega
  | 9 => have := p9 hbp; have := q9 (hb.symm.trans hbp); omega
  | 10 => have := p10 hbp; have := q10 (hb.symm.trans hbp); omega
  | 11 => have := p11 hbp; have := q11 (hb.symm.trans hbp); omega
  | 12 => have := p12 hbp; have := q12 (hb.symm.trans hbp); omega
  | _ + 13 => omega

private lemma gMinus_cover_mid_odd (a r t w j : ℕ)
    (hw : w = r + (2 * j + 1)) (hj : j ≤ r + 4 * t + 2) :
    ∃ x y, Spider4Rel a (2 * r + 1) (t + 1) (2 * t + 1) x y ∧
      Nat.dist (gMinus a r t x) (gMinus a r t y) = w := by
  unfold Spider4Rel Nat.dist
  by_cases h1 : j ≤ t
  · refine ⟨a + 2 * r + 2 + j, a + 4 * r + 3 * t + 5 + j, by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h2 : j ≤ 3 * t + 1
  · refine ⟨a + 4 * r + 7 * t + 8 + (j - (t + 1)),
            a + 4 * r + 9 * t + 9 + (j - (t + 1)), by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h3 : j ≤ 4 * t + 2
  · refine ⟨a + 4 * r + 3 * t + 5 + (4 * t + 2 - j),
            a + 4 * r + 6 * t + 7 + (4 * t + 2 - j), by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨a + 1 + (r + 4 * t + 2 - j),
            a + 2 * r + 3 * t + 4 + (r + 4 * t + 2 - j), by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega

private lemma gMinus_cover_mid_even (a r t w j : ℕ)
    (hw : w = r + (2 * j + 2)) (hj : j ≤ r + 4 * t + 2) :
    ∃ x y, Spider4Rel a (2 * r + 1) (t + 1) (2 * t + 1) x y ∧
      Nat.dist (gMinus a r t x) (gMinus a r t y) = w := by
  unfold Spider4Rel Nat.dist
  by_cases h1 : j ≤ 2 * t
  · refine ⟨a + 4 * r + 4 * t + 6 + j, a + 4 * r + 7 * t + 8 + j, by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h2 : j ≤ r + 2 * t + 1
  · refine ⟨a + r + 1 + (j - (2 * t + 1)),
            a + 3 * r + 3 * t + 4 + (j - (2 * t + 1)), by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨a + 2 * r + t + 3 + (j - (r + 2 * t + 2)),
            a + 4 * r + 4 * t + 6 + (j - (r + 2 * t + 2)), by omega, ?_⟩
    unfold gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega

private lemma gMinus_cover (a r t w : ℕ) (h1 : 1 ≤ w) (h2 : w ≤ a + 4 * r + 11 * t + 9) :
    ∃ x y, Spider4Rel a (2 * r + 1) (t + 1) (2 * t + 1) x y ∧
      Nat.dist (gMinus a r t x) (gMinus a r t y) = w := by
  have hz : gMinus a r t 0 = 0 := rfl
  by_cases hA : w ≤ r
  · refine ⟨0, a + w, Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hB : w ≤ 3 * r + 8 * t + 6
  · rcases Nat.even_or_odd (w - r) with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact gMinus_cover_mid_even a r t w (k - 1) (by omega) (by omega)
    · exact gMinus_cover_mid_odd a r t w j (by omega) (by omega)
  by_cases hC : w ≤ 3 * r + 9 * t + 7
  · refine ⟨0, a + 2 * r + 2 + (w - (3 * r + 8 * t + 7)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hD : w ≤ 4 * r + 9 * t + 8
  · refine ⟨0, a + r + 1 + (w - (3 * r + 9 * t + 8)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hE : w ≤ 4 * r + 11 * t + 9
  · refine ⟨0, a + 2 * r + t + 3 + (w - (4 * r + 9 * t + 9)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨0, w - (4 * r + 11 * t + 9), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gMinus
    simp (disch := omega) only [if_pos, if_neg]; omega

/-
Part 2: Case `d = 2 * c + 1` (`b = 2 * r + 1`, `c = t`, `d = 2 * t + 1`).
-/

private def gPlus (a r t p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a + 2 * r + 3 * t + 2 then
    if p ≤ a then 4 * r + 11 * t + 6 + p
    else if p ≤ a + r then p - a
    else if p ≤ a + 2 * r + 1 then 2 * r + 11 * t + 5 + p - a
    else if p ≤ a + 2 * r + t + 1 then r + 10 * t + 4 + p - a
    else r + 7 * t + 3 + p - a
  else if p ≤ a + 4 * r + 6 * t + 4 then
    if p ≤ a + 3 * r + 3 * t + 2 then a + 5 * r + 11 * t + 7 - p
    else if p ≤ a + 4 * r + 3 * t + 3 then a + 5 * r + 6 * t + 5 - p
    else if p ≤ a + 4 * r + 4 * t + 3 then a + 6 * r + 7 * t + 6 - p
    else a + 6 * r + 12 * t + 8 - p
  else
    if p ≤ a + 4 * r + 7 * t + 4 then p - (a + 3 * r + 4 * t + 3)
    else if p ≤ a + 4 * r + 9 * t + 5 then p - (a + 3 * r + 7 * t + 4)
    else a + 6 * r + 15 * t + 9 - p

private def bandP (a r t p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a + 2 * r + 3 * t + 2 then
    if p ≤ a then 12
    else if p ≤ a + r then 1
    else if p ≤ a + 2 * r + 1 then 11
    else if p ≤ a + 2 * r + t + 1 then 10
    else 9
  else if p ≤ a + 4 * r + 6 * t + 4 then
    if p ≤ a + 3 * r + 3 * t + 2 then 8
    else if p ≤ a + 4 * r + 3 * t + 3 then 4
    else if p ≤ a + 4 * r + 4 * t + 3 then 5
    else 7
  else
    if p ≤ a + 4 * r + 7 * t + 4 then 3
    else if p ≤ a + 4 * r + 9 * t + 5 then 2
    else 6

private def bandPLo (r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => r + 1
  | 3 => r + 2 * t + 2
  | 4 => r + 3 * t + 2
  | 5 => 2 * r + 3 * t + 3
  | 6 => 2 * r + 4 * t + 3
  | 7 => 2 * r + 6 * t + 4
  | 8 => 2 * r + 8 * t + 5
  | 9 => 3 * r + 8 * t + 5
  | 10 => 3 * r + 10 * t + 6
  | 11 => 3 * r + 11 * t + 6
  | _ => 4 * r + 11 * t + 7

private def bandPHi (a r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => r
  | 2 => r + 2 * t + 1
  | 3 => r + 3 * t + 1
  | 4 => 2 * r + 3 * t + 2
  | 5 => 2 * r + 4 * t + 2
  | 6 => 2 * r + 6 * t + 3
  | 7 => 2 * r + 8 * t + 4
  | 8 => 3 * r + 8 * t + 4
  | 9 => 3 * r + 10 * t + 5
  | 10 => 3 * r + 11 * t + 5
  | 11 => 4 * r + 11 * t + 6
  | _ => 4 * r + 11 * t + 6 + a

private lemma bandPHi_step (a r t b : ℕ) :
    bandPHi a r t b ≤ bandPHi a r t (b + 1) := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 =>
    simp only [bandPHi]; omega

private lemma bandPHi_mono (a r t : ℕ) {b1 b2 : ℕ} (h : b1 ≤ b2) :
    bandPHi a r t b1 ≤ bandPHi a r t b2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (bandPHi_step a r t _)

private lemma bandPLo_succ_eq (a r t b : ℕ) (hb : b ≤ 11) :
    bandPLo r t (b + 1) = bandPHi a r t b + 1 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp only [bandPLo, bandPHi]

private lemma bandP_sep (a r t : ℕ) {b1 b2 : ℕ} (h : b1 < b2) (hb2 : b2 ≤ 12) :
    bandPHi a r t b1 < bandPLo r t b2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt h))
  rw [bandPLo_succ_eq a r t k (by omega)]
  have hm := bandPHi_mono a r t (b1 := b1) (b2 := k) (by omega)
  omega

private lemma gPlus_band_bounds (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 6) :
    bandP a r t p ≤ 12 ∧
    bandPLo r t (bandP a r t p) ≤ gPlus a r t p ∧
    gPlus a r t p ≤ bandPHi a r t (bandP a r t p) := by
  unfold bandP gPlus
  by_cases h0 : p = 0
  · rw [if_pos h0, if_pos h0]; simp only [bandPLo, bandPHi]; omega
  rw [if_neg h0, if_neg h0]
  by_cases hL1 : p ≤ a + 2 * r + 3 * t + 2
  · rw [if_pos hL1, if_pos hL1]
    by_cases h1 : p ≤ a
    · rw [if_pos h1, if_pos h1]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : p ≤ a + r
    · rw [if_pos h2, if_pos h2]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h3 : p ≤ a + 2 * r + 1
    · rw [if_pos h3, if_pos h3]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h3, if_neg h3]
    by_cases h4 : p ≤ a + 2 * r + t + 1
    · rw [if_pos h4, if_pos h4]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h4, if_neg h4]; simp only [bandPLo, bandPHi]; omega
  rw [if_neg hL1, if_neg hL1]
  by_cases hL2 : p ≤ a + 4 * r + 6 * t + 4
  · rw [if_pos hL2, if_pos hL2]
    by_cases h5 : p ≤ a + 3 * r + 3 * t + 2
    · rw [if_pos h5, if_pos h5]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h5, if_neg h5]
    by_cases h6 : p ≤ a + 4 * r + 3 * t + 3
    · rw [if_pos h6, if_pos h6]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h6, if_neg h6]
    by_cases h7 : p ≤ a + 4 * r + 4 * t + 3
    · rw [if_pos h7, if_pos h7]; simp only [bandPLo, bandPHi]; omega
    rw [if_neg h7, if_neg h7]; simp only [bandPLo, bandPHi]; omega
  rw [if_neg hL2, if_neg hL2]
  by_cases h8 : p ≤ a + 4 * r + 7 * t + 4
  · rw [if_pos h8, if_pos h8]; simp only [bandPLo, bandPHi]; omega
  rw [if_neg h8, if_neg h8]
  by_cases h9 : p ≤ a + 4 * r + 9 * t + 5
  · rw [if_pos h9, if_pos h9]; simp only [bandPLo, bandPHi]; omega
  rw [if_neg h9, if_neg h9]; simp only [bandPLo, bandPHi]; omega

private lemma gPlus_le (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 6) :
    gPlus a r t p ≤ a + 4 * r + 11 * t + 6 := by
  obtain ⟨hb, _, hhi⟩ := gPlus_band_bounds a r t p hp
  have hm := bandPHi_mono a r t hb
  have htop : bandPHi a r t 12 = 4 * r + 11 * t + 6 + a := rfl
  omega

private lemma gPlus_same_band (a r t p q : ℕ)
    (hp : p ≤ a + 4 * r + 11 * t + 6) (hq : q ≤ a + 4 * r + 11 * t + 6)
    (h : gPlus a r t p = gPlus a r t q) : bandP a r t p = bandP a r t q := by
  obtain ⟨hb1, hlo1, hhi1⟩ := gPlus_band_bounds a r t p hp
  obtain ⟨hb2, hlo2, hhi2⟩ := gPlus_band_bounds a r t q hq
  rcases Nat.lt_trichotomy (bandP a r t p) (bandP a r t q) with hlt | heq | hgt
  · exfalso; have := bandP_sep a r t hlt hb2; omega
  · exact heq
  · exfalso; have := bandP_sep a r t hgt hb1; omega

private lemma gPlus_piece_spec (a r t p : ℕ) (hp : p ≤ a + 4 * r + 11 * t + 6) :
    (bandP a r t p = 0 → p = 0) ∧
    (bandP a r t p = 1 → a < p ∧ p ≤ a + r ∧ gPlus a r t p = p - a) ∧
    (bandP a r t p = 2 → a + 4 * r + 7 * t + 4 < p ∧ p ≤ a + 4 * r + 9 * t + 5 ∧
      gPlus a r t p = p - (a + 3 * r + 7 * t + 4)) ∧
    (bandP a r t p = 3 → a + 4 * r + 6 * t + 4 < p ∧ p ≤ a + 4 * r + 7 * t + 4 ∧
      gPlus a r t p = p - (a + 3 * r + 4 * t + 3)) ∧
    (bandP a r t p = 4 → a + 3 * r + 3 * t + 2 < p ∧ p ≤ a + 4 * r + 3 * t + 3 ∧
      gPlus a r t p = a + 5 * r + 6 * t + 5 - p) ∧
    (bandP a r t p = 5 → a + 4 * r + 3 * t + 3 < p ∧ p ≤ a + 4 * r + 4 * t + 3 ∧
      gPlus a r t p = a + 6 * r + 7 * t + 6 - p) ∧
    (bandP a r t p = 6 → a + 4 * r + 9 * t + 5 < p ∧ p ≤ a + 4 * r + 11 * t + 6 ∧
      gPlus a r t p = a + 6 * r + 15 * t + 9 - p) ∧
    (bandP a r t p = 7 → a + 4 * r + 4 * t + 3 < p ∧ p ≤ a + 4 * r + 6 * t + 4 ∧
      gPlus a r t p = a + 6 * r + 12 * t + 8 - p) ∧
    (bandP a r t p = 8 → a + 2 * r + 3 * t + 2 < p ∧ p ≤ a + 3 * r + 3 * t + 2 ∧
      gPlus a r t p = a + 5 * r + 11 * t + 7 - p) ∧
    (bandP a r t p = 9 → a + 2 * r + t + 1 < p ∧ p ≤ a + 2 * r + 3 * t + 2 ∧
      gPlus a r t p = r + 7 * t + 3 + p - a) ∧
    (bandP a r t p = 10 → a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + t + 1 ∧
      gPlus a r t p = r + 10 * t + 4 + p - a) ∧
    (bandP a r t p = 11 → a + r < p ∧ p ≤ a + 2 * r + 1 ∧
      gPlus a r t p = 2 * r + 11 * t + 5 + p - a) ∧
    (bandP a r t p = 12 → 1 ≤ p ∧ p ≤ a ∧ gPlus a r t p = 4 * r + 11 * t + 6 + p) := by
  unfold bandP gPlus
  by_cases h0 : p = 0
  · rw [if_pos h0, if_pos h0]; omega
  rw [if_neg h0, if_neg h0]
  by_cases hL1 : p ≤ a + 2 * r + 3 * t + 2
  · rw [if_pos hL1, if_pos hL1]
    by_cases h1 : p ≤ a
    · rw [if_pos h1, if_pos h1]; omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : p ≤ a + r
    · rw [if_pos h2, if_pos h2]; omega
    rw [if_neg h2, if_neg h2]
    by_cases h3 : p ≤ a + 2 * r + 1
    · rw [if_pos h3, if_pos h3]; omega
    rw [if_neg h3, if_neg h3]
    by_cases h4 : p ≤ a + 2 * r + t + 1
    · rw [if_pos h4, if_pos h4]; omega
    rw [if_neg h4, if_neg h4]; omega
  rw [if_neg hL1, if_neg hL1]
  by_cases hL2 : p ≤ a + 4 * r + 6 * t + 4
  · rw [if_pos hL2, if_pos hL2]
    by_cases h5 : p ≤ a + 3 * r + 3 * t + 2
    · rw [if_pos h5, if_pos h5]; omega
    rw [if_neg h5, if_neg h5]
    by_cases h6 : p ≤ a + 4 * r + 3 * t + 3
    · rw [if_pos h6, if_pos h6]; omega
    rw [if_neg h6, if_neg h6]
    by_cases h7 : p ≤ a + 4 * r + 4 * t + 3
    · rw [if_pos h7, if_pos h7]; omega
    rw [if_neg h7, if_neg h7]; omega
  rw [if_neg hL2, if_neg hL2]
  by_cases h8 : p ≤ a + 4 * r + 7 * t + 4
  · rw [if_pos h8, if_pos h8]; omega
  rw [if_neg h8, if_neg h8]
  by_cases h9 : p ≤ a + 4 * r + 9 * t + 5
  · rw [if_pos h9, if_pos h9]; omega
  rw [if_neg h9, if_neg h9]; omega

private lemma gPlus_inj (a r t p q : ℕ)
    (hp : p ≤ a + 4 * r + 11 * t + 6) (hq : q ≤ a + 4 * r + 11 * t + 6)
    (h : gPlus a r t p = gPlus a r t q) : p = q := by
  have hb := gPlus_same_band a r t p q hp hq h
  have hble := (gPlus_band_bounds a r t p hp).1
  have sp := gPlus_piece_spec a r t p hp
  have sq := gPlus_piece_spec a r t q hq
  rcases sp with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩
  rcases sq with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩
  match hbp : bandP a r t p with
  | 0 => have := p0 hbp; have := q0 (hb.symm.trans hbp); omega
  | 1 => have := p1 hbp; have := q1 (hb.symm.trans hbp); omega
  | 2 => have := p2 hbp; have := q2 (hb.symm.trans hbp); omega
  | 3 => have := p3 hbp; have := q3 (hb.symm.trans hbp); omega
  | 4 => have := p4 hbp; have := q4 (hb.symm.trans hbp); omega
  | 5 => have := p5 hbp; have := q5 (hb.symm.trans hbp); omega
  | 6 => have := p6 hbp; have := q6 (hb.symm.trans hbp); omega
  | 7 => have := p7 hbp; have := q7 (hb.symm.trans hbp); omega
  | 8 => have := p8 hbp; have := q8 (hb.symm.trans hbp); omega
  | 9 => have := p9 hbp; have := q9 (hb.symm.trans hbp); omega
  | 10 => have := p10 hbp; have := q10 (hb.symm.trans hbp); omega
  | 11 => have := p11 hbp; have := q11 (hb.symm.trans hbp); omega
  | 12 => have := p12 hbp; have := q12 (hb.symm.trans hbp); omega
  | _ + 13 => omega

private lemma gPlus_cover_mid_odd (a r t w j : ℕ)
    (hw : w = r + (2 * j + 1)) (hj : j ≤ r + 4 * t + 1) :
    ∃ x y, Spider4Rel a (2 * r + 1) t (2 * t + 1) x y ∧
      Nat.dist (gPlus a r t x) (gPlus a r t y) = w := by
  unfold Spider4Rel Nat.dist
  by_cases h1 : j ≤ 2 * t
  · refine ⟨a + 2 * r + t + 2 + j, a + 4 * r + 4 * t + 4 + j, by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h2 : j ≤ 4 * t + 1
  · refine ⟨a + 4 * r + 4 * t + 4 + (4 * t + 1 - j),
            a + 4 * r + 7 * t + 5 + (4 * t + 1 - j), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨a + 1 + (r + 4 * t + 1 - j),
            a + 2 * r + 3 * t + 3 + (r + 4 * t + 1 - j), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega

private lemma gPlus_cover_mid_even (a r t w j : ℕ)
    (hw : w = r + (2 * j + 2)) (hj : j ≤ r + 4 * t + 1) :
    ∃ x y, Spider4Rel a (2 * r + 1) t (2 * t + 1) x y ∧
      Nat.dist (gPlus a r t x) (gPlus a r t y) = w := by
  unfold Spider4Rel Nat.dist
  by_cases h1 : j < t
  · refine ⟨a + 4 * r + 3 * t + 4 + (t - 1 - j),
            a + 4 * r + 6 * t + 5 + (t - 1 - j), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h2 : j ≤ 3 * t
  · refine ⟨a + 4 * r + 7 * t + 5 + (3 * t - j),
            a + 4 * r + 9 * t + 6 + (3 * t - j), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases h3 : j ≤ 4 * t
  · refine ⟨a + 2 * r + 2 + (j - (3 * t + 1)),
            a + 4 * r + 3 * t + 4 + (j - (3 * t + 1)), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨a + r + 1 + (j - (4 * t + 1)),
            a + 3 * r + 3 * t + 3 + (j - (4 * t + 1)), by omega, ?_⟩
    unfold gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega

private lemma gPlus_cover (a r t w : ℕ) (h1 : 1 ≤ w) (h2 : w ≤ a + 4 * r + 11 * t + 6) :
    ∃ x y, Spider4Rel a (2 * r + 1) t (2 * t + 1) x y ∧
      Nat.dist (gPlus a r t x) (gPlus a r t y) = w := by
  have hz : gPlus a r t 0 = 0 := rfl
  by_cases hA : w ≤ r
  · refine ⟨0, a + w, Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hB : w ≤ 3 * r + 8 * t + 4
  · rcases Nat.even_or_odd (w - r) with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact gPlus_cover_mid_even a r t w (k - 1) (by omega) (by omega)
    · exact gPlus_cover_mid_odd a r t w j (by omega) (by omega)
  by_cases hC : w ≤ 3 * r + 10 * t + 5
  · refine ⟨0, a + 2 * r + t + 2 + (w - (3 * r + 8 * t + 5)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hD : w ≤ 3 * r + 11 * t + 5
  · refine ⟨0, a + 2 * r + 2 + (w - (3 * r + 10 * t + 6)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  by_cases hE : w ≤ 4 * r + 11 * t + 6
  · refine ⟨0, a + r + 1 + (w - (3 * r + 11 * t + 6)), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega
  · refine ⟨0, w - (4 * r + 11 * t + 6), Or.inl (by omega), ?_⟩
    rw [hz]; unfold Nat.dist gPlus
    simp (disch := omega) only [if_pos, if_neg]; omega

/-
Part 3: Universal 2-leg attachment (`b → b + 1`) from any `0`-center graceful labeling.
-/

private def proj2 (a b c d p : ℕ) : ℕ :=
  if p < a + b + 1 then p
  else if p < a + 2 * b + c + d + 2 then p - 1
  else p - 2

private def emb2 (a b c d q : ℕ) : ℕ :=
  if q < a + b + 1 then q
  else if q < a + 2 * b + c + d + 1 then q + 1
  else q + 2

private def lift2 (a b c d : ℕ) (L : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p = a + b + 1 then a + 2 * b + 3 * c + 4 * d + 2
  else if p = a + 2 * b + c + d + 2 then 0
  else L (proj2 a b c d p) + 1

private lemma proj2_le (a b c d p : ℕ)
    (hp : p ≤ a + 2 * (b + 1) + 3 * c + 4 * d) :
    proj2 a b c d p ≤ a + 2 * b + 3 * c + 4 * d := by
  unfold proj2
  by_cases ha : p < a + b + 1
  · rw [if_pos ha]; omega
  rw [if_neg ha]
  by_cases hb : p < a + 2 * b + c + d + 2
  · rw [if_pos hb]; omega
  rw [if_neg hb]; omega

private lemma proj2_inj (a b c d p q : ℕ)
    (hp1 : p ≠ a + b + 1) (hp2 : p ≠ a + 2 * b + c + d + 2)
    (hq1 : q ≠ a + b + 1) (hq2 : q ≠ a + 2 * b + c + d + 2)
    (h : proj2 a b c d p = proj2 a b c d q) : p = q := by
  unfold proj2 at h
  by_cases hpa : p < a + b + 1
  · rw [if_pos hpa] at h
    by_cases hqa : q < a + b + 1
    · rw [if_pos hqa] at h; omega
    rw [if_neg hqa] at h
    by_cases hqb : q < a + 2 * b + c + d + 2
    · rw [if_pos hqb] at h; omega
    rw [if_neg hqb] at h; omega
  rw [if_neg hpa] at h
  by_cases hpb : p < a + 2 * b + c + d + 2
  · rw [if_pos hpb] at h
    by_cases hqa : q < a + b + 1
    · rw [if_pos hqa] at h; omega
    rw [if_neg hqa] at h
    by_cases hqb : q < a + 2 * b + c + d + 2
    · rw [if_pos hqb] at h; omega
    rw [if_neg hqb] at h; omega
  rw [if_neg hpb] at h
  by_cases hqa : q < a + b + 1
  · rw [if_pos hqa] at h; omega
  rw [if_neg hqa] at h
  by_cases hqb : q < a + 2 * b + c + d + 2
  · rw [if_pos hqb] at h; omega
  rw [if_neg hqb] at h; omega

private lemma proj2_emb2 (a b c d q : ℕ) :
    proj2 a b c d (emb2 a b c d q) = q := by
  unfold proj2 emb2
  by_cases h1 : q < a + b + 1
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1]
  by_cases h2 : q < a + 2 * b + c + d + 1
  · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg h2, if_neg (by omega), if_neg (by omega)]; omega

private lemma emb2_ne_extra (a b c d q : ℕ) :
    emb2 a b c d q ≠ a + b + 1 ∧ emb2 a b c d q ≠ a + 2 * b + c + d + 2 := by
  unfold emb2
  by_cases h1 : q < a + b + 1
  · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : q < a + 2 * b + c + d + 1
  · rw [if_pos h2]; omega
  rw [if_neg h2]; omega

private lemma emb2_rel (a b c d x y : ℕ) (h : Spider4Rel a b c d x y) :
    Spider4Rel a (b + 1) c d (emb2 a b c d x) (emb2 a b c d y) := by
  rcases h with ⟨rfl, hy1, hy2⟩ | ⟨hx1, hx2, rfl⟩ | ⟨hx1, hx2, rfl⟩ | ⟨hx1, hx2, rfl⟩
  · left
    have hex : emb2 a b c d 0 = 0 := by unfold emb2; rw [if_pos (by omega)]
    rw [hex]
    unfold emb2
    by_cases h1 : y < a + b + 1
    · rw [if_pos h1]; omega
    rw [if_neg h1, if_pos (by omega)]; omega
  · right; left
    unfold emb2
    by_cases h1 : x < a + b + 1
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; omega
    rw [if_neg h1, if_pos (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · right; right; left
    unfold emb2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · right; right; right
    unfold emb2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma lift2_graceful (a b c d : ℕ) (L : ℕ → ℕ)
    (hL0 : L 0 = 0)
    (hLle : ∀ p ≤ a + 2 * b + 3 * c + 4 * d, L p ≤ a + 2 * b + 3 * c + 4 * d)
    (hLinj : ∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 2 * b + 3 * c + 4 * d,
      L p = L q → p = q)
    (hLcov : ∀ w, 1 ≤ w → w ≤ a + 2 * b + 3 * c + 4 * d →
      ∃ x y, Spider4Rel a b c d x y ∧ Nat.dist (L x) (L y) = w) :
    (∀ p ≤ a + 2 * (b + 1) + 3 * c + 4 * d,
      lift2 a b c d L p ≤ a + 2 * (b + 1) + 3 * c + 4 * d) ∧
    (∀ p ≤ a + 2 * (b + 1) + 3 * c + 4 * d, ∀ q ≤ a + 2 * (b + 1) + 3 * c + 4 * d,
      lift2 a b c d L p = lift2 a b c d L q → p = q) ∧
    (∀ w, 1 ≤ w → w ≤ a + 2 * (b + 1) + 3 * c + 4 * d →
      ∃ x y, Spider4Rel a (b + 1) c d x y ∧
        Nat.dist (lift2 a b c d L x) (lift2 a b c d L y) = w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold lift2
    by_cases h1 : p = a + b + 1
    · rw [if_pos h1]; omega
    rw [if_neg h1]
    by_cases h2 : p = a + 2 * b + c + d + 2
    · rw [if_pos h2]; omega
    rw [if_neg h2]
    have := hLle _ (proj2_le a b c d p hp)
    omega
  · intro p hp q hq h
    unfold lift2 at h
    by_cases hp1 : p = a + b + 1
    · rw [if_pos hp1] at h
      by_cases hq1 : q = a + b + 1
      · omega
      rw [if_neg hq1] at h
      by_cases hq2 : q = a + 2 * b + c + d + 2
      · rw [if_pos hq2] at h; omega
      rw [if_neg hq2] at h
      have := hLle _ (proj2_le a b c d q hq); omega
    rw [if_neg hp1] at h
    by_cases hp2 : p = a + 2 * b + c + d + 2
    · rw [if_pos hp2] at h
      by_cases hq1 : q = a + b + 1
      · rw [if_pos hq1] at h; omega
      rw [if_neg hq1] at h
      by_cases hq2 : q = a + 2 * b + c + d + 2
      · omega
      rw [if_neg hq2] at h; omega
    rw [if_neg hp2] at h
    by_cases hq1 : q = a + b + 1
    · rw [if_pos hq1] at h
      have := hLle _ (proj2_le a b c d p hp); omega
    rw [if_neg hq1] at h
    by_cases hq2 : q = a + 2 * b + c + d + 2
    · rw [if_pos hq2] at h; omega
    rw [if_neg hq2] at h
    have hpeq := hLinj _ (proj2_le a b c d p hp) _ (proj2_le a b c d q hq) (by omega)
    exact proj2_inj a b c d p q hp1 hp2 hq1 hq2 hpeq
  · intro w hw1 hw2
    by_cases hsmall : w ≤ a + 2 * b + 3 * c + 4 * d
    · obtain ⟨x, y, hxy, hd⟩ := hLcov w hw1 hsmall
      refine ⟨emb2 a b c d x, emb2 a b c d y, emb2_rel a b c d x y hxy, ?_⟩
      have hxne := emb2_ne_extra a b c d x
      have hyne := emb2_ne_extra a b c d y
      unfold lift2
      rw [if_neg hxne.1, if_neg hxne.2, if_neg hyne.1, if_neg hyne.2,
          proj2_emb2, proj2_emb2]
      unfold Nat.dist at hd ⊢; omega
    · by_cases hmid : w = a + 2 * b + 3 * c + 4 * d + 1
      · refine ⟨0, a + b + 1, Or.inl (by omega), ?_⟩
        unfold lift2 proj2
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl, hL0]
        unfold Nat.dist; omega
      · refine ⟨a + b + 1, a + 2 * b + c + d + 2, Or.inr (Or.inl (by omega)), ?_⟩
        unfold lift2
        rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        unfold Nat.dist; omega

/-
Part 4: Combining both cases and pulling back along the BFS bijection `φ`.
-/

private lemma spider_even_positions (a b c d : ℕ)
    (hb : Even b) (hbpos : 0 < b) (hcd : d + 1 = 2 * c ∨ d = 2 * c + 1) :
    ∃ L : ℕ → ℕ,
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, L p ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 2 * b + 3 * c + 4 * d, L p = L q → p = q) ∧
      (∀ w, 1 ≤ w → w ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, Spider4Rel a b c d x y ∧ Nat.dist (L x) (L y) = w) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨r, rfl⟩ : ∃ r, b = (2 * r + 1) + 1 := ⟨k - 1, by omega⟩
  rcases hcd with hminus | hplus
  · obtain ⟨t, rfl, rfl⟩ : ∃ t, c = t + 1 ∧ d = 2 * t + 1 := ⟨c - 1, by omega, by omega⟩
    have hm : a + 2 * (2 * r + 1) + 3 * (t + 1) + 4 * (2 * t + 1) = a + 4 * r + 11 * t + 9 := by
      omega
    refine ⟨lift2 a (2 * r + 1) (t + 1) (2 * t + 1) (gMinus a r t), ?_⟩
    exact lift2_graceful a (2 * r + 1) (t + 1) (2 * t + 1) (gMinus a r t) rfl
      (fun p hp => hm ▸ gMinus_le a r t p (hm ▸ hp))
      (fun p hp q hq h => gMinus_inj a r t p q (hm ▸ hp) (hm ▸ hq) h)
      (fun w h1 h2 => gMinus_cover a r t w h1 (hm ▸ h2))
  · subst hplus
    have hm : a + 2 * (2 * r + 1) + 3 * c + 4 * (2 * c + 1) = a + 4 * r + 11 * c + 6 := by
      omega
    refine ⟨lift2 a (2 * r + 1) c (2 * c + 1) (gPlus a r c), ?_⟩
    exact lift2_graceful a (2 * r + 1) c (2 * c + 1) (gPlus a r c) rfl
      (fun p hp => hm ▸ gPlus_le a r c p (hm ▸ hp))
      (fun p hp q hq h => gPlus_inj a r c p q (hm ▸ hp) (hm ▸ hq) h)
      (fun w h1 h2 => gPlus_cover a r c w h1 (hm ▸ h2))

private lemma card_eq_of_bij {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ)
    (hinj : Function.Injective φ) (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) :
    Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p.val (by omega)
  exact ⟨v, Fin.ext hv⟩

end GracefulSpiderR7

open SimpleGraph GracefulSpiderR7 in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R7.H1 := by
  intro V _ _ T _ K tree hclass m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed
  obtain ⟨a, b, c, d, φ, ⟨hb, hbpos, hcd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ x y, T.Adj x y ↔ Spider4Rel a b c d (φ x) (φ y) ∨ Spider4Rel a b c d (φ y) (φ x) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := tree.card_edgeFinset
    have h2 := card_eq_of_bij φ _ hinj hle hsurj
    omega
  obtain ⟨L, hLle, hLinj, hLcov⟩ := spider_even_positions a b c d hb hbpos hcd
  refine ⟨fun v => L (φ v), fun x y h => hinj (hLinj _ (hle x) _ (hle y) h), fun v => ?_, ?_⟩
  · have hK1' : a + 2 * b + 3 * c + 4 * d + 2 ≤ K := by rw [← hm]; exact hK1
    have hv := hLle _ (hle v)
    dsimp only; omega
  · intro w hw
    rw [Finset.mem_Icc] at hw
    obtain ⟨x, y, hxy, hdist⟩ := hLcov w hw.1 (hm ▸ hw.2)
    have hx : x ≤ a + 2 * b + 3 * c + 4 * d := by unfold Spider4Rel at hxy; omega
    have hy : y ≤ a + 2 * b + 3 * c + 4 * d := by unfold Spider4Rel at hxy; omega
    obtain ⟨vx, rfl⟩ := hsurj x hx
    obtain ⟨vy, rfl⟩ := hsurj y hy
    exact ⟨vx, vy, (hadj' vx vy).mpr (Or.inl hxy), hdist⟩
