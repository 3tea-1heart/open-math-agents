import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R5
import Mathlib

/-!
Graceful labeling of the four-leg spider family `S(1^a, 3^c, 4^d)` (`b = 0`) for
`GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2.R5.H1`.

We construct an explicit piecewise-linear center-0 graceful labeling `labO` whenever
`c + d` is odd, verified via an explicit piecewise left-inverse `invO` and explicit
edge witnesses `labO_cover`. When `c + d` is even:
- if `d >= 1`, shifting `labO` for `(a, c, d - 1)` by `+2` and attaching a 4-edge leg
  with labels `(M - 1, 1, M, 0)` gives `labE4` (with left-inverse `invE4`);
- if `d = 0` and `c >= 2`, shifting `labO` for `(a + 1, c - 1, 0)` by `+1` and extending
  the `(a + 1)`-th length-1 leaf by `(0, M)` gives `labV`;
- if `c = 0` and `d = 0`, the identity labels the star `S(1^a)`.
-/

namespace OMA.SpiderGraceful4LegB0

-- Parent-child relation in the breadth-first numbering of S(1^a, 3^c, 4^d) (b = 0).
def E4 (a c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + c + d) ∨
  (a < x ∧ x ≤ a + c + d ∧ y = x + c + d) ∨
  (a + c + d < x ∧ x ≤ a + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 3 * c + 2 * d < x ∧ x ≤ a + 3 * c + 3 * d ∧ y = x + d)

-- Center-0 piecewise-linear graceful labeling of S(1^a, 3^(p3+q3), 4^(p4+q4))
-- when q3 + q4 = p3 + p4 + 1 (no let-bindings so rw/omega reduces top-down fast).
def labO (a p3 p4 q3 q4 pos : ℕ) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ a then 3 * (p3 + q3) + 4 * (p4 + q4) + pos
  else if pos ≤ a + q3 then 5 * (p3 + p4) + (p4 + q4) + 2 + pos - a
  else if pos ≤ a + (p3 + q3) + p4 then 1 + a + (p3 + q3) + p4 - pos
  else if pos ≤ a + (p3 + q3 + p4 + q4) then 4 * (p3 + p4) + (p4 + q4) + 2 + pos - a
  else if pos ≤ a + (p3 + q3 + p4 + q4) + q3 then
    2 * (p3 + p4) + 2 + a + (p3 + q3 + p4 + q4) - pos
  else if pos ≤ a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4 then
    5 * (p3 + p4) + (p4 + q4) + 2 + pos - (a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4)
  else if pos ≤ a + 2 * (p3 + q3 + p4 + q4) then
    3 * (p3 + p4) + 2 + a + (p3 + q3 + p4 + q4) - pos
  else if pos ≤ a + 2 * (p3 + q3 + p4 + q4) + q3 then
    3 * (p3 + p4) + (p4 + q4) + 1 + pos - (a + 2 * (p3 + q3 + p4 + q4))
  else if pos ≤ a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 then
    2 * (p3 + p4) + 2 + a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - pos
  else if pos ≤ a + 3 * (p3 + q3 + p4 + q4) then
    2 * (p3 + p4) + (p4 + q4) + 1 + pos - (a + 2 * (p3 + q3 + p4 + q4))
  else if pos ≤ a + 3 * (p3 + q3 + p4 + q4) + p4 then
    3 * (p3 + p4) + 1 + (p4 + q4) + pos - (a + 3 * (p3 + q3 + p4 + q4) + p4)
  else
    3 * (p3 + p4) + 2 + (p4 + q4) + a + 3 * (p3 + q3 + p4 + q4) - pos

-- Explicit piecewise left-inverse of labO on 0 .. a + 3*(p3+q3) + 4*(p4+q4).
def invO (a p3 p4 q3 q4 v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ p3 + p4 then 1 + a + (p3 + q3) + p4 - v
  else if v ≤ p3 + p4 + q4 then 3 * (p3 + p4) + 2 + a + (p3 + q3 + p4 + q4) - v
  else if v ≤ 2 * (p3 + p4) + 1 then 2 * (p3 + p4) + 2 + a + (p3 + q3 + p4 + q4) - v
  else if v ≤ 3 * (p3 + p4) + 1 then
    2 * (p3 + p4) + 2 + a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - v
  else if v ≤ 3 * (p3 + p4) + 1 + q4 then
    3 * (p3 + p4) + 2 + (p4 + q4) + a + 3 * (p3 + q3 + p4 + q4) - v
  else if v ≤ 3 * (p3 + p4) + 1 + (p4 + q4) then
    v + a + 3 * (p3 + q3 + p4 + q4) + p4 - (3 * (p3 + p4) + 1 + (p4 + q4))
  else if v ≤ 3 * (p3 + p4) + 1 + (p4 + q4) + q3 then
    v + a + 2 * (p3 + q3 + p4 + q4) - (3 * (p3 + p4) + (p4 + q4) + 1)
  else if v ≤ 4 * (p3 + p4) + 2 + (p4 + q4) then
    v + a + 2 * (p3 + q3 + p4 + q4) - (2 * (p3 + p4) + (p4 + q4) + 1)
  else if v ≤ 5 * (p3 + p4) + 2 + (p4 + q4) then
    v + a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - (5 * (p3 + p4) + (p4 + q4) + 2)
  else if v ≤ 5 * (p3 + p4) + 2 + (p4 + q4) + q3 then
    v + a - (5 * (p3 + p4) + (p4 + q4) + 2)
  else if v ≤ 6 * (p3 + p4) + 3 + (p4 + q4) then
    v + a - (4 * (p3 + p4) + (p4 + q4) + 2)
  else
    v - (3 * (p3 + q3) + 4 * (p4 + q4))

lemma labO_le (a p3 p4 q3 q4 pos : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hp : pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4)) :
    labO a p3 p4 q3 q4 pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4) := by
  unfold labO
  by_cases h1 : pos = 0; · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a; · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + q3; · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + (p3 + q3) + p4; · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + (p3 + q3 + p4 + q4); · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (p3 + q3 + p4 + q4) + q3; · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4; · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + 2 * (p3 + q3 + p4 + q4); · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + 2 * (p3 + q3 + p4 + q4) + q3; · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4; · rw [if_pos h10]; omega
  rw [if_neg h10]
  by_cases h11 : pos ≤ a + 3 * (p3 + q3 + p4 + q4); · rw [if_pos h11]; omega
  rw [if_neg h11]
  by_cases h12 : pos ≤ a + 3 * (p3 + q3 + p4 + q4) + p4; · rw [if_pos h12]; omega
  rw [if_neg h12]
  omega

lemma labO_inv (a p3 p4 q3 q4 pos : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hp : pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4)) :
    invO a p3 p4 q3 q4 (labO a p3 p4 q3 q4 pos) = pos := by
  unfold labO
  by_cases h1 : pos = 0
  · rw [if_pos h1]; unfold invO; rw [if_pos rfl]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a
  · rw [if_pos h2]; unfold invO; (repeat rw [if_neg (by omega)]); omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + q3
  · rw [if_pos h3]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + (p3 + q3) + p4
  · rw [if_pos h4]; unfold invO; rw [if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + (p3 + q3 + p4 + q4)
  · rw [if_pos h5]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (p3 + q3 + p4 + q4) + q3
  · rw [if_pos h6]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4
  · rw [if_pos h7]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + 2 * (p3 + q3 + p4 + q4)
  · rw [if_pos h8]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + 2 * (p3 + q3 + p4 + q4) + q3
  · rw [if_pos h9]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4
  · rw [if_pos h10]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h10]
  by_cases h11 : pos ≤ a + 3 * (p3 + q3 + p4 + q4)
  · rw [if_pos h11]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h11]
  by_cases h12 : pos ≤ a + 3 * (p3 + q3 + p4 + q4) + p4
  · rw [if_pos h12]; unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h12]
  unfold invO; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega

lemma labO_inj (a p3 p4 q3 q4 x y : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hx : x ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4))
    (hy : y ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4))
    (e : labO a p3 p4 q3 q4 x = labO a p3 p4 q3 q4 y) : x = y := by
  have hx' := labO_inv a p3 p4 q3 q4 x hq hx
  have hy' := labO_inv a p3 p4 q3 q4 y hq hy
  rw [← hx', ← hy', e]

set_option maxHeartbeats 800000 in
lemma labO_cover (a p3 p4 q3 q4 diff : ℕ)
    (hpar : (q3 = p3 + 1 ∧ q4 = p4) ∨ (q3 = p3 ∧ q4 = p4 + 1))
    (h1 : 1 ≤ diff) (h2 : diff ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4)) :
    ∃ x y, E4 a (p3 + q3) (p4 + q4) x y ∧
      Nat.dist (labO a p3 p4 q3 q4 x) (labO a p3 p4 q3 q4 y) = diff := by
  have hz : labO a p3 p4 q3 q4 0 = 0 := rfl
  unfold E4 Nat.dist
  by_cases hA : diff ≤ p3 + p4
  · refine ⟨0, a + (p3 + q3) + p4 + 1 - diff, by omega, ?_⟩
    rw [hz]
    unfold labO
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hB : diff ≤ p3 + p4 + (p4 + q4)
  · rcases Nat.even_or_odd' (p3 + p4 + (p4 + q4) - diff) with ⟨idx, hr | hr⟩
    · refine ⟨a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 + 1 + (q4 - 1 - idx),
        a + 3 * (p3 + q3 + p4 + q4) + p4 + 1 + (q4 - 1 - idx), by omega, ?_⟩
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    · refine ⟨a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - idx,
        a + 3 * (p3 + q3 + p4 + q4) + p4 - idx, by omega, ?_⟩
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hC : diff ≤ 3 * (p3 + p4) + (p4 + q4) + 1
  · rcases Nat.even_or_odd' (diff - (p3 + p4 + (p4 + q4) + 1)) with ⟨j, hr | hr⟩
    · by_cases hj : j < q3
      · refine ⟨a + (p3 + q3 + p4 + q4) + 1 + j, a + 2 * (p3 + q3 + p4 + q4) + 1 + j, by omega, ?_⟩
        unfold labO
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + (p3 + q3 + p4 + q4) + (p3 + p4) + 1 + j,
          a + 2 * (p3 + q3 + p4 + q4) + (p3 + p4) + 1 + j, by omega, ?_⟩
        unfold labO
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
    · refine ⟨a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - (p3 + p4 - 1 - j),
        a + 2 * (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - (p3 + p4 - 1 - j), by omega, ?_⟩
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hD : diff ≤ 5 * (p3 + p4) + (p4 + q4) + 2
  · rcases Nat.even_or_odd' (diff - (3 * (p3 + p4) + (p4 + q4) + 2)) with ⟨j, hr | hr⟩
    · by_cases hj : j < q3
      · refine ⟨a + 1 + j, a + (p3 + q3 + p4 + q4) + 1 + j, by omega, ?_⟩
        unfold labO
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + (p3 + p4) + 1 + j, a + (p3 + q3 + p4 + q4) + (p3 + p4) + 1 + j, by omega, ?_⟩
        unfold labO
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
    · refine ⟨a + (p3 + q3) + p4 - (p3 + p4 - 1 - j),
        a + (p3 + q3 + p4 + q4) + (p3 + q3) + p4 - (p3 + p4 - 1 - j), by omega, ?_⟩
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hE : diff ≤ 6 * (p3 + p4) + (p4 + q4) + 3
  · by_cases hj : diff - (5 * (p3 + p4) + (p4 + q4) + 3) < q3
    · refine ⟨0, a + 1 + (diff - (5 * (p3 + p4) + (p4 + q4) + 3)), by omega, ?_⟩
      rw [hz]
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    · refine ⟨0, a + (p3 + p4) + 1 + (diff - (5 * (p3 + p4) + (p4 + q4) + 3)), by omega, ?_⟩
      rw [hz]
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  · refine ⟨0, diff - (3 * (p3 + q3) + 4 * (p4 + q4)), by omega, ?_⟩
    rw [hz]
    unfold labO
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega

-- Embedding of S(1^a, 3^c, 4^d0) into S(1^a, 3^c, 4^(d0+1)) by deleting the last 4-leg.
def psi4 (a c d0 pos : ℕ) : ℕ :=
  if pos ≤ a + (c + d0) + 1 then pos
  else if pos ≤ a + 2 * (c + d0) + 2 then pos - 1
  else if pos ≤ a + 3 * (c + d0) + 3 then pos - 2
  else pos - 3

def phi4 (a c d0 q : ℕ) : ℕ :=
  if q ≤ a + (c + d0) then q
  else if q ≤ a + 2 * (c + d0) then q + 1
  else if q ≤ a + 3 * (c + d0) then q + 2
  else q + 3

-- Shift labO by +2 and attach a 4-edge leg (M-1, 1, M, 0) at center 2.
def labE4 (a p3 p4 q3 q4 pos : ℕ) : ℕ :=
  if pos = a + (p3 + q3 + p4 + q4) + 1 then a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1) - 1
  else if pos = a + 2 * (p3 + q3 + p4 + q4) + 2 then 1
  else if pos = a + 3 * (p3 + q3 + p4 + q4) + 3 then a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1)
  else if pos = a + 3 * (p3 + q3 + p4 + q4) + (p4 + q4) + 4 then 0
  else labO a p3 p4 q3 q4 (psi4 a (p3 + q3) (p4 + q4) pos) + 2

def invE4 (a p3 p4 q3 q4 v : ℕ) : ℕ :=
  if v = a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1) - 1 then a + (p3 + q3 + p4 + q4) + 1
  else if v = 1 then a + 2 * (p3 + q3 + p4 + q4) + 2
  else if v = a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1) then a + 3 * (p3 + q3 + p4 + q4) + 3
  else if v = 0 then a + 3 * (p3 + q3 + p4 + q4) + (p4 + q4) + 4
  else phi4 a (p3 + q3) (p4 + q4) (invO a p3 p4 q3 q4 (v - 2))

lemma psi4_le (a c d0 pos : ℕ) (hp : pos ≤ a + 3 * c + 4 * (d0 + 1))
    (h1 : pos ≠ a + (c + d0) + 1) (h2 : pos ≠ a + 2 * (c + d0) + 2)
    (h3 : pos ≠ a + 3 * (c + d0) + 3) (h4 : pos ≠ a + 3 * (c + d0) + d0 + 4) :
    psi4 a c d0 pos ≤ a + 3 * c + 4 * d0 := by
  unfold psi4; split_ifs <;> omega

lemma phi4_psi4 (a c d0 pos : ℕ)
    (h1 : pos ≠ a + (c + d0) + 1) (h2 : pos ≠ a + 2 * (c + d0) + 2)
    (h3 : pos ≠ a + 3 * (c + d0) + 3) (h4 : pos ≠ a + 3 * (c + d0) + d0 + 4) :
    phi4 a c d0 (psi4 a c d0 pos) = pos := by
  unfold phi4 psi4; split_ifs <;> omega

lemma labE4_le (a p3 p4 q3 q4 pos : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hp : pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1)) :
    labE4 a p3 p4 q3 q4 pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1) := by
  unfold labE4
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · omega
  · omega
  · have hps := psi4_le a (p3 + q3) (p4 + q4) pos hp (by omega) (by omega) (by omega) (by omega)
    have hl := labO_le a p3 p4 q3 q4 (psi4 a (p3 + q3) (p4 + q4) pos) hq hps
    omega

lemma labE4_inv (a p3 p4 q3 q4 pos : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hp : pos ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1)) :
    invE4 a p3 p4 q3 q4 (labE4 a p3 p4 q3 q4 pos) = pos := by
  unfold labE4
  split_ifs with h1 h2 h3 h4
  · unfold invE4; rw [if_pos (by omega)]; omega
  · unfold invE4; rw [if_neg (by omega), if_pos (by omega)]; omega
  · unfold invE4; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · unfold invE4; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · have hps := psi4_le a (p3 + q3) (p4 + q4) pos hp (by omega) (by omega) (by omega) (by omega)
    have hl := labO_le a p3 p4 q3 q4 (psi4 a (p3 + q3) (p4 + q4) pos) hq hps
    unfold invE4
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsub : labO a p3 p4 q3 q4 (psi4 a (p3 + q3) (p4 + q4) pos) + 2 - 2 =
        labO a p3 p4 q3 q4 (psi4 a (p3 + q3) (p4 + q4) pos) := by omega
    rw [hsub, labO_inv a p3 p4 q3 q4 _ hq hps,
      phi4_psi4 a (p3 + q3) (p4 + q4) pos (by omega) (by omega) (by omega) (by omega)]

lemma labE4_inj (a p3 p4 q3 q4 x y : ℕ) (hq : q3 + q4 = p3 + p4 + 1)
    (hx : x ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1))
    (hy : y ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1))
    (e : labE4 a p3 p4 q3 q4 x = labE4 a p3 p4 q3 q4 y) : x = y := by
  have hx' := labE4_inv a p3 p4 q3 q4 x hq hx
  have hy' := labE4_inv a p3 p4 q3 q4 y hq hy
  rw [← hx', ← hy', e]

lemma labE4_phi4 (a p3 p4 q3 q4 q : ℕ) (hqle : q ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4)) :
    labE4 a p3 p4 q3 q4 (phi4 a (p3 + q3) (p4 + q4) q) = labO a p3 p4 q3 q4 q + 2 := by
  have hpsi : psi4 a (p3 + q3) (p4 + q4) (phi4 a (p3 + q3) (p4 + q4) q) = q := by
    unfold psi4 phi4; split_ifs <;> omega
  have hne1 : phi4 a (p3 + q3) (p4 + q4) q ≠ a + (p3 + q3 + p4 + q4) + 1 := by
    unfold phi4; split_ifs <;> omega
  have hne2 : phi4 a (p3 + q3) (p4 + q4) q ≠ a + 2 * (p3 + q3 + p4 + q4) + 2 := by
    unfold phi4; split_ifs <;> omega
  have hne3 : phi4 a (p3 + q3) (p4 + q4) q ≠ a + 3 * (p3 + q3 + p4 + q4) + 3 := by
    unfold phi4; split_ifs <;> omega
  have hne4 : phi4 a (p3 + q3) (p4 + q4) q ≠ a + 3 * (p3 + q3 + p4 + q4) + (p4 + q4) + 4 := by
    unfold phi4; split_ifs <;> omega
  rw [labE4, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, hpsi]

lemma labE4_cover (a p3 p4 q3 q4 diff : ℕ)
    (hpar : (q3 = p3 + 1 ∧ q4 = p4) ∨ (q3 = p3 ∧ q4 = p4 + 1))
    (h1 : 1 ≤ diff) (h2 : diff ≤ a + 3 * (p3 + q3) + 4 * (p4 + q4 + 1)) :
    ∃ x y, E4 a (p3 + q3) (p4 + q4 + 1) x y ∧
      Nat.dist (labE4 a p3 p4 q3 q4 x) (labE4 a p3 p4 q3 q4 y) = diff := by
  set c := p3 + q3
  set d0 := p4 + q4
  set S0 := c + d0
  set M := a + 3 * c + 4 * (d0 + 1)
  have h0 : labE4 a p3 p4 q3 q4 0 = 2 := by
    unfold labE4
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have : psi4 a c d0 0 = 0 := by unfold psi4; rw [if_pos (by omega)]
    rw [this]; rfl
  have hv1 : labE4 a p3 p4 q3 q4 (a + S0 + 1) = M - 1 := by
    unfold labE4; rw [if_pos (by omega)]
  have hv2 : labE4 a p3 p4 q3 q4 (a + 2 * S0 + 2) = 1 := by
    unfold labE4; rw [if_neg (by omega), if_pos (by omega)]
  have hv3 : labE4 a p3 p4 q3 q4 (a + 3 * S0 + 3) = M := by
    unfold labE4; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hv4 : labE4 a p3 p4 q3 q4 (a + 3 * S0 + d0 + 4) = 0 := by
    unfold labE4
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  by_cases hm0 : diff = M
  · refine ⟨a + 3 * S0 + 3, a + 3 * S0 + d0 + 4, ?_, ?_⟩
    · unfold E4; omega
    · rw [hv3, hv4]; unfold Nat.dist; omega
  by_cases hm1 : diff = M - 1
  · refine ⟨a + 2 * S0 + 2, a + 3 * S0 + 3, ?_, ?_⟩
    · unfold E4; omega
    · rw [hv2, hv3]; unfold Nat.dist; omega
  by_cases hm2 : diff = M - 2
  · refine ⟨a + S0 + 1, a + 2 * S0 + 2, ?_, ?_⟩
    · unfold E4; omega
    · rw [hv1, hv2]; unfold Nat.dist; omega
  by_cases hm3 : diff = M - 3
  · refine ⟨0, a + S0 + 1, ?_, ?_⟩
    · unfold E4; omega
    · rw [h0, hv1]; unfold Nat.dist; omega
  obtain ⟨x, y, hxy, hd⟩ := labO_cover a p3 p4 q3 q4 diff hpar h1 (by omega)
  have hx : x ≤ a + 3 * c + 4 * d0 := by unfold E4 at hxy; omega
  have hy : y ≤ a + 3 * c + 4 * d0 := by unfold E4 at hxy; omega
  refine ⟨phi4 a c d0 x, phi4 a c d0 y, ?_, ?_⟩
  · unfold E4 at hxy ⊢
    unfold phi4
    split_ifs <;> omega
  · rw [labE4_phi4 a p3 p4 q3 q4 x hx, labE4_phi4 a p3 p4 q3 q4 y hy]
    unfold Nat.dist at hd ⊢
    omega

-- Extension for d = 0, c = 2*h + 2: extend the (a+1)-th 1-leg of S(1^(a+1), 3^(2*h+1)) by (0, M).
def psi2 (a h pos : ℕ) : ℕ :=
  if pos ≤ a + 2 * h + 2 then pos
  else if pos ≤ a + 4 * h + 4 then pos - 1
  else pos - 2

def phi2 (a h q : ℕ) : ℕ :=
  if q ≤ a + 2 * h + 2 then q
  else if q ≤ a + 4 * h + 3 then q + 1
  else q + 2

def labV (a h pos : ℕ) : ℕ :=
  if pos = a + 2 * h + 3 then 0
  else if pos = a + 4 * h + 5 then a + 3 * (2 * h + 2)
  else labO (a + 1) h 0 (h + 1) 0 (psi2 a h pos) + 1

lemma psi2_le (a h pos : ℕ) (hp : pos ≤ a + 3 * (2 * h + 2)) :
    psi2 a h pos ≤ a + 1 + 3 * (2 * h + 1) := by
  unfold psi2; split_ifs <;> omega

lemma labV_le (a h pos : ℕ) (hp : pos ≤ a + 3 * (2 * h + 2)) :
    labV a h pos ≤ a + 3 * (2 * h + 2) := by
  have hps := psi2_le a h pos hp
  have hl := labO_le (a + 1) h 0 (h + 1) 0 (psi2 a h pos) (by omega) (by omega)
  unfold labV; split_ifs <;> omega

lemma labV_inj (a h x y : ℕ) (hx : x ≤ a + 3 * (2 * h + 2)) (hy : y ≤ a + 3 * (2 * h + 2))
    (e : labV a h x = labV a h y) : x = y := by
  have hpx := psi2_le a h x hx
  have hpy := psi2_le a h y hy
  have lx := labO_le (a + 1) h 0 (h + 1) 0 (psi2 a h x) (by omega) (by omega)
  have ly := labO_le (a + 1) h 0 (h + 1) 0 (psi2 a h y) (by omega) (by omega)
  unfold labV at e
  split_ifs at e with e1 e2 e3 e4 e3 e4 <;> try omega
  have e' : labO (a + 1) h 0 (h + 1) 0 (psi2 a h x) =
      labO (a + 1) h 0 (h + 1) 0 (psi2 a h y) := by omega
  have hpsi := labO_inj (a + 1) h 0 (h + 1) 0 (psi2 a h x) (psi2 a h y) (by omega) (by omega) (by omega) e'
  unfold psi2 at hpsi
  split_ifs at hpsi <;> omega

lemma labV_phi2 (a h q : ℕ) (hq : q ≤ a + 1 + 3 * (2 * h + 1)) :
    labV a h (phi2 a h q) = labO (a + 1) h 0 (h + 1) 0 q + 1 := by
  have hpsi : psi2 a h (phi2 a h q) = q := by
    unfold psi2 phi2; split_ifs <;> omega
  have hne1 : phi2 a h q ≠ a + 2 * h + 3 := by
    unfold phi2; split_ifs <;> omega
  have hne2 : phi2 a h q ≠ a + 4 * h + 5 := by
    unfold phi2; split_ifs <;> omega
  rw [labV, if_neg hne1, if_neg hne2, hpsi]

lemma labV_cover (a h diff : ℕ) (h1 : 1 ≤ diff) (h2 : diff ≤ a + 3 * (2 * h + 2)) :
    ∃ x y, E4 a (2 * h + 2) 0 x y ∧ Nat.dist (labV a h x) (labV a h y) = diff := by
  have e0 : labV a h (a + 2 * h + 3) = 0 := by rw [labV, if_pos rfl]
  by_cases hm : diff = a + 3 * (2 * h + 2)
  · have e2 : labV a h (a + 4 * h + 5) = a + 3 * (2 * h + 2) := by
      rw [labV, if_neg (by omega), if_pos rfl]
    refine ⟨a + 2 * h + 3, a + 4 * h + 5, ?_, ?_⟩
    · unfold E4; omega
    · rw [e0, e2]; unfold Nat.dist; omega
  by_cases hm1 : diff = a + 3 * (2 * h + 2) - 1
  · have e1 : labV a h (a + 1) = a + 3 * (2 * h + 2) - 1 := by
      rw [labV, if_neg (by omega), if_neg (by omega), psi2, if_pos (by omega)]
      unfold labO
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    refine ⟨a + 1, a + 2 * h + 3, ?_, ?_⟩
    · unfold E4; omega
    · rw [e0, e1]; unfold Nat.dist; omega
  obtain ⟨x, y, hxy, hd⟩ := labO_cover (a + 1) h 0 (h + 1) 0 diff (Or.inl ⟨rfl, rfl⟩) h1 (by omega)
  have hx : x ≤ a + 1 + 3 * (2 * h + 1) := by unfold E4 at hxy; omega
  have hy : y ≤ a + 1 + 3 * (2 * h + 1) := by unfold E4 at hxy; omega
  refine ⟨phi2 a h x, phi2 a h y, ?_, ?_⟩
  · unfold E4 at hxy ⊢
    unfold phi2
    split_ifs <;> omega
  · rw [labV_phi2 a h x hx, labV_phi2 a h y hy]
    unfold Nat.dist at hd ⊢
    omega

theorem spider4_positions (a c d : ℕ) :
    ∃ L : ℕ → ℕ, (∀ pos ≤ a + 3 * c + 4 * d, L pos ≤ a + 3 * c + 4 * d) ∧
      (∀ x ≤ a + 3 * c + 4 * d, ∀ y ≤ a + 3 * c + 4 * d, L x = L y → x = y) ∧
      ∀ diff, 1 ≤ diff → diff ≤ a + 3 * c + 4 * d →
        ∃ x y, E4 a c d x y ∧ Nat.dist (L x) (L y) = diff := by
  by_cases hodd : (c + d) % 2 = 1
  · set p3 := c / 2
    set p4 := d / 2
    set q3 := c - p3
    set q4 := d - p4
    have hpar : (q3 = p3 + 1 ∧ q4 = p4) ∨ (q3 = p3 ∧ q4 = p4 + 1) := by omega
    have hc : p3 + q3 = c := by omega
    have hd : p4 + q4 = d := by omega
    refine ⟨labO a p3 p4 q3 q4, fun pos hp => ?_, fun x hx y hy e => ?_, fun diff h1 h2 => ?_⟩
    · have := labO_le a p3 p4 q3 q4 pos (by omega) (by omega); omega
    · exact labO_inj a p3 p4 q3 q4 x y (by omega) (by omega) (by omega) e
    · obtain ⟨x, y, hxy, hdist⟩ := labO_cover a p3 p4 q3 q4 diff hpar h1 (by omega)
      rw [hc, hd] at hxy
      exact ⟨x, y, hxy, hdist⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · refine ⟨fun pos => pos, fun pos hp => hp, fun x _ y _ e => e,
          fun diff h1 h2 => ⟨0, diff, ?_, ?_⟩⟩
        · unfold E4; omega
        · dsimp only; unfold Nat.dist; omega
      · obtain ⟨h, rfl⟩ : ∃ h, c = 2 * h + 2 := ⟨c / 2 - 1, by omega⟩
        refine ⟨labV a h, fun pos hp => ?_, fun x hx y hy e => ?_, fun diff h1 h2 => ?_⟩
        · have := labV_le a h pos (by omega); omega
        · exact labV_inj a h x y (by omega) (by omega) e
        · exact labV_cover a h diff h1 (by omega)
    · obtain ⟨d0, rfl⟩ : ∃ d0, d = d0 + 1 := ⟨d - 1, by omega⟩
      set p3 := c / 2
      set p4 := d0 / 2
      set q3 := c - p3
      set q4 := d0 - p4
      have hpar : (q3 = p3 + 1 ∧ q4 = p4) ∨ (q3 = p3 ∧ q4 = p4 + 1) := by omega
      have hc : p3 + q3 = c := by omega
      have hd0 : p4 + q4 = d0 := by omega
      refine ⟨labE4 a p3 p4 q3 q4, fun pos hp => ?_, fun x hx y hy e => ?_, fun diff h1 h2 => ?_⟩
      · have := labE4_le a p3 p4 q3 q4 pos (by omega) (by omega); omega
      · exact labE4_inj a p3 p4 q3 q4 x y (by omega) (by omega) (by omega) e
      · obtain ⟨x, y, hxy, hdist⟩ := labE4_cover a p3 p4 q3 q4 diff hpar h1 (by omega)
        rw [hc, hd0] at hxy
        exact ⟨x, y, hxy, hdist⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4LegB0

open SimpleGraph OMA.SpiderGraceful4LegB0 in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R5.H1 := by
  intro V _ _ T _ hT hclass nr spider noMatch ih m
  obtain ⟨a, b, c, d, φ, rfl, hinj, hle, hsurj, hadj⟩ := hclass
  have hle' : ∀ v, φ v ≤ a + 3 * c + 4 * d := fun v => by have := hle v; omega
  have hsurj' : ∀ p ≤ a + 3 * c + 4 * d, ∃ v, φ v = p := fun p hp => hsurj p (by omega)
  have hadj' : ∀ u v, T.Adj u v ↔ E4 a c d (φ u) (φ v) ∨ E4 a c d (φ v) (φ u) := by
    intro u v
    rw [hadj u v]
    unfold E4
    constructor <;> intro h <;> rcases h with h | h
    · left; rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> omega
    · right; rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> omega
    · left; rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> omega
    · right; rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> omega
  have hm : T.edgeFinset.card = a + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ (a + 3 * c + 4 * d) hinj hle' hsurj'
    omega
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider4_positions a c d
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle' u) _ (hle' v) h),
    fun v => (hLle _ (hle' v)).trans_eq hm.symm, ?_⟩
  intro diff hdiff
  rw [Finset.mem_Icc] at hdiff
  obtain ⟨x, y, hxy, hd'⟩ := hcov diff hdiff.1 (hdiff.2.trans_eq hm)
  have hx : x ≤ a + 3 * c + 4 * d := by unfold E4 at hxy; omega
  have hy : y ≤ a + 3 * c + 4 * d := by unfold E4 at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj' x hx
  obtain ⟨v, rfl⟩ := hsurj' y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
