import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R6
import Mathlib

/-!
Graceful labeling of the four-leg spider family `S(1^a, 2^b, 3^c, 4^d)` with `b` even
positive and `d = 2c - 1` or `d = 2c + 1`, solving
`GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2.R6.H1`.

We construct two explicit piecewise-linear center-0 graceful labelings for odd `b0 = 2r + 1`
(`labM` for `c = k + 1, d = 2k + 1` and `labP` for `d = 2c + 1`), each placing the `a`
length-1 leaves at the top labels `M0 - a + 1 .. M0`, verified via explicit piecewise
left-inverses `invM`, `invP` and explicit edge witnesses. Applying the `+1` complement
extension `liftE1` to `(a + 1, 2r + 1, c, d)` turns the `(a + 1)`-th length-1 leg into a
length-2 leg, yielding `S(1^a, 2^(2r + 2), 3^c, 4^d)`.
-/

namespace OMA.SpiderGraceful4LegEvenB

-- Parent-child relation in the breadth-first numbering of S(1^a, 2^b, 3^c, 4^d).
def EFull (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
  (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
  (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

-- Base labeling for b = 2*r + 1, c = k + 1, d = 2*k + 1 (so d + 1 = 2*c).
-- Here S = b + c + d = 2*r + 3*k + 3 and M0 = 2*b + 3*c + 4*d = 4*r + 11*k + 9.
def labM (a r k pos : ℕ) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ a then 4 * r + 11 * k + 9 + pos
  else if pos ≤ a + r then pos - a
  else if pos ≤ a + 2 * r + 1 then 2 * r + 11 * k + 8 + pos - a
  else if pos ≤ a + (2 * r + 3 * k + 3) then r + 8 * k + 5 + pos - a
  else if pos ≤ a + (2 * r + 3 * k + 3) + r then
    3 * r + 8 * k + 7 + a + (2 * r + 3 * k + 3) - pos
  else if pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1 then
    3 * r + 3 * k + 4 + a + (2 * r + 3 * k + 3) - pos
  else if pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1 + (k + 1) then
    4 * r + 8 * k + 8 + a + (2 * r + 3 * k + 3) - pos
  else if pos ≤ a + 2 * (2 * r + 3 * k + 3) then
    4 * r + 6 * k + 7 + a + (2 * r + 3 * k + 3) - pos
  else if pos ≤ a + 2 * (2 * r + 3 * k + 3) + (3 * k + 2) then
    r + pos - (a + 2 * (2 * r + 3 * k + 3))
  else
    2 * r + 7 * k + 6 + a + 2 * (2 * r + 3 * k + 3) + (3 * k + 2) - pos

def invM (a r k v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ r then a + v
  else if v ≤ r + 3 * k + 2 then v + a + 2 * (2 * r + 3 * k + 3) - r
  else if v ≤ 2 * r + 3 * k + 3 then 3 * r + 3 * k + 4 + a + (2 * r + 3 * k + 3) - v
  else if v ≤ 2 * r + 5 * k + 4 then 4 * r + 6 * k + 7 + a + (2 * r + 3 * k + 3) - v
  else if v ≤ 2 * r + 7 * k + 5 then
    2 * r + 7 * k + 6 + a + 2 * (2 * r + 3 * k + 3) + (3 * k + 2) - v
  else if v ≤ 2 * r + 8 * k + 6 then 4 * r + 8 * k + 8 + a + (2 * r + 3 * k + 3) - v
  else if v ≤ 3 * r + 8 * k + 6 then 3 * r + 8 * k + 7 + a + (2 * r + 3 * k + 3) - v
  else if v ≤ 3 * r + 11 * k + 8 then v + a - (r + 8 * k + 5)
  else if v ≤ 4 * r + 11 * k + 9 then v + a - (2 * r + 11 * k + 8)
  else v - (4 * r + 11 * k + 9)

lemma labM_le (a r k pos : ℕ) (hp : pos ≤ a + 4 * r + 11 * k + 9) :
    labM a r k pos ≤ a + 4 * r + 11 * k + 9 := by
  unfold labM
  by_cases h1 : pos = 0; · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a; · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + r; · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + 2 * r + 1; · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + (2 * r + 3 * k + 3); · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (2 * r + 3 * k + 3) + r; · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1; · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1 + (k + 1); · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + 2 * (2 * r + 3 * k + 3); · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (2 * r + 3 * k + 3) + (3 * k + 2); · rw [if_pos h10]; omega
  rw [if_neg h10]
  omega

lemma labM_inv (a r k pos : ℕ) (hp : pos ≤ a + 4 * r + 11 * k + 9) :
    invM a r k (labM a r k pos) = pos := by
  unfold labM
  by_cases h1 : pos = 0
  · rw [if_pos h1]; unfold invM; rw [if_pos rfl]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a
  · rw [if_pos h2]; unfold invM; (repeat rw [if_neg (by omega)]); omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + r
  · rw [if_pos h3]; unfold invM; rw [if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + 2 * r + 1
  · rw [if_pos h4]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + (2 * r + 3 * k + 3)
  · rw [if_pos h5]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (2 * r + 3 * k + 3) + r
  · rw [if_pos h6]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1
  · rw [if_pos h7]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + (2 * r + 3 * k + 3) + 2 * r + 1 + (k + 1)
  · rw [if_pos h8]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + 2 * (2 * r + 3 * k + 3)
  · rw [if_pos h9]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (2 * r + 3 * k + 3) + (3 * k + 2)
  · rw [if_pos h10]; unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h10]
  unfold invM; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega

lemma labM_inj (a r k x y : ℕ) (hx : x ≤ a + 4 * r + 11 * k + 9)
    (hy : y ≤ a + 4 * r + 11 * k + 9) (e : labM a r k x = labM a r k y) : x = y := by
  have hx' := labM_inv a r k x hx
  have hy' := labM_inv a r k y hy
  rw [← hx', ← hy', e]

set_option maxHeartbeats 800000 in
lemma labM_cover (a r k diff : ℕ) (h1 : 1 ≤ diff) (h2 : diff ≤ a + 4 * r + 11 * k + 9) :
    ∃ x y, EFull a (2 * r + 1) (k + 1) (2 * k + 1) x y ∧
      Nat.dist (labM a r k x) (labM a r k y) = diff := by
  have hz : labM a r k 0 = 0 := rfl
  unfold EFull Nat.dist
  by_cases hA : diff ≤ r
  · refine ⟨0, a + diff, by omega, ?_⟩
    rw [hz]; unfold labM
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hB : diff ≤ r + 8 * k + 5
  · rcases Nat.even_or_odd' (diff - r) with ⟨t, hr | hr⟩
    · by_cases ht : t ≤ 2 * k + 1
      · refine ⟨a + (2 * r + 3 * k + 3) + 2 * r + 1 + (k + 1) + 1 + (2 * k + 1 - t),
          a + (2 * r + 3 * k + 3) + 2 * r + 1 + (k + 1) + 1 + (2 * k + 1 - t) + (3 * k + 2),
          by omega, ?_⟩
        unfold labM
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + 2 * r + 1 + (k + 1) + 1 + (t - (2 * k + 2)),
          a + 2 * r + 1 + (k + 1) + 1 + (t - (2 * k + 2)) + (2 * r + 3 * k + 3),
          by omega, ?_⟩
        unfold labM
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
    · by_cases ht1 : t ≤ k
      · refine ⟨a + 2 * r + 2 + t, a + 2 * r + 2 + t + (2 * r + 3 * k + 3), by omega, ?_⟩
        unfold labM
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      by_cases ht2 : t ≤ 3 * k + 1
      · refine ⟨a + 2 * (2 * r + 3 * k + 3) + (k + 1) + 1 + (3 * k + 1 - t),
          a + 2 * (2 * r + 3 * k + 3) + (k + 1) + 1 + (3 * k + 1 - t) + (2 * k + 1),
          by omega, ?_⟩
        unfold labM
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + (2 * r + 3 * k + 3) + 2 * r + 2 + (4 * k + 2 - t),
          a + (2 * r + 3 * k + 3) + 2 * r + 2 + (4 * k + 2 - t) + (3 * k + 2),
          by omega, ?_⟩
        unfold labM
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
  by_cases hC : diff ≤ 3 * r + 8 * k + 6
  · rcases Nat.even_or_odd' (diff - (r + 8 * k + 6)) with ⟨j, hr | hr⟩
    · refine ⟨a + r + 1 + j, a + r + 1 + j + (2 * r + 3 * k + 3), by omega, ?_⟩
      unfold labM
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    · refine ⟨a + 1 + (r - 1 - j), a + 1 + (r - 1 - j) + (2 * r + 3 * k + 3), by omega, ?_⟩
      unfold labM
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hD : diff ≤ 3 * r + 11 * k + 8
  · refine ⟨0, diff + a - (r + 8 * k + 5), by omega, ?_⟩
    rw [hz]; unfold labM
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hE : diff ≤ 4 * r + 11 * k + 9
  · refine ⟨0, diff + a - (2 * r + 11 * k + 8), by omega, ?_⟩
    rw [hz]; unfold labM
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  · refine ⟨0, diff - (4 * r + 11 * k + 9), by omega, ?_⟩
    rw [hz]; unfold labM
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega

-- Base labeling for b = 2*r + 1, c, d = 2*c + 1.
-- Here S = b + c + d = 2*r + 3*c + 2 and M0 = 2*b + 3*c + 4*d = 4*r + 11*c + 6.
def labP (a r c pos : ℕ) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ a then 4 * r + 11 * c + 6 + pos
  else if pos ≤ a + r then pos - a
  else if pos ≤ a + 2 * r + 1 then 2 * r + 11 * c + 5 + pos - a
  else if pos ≤ a + 2 * r + 1 + c then r + 10 * c + 4 + pos - a
  else if pos ≤ a + (2 * r + 3 * c + 2) then r + 7 * c + 3 + pos - a
  else if pos ≤ a + (2 * r + 3 * c + 2) + r then
    3 * r + 8 * c + 5 + a + (2 * r + 3 * c + 2) - pos
  else if pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1 then
    3 * r + 3 * c + 3 + a + (2 * r + 3 * c + 2) - pos
  else if pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1 + c then
    4 * r + 4 * c + 4 + a + (2 * r + 3 * c + 2) - pos
  else if pos ≤ a + 2 * (2 * r + 3 * c + 2) then
    4 * r + 9 * c + 6 + a + (2 * r + 3 * c + 2) - pos
  else if pos ≤ a + 2 * (2 * r + 3 * c + 2) + c then
    r + 2 * c + 1 + pos - (a + 2 * (2 * r + 3 * c + 2))
  else if pos ≤ a + 2 * (2 * r + 3 * c + 2) + (3 * c + 1) then
    r + pos - (a + 2 * (2 * r + 3 * c + 2) + c)
  else
    2 * r + 6 * c + 4 + a + 2 * (2 * r + 3 * c + 2) + (3 * c + 1) - pos

def invP (a r c v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ r then a + v
  else if v ≤ r + 2 * c + 1 then v + a + 2 * (2 * r + 3 * c + 2) + c - r
  else if v ≤ r + 3 * c + 1 then v + a + 2 * (2 * r + 3 * c + 2) - (r + 2 * c + 1)
  else if v ≤ 2 * r + 3 * c + 2 then 3 * r + 3 * c + 3 + a + (2 * r + 3 * c + 2) - v
  else if v ≤ 2 * r + 4 * c + 2 then 4 * r + 4 * c + 4 + a + (2 * r + 3 * c + 2) - v
  else if v ≤ 2 * r + 6 * c + 3 then
    2 * r + 6 * c + 4 + a + 2 * (2 * r + 3 * c + 2) + (3 * c + 1) - v
  else if v ≤ 2 * r + 8 * c + 4 then 4 * r + 9 * c + 6 + a + (2 * r + 3 * c + 2) - v
  else if v ≤ 3 * r + 8 * c + 4 then 3 * r + 8 * c + 5 + a + (2 * r + 3 * c + 2) - v
  else if v ≤ 3 * r + 10 * c + 5 then v + a - (r + 7 * c + 3)
  else if v ≤ 3 * r + 11 * c + 5 then v + a - (r + 10 * c + 4)
  else if v ≤ 4 * r + 11 * c + 6 then v + a - (2 * r + 11 * c + 5)
  else v - (4 * r + 11 * c + 6)

lemma labP_le (a r c pos : ℕ) (hp : pos ≤ a + 4 * r + 11 * c + 6) :
    labP a r c pos ≤ a + 4 * r + 11 * c + 6 := by
  unfold labP
  by_cases h1 : pos = 0; · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a; · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + r; · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + 2 * r + 1; · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + 2 * r + 1 + c; · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (2 * r + 3 * c + 2); · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (2 * r + 3 * c + 2) + r; · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1; · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1 + c; · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (2 * r + 3 * c + 2); · rw [if_pos h10]; omega
  rw [if_neg h10]
  by_cases h11 : pos ≤ a + 2 * (2 * r + 3 * c + 2) + c; · rw [if_pos h11]; omega
  rw [if_neg h11]
  by_cases h12 : pos ≤ a + 2 * (2 * r + 3 * c + 2) + (3 * c + 1); · rw [if_pos h12]; omega
  rw [if_neg h12]
  omega

lemma labP_inv (a r c pos : ℕ) (hp : pos ≤ a + 4 * r + 11 * c + 6) :
    invP a r c (labP a r c pos) = pos := by
  unfold labP
  by_cases h1 : pos = 0
  · rw [if_pos h1]; unfold invP; rw [if_pos rfl]; omega
  rw [if_neg h1]
  by_cases h2 : pos ≤ a
  · rw [if_pos h2]; unfold invP; (repeat rw [if_neg (by omega)]); omega
  rw [if_neg h2]
  by_cases h3 : pos ≤ a + r
  · rw [if_pos h3]; unfold invP; rw [if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg h3]
  by_cases h4 : pos ≤ a + 2 * r + 1
  · rw [if_pos h4]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h4]
  by_cases h5 : pos ≤ a + 2 * r + 1 + c
  · rw [if_pos h5]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h5]
  by_cases h6 : pos ≤ a + (2 * r + 3 * c + 2)
  · rw [if_pos h6]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h6]
  by_cases h7 : pos ≤ a + (2 * r + 3 * c + 2) + r
  · rw [if_pos h7]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h7]
  by_cases h8 : pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1
  · rw [if_pos h8]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h8]
  by_cases h9 : pos ≤ a + (2 * r + 3 * c + 2) + 2 * r + 1 + c
  · rw [if_pos h9]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h9]
  by_cases h10 : pos ≤ a + 2 * (2 * r + 3 * c + 2)
  · rw [if_pos h10]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h10]
  by_cases h11 : pos ≤ a + 2 * (2 * r + 3 * c + 2) + c
  · rw [if_pos h11]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h11]
  by_cases h12 : pos ≤ a + 2 * (2 * r + 3 * c + 2) + (3 * c + 1)
  · rw [if_pos h12]; unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega
  rw [if_neg h12]
  unfold invP; (repeat rw [if_neg (by omega)]); rw [if_pos (by omega)]; omega

lemma labP_inj (a r c x y : ℕ) (hx : x ≤ a + 4 * r + 11 * c + 6)
    (hy : y ≤ a + 4 * r + 11 * c + 6) (e : labP a r c x = labP a r c y) : x = y := by
  have hx' := labP_inv a r c x hx
  have hy' := labP_inv a r c y hy
  rw [← hx', ← hy', e]

set_option maxHeartbeats 800000 in
lemma labP_cover (a r c diff : ℕ) (h1 : 1 ≤ diff) (h2 : diff ≤ a + 4 * r + 11 * c + 6) :
    ∃ x y, EFull a (2 * r + 1) c (2 * c + 1) x y ∧
      Nat.dist (labP a r c x) (labP a r c y) = diff := by
  have hz : labP a r c 0 = 0 := rfl
  unfold EFull Nat.dist
  by_cases hA : diff ≤ r
  · refine ⟨0, a + diff, by omega, ?_⟩
    rw [hz]; unfold labP
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hB : diff ≤ r + 8 * c + 3
  · rcases Nat.even_or_odd' (diff - r) with ⟨t, hr | hr⟩
    · by_cases ht1 : t ≤ c
      · refine ⟨a + (2 * r + 3 * c + 2) + 2 * r + 2 + (c - t),
          a + (2 * r + 3 * c + 2) + 2 * r + 2 + (c - t) + (3 * c + 1), by omega, ?_⟩
        unfold labP
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      by_cases ht2 : t ≤ 3 * c + 1
      · refine ⟨a + 2 * (2 * r + 3 * c + 2) + c + 1 + (3 * c + 1 - t),
          a + 2 * (2 * r + 3 * c + 2) + c + 1 + (3 * c + 1 - t) + (2 * c + 1), by omega, ?_⟩
        unfold labP
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + 2 * r + 2 + (t - (3 * c + 2)),
          a + 2 * r + 2 + (t - (3 * c + 2)) + (2 * r + 3 * c + 2), by omega, ?_⟩
        unfold labP
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
    · by_cases ht : t ≤ 2 * c
      · refine ⟨a + 2 * r + 1 + c + 1 + t,
          a + 2 * r + 1 + c + 1 + t + (2 * r + 3 * c + 2), by omega, ?_⟩
        unfold labP
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
      · refine ⟨a + (2 * r + 3 * c + 2) + 2 * r + 1 + c + 1 + (4 * c + 1 - t),
          a + (2 * r + 3 * c + 2) + 2 * r + 1 + c + 1 + (4 * c + 1 - t) + (3 * c + 1),
          by omega, ?_⟩
        unfold labP
        repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
        omega
  by_cases hC : diff ≤ 3 * r + 8 * c + 4
  · rcases Nat.even_or_odd' (diff - (r + 8 * c + 4)) with ⟨j, hr | hr⟩
    · refine ⟨a + r + 1 + j, a + r + 1 + j + (2 * r + 3 * c + 2), by omega, ?_⟩
      unfold labP
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    · refine ⟨a + 1 + (r - 1 - j), a + 1 + (r - 1 - j) + (2 * r + 3 * c + 2), by omega, ?_⟩
      unfold labP
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hD : diff ≤ 3 * r + 10 * c + 5
  · refine ⟨0, diff + a - (r + 7 * c + 3), by omega, ?_⟩
    rw [hz]; unfold labP
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hE : diff ≤ 3 * r + 11 * c + 5
  · refine ⟨0, diff + a - (r + 10 * c + 4), by omega, ?_⟩
    rw [hz]; unfold labP
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hF : diff ≤ 4 * r + 11 * c + 6
  · refine ⟨0, diff + a - (2 * r + 11 * c + 5), by omega, ?_⟩
    rw [hz]; unfold labP
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  · refine ⟨0, diff - (4 * r + 11 * c + 6), by omega, ?_⟩
    rw [hz]; unfold labP
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega

-- Generic +1 complement extension from (a + 1, b0, c, d) to (a, b0 + 1, c, d).
def psi1 (a b0 c d pos : ℕ) : ℕ :=
  if pos ≤ a + (b0 + 1) + c + d then pos else pos - 1

def phi1 (a b0 c d q : ℕ) : ℕ :=
  if q ≤ a + (b0 + 1) + c + d then q else q + 1

def liftE1 (L : ℕ → ℕ) (a b0 c d pos : ℕ) : ℕ :=
  if pos = a + (b0 + 1) + c + d + 1 then a + 2 * (b0 + 1) + 3 * c + 4 * d
  else a + 2 * (b0 + 1) + 3 * c + 4 * d - 1 - L (psi1 a b0 c d pos)

lemma liftE1_graceful (L : ℕ → ℕ) (a b0 c d : ℕ)
    (hLle : ∀ q ≤ a + 1 + 2 * b0 + 3 * c + 4 * d, L q ≤ a + 1 + 2 * b0 + 3 * c + 4 * d)
    (hLinj : ∀ x ≤ a + 1 + 2 * b0 + 3 * c + 4 * d,
      ∀ y ≤ a + 1 + 2 * b0 + 3 * c + 4 * d, L x = L y → x = y)
    (hLcov : ∀ diff, 1 ≤ diff → diff ≤ a + 1 + 2 * b0 + 3 * c + 4 * d →
      ∃ x y, EFull (a + 1) b0 c d x y ∧ Nat.dist (L x) (L y) = diff)
    (hLtop : L (a + 1) = a + 1 + 2 * b0 + 3 * c + 4 * d) :
    (∀ pos ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d,
      liftE1 L a b0 c d pos ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d) ∧
    (∀ x ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d, ∀ y ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d,
      liftE1 L a b0 c d x = liftE1 L a b0 c d y → x = y) ∧
    (∀ diff, 1 ≤ diff → diff ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d →
      ∃ x y, EFull a (b0 + 1) c d x y ∧
        Nat.dist (liftE1 L a b0 c d x) (liftE1 L a b0 c d y) = diff) := by
  have hpsi_le : ∀ pos ≤ a + 2 * (b0 + 1) + 3 * c + 4 * d,
      psi1 a b0 c d pos ≤ a + 1 + 2 * b0 + 3 * c + 4 * d := by
    intro pos hp; unfold psi1; split_ifs <;> omega
  have hlphi : ∀ q ≤ a + 1 + 2 * b0 + 3 * c + 4 * d,
      liftE1 L a b0 c d (phi1 a b0 c d q) = a + 2 * (b0 + 1) + 3 * c + 4 * d - 1 - L q := by
    intro q hq
    have hps : psi1 a b0 c d (phi1 a b0 c d q) = q := by
      unfold psi1 phi1; split_ifs <;> omega
    have hne : phi1 a b0 c d q ≠ a + (b0 + 1) + c + d + 1 := by
      unfold phi1; split_ifs <;> omega
    rw [liftE1, if_neg hne, hps]
  refine ⟨?_, ?_, ?_⟩
  · intro pos _
    unfold liftE1; split_ifs <;> omega
  · intro x hx y hy e
    have hpx := hpsi_le x hx
    have hpy := hpsi_le y hy
    have lx := hLle _ hpx
    have ly := hLle _ hpy
    unfold liftE1 at e
    split_ifs at e with e1 e2 e2
    · omega
    · omega
    · omega
    · have e' : L (psi1 a b0 c d x) = L (psi1 a b0 c d y) := by omega
      have hpsi := hLinj _ hpx _ hpy e'
      unfold psi1 at hpsi; split_ifs at hpsi <;> omega
  · intro diff h1 h2
    by_cases hm : diff = a + 2 * (b0 + 1) + 3 * c + 4 * d
    · have e1 : liftE1 L a b0 c d (a + 1) = 0 := by
        rw [liftE1, if_neg (by omega), psi1, if_pos (by omega), hLtop]
        omega
      have e2 : liftE1 L a b0 c d (a + (b0 + 1) + c + d + 1) =
          a + 2 * (b0 + 1) + 3 * c + 4 * d := by
        rw [liftE1, if_pos rfl]
      refine ⟨a + 1, a + (b0 + 1) + c + d + 1, ?_, ?_⟩
      · unfold EFull; omega
      · rw [e1, e2]; unfold Nat.dist; omega
    · obtain ⟨x, y, hxy, hd⟩ := hLcov diff h1 (by omega)
      have hx : x ≤ a + 1 + 2 * b0 + 3 * c + 4 * d := by unfold EFull at hxy; omega
      have hy : y ≤ a + 1 + 2 * b0 + 3 * c + 4 * d := by unfold EFull at hxy; omega
      have lx := hLle x hx
      have ly := hLle y hy
      refine ⟨phi1 a b0 c d x, phi1 a b0 c d y, ?_, ?_⟩
      · unfold EFull at hxy ⊢
        unfold phi1; split_ifs <;> omega
      · rw [hlphi x hx, hlphi y hy]
        unfold Nat.dist at hd ⊢; omega

theorem spider4_even_positions (a b c d : ℕ) (hb : Even b) (hb0 : 0 < b)
    (hcd : d + 1 = 2 * c ∨ d = 2 * c + 1) :
    ∃ L : ℕ → ℕ, (∀ pos ≤ a + 2 * b + 3 * c + 4 * d, L pos ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ x ≤ a + 2 * b + 3 * c + 4 * d, ∀ y ≤ a + 2 * b + 3 * c + 4 * d, L x = L y → x = y) ∧
      ∀ diff, 1 ≤ diff → diff ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, EFull a b c d x y ∧ Nat.dist (L x) (L y) = diff := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨r, rfl⟩ : ∃ r, b = (2 * r + 1) + 1 := ⟨s - 1, by omega⟩
  rcases hcd with hM | hP
  · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hd : d = 2 * k + 1 := by omega
    subst hd
    have htop : labM (a + 1) r k (a + 1) =
        a + 1 + 2 * (2 * r + 1) + 3 * (k + 1) + 4 * (2 * k + 1) := by
      unfold labM; rw [if_neg (by omega), if_pos le_rfl]; omega
    exact ⟨liftE1 (labM (a + 1) r k) a (2 * r + 1) (k + 1) (2 * k + 1),
      liftE1_graceful (labM (a + 1) r k) a (2 * r + 1) (k + 1) (2 * k + 1)
        (fun q hq => by have := labM_le (a + 1) r k q (by omega); omega)
        (fun x hx y hy e => labM_inj (a + 1) r k x y (by omega) (by omega) e)
        (fun diff h1 h2 => labM_cover (a + 1) r k diff h1 (by omega))
        htop⟩
  · subst hP
    have htop : labP (a + 1) r c (a + 1) =
        a + 1 + 2 * (2 * r + 1) + 3 * c + 4 * (2 * c + 1) := by
      unfold labP; rw [if_neg (by omega), if_pos le_rfl]; omega
    exact ⟨liftE1 (labP (a + 1) r c) a (2 * r + 1) c (2 * c + 1),
      liftE1_graceful (labP (a + 1) r c) a (2 * r + 1) c (2 * c + 1)
        (fun q hq => by have := labP_le (a + 1) r c q (by omega); omega)
        (fun x hx y hy e => labP_inj (a + 1) r c x y (by omega) (by omega) e)
        (fun diff h1 h2 => labP_cover (a + 1) r c diff h1 (by omega))
        htop⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4LegEvenB

open SimpleGraph OMA.SpiderGraceful4LegEvenB in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R6.H1 := by
  intro V _ _ T _ hT hclass nr spider noMatch ih m
  obtain ⟨a, b, c, d, φ, ⟨hb, hb0, hcd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ EFull a b c d (φ u) (φ v) ∨ EFull a b c d (φ v) (φ u) := hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ (a + 2 * b + 3 * c + 4 * d) hinj hle hsurj
    omega
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider4_even_positions a b c d hb hb0 hcd
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro diff hdiff
  rw [Finset.mem_Icc] at hdiff
  obtain ⟨x, y, hxy, hd'⟩ := hcov diff hdiff.1 (hdiff.2.trans_eq hm)
  have hx : x ≤ a + 2 * b + 3 * c + 4 * d := by unfold EFull at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c + 4 * d := by unfold EFull at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
