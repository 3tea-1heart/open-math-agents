import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R7
import Mathlib

/-!
Graceful labeling of the four-leg spider family `S(1^a, 2^b, 3^c, 4^d)` with `b` odd
and `d = 2c`, `d = 2c + 2`, or `d + 3 = 2c`, solving
`GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2.R7.H1`.

Using the center-0 piecewise-linear base labelings `labM` (`d = 2c - 1`) and `labP`
(`d = 2c + 1`) for odd `b = 2r + 1`, plus `lab2` for `c = d = 0`:
- `d = 2c` (`c >= 1`) follows from `liftE4` (+4 center extension) on `labM`;
- `d = 2c + 2` follows from `liftE4` (+4 center extension) on `labP`;
- `d + 3 = 2c` (`c >= 2`) follows from `liftV` (+2 leaf extension) on `labM`;
- `c = 0, d = 0` follows directly from `lab2`.
-/

namespace OMA.SpiderGraceful4LegOddB

-- Parent-child relation in the breadth-first numbering of S(1^a, 2^b, 3^c, 4^d).
def EFull (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
  (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
  (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

-- Labeling of S(1^a, 2^(2*r + 1)) (c = 0, d = 0).
def lab2 (a r pos : ℕ) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ a then 4 * r + 2 + pos
  else if pos ≤ a + r then pos - a
  else if pos ≤ a + 2 * r + 1 then 2 * r + 1 + pos - a
  else a + 5 * r + 3 - pos

lemma lab2_le (a r pos : ℕ) (hp : pos ≤ a + 2 * (2 * r + 1)) :
    lab2 a r pos ≤ a + 2 * (2 * r + 1) := by
  unfold lab2; split_ifs <;> omega

lemma lab2_inj (a r x y : ℕ) (hx : x ≤ a + 2 * (2 * r + 1)) (hy : y ≤ a + 2 * (2 * r + 1))
    (e : lab2 a r x = lab2 a r y) : x = y := by
  unfold lab2 at e; split_ifs at e <;> omega

lemma lab2_cover (a r diff : ℕ) (h1 : 1 ≤ diff) (h2 : diff ≤ a + 2 * (2 * r + 1)) :
    ∃ x y, EFull a (2 * r + 1) 0 0 x y ∧ Nat.dist (lab2 a r x) (lab2 a r y) = diff := by
  have hz : lab2 a r 0 = 0 := rfl
  unfold EFull Nat.dist
  by_cases hA : diff ≤ r
  · refine ⟨0, a + diff, by omega, ?_⟩
    rw [hz]; unfold lab2
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  by_cases hB : diff ≤ 3 * r + 1
  · rcases Nat.even_or_odd' (diff - (r + 1)) with ⟨j, hr | hr⟩
    · refine ⟨a + r + 1 + j, a + 3 * r + 2 + j, by omega, ?_⟩
      unfold lab2
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
    · refine ⟨a + 1 + (r - 1 - j), a + 2 * r + 2 + (r - 1 - j), by omega, ?_⟩
      unfold lab2
      repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      omega
  by_cases hC : diff ≤ 4 * r + 2
  · refine ⟨0, a + diff - (2 * r + 1), by omega, ?_⟩
    rw [hz]; unfold lab2
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega
  · refine ⟨0, diff - (4 * r + 2), by omega, ?_⟩
    rw [hz]; unfold lab2
    repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    omega

-- Base labeling for b = 2*r + 1, c = k + 1, d = 2*k + 1 (so d + 1 = 2*c).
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

-- Generic +4 center extension from (a, b, c, d0) to (a, b, c, d0 + 1).
def psi4 (a b c d0 pos : ℕ) : ℕ :=
  if pos ≤ a + b + c + d0 + 1 then pos
  else if pos ≤ a + 2 * b + 2 * c + 2 * d0 + 2 then pos - 1
  else if pos ≤ a + 2 * b + 3 * c + 3 * d0 + 3 then pos - 2
  else pos - 3

def phi4 (a b c d0 q : ℕ) : ℕ :=
  if q ≤ a + b + c + d0 then q
  else if q ≤ a + 2 * b + 2 * c + 2 * d0 then q + 1
  else if q ≤ a + 2 * b + 3 * c + 3 * d0 then q + 2
  else q + 3

def liftE4 (L : ℕ → ℕ) (a b c d0 pos : ℕ) : ℕ :=
  if pos = a + b + c + d0 + 1 then a + 2 * b + 3 * c + 4 * (d0 + 1) - 1
  else if pos = a + 2 * b + 2 * c + 2 * d0 + 2 then 1
  else if pos = a + 2 * b + 3 * c + 3 * d0 + 3 then a + 2 * b + 3 * c + 4 * (d0 + 1)
  else if pos = a + 2 * b + 3 * c + 4 * d0 + 4 then 0
  else L (psi4 a b c d0 pos) + 2

lemma liftE4_graceful (L : ℕ → ℕ) (a b c d0 : ℕ)
    (hL0 : L 0 = 0)
    (hLle : ∀ q ≤ a + 2 * b + 3 * c + 4 * d0, L q ≤ a + 2 * b + 3 * c + 4 * d0)
    (hLinj : ∀ x ≤ a + 2 * b + 3 * c + 4 * d0,
      ∀ y ≤ a + 2 * b + 3 * c + 4 * d0, L x = L y → x = y)
    (hLcov : ∀ diff, 1 ≤ diff → diff ≤ a + 2 * b + 3 * c + 4 * d0 →
      ∃ x y, EFull a b c d0 x y ∧ Nat.dist (L x) (L y) = diff) :
    (∀ pos ≤ a + 2 * b + 3 * c + 4 * (d0 + 1),
      liftE4 L a b c d0 pos ≤ a + 2 * b + 3 * c + 4 * (d0 + 1)) ∧
    (∀ x ≤ a + 2 * b + 3 * c + 4 * (d0 + 1), ∀ y ≤ a + 2 * b + 3 * c + 4 * (d0 + 1),
      liftE4 L a b c d0 x = liftE4 L a b c d0 y → x = y) ∧
    (∀ diff, 1 ≤ diff → diff ≤ a + 2 * b + 3 * c + 4 * (d0 + 1) →
      ∃ x y, EFull a b c (d0 + 1) x y ∧
        Nat.dist (liftE4 L a b c d0 x) (liftE4 L a b c d0 y) = diff) := by
  set M := a + 2 * b + 3 * c + 4 * (d0 + 1)
  set v1 := a + b + c + d0 + 1
  set v2 := a + 2 * b + 2 * c + 2 * d0 + 2
  set v3 := a + 2 * b + 3 * c + 3 * d0 + 3
  set v4 := a + 2 * b + 3 * c + 4 * d0 + 4
  have hpsi_le : ∀ pos ≤ M, pos ≠ v1 → pos ≠ v2 → pos ≠ v3 → pos ≠ v4 →
      psi4 a b c d0 pos ≤ a + 2 * b + 3 * c + 4 * d0 := by
    intro pos hp h1 h2 h3 h4; unfold psi4; split_ifs <;> omega
  have hmid : ∀ pos ≤ M, pos ≠ v1 → pos ≠ v2 → pos ≠ v3 → pos ≠ v4 →
      2 ≤ liftE4 L a b c d0 pos ∧ liftE4 L a b c d0 pos ≤ M - 2 := by
    intro pos hp h1 h2 h3 h4
    have hps := hpsi_le pos hp h1 h2 h3 h4
    have hl := hLle _ hps
    rw [liftE4, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    omega
  have hlphi : ∀ q ≤ a + 2 * b + 3 * c + 4 * d0,
      liftE4 L a b c d0 (phi4 a b c d0 q) = L q + 2 := by
    intro q hq
    have hps : psi4 a b c d0 (phi4 a b c d0 q) = q := by
      unfold psi4 phi4; split_ifs <;> omega
    have hn1 : phi4 a b c d0 q ≠ v1 := by unfold phi4; split_ifs <;> omega
    have hn2 : phi4 a b c d0 q ≠ v2 := by unfold phi4; split_ifs <;> omega
    have hn3 : phi4 a b c d0 q ≠ v3 := by unfold phi4; split_ifs <;> omega
    have hn4 : phi4 a b c d0 q ≠ v4 := by unfold phi4; split_ifs <;> omega
    rw [liftE4, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, hps]
  have hv1 : liftE4 L a b c d0 v1 = M - 1 := by rw [liftE4, if_pos rfl]
  have hv2 : liftE4 L a b c d0 v2 = 1 := by rw [liftE4, if_neg (by omega), if_pos rfl]
  have hv3 : liftE4 L a b c d0 v3 = M := by
    rw [liftE4, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hv4 : liftE4 L a b c d0 v4 = 0 := by
    rw [liftE4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro pos hp
    by_cases h1 : pos = v1; · rw [h1, hv1]; omega
    by_cases h2 : pos = v2; · rw [h2, hv2]; omega
    by_cases h3 : pos = v3; · rw [h3, hv3]
    by_cases h4 : pos = v4; · rw [h4, hv4]; omega
    have := hmid pos hp h1 h2 h3 h4; omega
  · intro x hx y hy e
    by_cases hx1 : x = v1
    · rw [hx1, hv1] at e
      by_cases hy1 : y = v1; · omega
      by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
      by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
      by_cases hy4 : y = v4; · rw [hy4, hv4] at e; omega
      have := hmid y hy hy1 hy2 hy3 hy4; omega
    by_cases hx2 : x = v2
    · rw [hx2, hv2] at e
      by_cases hy1 : y = v1; · rw [hy1, hv1] at e; omega
      by_cases hy2 : y = v2; · omega
      by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
      by_cases hy4 : y = v4; · rw [hy4, hv4] at e; omega
      have := hmid y hy hy1 hy2 hy3 hy4; omega
    by_cases hx3 : x = v3
    · rw [hx3, hv3] at e
      by_cases hy1 : y = v1; · rw [hy1, hv1] at e; omega
      by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
      by_cases hy3 : y = v3; · omega
      by_cases hy4 : y = v4; · rw [hy4, hv4] at e; omega
      have := hmid y hy hy1 hy2 hy3 hy4; omega
    by_cases hx4 : x = v4
    · rw [hx4, hv4] at e
      by_cases hy1 : y = v1; · rw [hy1, hv1] at e; omega
      by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
      by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
      by_cases hy4 : y = v4; · omega
      have := hmid y hy hy1 hy2 hy3 hy4; omega
    have hmx := hmid x hx hx1 hx2 hx3 hx4
    by_cases hy1 : y = v1; · rw [hy1, hv1] at e; omega
    by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
    by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
    by_cases hy4 : y = v4; · rw [hy4, hv4] at e; omega
    rw [liftE4, if_neg hx1, if_neg hx2, if_neg hx3, if_neg hx4,
      liftE4, if_neg hy1, if_neg hy2, if_neg hy3, if_neg hy4] at e
    have hpx := hpsi_le x hx hx1 hx2 hx3 hx4
    have hpy := hpsi_le y hy hy1 hy2 hy3 hy4
    have hpsi := hLinj _ hpx _ hpy (by omega)
    unfold psi4 at hpsi; split_ifs at hpsi <;> omega
  · intro diff h1 h2
    have h0 : liftE4 L a b c d0 0 = 2 := by
      rw [liftE4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have : psi4 a b c d0 0 = 0 := by unfold psi4; rw [if_pos (by omega)]
      rw [this, hL0]
    by_cases hm0 : diff = M
    · refine ⟨v3, v4, ?_, ?_⟩
      · unfold EFull; omega
      · rw [hv3, hv4]; unfold Nat.dist; omega
    by_cases hm1 : diff = M - 1
    · refine ⟨v2, v3, ?_, ?_⟩
      · unfold EFull; omega
      · rw [hv2, hv3]; unfold Nat.dist; omega
    by_cases hm2 : diff = M - 2
    · refine ⟨v1, v2, ?_, ?_⟩
      · unfold EFull; omega
      · rw [hv1, hv2]; unfold Nat.dist; omega
    by_cases hm3 : diff = M - 3
    · refine ⟨0, v1, ?_, ?_⟩
      · unfold EFull; omega
      · rw [h0, hv1]; unfold Nat.dist; omega
    obtain ⟨x, y, hxy, hd⟩ := hLcov diff h1 (by omega)
    have hx : x ≤ a + 2 * b + 3 * c + 4 * d0 := by unfold EFull at hxy; omega
    have hy : y ≤ a + 2 * b + 3 * c + 4 * d0 := by unfold EFull at hxy; omega
    refine ⟨phi4 a b c d0 x, phi4 a b c d0 y, ?_, ?_⟩
    · unfold EFull at hxy ⊢
      unfold phi4; split_ifs <;> omega
    · rw [hlphi x hx, hlphi y hy]
      unfold Nat.dist at hd ⊢; omega

-- Generic +2 leaf extension from (a + 1, b, c0, d) to (a, b, c0 + 1, d).
def psi2 (a b c0 d pos : ℕ) : ℕ :=
  if pos ≤ a then pos
  else if pos ≤ a + b then pos + 1
  else if pos = a + b + 1 then a + 1
  else if pos < a + 2 * b + c0 + d + 2 then pos
  else if pos < a + 2 * b + 2 * c0 + 2 * d + 3 then pos - 1
  else pos - 2

def phi2 (a b c0 d q : ℕ) : ℕ :=
  if q ≤ a then q
  else if q = a + 1 then a + b + 1
  else if q ≤ a + b + 1 then q - 1
  else if q < a + 2 * b + c0 + d + 2 then q
  else if q < a + 2 * b + 2 * c0 + 2 * d + 2 then q + 1
  else q + 2

def liftV (L : ℕ → ℕ) (a b c0 d pos : ℕ) : ℕ :=
  if pos = a + 2 * b + c0 + d + 2 then 0
  else if pos = a + 2 * b + 2 * c0 + 2 * d + 3 then a + 2 * b + 3 * (c0 + 1) + 4 * d
  else L (psi2 a b c0 d pos) + 1

lemma psi2_phi2 (a b c0 d q : ℕ) : psi2 a b c0 d (phi2 a b c0 d q) = q := by
  unfold phi2
  by_cases h1 : q ≤ a
  · rw [if_pos h1]; unfold psi2; rw [if_pos (by omega)]
  rw [if_neg h1]
  by_cases h2 : q = a + 1
  · rw [if_pos h2]; unfold psi2; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
  rw [if_neg h2]
  by_cases h3 : q ≤ a + b + 1
  · rw [if_pos h3]; unfold psi2; rw [if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg h3]
  by_cases h4 : q < a + 2 * b + c0 + d + 2
  · rw [if_pos h4]; unfold psi2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [if_neg h4]
  by_cases h5 : q < a + 2 * b + 2 * c0 + 2 * d + 2
  · rw [if_pos h5]; unfold psi2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  rw [if_neg h5]
  unfold psi2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

lemma phi2_psi2 (a b c0 d pos : ℕ)
    (h2 : pos ≠ a + 2 * b + c0 + d + 2) (h3 : pos ≠ a + 2 * b + 2 * c0 + 2 * d + 3) :
    phi2 a b c0 d (psi2 a b c0 d pos) = pos := by
  unfold psi2
  by_cases c1 : pos ≤ a
  · rw [if_pos c1]; unfold phi2; rw [if_pos (by omega)]
  rw [if_neg c1]
  by_cases c2 : pos ≤ a + b
  · rw [if_pos c2]; unfold phi2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  rw [if_neg c2]
  by_cases c3 : pos = a + b + 1
  · rw [if_pos c3]; unfold phi2; rw [if_neg (by omega), if_pos rfl]; omega
  rw [if_neg c3]
  by_cases c4 : pos < a + 2 * b + c0 + d + 2
  · rw [if_pos c4]; unfold phi2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [if_neg c4]
  by_cases c5 : pos < a + 2 * b + 2 * c0 + 2 * d + 3
  · rw [if_pos c5]; unfold phi2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  rw [if_neg c5]
  unfold phi2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

lemma phi2_efull (a b c0 d x y : ℕ) (hxy : EFull (a + 1) b c0 d x y) :
    EFull a b (c0 + 1) d (phi2 a b c0 d x) (phi2 a b c0 d y) := by
  unfold EFull at hxy ⊢
  rcases hxy with h | h | h | h
  · left
    have hx : phi2 a b c0 d x = 0 := by unfold phi2; rw [if_pos (by omega)]; omega
    rw [hx]
    have hy : 1 ≤ phi2 a b c0 d y ∧ phi2 a b c0 d y ≤ a + b + (c0 + 1) + d := by
      unfold phi2
      by_cases c1 : y ≤ a; · rw [if_pos c1]; omega
      rw [if_neg c1]
      by_cases c2 : y = a + 1; · rw [if_pos c2]; omega
      rw [if_neg c2]
      by_cases c3 : y ≤ a + b + 1; · rw [if_pos c3]; omega
      rw [if_neg c3]
      rw [if_pos (by omega)]; omega
    exact ⟨rfl, hy.1, hy.2⟩
  · right; left
    by_cases cx : x ≤ a + b + 1
    · have hx : phi2 a b c0 d x = x - 1 := by
        unfold phi2; rw [if_neg (by omega), if_neg (by omega), if_pos cx]
      have hy : phi2 a b c0 d y = y := by
        unfold phi2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hx, hy]; omega
    · have hx : phi2 a b c0 d x = x := by
        unfold phi2; rw [if_neg (by omega), if_neg (by omega), if_neg cx, if_pos (by omega)]
      have hy : phi2 a b c0 d y = y + 1 := by
        unfold phi2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      rw [hx, hy]; omega
  · right; right; left
    have hx : phi2 a b c0 d x = x + 1 := by
      unfold phi2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have hy : phi2 a b c0 d y = y + 2 := by
      unfold phi2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rw [hx, hy]; omega
  · right; right; right
    have hx : phi2 a b c0 d x = x + 2 := by
      unfold phi2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    have hy : phi2 a b c0 d y = y + 2 := by
      unfold phi2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rw [hx, hy]; omega

lemma liftV_graceful (L : ℕ → ℕ) (a b c0 d : ℕ)
    (hLle : ∀ q ≤ a + 1 + 2 * b + 3 * c0 + 4 * d, L q ≤ a + 1 + 2 * b + 3 * c0 + 4 * d)
    (hLinj : ∀ x ≤ a + 1 + 2 * b + 3 * c0 + 4 * d,
      ∀ y ≤ a + 1 + 2 * b + 3 * c0 + 4 * d, L x = L y → x = y)
    (hLcov : ∀ diff, 1 ≤ diff → diff ≤ a + 1 + 2 * b + 3 * c0 + 4 * d →
      ∃ x y, EFull (a + 1) b c0 d x y ∧ Nat.dist (L x) (L y) = diff)
    (hLtop : L (a + 1) = a + 1 + 2 * b + 3 * c0 + 4 * d) :
    (∀ pos ≤ a + 2 * b + 3 * (c0 + 1) + 4 * d,
      liftV L a b c0 d pos ≤ a + 2 * b + 3 * (c0 + 1) + 4 * d) ∧
    (∀ x ≤ a + 2 * b + 3 * (c0 + 1) + 4 * d, ∀ y ≤ a + 2 * b + 3 * (c0 + 1) + 4 * d,
      liftV L a b c0 d x = liftV L a b c0 d y → x = y) ∧
    (∀ diff, 1 ≤ diff → diff ≤ a + 2 * b + 3 * (c0 + 1) + 4 * d →
      ∃ x y, EFull a b (c0 + 1) d x y ∧
        Nat.dist (liftV L a b c0 d x) (liftV L a b c0 d y) = diff) := by
  set M := a + 2 * b + 3 * (c0 + 1) + 4 * d
  set v2 := a + 2 * b + c0 + d + 2
  set v3 := a + 2 * b + 2 * c0 + 2 * d + 3
  have hpsi_le : ∀ pos ≤ M, pos ≠ v2 → pos ≠ v3 →
      psi2 a b c0 d pos ≤ a + 1 + 2 * b + 3 * c0 + 4 * d := by
    intro pos hp h2 h3; unfold psi2
    by_cases c1 : pos ≤ a; · rw [if_pos c1]; omega
    rw [if_neg c1]
    by_cases c2 : pos ≤ a + b; · rw [if_pos c2]; omega
    rw [if_neg c2]
    by_cases c3 : pos = a + b + 1; · rw [if_pos c3]; omega
    rw [if_neg c3]
    by_cases c4 : pos < a + 2 * b + c0 + d + 2; · rw [if_pos c4]; omega
    rw [if_neg c4]
    by_cases c5 : pos < a + 2 * b + 2 * c0 + 2 * d + 3; · rw [if_pos c5]; omega
    rw [if_neg c5]; omega
  have hmid : ∀ pos ≤ M, pos ≠ v2 → pos ≠ v3 →
      1 ≤ liftV L a b c0 d pos ∧ liftV L a b c0 d pos ≤ M - 1 := by
    intro pos hp h2 h3
    have hps := hpsi_le pos hp h2 h3
    have hl := hLle _ hps
    rw [liftV, if_neg h2, if_neg h3]
    omega
  have hlphi : ∀ q ≤ a + 1 + 2 * b + 3 * c0 + 4 * d,
      liftV L a b c0 d (phi2 a b c0 d q) = L q + 1 := by
    intro q hq
    have hps := psi2_phi2 a b c0 d q
    have hn2 : phi2 a b c0 d q ≠ v2 := by
      unfold phi2
      by_cases c1 : q ≤ a; · rw [if_pos c1]; omega
      rw [if_neg c1]
      by_cases c2 : q = a + 1; · rw [if_pos c2]; omega
      rw [if_neg c2]
      by_cases c3 : q ≤ a + b + 1; · rw [if_pos c3]; omega
      rw [if_neg c3]
      by_cases c4 : q < a + 2 * b + c0 + d + 2; · rw [if_pos c4]; omega
      rw [if_neg c4]
      by_cases c5 : q < a + 2 * b + 2 * c0 + 2 * d + 2; · rw [if_pos c5]; omega
      rw [if_neg c5]; omega
    have hn3 : phi2 a b c0 d q ≠ v3 := by
      unfold phi2
      by_cases c1 : q ≤ a; · rw [if_pos c1]; omega
      rw [if_neg c1]
      by_cases c2 : q = a + 1; · rw [if_pos c2]; omega
      rw [if_neg c2]
      by_cases c3 : q ≤ a + b + 1; · rw [if_pos c3]; omega
      rw [if_neg c3]
      by_cases c4 : q < a + 2 * b + c0 + d + 2; · rw [if_pos c4]; omega
      rw [if_neg c4]
      by_cases c5 : q < a + 2 * b + 2 * c0 + 2 * d + 2; · rw [if_pos c5]; omega
      rw [if_neg c5]; omega
    rw [liftV, if_neg hn2, if_neg hn3, hps]
  have hv2 : liftV L a b c0 d v2 = 0 := by rw [liftV, if_pos rfl]
  have hv3 : liftV L a b c0 d v3 = M := by rw [liftV, if_neg (by omega), if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro pos hp
    by_cases h2 : pos = v2; · rw [h2, hv2]; omega
    by_cases h3 : pos = v3; · rw [h3, hv3]
    have := hmid pos hp h2 h3; omega
  · intro x hx y hy e
    by_cases hx2 : x = v2
    · rw [hx2, hv2] at e
      by_cases hy2 : y = v2; · omega
      by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
      have := hmid y hy hy2 hy3; omega
    by_cases hx3 : x = v3
    · rw [hx3, hv3] at e
      by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
      by_cases hy3 : y = v3; · omega
      have := hmid y hy hy2 hy3; omega
    have hmx := hmid x hx hx2 hx3
    by_cases hy2 : y = v2; · rw [hy2, hv2] at e; omega
    by_cases hy3 : y = v3; · rw [hy3, hv3] at e; omega
    rw [liftV, if_neg hx2, if_neg hx3, liftV, if_neg hy2, if_neg hy3] at e
    have hpx := hpsi_le x hx hx2 hx3
    have hpy := hpsi_le y hy hy2 hy3
    have hpsi := hLinj _ hpx _ hpy (by omega)
    have hix := phi2_psi2 a b c0 d x hx2 hx3
    have hiy := phi2_psi2 a b c0 d y hy2 hy3
    rw [← hix, ← hiy, hpsi]
  · intro diff h1 h2
    by_cases hm0 : diff = M
    · refine ⟨v2, v3, ?_, ?_⟩
      · unfold EFull; omega
      · rw [hv2, hv3]; unfold Nat.dist; omega
    by_cases hm1 : diff = M - 1
    · have e1 : liftV L a b c0 d (a + b + 1) = M - 1 := by
        rw [liftV, if_neg (by omega), if_neg (by omega)]
        have : psi2 a b c0 d (a + b + 1) = a + 1 := by
          unfold psi2; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [this, hLtop]; omega
      refine ⟨a + b + 1, v2, ?_, ?_⟩
      · unfold EFull; omega
      · rw [e1, hv2]; unfold Nat.dist; omega
    obtain ⟨x, y, hxy, hd⟩ := hLcov diff h1 (by omega)
    have hx : x ≤ a + 1 + 2 * b + 3 * c0 + 4 * d := by unfold EFull at hxy; omega
    have hy : y ≤ a + 1 + 2 * b + 3 * c0 + 4 * d := by unfold EFull at hxy; omega
    refine ⟨phi2 a b c0 d x, phi2 a b c0 d y, phi2_efull a b c0 d x y hxy, ?_⟩
    rw [hlphi x hx, hlphi y hy]
    unfold Nat.dist at hd ⊢; omega

theorem spider4_odd_positions (a b c d : ℕ) (hb : Odd b)
    (hcd : d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c) :
    ∃ L : ℕ → ℕ, (∀ pos ≤ a + 2 * b + 3 * c + 4 * d, L pos ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ x ≤ a + 2 * b + 3 * c + 4 * d, ∀ y ≤ a + 2 * b + 3 * c + 4 * d, L x = L y → x = y) ∧
      ∀ diff, 1 ≤ diff → diff ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, EFull a b c d x y ∧ Nat.dist (L x) (L y) = diff := by
  obtain ⟨r, rfl⟩ := hb
  rcases hcd with h1 | h2 | h3
  · rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · have hd0 : d = 0 := by omega
      subst hd0
      exact ⟨lab2 a r,
        fun pos hp => by have := lab2_le a r pos (by omega); omega,
        fun x hx y hy e => lab2_inj a r x y (by omega) (by omega) e,
        fun diff h1' h2' => lab2_cover a r diff h1' (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
      have hd : d = (2 * k + 1) + 1 := by omega
      subst hd
      exact ⟨liftE4 (labM a r k) a (2 * r + 1) (k + 1) (2 * k + 1),
        liftE4_graceful (labM a r k) a (2 * r + 1) (k + 1) (2 * k + 1) rfl
          (fun q hq => by have := labM_le a r k q (by omega); omega)
          (fun x hx y hy e => labM_inj a r k x y (by omega) (by omega) e)
          (fun diff h1' h2' => labM_cover a r k diff h1' (by omega))⟩
  · have hd : d = (2 * c + 1) + 1 := by omega
    subst hd
    exact ⟨liftE4 (labP a r c) a (2 * r + 1) c (2 * c + 1),
      liftE4_graceful (labP a r c) a (2 * r + 1) c (2 * c + 1) rfl
        (fun q hq => by have := labP_le a r c q (by omega); omega)
        (fun x hx y hy e => labP_inj a r c x y (by omega) (by omega) e)
        (fun diff h1' h2' => labP_cover a r c diff h1' (by omega))⟩
  · obtain ⟨k, rfl⟩ : ∃ k, c = (k + 1) + 1 := ⟨c - 2, by omega⟩
    have hd : d = 2 * k + 1 := by omega
    subst hd
    have htop : labM (a + 1) r k (a + 1) =
        a + 1 + 2 * (2 * r + 1) + 3 * (k + 1) + 4 * (2 * k + 1) := by
      unfold labM; rw [if_neg (by omega), if_pos le_rfl]; omega
    exact ⟨liftV (labM (a + 1) r k) a (2 * r + 1) (k + 1) (2 * k + 1),
      liftV_graceful (labM (a + 1) r k) a (2 * r + 1) (k + 1) (2 * k + 1)
        (fun q hq => by have := labM_le (a + 1) r k q (by omega); omega)
        (fun x hx y hy e => labM_inj (a + 1) r k x y (by omega) (by omega) e)
        (fun diff h1' h2' => labM_cover (a + 1) r k diff h1' (by omega))
        htop⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4LegOddB

open SimpleGraph OMA.SpiderGraceful4LegOddB in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R7.H1 := by
  intro V _ _ T _ hT hclass nr spider noMatch ih m
  obtain ⟨a, b, c, d, φ, ⟨hb, hcd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ EFull a b c d (φ u) (φ v) ∨ EFull a b c d (φ v) (φ u) := hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ (a + 2 * b + 3 * c + 4 * d) hinj hle hsurj
    omega
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider4_odd_positions a b c d hb hcd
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
