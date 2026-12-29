import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3` into 2 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 1), (168, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 1), (168, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb3 : c 115 = 1 := hmem (115, 1) (by decide)
  have hb4 : c 124 = 1 := hmem (124, 1) (by decide)
  have hb5 : c 114 = 1 := hmem (114, 1) (by decide)
  have hb6 : c 125 = 1 := hmem (125, 1) (by decide)
  have hb7 : c 127 = 0 := hmem (127, 0) (by decide)
  have hb8 : c 129 = 1 := hmem (129, 1) (by decide)
  have hb9 : c 135 = 1 := hmem (135, 1) (by decide)
  have hb10 : c 126 = 1 := hmem (126, 1) (by decide)
  have hb11 : c 132 = 1 := hmem (132, 1) (by decide)
  have hb12 : c 111 = 1 := hmem (111, 1) (by decide)
  have hb13 : c 108 = 0 := hmem (108, 0) (by decide)
  rcases two (c 141) with hw141_0 | hw141_0
  ·
    exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 147) with hw147_1 | hw147_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 144) with hw144_2 | hw144_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 153) with hw153_3 | hw153_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 159) with hw159_4 | hw159_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3, hw159_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 162) with hw162_5 | hw162_5
            ·
              exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3, hw159_4, hw162_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 165) with hw165_6 | hw165_6
              ·
                exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3, hw159_4, hw162_5, hw165_6]⟩ hp hq hsym hr hb
              ·
                rcases two (c 168) with hw168_7 | hw168_7
                ·
                  exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 1), (168, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3, hw159_4, hw162_5, hw165_6, hw168_7]⟩ hp hq hsym hr hb
                ·
                  exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 0), (141, 1), (147, 1), (144, 1), (153, 1), (159, 1), (162, 1), (165, 1), (168, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw141_0, hw147_1, hw144_2, hw153_3, hw159_4, hw162_5, hw165_6, hw168_7]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 116 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 116 238 (0x100040080800000000000000000000000000, 0x493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000040080800000000000000000000000000, 0x10493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000040080800000000000000000000000000, 0x490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x20000000040080800000000000000000000000000, 0x410490493c764000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 157
(br 139
(br 109
(k 5 9 0x145a895618282d44a96a9512ad9abb1822692f4fd4f331529f97626ebb23d82c5)
(br 100
(k 6 15 0x4fd2718b0f097dbd392153a9b97230502d323e9fa6d2b08b26693a3c772e54a49d82c327e6c98b0313f998a33048b214a98f93d4bd376cacc5c847a8c6b48596668a3514b933606cf)
(br 172
(k 7 15 0x1054cc92b3c20b51485771f11a2057aa288f0ca9e8e23ea0493dcd4a4f64a1875dade9fc7d3d82b042f5276090aad14a16432934895e91f4f6e656aa44c95a30d612b54a92a0a544d347d7ab927e5d95e54a9a2accb2bd9e20abb1764fb4d0360b14b995a82952cd)
(br 82
(br 102
(k 4 8 0xa92a267a3e9ecdc54aac95a3cd5)
(br 106
(k 5 12 0xb92844e4892a5766299628d7250982811425c98a57a5660dcc2cc8b0ca815d98a2a296aed726b)
(br 94 (br 130 (k 4 8 0x1125cb64c515358d495157642a7f1f) (br 144 (k 4 7 0x4cd94a8acb95504c549461ae74d) (k 5 15 0x478bb38df6a25098205d98a99beb8b5165525305028ea9a23b5134867a74ab4de832f))) (br 96 (k 6 14 0x54525515611332eccbe851f51a7a196a7a04c3586429788fa8ca7a3f3d4bed765081b3cbb365462ee4297df54d13347d6751a5f1d27a8f94f40a4305) (br 92 (k 4 7 0xbb2a4d315151a5e9ea9a27a8127e0ad9) (br 86 (k 3 4 0x1665d98ad9) (br 84 (k 3 5 0x32cf22e90ec5) (k 6 15 0x2ec40c9790a1e8c281b4d6608fc154f21ca341a4a53a04ab5d8a6aed8a27a8140cb361b64699565d8ee99))))))))
(br 181 (k 7 14 0x3048d1a4c49524aee635b54609730511f82acebd11f60b22569726c93f1513057695b565e356ce5a5779e8c547d3f8292b34c6c98a8fc15675ea0440d2b6c99667a665367a8f974828bb34ccb5c9494f54f536de4f68a1b262a3f05b0a6e6f) (br 55 (k 6 15 0xbd31432d0e90a0a4c97ac133c12141b46a7a86bb4ac5693ed332d823651fa69212e53347cd9598bd3359f7d0beaec8b14e4fb4ccb60897b6482c7d3d5999fb3) (br 64 (k 7 15 0x2c2a2899acea33152f8e82e9f5454c88fd854582b04a12e4495652154697ae23060ad911f3160a90af45e972284ad2a5852e5761524ea825eacc896c89d20a65a9ebb3658216f82b057759d8a304c53546ac846091a548d24895a6ca8d9f7d1aa1a1b7b0ebb34e3e30b514cd1f608d340e7e366d2172d54bda167a7bb3) (k 5 8 0x5e95646986d933c2e4d56099e9fccc998fe485a71f))))))))
(br 129
(br 153
(br 197 (k 7 15 0xcd484644c5634cd48692b3a7a5659d55d8db69534fd454a58d929645b56755d292ce8c479574fcc5615a1ac91d3248d2a464ab494b64b92da5cb554666a43610d509d1d5926ab065b85cb38ca609aa595194f908d52e59b7711e324b72ecb935546454c5aca429e99a85) (br 167 (br 71 (k 4 8 0x19e14ac1519866de4c5ccc515) (br 171 (k 4 7 0x5656f2e4d51ab213353d) (k 6 15 0x106d52e4324b25690a326c2a991d6c99a5c96d0a12cac3492e5aaa30b9355462b2a65b5aa3f14a6aa628ae9c54d61364a4906d52e54667))) (br 209 (k 5 10 0x3357b062b04b3b0a4aaad7c6d8afa7f61106d515eb9112b2ca546d3aaf67) (br 215 (k 5 11 0x4b946478a35793e2cea336ede879579f9ac2bd3f28cb9b3953495916d851b3d87bb2ce90a7ab3) (k 7 15 0x1155dc2a683219676f0a355d06bb966cf0b0ead4658766b5aaf3f05b52560aee6b2e6be10b5f13e4795ed0b04c690b154c50613f5f59b9e3265921577df84e8db649ac8327ab387e5c33d0f4fd0618351c3c5196ed3d9d67c70598569f1feaea39cf146679666ddbc5bd12b0cfecfbb)))))
(br 97
(k 7 15 0xa733d1522a6da42a9090a759ea3a2a47a7a24ecf59d3f8d8cf5dd3da990f57ccf94b0429c9d5291a8ea7a82a524a4d35eae44e976484db489424f4db48552c511d50492972a54a4b0dd5469e93f53e0ad913f57d4f43d466da42c9)
(br 146
(br 158 (k 3 5 0x1153644148d4a71ac1) (k 8 15 0x5289f2de0a208f2c15dcdb324608c1324b9316425bcc9304b9116c5ac881474c923460a94ad5199acf13fb78b0aef6f828c15dcb2a8acfcb8b7b5ac2c171a27e82dbf0641565ba9053c8b7414a5102c95199ad915918305336ae19aacb3e8a334c519a629b39119a6da569f9fca45668240a4214955d4b6512136cfa5299a64d04bd236b7d64acca5822f529564204ca62b25222eac92f4c533521508a3335b315))
(br 160
(k 7 13 0x3054d146192d5595123f86ab05315dca4306525ea9c0fe53b24bb152cd11b4c4b2c1518c19773753ca74c72a19241dbc6b1fcbb3bc54564a95e992274c954d1b3564215a59584d5519292a59acf0bb264cf6a93735aa4e35833d19ea993914e9be0d46136b0a8eea2a4bb2f59a2dcbb304bd8288133d2916d52cc67ad9)
(br 181
(k 8 15 0x20b61166ff2b229f6f28b435660a3fccf172bb34d9a19240a3a8296417215462a457946c9315b62e4cd3067aa722a9e89eb64c1334c9539f4315825499221ca33359e28d05363516c8ff355450a76fe7eab99e3fcaf33eca4fc6d2b17a82cc62a2b4af33cd5305ad1765398adb2cea7b3460acaa7c168e334d53067a8b146699b633545354b95957651d3a36c544b237c14cd628cd0b2a367898b14cd30460a9cb95267a99)
(br 76
(k 7 15 0x12933c25c2b0dd065d9a65190a4ddfc7f965b3e8cbfaeeb3ade87d0c43f461d71a42e5d2b1725699a55582988b92ca82cdcb4a9ad5a38bb4fd3a5dd4d5a52d43c9b99351136699776f1aab79729bd1d8a1469d28ebba92d524266aeeb92debbd4d9e5a414941b14a790d345ccc67b4f)
(br 69
(k 7 13 0x27c147679fafeb28c55dd9e8793f2905994a1e42a3c295052c8862df4642936ff13d7f89e4798d68c8526efe3fccfcbc6c565821069b94ec1284c962840aa6c9679b20c990a62ff18254942d52beb4aaf378a86797664982d517a5dbfcb4aa36115f37a38c5304d94167b4f)
(br 62
(k 5 11 0x67b250547448ae2508c960ca4629225093d2ca9ea94b4a7e46d654d47582669b251cd933d934f)
(br 83
(br 202
(k 6 13 0x6b0c1bf98dcba56ff13d33eb229b1533e7eaaa8ecba871b2ceacca4b95dcb7952ac8bd7f96f1ac7b28cdb3fd1e4153d5c864dbd2d5666f4f)
(br 209
(k 6 14 0xbb64c7b28e8eb1a564a4a3b3bfccf2573f2fe9fb4eaf43c1466dcb539a399e6c896d8537a8a2b4f)
(br 216 (k 5 9 0x1151298aa0b8d22a5917a66a6c66a157717726d4a42aaa8288f4de2b4f) (br 223 (k 6 15 0x5fca336c62b8e591bc852b254a6cb78c9ac967969acb32aa59539b3eec359365989b2cd5296ebc0bb47b7aae67a1f4321e28dfe5ca3642e5d2b2b2649b65c8bb28c3725d3f7f9592a52d4ae6f4f) (br 230 (k 6 15 0x3148f4ac52a0a591063d9a66db8eddb5e5990fa1a566f1056c94285286649229b5dc4f60a8a9314deb2584ff51d3da1a5b4f) (br 48 (k 6 13 0x19d525af33d3f4e55555c418833790a325377f16659cb242e5cb799e87d0d2b0b94dd9236e3a3060b4f) (br 237 (k 5 10 0x6152d10659aa454e5d2b21f4319e879fe6f19a62a15770a95c9fe96a6f4f) (br 80 (k 0 0 0x0) (br 167 (k 5 11 0x131484910bb40b12c123ac923a82a8ea6aca9ed0c4f5823b2429bd645ea3a9eaa436e8ea8a7b2d) (k 6 15 0x16f1fe57a7e67d9daf5fc87d0c2d91e3aa861714611475294c559d06364d632566a196433d06598cf43e866f10228d5228d92a1a6c4891d54a157721f2b))))))))))
(k 5 8 0x455474f4cd1059ba92c50b3b78bb33952d922a6ca8ec911ecf))))))))))
(br 135
(br 109 (br 138 (k 4 7 0xa314659d049f929514aba4b473317a6491ec3) (k 6 15 0x6ad3c9485ea92aa9d465514a56152b5ed824cca96a99abb27eb988310ccdb194fa99292ed8632e66c5)) (k 7 14 0x1332d699cbc5ca8c282c12254aaa97b8a97359334c893d4bca2d64ffa489794b4964972b88556932f6c8aca7a97ccdaab31825c8cb6a8a923659b242ad968db5454ae54622aa3ba8c3525735fd1b34e5e26ccb66cfc4d9159f933267539787fc5555514a0ad699cbe92455555144ccfd5366af4d1ad6a099b2b))
(br 127
(br 105 (k 5 10 0xc5364a0a4a7f51c5da4a32516a0c8417662c85534fe9e4c91592af44e95a4957a5c992b3) (k 8 15 0x28292c84bd242a9a4a5eacc356a233a5a60b6c2a4db51a560d5a8a64a1294a92b4b9132bd59dec36d462ed5327c8a94e30576db15a45992b34ae82176a1b6cb32f52bb5d8c4555a6a97a6095122d4729d965598a32d66959b33f14158d535dd5c6d97636ec62cf2122d3f36d4614db1a87491b77b54c2a553b9cfc5be7a9fc868227e8364d5350e4a2ecb8acedb1366dcfd9309b4fd52305b6a306dd250629d8ed71b))
(br 141
(br 109 (k 7 14 0x22c6f1f5060ff4151863485b7d9d2f2cf3f9987f9293f23d2f61c54324912655a559965b9864cd4328d5e4fcaf32cab1525299ab76a9374fd2f2bd7aa724eb7a7e9783fdbc8f252b9aa699cfd2f5488b19d3f4bd9ac516328d5330d33978d551cfe54d432255e4dc8ebb) (br 144 (k 7 14 0x4dd0c7b22c8323e47aceb7a7e67a8cd30bb528ea5dc6999759628c55c99ab88b6e5467d94c55e8cf19ea32ecb9b2daa4fcc113a67a8cd364cccbba6e67b26a68518eecf978cf9fd0417abbb78bb4f6fe4cca3679055067f250a32ec770c1b1b16c1aee8b32ebbd4e3e4791f59e7e2a4bd2e454b159ec3) (br 94 (k 7 14 0x1275bc87133659366988ae44cb61cfc6b11f8aa9a678cb2bd3334e7ecd26e34cc39fc14b78c39fcbc4da4a65ac6a1a666992f415877b0d31ae7e4fd9a97dc45a64ab5a6661a5e26c4cb4cc39fd9c5956fbfae68f867ccd2566ace4fd255060a19e9fcce5f53) (br 169 (k 4 6 0x33d4159cb78c999cfcc3a829fb0d25) (br 84 (k 8 15 0x47caf4bcbfa8e9b8b1b0d6b4ce3e57a5e8b27a9798a669726a9dc538b7c554d29ccfa0a669f17f5cd462b2b7a8d29a08a3a8cab64d73b58aaa8c66b2e66322a31e52f32d873f08b26477b59479993d51d2f6184554655b26b9dac51956b9ccc65b0e7f850cf4bd3fa0b2a27e5ca8ca3b2e6626c8364d634ced60c1b2a7b2f51d3f61decd6b22aca7a3c99a2965e2d6a0e0d734ccc39fdc499822547339f93f4ced64fd8767) (k 6 11 0x1926a93292a82a332c9b0cda094f730cd539299295962e82d310ab78a32ad45183adac8873259b33))))))
(br 149 (k 5 8 0x57d3f12159ae65acc33367e61ec619b4f4bcc3698c33364f1f) (br 147 (br 109 (k 5 9 0x4fd654ccb1aa69298699b141138568d824ccd5598c3b48c3a6aecb18c1519664be669298715) (k 7 15 0x9ea5ec32ec2534997a7a8291f12997d2582365720c1ac94a5bccd6b6a92f28d922e56b27ad9326e2b326616e67aa733415669f1964ccd1d4c9b2acbb978bb2ad9a82af45e91533e8233cd3aae6696ebb1aa66a8cab998c289f679666097b3311f99a2c304b3314bd67c9596324c52e43163f532ac8f22aa1cbc54d616097262b3d8721129a0a4a30eb59969cc7d474a497dfd873f)) (br 169 (k 6 9 0x2f4b334c9714665cfc4fd212ceb2484a919e5cacd922a467acc305665b952bb6a8b72cb21334c9aab2f5eccc5def6bab2629b9b34edeb48cd5be7f4f) (br 144 (k 6 15 0x34c528ea8a8bb34d8a66965315155e9615bcb92cd920a7524cb2847d59972a32ac7f2edab33059a8e664596f14ab322d762e5a74f0c9b08b35c956c3) (br 94 (k 5 13 0x66ccd43267632cc9b2ac4bb0cbb186d317705266619a72f1a65da5f71) (br 79 (k 5 9 0x11d3248b9988ba794f3f06c972d3a8e66b3066cfe6619266cfd29a7ae2d3) (k 6 15 0xa39991666cfc28c879fb0c9e91697aec304d95da9e13d4bed65bafaacb54d9172c9999336998615199b22d536529324648b0a62a8ccdab594167e051cce7e5db56e2b3))))))))))))
(br 129
(br 77
(br 108 (k 7 15 0x26f7b4754743d2b28e8ea0a52537ae9372a55dbc9f42ee6ea7a8e53e5687a368b26217ea957464a04bd9b88aaaa8294a45e2cbb24e8eded2ba488aaed8b5ed074112966a7a2f4bb82946a718a5d8bb1da8e454974c49a3892b53b0c20a816b5492f682506a61024fcfc979488f4a63b25) (br 100 (br 98 (k 3 6 0x54d4d455172fcdb) (br 138 (br 149 (k 1 1 0x147) (k 5 15 0x2ba6194f294e5375644df07415ec9bd8d57051d066f4f51c5254594acaa6a82b1a8e9bc6d0f)) (k 4 6 0x4fc6da5ca514e4e9124b96729))) (k 7 12 0x8d95a992a456942549132914252912bb4546d97e53d1720c535298bcdc8ec95421168ba8512147a7c451d4a49f94b1723aa7548bb4dcc3116669b63b93720d52a526e6690669a24429227b4cb1451d3a669761871531443aed5236c873354e14a44a5259aec0fa5246a9c448f6c54caf42a58a8a976454bb4468251d293e8c52ee2e0892054a1c566bb31532d5)))
(br 66
(br 108 (k 7 14 0x22c7faed1b09d3d8c32dcff27c8f2cd1630cb98d976a304ea4cb39588f3fc4324d168d976bf131294bb2c8a5228a5474c93689f5eb344fd1b10f318893749d312849ba369a4c481a0cf42dcd32ecb32fc95ac2b894238a74cd2c8cd2e445ae8cd2fcb33688dae4bb40893acc8da8e95cfd694557b05) (br 100 (k 5 11 0xa52744ea24972cc9b97b36d6b46e82aca9a95921a3c5454a2e5f9b6c5) (k 7 15 0x112bb2bc9bacd330891dca321d7659aa4a11528b85492edb1acbf889026aa3a92b14ad18522f695d92162ae4538bb2d2a74498a26646a9ca0c54c514a9890ebb5491730c99488c55caf41f532388f2262bb4489914a46aed425c8bb284691e493224b99e8a12e5312ee664c4569424c973114758acd)))
(br 55
(br 109
(k 7 14 0xa12dcad334d51436092e43d17a888bcdd454b531b7b1462a9c928b4d75255066e50e2e87a362828bd0e4e2feb1cdd435bd2743ea7292d2225696695a25daa16f5fcbf9ba86a9a9ebb24ca1aa6c560cf422e93a6ea7aed7724cc5608c1316633324aa0a6687a3715)
(br 149
(k 6 12 0x1334546a95a4dd45495b24dd25629454dd41999493fcabcde5255d678aafd471768a89d30453af48aa95b2253494dd25629ab05030a9ca7cde8e2f4d582a8321)
(br 141 (br 97 (k 3 5 0x1bb2b4c92f5a3) (br 105 (k 4 10 0x9f60a86a72aea3adcaf2b4bd324d9) (br 93 (k 6 15 0x87a0a52811130523429d458290ebd444a11fe88912a52a45eab45fb649b8adc8915194ff44b344de82b5952d5) (k 6 10 0xae3fca4d913735c546cd1cb9b3c15c6b1fd694c65251e2a495b218cff5ac5bd825e95e7f9ed4e83)))) (br 189 (k 7 15 0xfc2b28eb28cd6ca7a166cf4f6868786ca7b4f50e2e3151529c5395e304b264a4cb39b9ec2c74353cb7b5e3371ea79ed579b8912b4a12a4c53650206b2fcb3a08cfa396382a3ac12844398aa90d620c6b29d0ebd4e85994e3dcdd477f899182a8a429d2948d1846917a7110e82862810874e92e4999a52a25112a5aabb) (br 205 (k 5 10 0xbf21ca69fe6a89d15cff364d55f8948ae9b9fe6a91c949fe6aa259a4dc67d0d0ebb) (br 181 (k 6 14 0x3349ca5a9eac71755c5be9eb2afe9ec9c9ed1c9e85d94e5796e8314c4b5ccb316c6bb3ccc8299a9e8a29ab054f4569aabf3357743) (k 8 15 0x19da71ecb7c1cdd7343ca7ae72726f4729e8bb265bd4c05cc15fccf3560a668913557f431614dca13fca92b25ea9a7fb149b952d59088354d252baa6a6292cdd1716f5e95a609aa67d0e0a1529d15cff16652912d53657e1539ba1f572a65ed0d0e2f4c88c544ca5453fcd566eecd598a4cd47948a1a663b2a5aaa298319d572dd4312c7b9b94317ea7cdc9ba2f7f526a651dffdb1639b9feab937a98ffa789bc850526ecda38878796349c29d4e2e55da72de67cb)))))))
(br 176
(br 163
(k 8 15 0x183591ab2114eb2c145eb3466a0a51f2c3a899a9e53986bd5489faa4bb6289fccd411f5aa22b410b7adca350e6ea4cccc3608c564b6c4dc3b5253f998c5539864ccc35de6c6da624e49f36ccd9f83e91705334db30e4e5cd4359cdb99dac5fc1f4a744d757994986a2a86a08acaba61a4eb6acf299f8a9575419ba431b18a6a8c5454d52ef3e354bd17ad926ec109f53ae4d32ee0a1aacd2ef0614fc74dece618bd534c9356432b)
(br 153
(br 149 (k 5 12 0x157bb91ea1a624c63abf0d55fd043157f11044a2a98ca52630592b59762ee3a88b3521) (br 109 (k 4 10 0x2533f0bb24daa32aaa9298ac128b3128315) (br 93 (k 5 15 0x16b1ab5924d110aca04d52346ac754f60972279b23fa8c6a97a5ba22cd11d3552688afd21) (k 6 15 0x55d4f27ea78d54451d4954633aae5bddc16f0f94a235311e33c5c438d645c8ea226c9aa8b51949355252e5435f91d66dac47543b5aa64fe5290eac2ae47ca55343d1d45f169be6d7b))))
(br 138 (k 6 14 0x4a53949453d4d4170636e82b1941bdcdc366b9cfd5d30d4114f6758e525654192a6f1b29a94c3c4fd3154549949aa18a4e9aa60c169b2b) (br 148 (k 7 15 0xdb3245694932512cd282a9aa2a4937bb99ea68ab65614305b645cc35f8a766b1466cdb9faa21b24594f3f69d5354549aeaf213ad92bac1a08c8cfd870522e14ecacad7f62c95db4db3166dd4e7e282abcacdb54e6f2513f6d97695a2ed5) (br 108 (k 5 9 0x414c9535112fab8a9aa094582a237926e92a7216660a9b0595d94a0a2e5164a9ba636f) (br 103 (br 168 (k 3 6 0x4154d3251d46d11) (br 188 (k 2 2 0x29d25) (k 6 15 0x59493a429c85c69ea1a1f6fb5b567b66c9fb365b62c5ce4ea9a8650e2ebb22c9faa71b17b5ad6f93a2e8daa783))) (k 5 11 0x14d20ac10bd3554245d825c98692992314d52e4c94e8c12e5113254f51)))))))
(br 44
(br 187
(br 109 (k 5 7 0x1526196e5ea9c53933495824dd254cd9ac524a4de6715) (br 141 (k 5 10 0x27d7f62a9c7f2bca3b3c9499e5b9474dd15669aa6ca8c2bd4ed3316c3) (br 149 (k 5 12 0x69acaa3a2a5698a609ab05145415b262a2abf1aa7fc84514ff35516cd) (br 189 (k 3 6 0xa7454b39ba1e7b) (k 7 15 0xc192667ca51d5cd2d07151a4aa78ce33521ab9255bcccc19264a4672de67370a79aaa3b3c3cbf8cf1727e8ba8e5ccb399867cfc9fc5c5197e669ab3351cd64cd4768c5199a4cd826b1d8d928e99a2c976b22e9b99e26ea319d572de662df3f45cd555d4732333b5ac6a196c33e7e6752547557486668b933b5e6c564cd7f9aa7b)))))
(br 198
(br 106 (k 6 15 0x1f5171845993d4cccf60a64cd314bd0cf6096e5d98a4e97a812341f53345d8211d608a349664bda0a242ccfb11166a6a2a62b246693aa12564aee618adb5ecbb4ae8ea9) (k 7 14 0x13ac12a48d2b4bd364568fa669825ec542e8bf6497ab39b6909412f62a7509945ca7454cf5e8ea4695a1769495a9966853a748bb35b3052da82a3a5ac7b5ed1b36d2164851a0a9ea74ad6c8c14559b2525a9297690a5608be160ac11324594e8ba9f4d1b63da573f4566e304972573f33d3a0ff4cd654d324bd30acc986a4c4636c5))
(br 231
(br 209 (k 7 14 0x51c8b66d7b14741582509525697abb4ac959b62cd154fec661702aca4e98cdc2be5690a5a29b374b5254fd15ac92d4aec614930d8b473664e98c6c28576699056c952649154959a22250d351533d8b291765e99a4dd3f4958a2cd319486dcdc98c6d0f8a89bc148aafc94b35316cbfc53d1762a7e2cd3f9994d9496b45d336787d4ce2ad5) (k 8 15 0x284890ff4957667a64a914a4eb0a4ad2753585b2a4a27492c6d9e275259983a99f415f559535058ab0450902449222ed522753349ccf4caf4276669282cd4e4ed15259499e257472434d4a62ac926e99892d156f3fed6bd8f64a4813fd7614a509828ec149ba4acd958a730d251154154e929b636d91fe8d93a45d054451d609175257f1324597c8bcdc9ea9cc3a69298a99ec51824f53f33d154cd0627e94a2a3ed247622a83bf911286da455334a66e264b6a528ecccbe19f334a4e2d5))
(br 209 (br 106 (k 5 10 0x132c55bd7950496b3c9ca571514288ca494c5c61593454a95d9156da5733) (k 8 15 0x99a2c6294e8ab6ca39a72b2ecb4a7e98a2a8112d45d4750d27b5af6958be8ea40a0ac128443aa4ad2f5769d0c5454bf6db166c9760bf415825eaed3b6f0aea83599ba5a92a569f8a3cad214b6da14930d8b473664e98c6c285766991b2ed2b6c952564bf36d2b649154959a2dcb1c6cbb4acdb62ca48285f99b2b5bd3f628c543ccd5d8c53365236d3f252a0a631b43e2a4fd43177392f73713f8297f2b4c5b2ff)) (br 152 (k 5 8 0x266a88ca56a7a9917644aa299a2ac10cd4754a3aa2ad9) (br 138 (k 5 9 0x14728f652f55935490d3460c143652250aa32920a5f9214cd826a97b41) (br 159 (k 6 12 0x1866697ed916ba2a4ac9266a3b0467af294b54669823fd45b59ac7b0d594a4a9bc6c6697e4a60b2b0a92dcc32f54edb) (br 166 (k 6 10 0x415714844ad8a1aadb5120a4858a64937485276697b472829cb3c8da3a93947546564dd2766b6450aa2b2a826aca44858a484a16a951505b33d) (br 103 (k 6 15 0x64d8528288a0a5e9b266905444a96aa52bb3165b316d5a8e6b1ec4153a6a8f77b30a6a947d7dacaba8650e8f1b) (k 6 10 0x11d18a6497b475953d13988ae250a4ad91b2569925eaccb28a5c2a0a525794955d5658a5950549495b16a2594c53551d1aa8ee1525998bf615b2c1))))))))))
(br 187
(br 33
(k 7 15 0x376c1a4cc308c53890d0da719d572fd2613e578eecd3d8a3d5d8659cac6195759afe6b13764cff3d97e13abf486ae8b09f5398351cbf9fea74599e3152e5cd6e256ff33d3f61c6c4c5332a4cd62a8e4cd4e4dd3f4ce2adb)
(br 0
(br 22 (k 7 15 0x9330cb3093a8adeb2a2aa3a676b28e4ced7ab66c69e2c13257b3521498cd485a629cd959cac5953351e8aa99aa7f8c51495bad6aba433351c7fa0a43a9e5633c9999f6b21e9bdfc99a5687d5c33d375fa0a90afe6709f2bd2543e6682adf168b0c52bd4e15ea715ea9a8ecf459871b1374958a4ce2a13c972bd4edb) (br 109 (k 4 6 0x26e9299ac528261a4a99c54a7) (k 7 15 0x9d3146ca2e930892cd4654eae4fd0f5bccc99a1e8bb3c5456f4567e1ad538b86b5ce66a3dac55e668ba9e9b845cfd1751d33b5ac65b09f95e87ccc8bb3f179b50c669394c5b262a2aa39ec51d3743cf699dec29c9916caf0766aa2cd3668a760d1551e0a4ce42475112e4458e69095e9304f5be0d7f2b1b267a8e5395e2fea72bcb9aa6cf19e9bd1d16698cf62d871b)))
(br 11 (br 109 (k 4 7 0x16e549254b99ac52de49a8e99c544f9fea7) (br 141 (k 5 11 0x12953a4b3f27e57d9d534dd4709f5fd4e27d37a38be5797354d4767a2c2bd4ed328e67b16c3) (br 149 (k 6 11 0xa94555e2d8ce15e1dca4a3cdcd5459a6cd12953b068a88b17d4f3fe8f0522a99c848ea22619722cc6322c732bd2627e27adf06bf) (k 7 15 0x1ab9fd4c6a98a8aa6f8343d17087518ce4fd0f5b953abccc99a1e8bb3c5451525b6f9f92d54e2e2ce6b19b7399a8f6b0b755e668ba9e9b88aadf3f45d474ced6b196c998d193e90ccc87a2ecfc5e6d431aa4e5316c95750ccd629258aa8e7b0b7d0c6cd3d1551d3743cf77b)))) (br 109 (k 5 8 0x50cb2a9253d179ba4a66b143368eb2a66a726e5066715) (br 141 (k 5 11 0x408c6bf93e57a9c1fea765d4733d9a1b2a765c7f51ccf8290e90a2cc3) (k 7 15 0x10f4dc414cda889fa1f4f50edeb2a2aa3a676b28e45d6354d474ced7ab2d79b26696a2e879a78b17e274731fcaf0b72be6647541929321cc54abd4ecd4852622acd485a617ed959caca99fe9b8af2fd21bf8bf484ce5b5252226aaa6a7ccd0fab8bf43c9ba4a87ccd055b887484949b28a91d99a8e3fd4eb731ea79fe5f8f7930bf41547949aaa2d5e565650520aaca748128f53266d528e87bfed68b))))))
(br 33
(br 220 (k 8 15 0x3644399acf45417aaf3fe0a337433fd3745d0e2a4631dd7e66aecd5b2643d17bda666b16eabb26cdae68b17e90a0a4155549515669376297a4a5156acacae8c565579538d5364bda0a4a4ad871b1524b88931533608c598a7e4dd0f4fd3365e2adb18a6c99e8a849d5e7fc143328687a2e870a19b5263bafc5ee6ea0a4ea38eecd5d8c36ad930f6c19877b4ccd649d0f458949fe6ac14870bbabb26a1afcd3b26cd958c550467a6467887cdb662ef06a727f2528ec38d894a8ec2926628b799b04a8a8e9494f4d2673121e99c55b7a3) (br 209 (br 109 (k 6 13 0xa6cdd391aa39a375129c7fa3653d1c504a74968687a2e5a5315366ec18a1c9d678da8f290b73158298ccc9babe87a6715) (br 141 (br 97 (k 4 5 0x4ad2759c366ce95cfd47) (br 93 (k 3 3 0x29495bfccf) (k 6 15 0x95a6eb3e0d971fea751ccf72ca3eccc1a5619f83b9b963312c29f3619a0c18a4e92e6ca0d3e3f99e7b13e5b94ed3))) (k 7 15 0x1b267d0c6cc9c8acdc2a52745daa9b9727f88ba4eaf1aa8bb3cff828af29c7fa4c776682fabf4343d17438871b250cda9324e775faec61b56c9827e6e939ed8330ef6999acc9ae687a2c0cdbb499a664d5f459930fda726e5e9ab571294997743828d39ef064cd0e535413fe420fe5dd5d9350d7f2b))) (k 8 15 0xc1cdd1743c9ba8e5beac87e4c1529344490a0547ddd0c9089e3fd9b7321e8bf2c8b8a749686c18c3b9e6c314bd3560a1829f2bca91dc47a2c3b97abb34d9a1aa61c44356861dd1e93326a1bfd7e1ab475354190cac4dd2751eae45cce3556f4de8650d4f51d3714f4d25c49d2db79aacf454f617aafb04a3e1453d351595dec458f65d9062fcbb2f483a093f5072a415152b2a6992c5ae95d5c521bc830652a0bfd279297f257274fd4761c6c5ba36a7a6626ea7e0d332988bdfc99d249997662cdd2529e8650d3767d2772dbb29fab66d9346d7b418ad29caf4ccd6db)))
(br 106 (k 6 9 0x147998b3a0a2f49132b899a4e91465532669925c943210c11451250972bd0c52ed156d8cf6690ea9) (br 102 (k 6 14 0x7faa57129acab12beae20c1228ba90a64a9226b28eb145c450af54ea0a2e56c145c9ff552ba60a42c2ad267c942255e5ad2b5495b15) (br 108 (k 5 9 0x555251553a97a62a2a92afc94cf422ac54091a5eabb05) (br 100 (k 4 6 0x2fc5f9ad7b46d21182db) (br 94 (k 4 6 0x90994bf14e679730526267b145398715) (k 7 15 0x891c436d3d3aa42c2a4a2362a7d0408d2b8c14db2654e0ff4c9028eb04974f91d57b14929128285fa651d62a744858aa107d475313aa2a36d212fd1d62aa4504516da7a5f91a82a222fd0562ab482952414a94858ab9)))))))))))))
(br 141
(br 109
(br 98 (k 7 14 0x558b24296e5294e991e489116a1147a6a2a29533454b3a5e9ba2a9990f4628e8b22aa3b0c9bccc4ba9ec24c49991661b2ca3a7e458a69997f61a9c53a9aa3cdeee0bf3f4548942aa42853729e9a5352e594895854a8a98d58662bb083525374c8fa45a4a999372faa2a9a9fa2b4113229dad2512faca8b332c848a62b732cbb25c48a62a12b71a495334dccb2deee1d54d24b29416c2c1) (br 93 (br 102 (k 5 10 0xc1454c29aa52a628aa242acbe418e29b8af28d8298a2a7324e7fa1e47) (k 7 15 0x24aa2a64949d511109a6a0a88a346152919505448f699822eca39912a12a4af608a14ba622a62abd0c12a6cab090a44a941867f862d0ad36511c89608c328e2a98ab422444a5d3211299989028aa2228c4a4fa3292eaf6084c90b652048952941265334248aa9d52d5)) (k 7 12 0x2d3654145352b4c53fa096d4fd3199b541d4975494a2ac4cadd9a4a53358c2659aa3578971525094ab72ac51abdaa4ccaf11299a62a94a57aa70e62822366653986bd548ad224a75182f54e3aaa59a13338a8298aa5aa0a961d1d6f4cc3e8b2379fc416c23f8cb21b1a3795c153293fd2f414ea6102bca66ad1d414be66419ac5ad5d45883378d53e9474a52f99a258315)))
(br 94
(br 97 (k 7 13 0x14ea925c9134cc118a68d1f2154a8a96d55447d4b494fca4e2c9f2f22a628d918298c7d334565e5d0e6189652965e364bb6727e19e60a05591bd15978a9a7f59949291eece87176c0952428bb29d422eca94c4912858a050a5ca9a394a7fa746293ad35cc84544d95052f608f647cd94a67e2b59e32d4a3662b0518a8f8a967a623d8a120d258a84db3c7b455b2bf) (br 105 (k 6 12 0x3644a59a90a5f331338fa82b59331ec7347d3a12e832d699ae48f4dc9f628a6a6238d4d695da641fe56b0569285769998a6ca2b2503acbe3e98a66415b309) (br 101 (br 130 (k 3 4 0x494a7424b9) (k 6 15 0x16e5694a8b282679bca7494a6a5c912e50927450d636068e7fc84274bba0a52872664568292a123fd095d8a3a664b2354ecd)) (k 8 14 0xd9062a3ea9334d99994c4e9316cc246c93a4ba9ca9a864184fe3e9d2e69bb3e124850510550d9e7320d63538d91b353424a19287319ccd19e538c6af4ca6c8f94e1b2caa4e46e0d062ba53e0c95dac8494e63b194724b291fc38a4acf29241a12caabb1fa995315cc1a8f41121a3a5297923335752519aa113a929b30929d568b31e5bc6bac92b7fa825cc8758d33292989492161220eba33e67530d653a832b97844b22b2a1253a8299cbc4cecab1d1c98a1292bfe421823da628a99e730ea529aa8aa24196827fe459a48423f435a6ba95925a9b0420d8297294a094f1533e0abb))))
(br 144
(br 64
(k 7 13 0x2668e7fa9408952a64c1a3942187594ce5ec527e678bb4943aa4a9d0ca3ea945d9a6bbb15834117619623a9582849430518a51d2f52892b160a42ae2b90c527e752268ea993fa0a5e6099ec901f4a55db053f182cfa088b32cbb33e1233cbb32e66d5)
(br 84 (br 100 (k 4 6 0x18a3054ec318acb14e4294aa319697946cf) (k 7 15 0x9e8c332d3aa50b2aed4a755544d9760cf65583acaef47529fe2baacd259132ca7a685954d5dd4b936a48b2868229a99145413ab14628c552b34998d2b8ae43075958e8ecab0e51e1251d4ea683794abb98acf4fc5db054d4f6822751f315fed5)) (br 59 (k 4 9 0x2ec116ab304d330d32c52e450972d5) (br 54 (k 5 9 0x6097262d64d50a7519a6c9212aed3464cbc6693a5d99e629ab05) (br 49 (k 5 14 0xdab159a519766195e53a64a10ea3eb04b919ec919ed5) (br 44 (k 5 13 0x1a69903fc8733d4a82aec62b2ca345b0457509a68c52eccf82b34528ea42a4a6299ec9176d5) (br 69 (k 6 15 0x4144d5da252533d32cd1f49d19a4ea841f582a5098aecc326d324153150b1426ca34c942d514665986c9) (k 5 8 0x3553a67a8c5393ad326c12e4293a9962972285aaab))))))))
(br 149
(br 79 (k 6 10 0x2a6a18b65793125d155588b25d96292c54551f2868fa9da6cd15a5c96e6099614ec569c1447e8645666bf) (br 105 (k 0 0 0x0) (br 64 (k 4 7 0x111141b1956a98c961cbc5295a5b996609ab05) (br 59 (k 5 8 0x31499aec9b18ac332c304c52e65e314b93057e26c8966996a9) (k 8 15 0x18a733546688aa4b495c55d39aec29ec61994957525a9a6ccb09d295b24c95a64aba52582c319a30d7f331fe2ac8b26c62972c35f8ab26caed4c524a56c95a5c99262b0e5e29c6caac53a6d9aa908914e1accd2fc875d9cd334586ca2a62cbd05192bf61899a4acd65964136449fe8b32cbb6694154cc3978c5304d58298c4bd332fd762fc28499574e6bb4942eed6aea4b534cd16176cd2dcbf24ac5355434d9966d)))))
(br 84
(br 169
(k 6 11 0x96dad8723e97a8f330c54ca52c125e61a5249e82998d584a8acf28247ed684d35690c55b545356524265e2d6aec454d2f26aca63e22d09504b6a6ccbb98ff426873f)
(br 174
(k 6 13 0x14b1559428e2a529776f14652a7d5529297a7a4cacaa6868c9ba0b02b0d249f528b7d249f32e52c518ab90755353f29485519554fc856184591a5290aa365b245c8eaaa94a5551232d8acd)
(br 179
(k 5 10 0x4558722b33424b9a86266a3a52a7267153654625f33265564cd314a5873f)
(br 184
(k 6 10 0xb733caf21cbb0cf29d46978cf5fb249fab4b916d8a92f528a326cc39fb642e73f4ce2a538a32e59e55996cd)
(br 189 (k 6 9 0x28e9ea5f41282a3a5f3314699dac6aa8b090a597a5a4be66c313330eb260e82a6a8e7f8a35a54d5fcb4dce5f3f) (br 194 (k 6 12 0x4f68eaba5ec31475366e61a5e96dacc1afab28c0d668e94a5f3342417dc1b2ac52d73dac933a38b5ae71f5bd47a69fe555595365e565735bd69586533f) (br 199 (k 5 9 0x137b9ac6a19739fd0423e9b41976b1dad0923ea197e43a5a9793d3fd4151ca0992cb4be7ec3) (br 204 (k 6 13 0xcd454c5186b5a66849dc3352fd18a52b4a2aaa2c58d5750d4762d813fe82b591599a129f1755f54dabadeb68c3b4941aa947536c33f) (br 209 (k 7 13 0x5051125ac55d4518a360b544b57567a956528eb58c19794b93137a0986b5a134d2668f94793a6f155a499933b996b25242a2b592eb612b2a6a3e88a5f555a5463fe862fd7317e6c912a350d360bf62972609cd91618d528d7526684b35973f) (br 159 (br 97 (k 4 8 0x1113254118a56992609739118a5c98273146cb) (k 6 15 0x1094cc106b9afecde1d6b53961a08a74ca12585492e53747d7355666a31295e4ff539564a55599a13431926685fe0d06324ad51a869b146a091151d3d99a12cb)) (k 6 12 0x4bc14a592848d354ad324d92892faaa2c534b9b3c939fea3a6f15a08a34b6d611f67a8cab28f1599a129f)))))))))))
(br 105 (k 5 10 0x292a74cd25264aca7a82b14a38a5998a71865229d338f8ea8a912cd14666b249e9468290ad9) (k 7 15 0x398b94894257b349d3644553a428bf2254a3e864ccc64c947d4255a265091f5aa15acf2259a335724a5552156b29553444308fb4129325425b2a318a6c89d2147d294ad3345f8fad50ab6690ad951a2c2a7334f58250525424ab354b9518a766b2c20c39d4d436695e9b)))))))
(br 149
(br 135 (k 7 12 0x9d1fe94aec92972c54546097a6285dbfcb96c965655852e4c549455b565229d6d4962b2f1b28aa3e23c9723e8aaac65a3e97a4c9b54b346a865b548b94549652cd49aa23053328a5eca494952d5252cd5d9334a55122e94aca60aa2cb4958a293295362adb) (br 127 (k 7 12 0x33abeb99529324282b0c4bcbf48491284a524292ae6a22a32f485055eacc3352f1ac619fe521825eaccc34588b30e8e6ccfc1867f9492929ea4a8aa0b04459b67b1b26a9525e9b74d17a3788b364bd414db61865a2cdb49a94545325094a54a52569295c9295eacd7763) (br 139 (k 7 13 0xbf36cab3145154fa18a5c198641497a0a66c7c13e5e315b65f99b5119a5fb64629aaa2ca6c6bb057accc15a4536bb6318a6ca3f7b167399791f31444ca59a514a4953a2c7e0ad311f1ccd32bcab2ed9a15e61996c16d8c15f8af21c9f47ca4ada9bafd673317e20ab32acbb67d83335b23366727) (k 8 15 0xb351c96c742f7268ad3d450c122d66618cb668b35fa423fcfc66a0ab5a2218b4a4d5b68a95acc35c84f53cbc66c4457d2954ebaa2af261c1577631564a4ab4597a50d5328f7b2bb634545b986a1cfe0a314b92a6a7b36ea1974753553908a7d4d730e22f97253d8d7b97b4c599765dd6b57d9aa9a433320a579b66697e494ab0db60a9b372e45497666b2cc324ad194d9bde58a20ac32ac57aec5d986bf2cd3a2cc2ecab5cada65c1432e8f213363e2fc6db04444c15fabea98dba3e142f51fb69965ccc4173112f462d066236ccb60b3460b0a98c8666444ab30cbb14f50450ecb2547d66558bd61c14cd6c836cc35e99253daa82d1ca3d362b27))))
(br 153
(br 143
(br 142
(k 5 12 0xbf1455570a34eee14666b2d8267c5c376cb66cab5ed6b5beb22d6c1356ea29ea8aaacb6697f3f)
(br 151 (k 7 15 0x25c16f6dcfb2f535bf26c2ab2b30d7b26c1286cf8b853b56420a52feda5397133e9229e2ed5365662a652ab2b330452b3c18271b694ed55eaec2cc5e98a1b36d53d02a4b76bb326d794661b2f6ba98213936156660af51130ce6364c144732304cf28f168b16667aad15) (br 139 (br 93 (k 5 7 0x17e27183af183930bf6a9b2ac97ab31aa5eab2564bf336d69ba86cf) (br 181 (k 4 9 0x5ca8c2e4c15654666b2c9e97e669468b2ac7f) (br 85 (k 4 9 0x5e9ab3f33ca569c6c9a66722ca3) (br 189 (k 4 7 0x2a54639aa633d3f458ad2e4c533526cb) (br 205 (k 0 0 0x0) (k 5 15 0x6684294a9bb241f0ec57274b9172d53354662dab30c9e94666aaab8d4d5f4595f62ce6cb)))))) (k 5 10 0x1573f13c7933552cb34cbb2b2a285dcf575156bf566a6304c9ae85d956d532692b3))))
(br 135 (k 8 14 0x524c520cab14615653a133f5759a9eb2c22294a1d826caec4598227e60cf428c7960d64cd6583254acb33c65b0586106c5b46a194359d4666b045199acf5dc5c6a9292a68bb3653b565e3556e54d170c5cbea6d53657610997a7ad95593d2ec6b304c928d96b31562ad17b58a991e8aa52c322a2dd5959aacd39791750c609092959e8acbd762ed9a22ecd65af4bb9828a876598b3305290c1a0c5596545553896151529a4a4a08964582a485328cd559a62bb28315316ce5ed515752555494d245da2a62a5f67d19152ecb328a94a2acb272710cd2f4c594d26e61826aa4c3059692b14a4a4a4b94a98aee9edb) (br 139 (br 103 (k 6 14 0xa928cab0a94e4c5ace2b2d72745acc0a96a9726c93e5e5f8b9668832cd46d192169c59a8e6e5ad934dd674be86bb0e63067a4dd3f5bd439097611ac12a46dd1d60a94ad35546cb) (br 159 (k 7 11 0xd318b69aad7b12f28d7e578a34bda68b25e5187328d56c30cd2f87e2df5913e5eb3521698b633973484cd18a4e94e4f0d56689f3745893274a713d46cb1aa4dc59b54bd539264dd8a24c6497aa731686db) (br 96 (k 7 15 0x484a3c9a123795e50d6b5f88ee5d6762c594265e172bf4bf5e2fc6697e6f58742bb03f1fd76d330c346a1aec93316922ecc55de6edb0cec3a4ea183749d3e19d27478de274c529c5d94e69b46b99bc6694693a7edecb) (br 187 (k 6 12 0x13d35abc49afd6fb5956b330c2cca35398adb14624cc561ebe27c8fb7b2c2ad666995f19c8f5bd9689) (k 7 15 0x2bc8f5bc9f2fc5e9926ca142f50a2d19643197a31922ecd35c9b3610bf5d9264f916659bc6a9422ecab17aa14e94a539225495a2eccb2f4ab5c92615e549a645996a76482fd6fc2dac5faecab6cacc354b95d9566d96f65a3a176459966d9bc3f57c6c972af17a5495a649b2bf27d6689))))) (k 8 13 0x176a3156bf29ed1cbc1175397956668cd5d8cd65af4454bd5d9593353d6593d4f888afd3d5ec4e99e94cbc5f8cf51aec6caaccb59d244a53750d4926f8518b9360835537608ce93614bd185609525295a425856aaed6616d516535326e62996a1d05475c6625bcbf4bca0cde2adb0d52f5155d986559b6584b93543559e5eb2cab30cdba3865b045859655a6ecf4c6a6324c58d52957665b045d956619b665c545d9436598655b3e8321))))
(br 109
(br 138 (k 0 0 0x0) (br 161 (k 6 14 0x1375154d354ab64ea2c3aed294f53f1aa9294f45cc3145669aabb948bb32d259e9471fc25e52504cb9ea8ea90d54b97e33b044965e1bc7fb797e4969ebb62c9c538cd58e7a4a546ff) (k 7 15 0xa0a8a59ad329495394f44f5295d98b2f2533f182a7ad2988a4cbd0529292d1c65dbd8a324cd2f46f26d610a499696d3daabae8c7f0ce5b94f65a92c52ec5d54d51682ae9338b94c9c5754194cdc87a6e109a88cd4267b2f51ca8a8e9ecdd76ff)))
(br 105 (br 135 (k 5 8 0x2ec4e503431b36b58c8b12f58db260acc50d0e10c21ea6bb4a5159799abd) (br 127 (br 169 (k 6 15 0x27a96a631f4dca3813699284c1a8a8ebb978a498b2f6ca8619a82aec6b116a1decc9ade9b32cc38faf53f1369f0cb26c97a0a52972bb8fa7ab3) (k 3 4 0x9f996bd27ab3)) (br 151 (k 6 13 0x6c992336bb5bc84a9f7b2ad7b5326e109cdb56bb2ac2e69ed0deea72110930ea74917a20582a69372af26949669f9630d94a57a6197266da43257b4d1b25c956b5992b3084a0d432cd76c14fea717) (k 8 15 0xab09b2aebaa7d4c64acc668cd424c3536a6212cdb193f4c60abd2629f94da18c54fd4382c8447c5993e8fdbc3363ea8adf3f27f876581bc7fbfdbcce23e94b2cab3654629ebb26cab27a9495647c40a4ca765cfe8613f6293d4dd3f8f976cb36426cde2f9378f95e6723e609b2a313f4e63e53aca54cab2e4a79e87b4fdb247caf5dd0ef6136a30fd7f26e94b2c65ca7bd93f5592965d0ee629eb48be59ce52d4fd3729e4f67f43b588fce45995f3718b5ee3f3f4a42eefec989b2cd46b5d4ec717)))) (k 7 15 0x7f21e6725ca30274f7474f64e7f87b879477b21ea29fe3d9676b14747ccf93ac6ab8b32f61e51aac3345499a4fc45294267e18259a429e8bd82946c327b2520a9ea83099393d27ea9a8dfe1131f4a4a724c6ab3c4998a4152128d9f278b93d18b17524cd2f61ecb1215389ec15212a61247d4d33e2eab91793a1e21cc512949c41609529ea0a326c14398b1710ebd24e8fc8586bb))))))))
  · exact (br 108
(br 129
(br 152
(k 7 12 0xcf13746e1687a642fda14ee16bd14f52a922fd4f16432ab57a87d045e97d564b78d8992ce7516ebd858b3d2d574fd5b87ca413ea7d2ccd5d5595e8ad28d753a94f5294b4fd4f50e1f3513ea789dda46510ba5554a15c8b93990f1426294ab9be8cba86a8ab7571365694b678d8b9614bd2b6531d)
(br 160
(br 94 (k 6 12 0x1944a61e47a7e43d1da7a562dd7e4109b2557e95de414e413352a95a736120aa592b4a96445d4321e962946f4d4914a97ead) (br 74 (k 6 14 0x1464ba2a4c85b52966c31663bb3c245955b5591f5023a9594c89f26f4f4ad4ac108db054a4c88234ab4175021fe6e94a36bb14a1223ca36a52655acd1662659e60a2abf) (br 154 (k 5 8 0x24e8eb029ea842caf29f942a53342751b54e963257e66a7aad) (br 164 (k 6 13 0x2dcb34c92227eb72fd3a27a8160529475822fd927d0932c36b13260adcc93e89a75142cd0c34793a8da56a50eea7ac2958a52767a5923a8da526494aad) (br 214 (k 4 7 0x14f4ad3d19e5b99a649056122a5299aa1) (br 86 (k 1 1 0x13d) (br 34 (k 3 4 0x5844d10482a7a59) (k 7 15 0x167474b0c153d1425b8ea48856d6e7b25d3a30d4a2959e669922dd61324cf59852ac24c9434f4e5761f56160a0445482268b72ec91324c12c87482a7a4ad3d0c3529924c93a413822099b611665d99266a850231))))))))
(br 168 (k 8 15 0x322b4aaa4c992a9d94254c51c45120722b497a0e226c5cc564d643499a5c8b6e44c9d49852572a324b724f162dc1d6eea1c08c95a6b2a2ca4aaad2508ad2b6bf27e85aae87a6d2b5a6522d6adcfd5750ede4fd432af2b8d9295655fa2c74b596e6694a54d655ad29102b5d0eda5b56756d434e72a4fd37c5a7a5253dc0862cdd4b2a69bce53dac9972fe3a27e9d4f49fd85592b337a7c14a784a4a9465f99a28c52b24bf335b9d68ca99aa4d85a926d972fd4f82977415b9557029e8412ea649c4adde5b922e9bda4b9ac8bf335ad5663b35) (br 156 (k 7 12 0x5652941453e3a64a6ac3b624a5379f9354e93d69a846295a615429a9055f555194a14e86295a50ca4b9c39a78120aa48c55f485292bea750229262c16ca205adac9922b4389929d2057a13a50a52bcc14add666b61) (br 172 (k 7 12 0x53d3d082afd665dd4a19d1b67899e470a53eb64a54546e2a4144d97f91d0a44b28e6bd937c894349d331bc52cd4ee172a9ced272ee99aa74308662aab3723aaaa9335a78b91c5491f4c52557e4d5159eb041943d40860ab73b4dd3d8289d3344a8d2c15566a33c4e9334ab04975e89d13a409f4c564a2b61) (br 176 (k 6 11 0x26ac92569f93f9d99ac0a9e13a62ae5a933581187130512b9f881304b79e88dcfd534deee52ccd191d0b66bea6b0519f1b9dca555) (br 180 (k 5 8 0x11b22d4f2fa4ca6a648712e652c10b98ea6a1b4954d469a3781192c10ba8ee4652a1) (k 7 15 0x1050ccddecac2afab6a8b2905c91e9f1ceba9a9354ad3f27f772578b4ecaaabf4549e924748ea8a4bada9eca4a54572247535d8a8452932649a908238973652cb3b5b5354f4327634909faea76baa6ab6e86522caa519240a371dc8b0440ab64f60a5ad5f5566a6448adf4596b667c14526fa4ed3d82b0459d5dbbb0a1d49960a2a4f6b6a194e04475054d542c098379))))))))
(br 139
(br 105 (br 138 (k 4 7 0xaca726517a732b31b0a152aac566968da5729) (br 159 (k 5 11 0x26e64d43a797d32537b6d2cab26ea1dad4529f5328b1b2fe8fa9f3b) (br 96 (k 7 15 0x2a65fe776112a3c946ad33eb7a1f4f20b2b28a23b4546d0fac873274b9a48a5d6545a889512aa394e14a2aa2a494f51652a0f64a2a3abca52a0f2c858874f4a1255055d8a1e4d6f4b51b3985d9471b4a57530ef42553d4152f5d90585a564b5499d882a7cc32ed0f28e37af10faca5223eb7d2d6b46d533b84f93c3d184949735d2ed5a43d3b28345b093b95e842a76f64d4b2ee363989593c734e97369) (br 180 (k 5 9 0x9d2f49527c4d49550a82ac94b2eea2b313e2df4b4ed0b599ec6d) (k 7 15 0x2f470a549f296568ee4ec1bd2ec2958af23f8767c28f3e13a55c7c9fc3d2cb59499daa76f43f0a54549585415f485a578f0e1be9bc94b24a8cd7b21729bb84a2d8464a6b295079667c9ddbc4ae738743f7a0eea7a7a50aa2b0d4cc3ced2bd78a590fc2994a19dc3ca5e2752a51ab497caf42b3))))) (br 133 (k 7 14 0x14a6097ebb1ac6319e31aaca587d124c156ea6932a67314f60ad2ad97e22cbf67a0c5d8c63981ec854a932508a6a790e5faed078320a6792a1ecad578ac9ccbb2b2952fe4e458b3a4eaddfc7b273938796f43d2714c730fcdbade39a4f6ba5acca79852b52b53e1e5655e0a64faac3318c7320e3743) (k 8 15 0x51477a5a8cad956a9c9c55aa70f2f633a4ebb12f1fe4ea5a9e25f274fc635194f5ed3d458a32cca0a9696a736f2df8714160a6e8adec5c957275dcec304a51c3155daa6a189ca9e64c67bbc3c0cf6170a829cc9d6623c7f0a7599828ac3d7b0fe33a872714abb61cac33ca506314d9e4394abba9857b3ca54fcbf95e6797ebba19594a42960a54eb2b395ba5d84b3a965860a2f14c216b29a94a648bb45cf41754a509dcc7ab68acac2e53567a2abf618579654910ac34d467a2a609325ece152a54324b9208a52997b174ca810cd47a7e5f96f3da2a7727a4dd5359d435697e3ba7d471b)))
(br 89
(br 133 (br 149 (k 4 6 0x1414d4e121e5064f050ab93a5245976bf) (k 8 15 0x304ca4ab62a1d2d0515ebf2c2a79852b36153c9b4a89ba86651dd4f26e0a0e62eadc4c6c2c2dfd37a5899afe672bd4320a94aed7f5319e87b62b7a8643c8793e9b13ead21f6153ea654cbb50d7f671725e8b91e5671a6a19770521cee56471d48bd20a439dec210e82d8482d3c6d0fa75172bd299054d89b4a8ab2755a14b45a74ab5fd24648950eea7936a1c14bf138998a2a1d9c56d2c5098305176bf3a87314aab2e6f335)) (br 135 (k 6 14 0x4d5534f54f26c5253f4d53d5bb26a193f8ea5f332ecc594e4d97622cbba989496e97d4eb64be66d30b09833d256522a681274ab6652962e82979339a9292eeb9587023ae4aacf294d4c9a7a4f2b) (k 7 15 0x4151509e9375d49e0a296a1946acd24a5a873f4d4a9a5a9fa6aaec15a64bd2956d1d50cacab6a1d26128ac7c4154b47d094564e39916c317a64a6ab3a7e4d53f59e3a8aa53330b0aa7395a45da7b4182a2b2b)))
(br 94
(br 133 (k 7 15 0x12e5fd2c675bd1b43c4598c23c534b90f52aac29aec98976679827328a9c97e47d27a484d8a6ab91e9718c87d9cbfa9a0c399365f87354d358d8995787313e9b57696264af26d4f2b52b5dd0c43d5f2beee5fa622be2a0d74b19ebf4accd255162ace617e8b4194b33577332d695ace529099ab22c1825cd75315a62d753513e5da569629535438a53060ad3) (br 105 (k 6 14 0xaea7f1d4d42952a35aa643953a59292968ad1ece254879a8128a2a1d2c959fc6c608c12c33f8dc144c69e4da2b2f13e57a7e8acac14aab274b94fe864fe36a9a570f) (br 97 (k 7 15 0x17e51cee318a3cd57745af6172cf304a5a989b23cbfb384e9324dafd4b49d159fc6c8da2a27e67c6ec2a7cec33d3f2fe37334bc8da2a97cac4fe864a5474d53f8d9534fe671f136a99532ee9e999294be570f) (k 7 15 0x4d94113e9b9f84590f3133ca5306a71b13111e3f94e4f95ea533cc121e158c63395e2bd367b19e95982732a6529359f982838dd0c295158dccc4b6664a61e11f43ea68710e4aa3aa399a7159c13cd5378da56bb))))
(br 79 (br 133 (k 4 7 0x2ac8b24d3334c3052782a2a6697f2b) (br 149 (k 2 3 0x11534c93) (br 147 (k 4 8 0x2b2c1a92a326d9354d43) (br 153 (k 4 7 0x14628caf22d3d9f89ecfda71b) (br 141 (k 7 15 0x17e9e9a314e962b4c24299a4a53b8aa8d93192528ad20cbf8ed0c28ea5d245fc74af518a341cd44fd1f5246bedf6751d4c454814d5468b10255a861fcafa98e69b04aab5825799222ac12acaf15a43a7ac92de7ed3) (k 0 0 0x0)))))) (k 7 12 0x29e98a665a53169c3d270cf2e8408ba3ab3d31398d330cb90bf9894aa17083858693b06f71b1612fcbaa7af63987b49955998528eac169c2cabacec19a69997e14a60c149ab033d4be1e8d86092e52c3c4d582558cd5292f0b46d154a88ab0cbb1334ac2d2714a60a2b1b40cac21293b8636a7a76999a64bd4153cd328ea08a5b0d171b49e573f))))))
(br 112
(br 89
(br 133
(br 105 (br 58 (k 4 6 0x4ac3ba5682a439324315) (k 6 15 0x12e48a1d21414484ca3b95aa79539494b56d339ea2a959acab90c399565d934328ee1577f32e7a959424155a570774f49bd3d2b35984416568ba42a7)) (br 93 (br 95 (k 4 8 0x11736abb37425492de99bfca5a6729) (k 6 15 0xa12e45691a2b5221fead4c9595254a608775c97a2f6ba5be2e95a1c3b95d9e97a9593c2f5fe409732116f409534ae6e0e57305)) (br 87 (k 5 10 0x1cc1ccf6bf8cf2705fa427b5fc6793deca7287330b94a8f2aca4357) (k 6 15 0xc10ce27db71bcff19d8293adeab933a593673244a99565152154d82939532acffbdaae53e668b2d633927658c1484ff3a9575392697))))
(br 127 (br 149 (k 0 0 0x0) (br 73 (k 1 1 0x143) (k 5 15 0x12125e9baae5ad2f28cbd4d55d48557456666592d9daed430654f666ada7e65a86a7))) (k 7 13 0xb54cc2e53b829498eaec29576d3454518949731f33c9b9733b50d7627aa2a52b7d2d3b25ec98af5f6a6b5a869daecb5c55a661c5c5d94e29da72b12b32d21475094cd315d882a3a5faee3e17690a3f3b15a4a97264b2d336792b3262b27)))
(br 94
(br 93 (br 144 (k 2 2 0x4e509) (br 151 (k 4 9 0x5696e53b04972953145460a6709) (k 6 15 0x2355a870ad0adbeb225aa05353fd0f2906b45c4fa588112ce42349160c2494860a2b292491732843922c184dd443d413fd1f45d0e84a2b590a538974a1))) (k 6 12 0x14945e9690b4d331364b972c318290b2c528f65589512aa5d6c4a549b3a9731485a6294bf4855e29422d2a43ab4832bc4a95a90b2d830b07f69a66254c93a98634d43151865a95ea7))
(br 139
(k 8 14 0x49c39d2d434ec93cad1b23e8a94ec3045a86cf47d8685ad408156b2d9e3f860b2c7b53a2a186cf455372e6762d4c315a5296a348b59493264b3cb98da8c2fccf418e64db2695a8654d43498cf51abc24c45c2d822548b5389da9e7e2d4c32be2ad313206724caf40b3d5a508b92648d284da4a4a315a8d11a41ae4af29c9960849946b91471b07b29c9b21e8654450cf4754188d51a054a2962a15a53932c1454cf11b419a649a9516bb)
(br 144
(br 74 (k 6 12 0x650448599f7d166f25e459aca9284b04304af85a3e67ae45388da17796790b4aea29ead45a8d315) (br 69 (k 6 10 0x9fa2a9899eb516a993044cd0b32d2b7f8859975328d1e20ca38d8cf55a9429cbb33c754556a33d3271) (k 7 15 0x22a7d40ad4c12f2a4902a50d328d6a5f8c326d02609c4498e25a94627a53a565d94661ad50227d3f304fa4ad0ab914a1f582204c35a8bb30cc13892b4f49f5c9642fd6a27a815c9153e98c529726d0c1264c911b244a55d986b528d0277)))
(br 149 (k 6 13 0xaf8594e5db044f61697a0a4aa36a54fc3065264a7315216236a55da2a6d176770c36096a295768106995e93b047b456169f9fe4a6369f) (br 133 (k 0 0 0x0) (br 93 (k 0 0 0x0) (br 79 (br 141 (br 138 (k 1 1 0xc9) (k 5 15 0x26c5a80ec99e2cab50e7ead27f3d2fca1aa7271094f66b375191613f4dd4356956a365936cf)) (k 3 4 0x9fc7cff082cfe3ed3)) (k 5 11 0x43d274ec7fa3ecb0938f94ed30a332c9b6785a98257b3ca194821d375a95ecf5c8ea34a131b)))))))))
(br 100
(br 144
(br 98
(br 105 (k 4 5 0x42d1b1fea8c0c7fcfd15) (k 6 15 0x61c0d1b2168da06cf14a81da48dcfc85a0640dfe45a6f1514b50cbbccc93858415955342cff5045326d2b2d3598d8ff5a5518189d206ff8aa5c99a365f91b22ccf4fd154d92646ca533d1545e06af))
(br 92 (k 5 8 0xa7187771265393a9eda46998649a2f3f1fe3da5634caf85a3e49acc5784f8ee9d659262bd66cf) (br 62 (k 7 12 0xb7aef1b4acff49d09236938c1819673326693069a9d338dd1c8b9fe22c6327e3659c7c48899a06755a942538168db3aa2eb55297e5b85f95e5ab6c4793a8d9fe8b12e6596a5393a816086096a8116a53bfd670b) (br 44 (k 6 12 0x14e57a9432d6acf0a51d49d23d6a4090b1514e29499678fe1dc813a86da3c831a67740ca74e8a766b04564cd60adc3a9364c8ff5290ab3057c55094e8af528819b6a71859aa1) (br 38 (k 6 10 0x1829d2f4cd214811d43a89136d3a5e8cf2ce122d4bd2159b910756d99a304791d57a409046d9024e8c1454a75e8ea42966a1) (br 32 (k 7 11 0xd32bcbf40c42e0649a3e772f451d3a538778f8a718c779eb0499a3f3f136519262f4816591b81b3c34d2b42cff458ff4de061d4c629559334b56d903150778a92e609225e860ad29fa2a9d348459695ea76126688b40cbd1dd4aa1) (br 80 (k 5 9 0xb72fc5297a3099b0b1419bc54528ea5ea9c9308b1dd03608f626c774b834a04bd2462a9d) (k 7 15 0x81b3c5197e57c544e902c12cc5a97a04435a748548813365b6b7ad4a6a9d214aa5bd3754c8f0ce5fbfd4a1a69129485668a99670b216ff8490933637910a5ade93a069d13a66e35511d53d6089326ca31ed03bb93342c9326b036785ea9c52b3c93599093fe7f61))))))))
(br 132
(k 7 15 0x33c9d29c7fb2c5399e6994b4f616b309bb3d4653936859a69390b49d673510b33d365987fa1c796590b69af49381f48d2855e6593ec12f4bf182b50ce3c90a4b96ab38582f582a11427b127609953a46d4edb)
(br 160
(br 154 (k 5 9 0x46c27d46a195346e0659996cf0a1b3e374714b59d3dadab293927566d30b) (br 94 (k 6 12 0xb4afe25d3b292d2508c12cdb66697f0b216539b6819664bd423b89d5f8d356c544397e40d9a97b3ca190622f4b5652f6995ec5) (br 164 (k 7 13 0x3e9d48dca50b6090b6791b4a62a2747752c5c879298ba172b11b4b93d4a50ba593f9399a8ab6c4ec60c74914e94e2fd5330569858772fcad6785293aad8ac0c19e7d949423a95a1f4cf566a67f94ab3) (br 64 (k 7 14 0x2869ba769790b3164e7f93b8ea3657d7124d678ab6c36e1e8dcfcb091b42e2a0b8ab45920d46cb42d9e28d66127ccab4774f56175583171532cd43879437f9438d94385a2f2b19a25cb3858509ec973053a42d4e14556a8c5696acd678a10a1668eaa2ab62b03) (br 34 (k 5 8 0xa54546d8fa3cb053d10446e2e42e5633c792fd0b456062b56771) (br 44 (k 8 15 0x22a62b6c8715a2e8ea4293252a8d2f14f4f62a8599ec124e8b885a5d27455b636d5981904519b697a7a314d252a842b70b4a4a531449c55b60db45e76ada371551ccf518b354d2b9e9434ae5f71115305b658606598db2cca1dc503d488ab6c9f54f2e24edb4bd4b95a7bd518a52ae2236a55662a154a55b51d5088aa971710b4ba4ea5849a95598ab6c949598ac0c8218aa51f4c3c114346d4b8ba7e454c16d8db4bd3d52e57ad) (k 6 11 0x5e49eb0433d4a3a90a2921667a5271206a9a7e958c66d9044d13a6694aa10db24cb38aa16ad1b6c5)))))))
(br 156
(br 80 (k 5 9 0x10322e8fcfca545449acc2071525cb35199a8114e2fd3b351b65f99abd) (br 168 (k 7 13 0x13b6154d374a459a2aa4a042cca58592b8a8974545eacca55393715a12a3a2aca526679c453926678d48a91dbca9220695c553f25c53acce24d11f9f88ede5611c54a15e51a7aa724d668a99440d0bac94623e87a597e669593fe7ab92b2a98818ea8ec5) (br 176 (br 56 (k 4 10 0x12945d4747ccf3150b19e62abc5eb4ccd) (br 72 (k 4 6 0x1849d19a7d1045fb1424d665293a65) (k 7 15 0x17a659b69d043af6969eb4c40c8a9a89d0e8521a8caa327a45d1f9f8b90a47d4b99e14e67abca359a04308b9678d32bd8a010bdadad22fa7e5999e1486a6293f2ccca110cf2953a3152e565a65799a210c55a4cf4fe0633ca58b8c56d9042049d1a4795694a2b4521a882204fa4d4bd204ca51))) (k 7 13 0x1172f4b521c61a8cdb2fc8b9466db346149bac94628d7e6690b33d294549d2f47d17ec5c882949d334b93146371146cba969599a452e34918a5caf742910fa4e98a2e44ea1d3d15a328e2a4b6c5995aa48e25ca8c2b4712e61651b36e281))))
(br 168
(br 148 (k 7 15 0x45d0328699a062b3698da1c23e85d3d225c8ceaf5ad322d0b5aced255d8e90345eb2244b909d329831d564f34b14333e2e26c9f1d4b91dcb293ead818cf0915851aa759a8c8d93a2cd462751b60afc959462cda699cbc22b6d5645393b1d29345568bd5088aa758adb10b454b5409321543529d42142c1454ca5c93346d9ecd) (br 154 (k 3 6 0x99a2ea3a3f772df4f) (k 6 15 0x95c5d7b47e8b7157c8199b5362d2f51cb7a06aea2a66bfcaf9fea3a5f4f28e97d940f34b4bcdb2fd8a52e1632d0b8f8cb42d9f1d)))
(br 172
(br 96 (br 164 (br 56 (k 5 8 0x4b8e62fe06a5ca48daf693a96bad945697f790bd56a9e5f94b15) (br 44 (k 4 11 0x5eaca0a88a8e99a811a4539e4a51b6819667d) (br 38 (k 3 6 0xb308d1e5b659ab4bd) (br 32 (k 4 9 0x85a7a94a2adb18c771b65fa9e3bc0cbd) (k 6 15 0x19e40a2a5a99a612949d102529446da2a4e97a690fe792060c29d24db6114a7599f42284a1113a5e8d2528f2204db40cfa1d0ee4ea7a35))))) (k 6 11 0x7927499244489345e95a410b340c8a6e66a409f481a2eb8a6a33c912757a1943a2f46a209034d57145cfb611266796a6d8fa297355697a71)) (k 7 12 0x17acf2cd15137031a65196a710b315a62c54a53c93a22a71668323351b1156999a7130d24b291b8a93a2970314c9b2fd8a5c881b3d852065ec555b14e499723e97ab394843ee3032f5175744d8fa5f8bf6297349d0a44a3a16b295b45d8a184c5065992454a28ccb42d9e24d6633e7a26652cbf5b2068b97acf21e8ba168f99e49ace5361))
(br 176
(br 170 (k 0 0 0x0) (br 164 (k 7 15 0x46cff45c4fccf4e93b49d1d5a8b30c91d0411c4a18eca58242ed230cb35a4ba42d334a4f34b12933e06274cb47c8e973298b8cf29566a30c63b9861fe8eb053f818735997abf0b2b043d94a9d85a8e25d694fca5628ff4ed1d94b6c45d0f47d832cd3393aee7f9995c68b3d10f24e52a3a7a8f99ecd) (k 7 14 0x51c818e8cd329728d2d4ad3145693a3089ee95d523e85a36a5eb45cadb85408b491da5e1440eb4b223f3f14e49acc30b3c2d63ac1ae93b9aee48193f6d99352d759590343d1b4fd6fc294f4f53bb897d6349fa566de146deb5712c93f6c53b53e6b6519a2fcdb3354f9a8db28c7b334612ccb2a10598f31d24696b6859c74416d97e33d9abd)))
(br 180 (br 96 (k 5 7 0x25e6697f1f2562757f0b2369acf4204bd4d4e2bc8bd4d54329) (k 7 15 0x47d151723ea8b293346684ed14b91f4cdb889d1f70aae8d3334b35ea6a4753d4d45994b7133417e85d16e266c569242ca299b15d8a842bca325c9d33692334bf2b57a145334b9b8afa8ed24bd38e8417a7b4553a51b6242d9a25e30cb350e7a1c48551d1469146b9654678b585b36e281)) (br 184 (br 164 (k 7 13 0x5c99a8116a519726689d2e4691f4d3294cd50984172a330897ae56a51c819365eb3d9a710c5a292e5c99a28cb52e4a5334e27917e274b95191b34d9a97a446da5e9e86d97e97a7a6f21f7717b1fa289d4553d3484e8fb454891b3fc9d528a733d9ac1) (k 6 15 0x26a334db4d666b79a70b4bc8aa8a9ac0ca7c5cabaa6aeb4e5decb1b2bf1f15733e168f9458d94f8ae44ab8b2cce9e2a6aea6ccb1b74f47e8a9795d5be7a9ac3c19e9b47e8acea6b7d)) (br 96 (br 188 (k 6 13 0x9d528cfa2df53501960651ddd9a574314f4bdd4866ddd8b285492f45ed953548b2a13f4b43c5dc8212df68a2f6db29) (br 200 (k 5 11 0x4f555614913351b14a66d94aee854515aa299f7d23f1d) (k 8 15 0x7d4d53d2bae0a7ad88a5a3f454f482104fba915acc97a23a812f6ca9a9c43a866e857a9aa841f6debb967baabae08a10bf819666d9f45e9b6cd09de1d4b8d93aa5b297727423e8714ca1d8b336517ee0e355d5563a15a5fe359946c99a3694e148ba53755566a27456942d6c744ea9491be887e158d5542755ad48ff5fa569ed94a2a3a5dd875bebb2911d51447a955a4be56184551d4a52757e19e4ec7491268bd50df74349))) (k 8 15 0x27462666ba36cb3b28b3296fa166318ed2412e6dadb294e97e66af43e99a336928137a59b0a8ab922f53d4d4c213a5199a612cd1529599a490b33d1517e97b147d23735066d24812f6ca17a5098b49656fa45d99616ea11599204ccdd4469423e97b85a2866946812f6da4fcb2e157d5254f9aca5239118a47c629ec3099a48a5c57a9449acd438907da4aba9a98a329152f53517ab6a7ba1146578a298a614553a66802cc85196685afc66a6c8ae5d8548d254379)))))))))))
(br 96
(br 132
(br 109 (k 7 14 0xff0655253ab28fe5145dbfd4f5857a50d3f14d4f2fe3a09d5ee154f2fe6b332865d97ea7d1c21d5f9a88d8569d4fd2782cf49f97e8791b51d435d90f99a5e29e971ccbb7fca425c585464fb36665d8a5ca49acf61e5853d93a4ca29454a4825155b4c44d54521af64165b8532821852a3d3ca6195652851d5650526729b08a9c14cacd4a1ca67a2671b49d7f0b) (br 144 (k 6 9 0x1949513a9e90b3fd4f3acd432cd326e5fc6e3e5e475335655d9612fe1642d9f05176699865969eb096126542bd) (br 94 (k 7 15 0x12908269d3c772168da8606f4e8cf42d294c53240e147fa8f611a74fa9898d3c4e903859a8cb2cd4f9f9943b8d3a7ac2a112a8288fa16409fe8719f2f254ea1766594ea1a16ff23ef24d450b2c85d3c59a7e52ad) (k 7 14 0x4cc274cf5194f1b0af49d332fe167fa3646d3350cff24d466981c902102ad53cea9eaed290ea408a29d29e205434ce7a5255a5fc2c9e90282a9d2b3527a29f0b4f60a4dd334bc9998669c3e5215a9e9051d69e5fc2d3729ec2a7a5197f334bc99bfcb8a67279a885c7535a489acce7eb3))))
(br 144
(br 154 (k 6 10 0x10b2fc5fd4493a069dcf48fadebc99e99b4253c5aad3852fc95a8969b2d640e4695096a2a26516a329273d4088193e59a760ab9) (br 94 (k 6 10 0x14f5852b147b092b46e82b2d2445565a7ac359142539e43b959a4a54a789db090229cf26509da7a5699) (br 130 (k 7 15 0x5dec2c50c52769e95052df53a276a2b299427cdb4e89a489029899a47c2fd3a5299b59388b097f590650f6b2a53346d1d4b5bc9a4a121620441585771dd8ad0aca584774aef2254b0b16d27911b5fb0a9588dafd854aef229d312f2d0a54a797ec5ac85fa56c5b4a641952a598519329f40cd0ab22ca54b34e865276ca2ecd340c699dc41264699974f2ca85cad8ab9) (br 160 (k 7 13 0x67a94a14f4d3690fa2fc8597662d4c2c8929d3fd1b528beda555d499b492067f885a2ab2a8e592cb49216a3a2aa49a69e51d1b5fd64858ee42cff2b27fc6d7e217271de56237696845a63695dde7a99) (br 172 (br 64 (k 5 8 0x2e5311c5a913a8ae1426a2a532a226a2a6522a6293b61) (k 7 15 0x42d174b4b5594496847922e85a37512068ba5aa4ad20ee590e56a9d0f2b4b143cc548f99e09aa899428f7d328fab4a770a19e5da62652e47d0412e4ca3ea74c55f8c5135652769e9912d5a4b23c84953cbf19e654c9445f42d6553a3699a3e8cf45cca88b996fa28ad21dd6a9d13b51528bea762a69)) (k 6 13 0x9fbfd273225a942be96dbca641c83aa64c53fcb2bc94238da42d45ada57d0f479408421e43d5a58a50b421e4b55f4a14cd2427b3b3fd0b81841c0ccb28d3e194b55f502b9))))))
(br 152
(br 94 (k 7 15 0x1034fe3a9ad442c2b8c2d1547c8594f0521687a2a3bd04f3792068789bd3c87ab6a240e2a29cf3590f251d0b5062abcaa34910b34cdba78622dca7398a165865284cd4f8409fe8756485c152f142db348a11341d142579047725434e9e1a5964fab412414399945696e57a35412d4322c248c2c771964f9fc53cad30efeb4a9cf21dc532846550c2bd76a199f4f14ca428f293291d4a52abc8ee99) (br 89 (k 7 12 0x5a8eb4f11a4a4595a4533ad844f8d6bf0db948b2aca92ad172269424a881ca4595693293065ca4b94693212b29264593a840a0b291655abb050ab43aad452e06a4a365216b29acc544b494ad2acd852aa7) (br 109 (k 7 15 0x26e9f8e7034bc81c3c9baeeb3a9e4de36a3a1e23779939531cc93a5c2c356a9b2b0b9491a529298eccca88ff46eb2bc91da4882a823c92ead254408ea4b9965f8f24aad4b706d34a86521dc8da0abf4cb148594b54d4750d3b4bd034dd27266a1c2e9e42d33c8aec52682254290e4451a65315) (br 129 (k 7 15 0x10f0ca524b92671abcaa250d1b43e529db3c13f2956ac25aea2ada9ea70cf8eccc544b9a78cdb0949252935685b49caf0d653d3e8b5f84fd8456535a8d3c4fa9ebf4194f69c2c2663a1731d528815c49507740ae24ad657926485ab63bae60a083612fcad94b141727fa6b514de9e94aec2bab8d84ad1674695a5ae1422afe52236b25654b15) (k 5 8 0x11d5194aa0c6cd34144994624da620b79102a4a0b5123e584bf8da1f292522c9d52b35)))))
(br 164
(br 148
(br 160
(k 6 15 0x5eab4a10b2c5d15a5a5e85a56bba767fea4a79fe43d15bb9f434b5a4c94b4551b55c911a4ea46d57be9775ee049d93226579b297acd15f17ea7d9d8d19e50b1b61a58add854760636aba7f1d)
(br 190
(br 135 (k 5 12 0x4cd2b2366053536d59569595dec2c2a56b509d56a564ac695c98acb5945856f60696acacf4f) (br 133 (k 5 12 0xd20d93a3cab456d64956154f4ac8d8eabf2fedb) (br 141 (k 5 11 0xad8bfb3acab8957b0c749115dd0b26ade04b3a873b326c2d6545) (k 5 15 0x519856853f6997e6dd2c9faaf03056d2e069fb0a5fd0d474ec8b9b72b1a1a5a7eb7cbd33256ff))))
(br 135 (k 6 11 0x14f2569e8a5a7b0b4ae9e1accd28c9d65a3462d949e895dc553a78bd65acaa1153a7e946d899a0651cd58f2deee0d33513a8d594992f6b22b63ab5) (br 195 (k 6 9 0xa12646990349946599b69f1151166da4ca74f9e48b8d34ae3a34c6dd64ace2c9fcee368fad46da574f) (br 205 (k 6 11 0x10b45d3547cb2a3a3a97a63d5936c85a37355a8c5264b51d51d2f535d28a99478f2075924d35468db4ec8dcd5434b) (br 210 (k 5 11 0x10d6147d35172d0aa62ff5f60f024d583adab2aeac2bcaeb4b) (br 215 (k 3 4 0x1574fd352df1f) (k 7 15 0x47d3540c254992e53e2e44d132953990b4bd2b47e9e65d2c36e2e9aa3e1323a8d29317ab7276db4d696a112a2695a38885af2692f542792169aa3e29f0b4ad2f1b6acc5d1f2b31b2c25b9b6acacb1da5ad49f854486b098a22eb5654d51d23aa29d45aaf48ea6a3357a3aa8447ceeb0a3697b9))))))))
(br 76 (k 5 8 0xa38d9febf147a794c85aa72b1dc8ba36a9aef3d) (br 60 (k 5 7 0x8bd653b3fc3a8ad5392662a042576949e16a3c748594ebd) (br 52 (k 6 12 0x22bad45c62a16a3df4bca16409fe5d424d2b40cfa2acf53aa5206459d454e7a85a8f350ff5d99e36cad4acbf56616a3c749595abd) (br 20 (k 6 13 0x454595ad4f4b29a9f4568b4c56048a93b8d9157f98a4f4bf0773e964c54ea94cd19e62c742caca8a93abd) (k 8 15 0x1275dcff166190b4910ea0e88a9a93d255ad27a67a8e8aef4b226a9d59475454c54888724cdb13d51d152d77a59244aa314ad13a8d9f70218a770fa2698a5313ad098a5962aad26ab2cf6b2813342b52b2fe160eb695d93524d9ea3c7443e7a5f8ee4ad2742ec242d5b5e5472ed3d316a61179e97f5918b1d27f3b8d947454597f8179f4bf2561b63b9f67a594e8c332c9e86adb2367fa565fa54a120695a5e3590b4553d6d92a590ca943b8a649d0bb0a5646c8f54d5abd))))))
(br 148
(br 94
(k 8 15 0x2bb4f4ac14922135c0ab2a2a74af28ea732847cca9d3b9041fe8f9dc4351c91c29472988a99d8550d1795de424872d6b0a488f21d6daac99a13a5a9064f95e539a453b34ca15932a74af12a3ca9c836101cd1e3f9069d61976255665783ab4d032cd3e22f6151d2b539c4958b33b96fb0a9e20a97a2b4f10e6d92b2b1a6599dc34adaa29953a1772b153b6a8a66ac2651dcfe0914a8e5754bcdb1e4ea4ed7f27ca7dbd1750d4753a8447cff5d8fe698755999e5794e2fab4a8250aed1529ccfa789aa54a3a6b4b069468f2b4d649ac14a136d964cd4347454ccf16db48a94eb48f35920a3c90291b2885a2a3a92ad32cd3ead)
(br 154
(br 58 (k 6 10 0xbc8a720e05950b4604e2208fa5520aa5af2912c2a784fddc7fa7638e870227cdb53f2a1c41d0d5792852269041c08af2d52234864142415e56112a38ac3690824aa4455c08411977a39) (br 64 (br 56 (k 4 5 0x81a8c59c14acb2a148fa95) (k 6 15 0x46a442d154cd0d47d0fa693022a922de8e4042b895a954f44f3351a2546d234adb4afa2ed032ce0a5aae44ac912b53d1ac6d414512d5c111a5ad45721119e3f94f5d93a29)) (br 52 (k 6 13 0x32cb51f4cd18645c5c3b8cd3989d29d6b03099a755a369220e8521a88d5c8a3389429f0ad4e8ca3693b5099a3e82b6b29d1fd6adb) (br 40 (k 6 14 0x234ad1225c88b46a744e86446924274cd468e45b90c2353a379b65b95cac99a5c8fa6109d8da1e9fc7c699466d9fc668952cd72248ff27f4f82a4c9da6685996cf) (br 70 (k 7 15 0x8193a508da3b90427d4220954274b527ce22a9429133420905104aa254b33e850a1c414890327d9a4906055ab8d85474a8ee599612a8fa4899a191422855a3289d2085a33cfa2b47d5e42853a3f99ed7e05222859a290b5818af368ad2d52a24ccb4f838aec5707182a7a9d24d66b9) (k 5 12 0x9d27cc2b910449172248825512a2089f32a44711b420892388da48ab4cd))))))
(br 64
(br 92 (k 6 9 0x499864f94f2b19695a3685c5c4148d5d92653acc1f4b519477b084f8e69330cbb958932ed5a5948d0b55952e7b03) (br 56 (k 6 11 0x105b4aa646cac5394c599767711ade96a4fab41fcc52ee3a4ad3fa28ad3e8a46da0652d1740d3f2d23b91b2b8e856c144755a255645a4ad3fa28e4194ad6d89f958ad4ae064bc5ab6e2e69) (br 176 (br 62 (k 5 8 0x11d6548ead4dcd048d1415a5765a93a678a4ca91a2d48d8ba0669) (k 7 15 0x59a9ccf234752de3cb349e917acb02207815963a114b512522415416687f29c753c83296adb23b1716b0334ab42eccf5693f4ac8d6696a4e8a45a8ea350ad4ae3a1dcadca97d4751fb688be04c0c743245d53ac92214f1d2442a352ca954ad1d772668b55f45dc756d6e4cd148668ebb93ca5442d264fd17a984facb051e445ad6062d666c5)) (k 5 10 0x56a1662a7a5dc0cb315a9ea9f170ee9ea96db18b2b))))
(br 74
(br 143 (k 4 5 0x932dc5bcfc46932ac8df17) (br 55 (k 6 10 0x10327c206511cb6cb32e46d9669911740d263f99e8d16e3c89f32c73142798e917488fa22e6dd3ccb0c93275) (k 7 15 0x19532a9356481b149151ca8a8229e9351d3253cb5282bcab3052883ba4d5951d1a515951f4b7245473ad2c2b34b18b02564316048a24cb70a87332c8194472176498ff2b4fd0345d1a40d1714b95ae259a068bc7595082a7996195b49111a7d0a15c63a489e4eb61)))
(br 54
(k 7 15 0x21e8dcad3f1dcac9262fce7032369f1271751c388f2489421cd4f1729f13e39b6d173489d1f5321423cab450b14ea4315a2b4791d491628fa26e28a76db27cb345c5766e9da7b03508ad3147dd48568fa39943032347745c5d96e57b6c825c9bc5dea2bcab29e8509729fae9594750542ce623b8136d3b56551b29174150fa790329f0b43f820d2a11e4b911a710d2ad2d2349f70b4b13f598d330e2f1f)
(br 34 (k 7 14 0xd324cff15e5390b34d3e3bcac99a5e87a569facc4988dd76b31726658553545594f93f3989fc148d266ca3fc569bd59aec0ca395d50545bc92b45c7747c822346938e6456b6c51c4699455184915c9055f48d155322e46d90551144d21a48d264912689315cf227cb912679388912e4190572e4e22a90523cb93093b1d1056e6068b94440c91829a55a264db1a4fb85) (br 24 (br 194 (k 5 11 0x2aaba0889a8d05146ae446832652d47d071458ee8b9055a55d4f9a44e8fa99) (br 204 (k 6 9 0x14736d4532de457505bcb1432a2e6d90427d1740d1a4c9452444f8ee99024eaa1065284ea5649351d1a71) (br 214 (k 6 10 0x5a8fa0c9d4488fa5c9a4508ea5aa645bab2a3a351f0bc9d47d5a9724c88b96779584412e51a1d54211a6d99434b160b5d) (br 224 (k 5 8 0x8aab2b52c3a52769fa8a9eab3690ca2698a389423ac143e95951d1a828d20c5208fa99124eb5d) (br 234 (k 4 8 0x99315163bcacacc5c4549346932b3132db) (k 7 15 0x928d0e446852a1334c52e45c9b67d062c1522468823e972691723e88dd0a648d85a8a2469424ca2c77958b0cfd534cd3b50d594f6062344996e752656624ca1d662e146b50d4291044d144cd314144294e9f424a84996da3f71)))))) (k 5 6 0x264b55f51d2c23e879568992b482751723296705))))))))
(br 76 (k 7 13 0x2cde42ccdb3788ea1697d3c3ba4f2b2ef3d2ce64166f20b38d2b2c6aeab2ee733ad0c51dd3dbc8c9c2d3dc88ca1666f4a86da5f4f4acbbcf4b2164955089e96495286d37135a19e62a174f0ef2b11b55d0f54d2bbbb1b3d21695a7b91cc8298ee9596495316d281256678eebd) (k 8 15 0xc56b54a5911740c9f52a548594ebd2164097a2058a42d3d0cf42e0a12881a95719e9644167a859534fd8a3150b3893db0a048590350e7b352166795abd34da4b0b5a2c399d48654f606544719a94f54d3d0874edb64bc8db6e2e53d614f60645d6754d033491759d532cd0382a3b9913b6da3a8beb44f6eeb494bada3b352c83ba75792066dd944e924236bb29d5aa7d448dace81c55475e845d538da6e81a94690fe4994e36d8a812f4f359)))))))
(br 132 (br 92 (k 5 9 0x27c33d0540933212165399e4cc5fb0d0b2c2b34e95e1354b929545359896690c2da6bd) (k 7 15 0x1765395ea14ba62db27c2d4b76dcfc82932acc84cf17653a5242d291847512e3d96696aec9d48834e164b57667a445d8ea8156859d4d3f0b5544b2810aeaecc2a8cc498c84ca2b6d310b5a89acc55b698f69f9fc999610bc77236479966d88385a6c7f4b94330cf62dccb59a7490a8624f0b1024cc84419369d4b84e9dd4f584ad3d89536d66bb2fe30943a7b2e0ed6fb0a9d42bd)) (br 92 (br 98 (k 8 14 0x53e0aa5867c154bb0a7b030cd678da52c5c56d3f2960a8bcac3b9a657af44f6068b97a4f42ea549f2f52e27b0327d172895b45d3d2f897368b0a7b0327d5d2f6d25454b0d382ace66a976153ca5b62b0cf67e27b0353d172f59f291a634caf5e8ff0ff95e854721669a8ea54fca7b3e0a20b4f5a442ccfa7a644e9a6a5586b321069976778183bc14a59088187311d3932ceed35e852e3a5295b82c0c96a0a52c85290cb294af69af69f31) (k 8 14 0x67accab1969da66958c38da1648566242cf42e06584bf19e4bb0d0b1424886b38acc48b2e529d15a584ad53db5544184412844a1da2f2926282ce5218590559c5992f292c259a569fa8e99c853ad326a828bb42c4c977794ce0642ca733d7a17aa9c0c81cd6a22ec9329c21e9329cbb8197b3113e5ea5c40cd332d311ec97499032f54f3f17627d17558a895e5dc0cab49b3e522f5174f6722fc53d61aa96a50cd45399ebd27e67c1642cd)) (k 7 14 0x1694fd15133650bb4568249a044e54a98a7f0527282cd44fd31454a88ea8594e4ea2b69348595175da2cb2b4d3f29c47cd2b4a7e59a2a48a76724548a9229d3c895aeca74caf4295694c57685a2a2954e42cb893b1f4545393b390812751534d248a94e4e9e4995ead43c93211b2fe16a8da5174fd15a0933069a94bd85a37692367fcfeca26539132a49034de73314fe0ac5)))))))
  · exact (br 147
(br 108
(br 132 (k 4 7 0x1114fcbd146498835e93e5998735) (br 141 (br 97 (k 4 6 0x26c70cd49a9c33f4ac5fab29ec0c399c2bd) (br 55 (k 3 5 0x2f682b5a6cbb) (k 6 15 0x1114bc217354552d55692d09066293f4acbd4c9034fcbd27f3727f7f50d2b1b88342d0328c8b4126e4cdac295034ad3253))) (k 6 13 0x5dc45352822acc32ce22a2cac256bf176a32665cb362303060c0d2b27c42accbd4d57e1bd332652a27ca92bcbd4d59a2f535a5c2c1bd7a52ccd9a9869fa5715)))
(br 98
(br 96 (k 7 15 0x40c90aa6a1a568d9b65da648198436ccd85a2a90a5f5d236a1aa695d0440d151fd0f6da433310b6a93353d3f949694a60a4ad3fa08d5414c24a51b32d6b6109ba833356c398ce1cd2f0b4151543db62a70b4cd439087324ca2b6e56041dbe1682a1e8ab6d2b4857654c4c95ba6a0a90cdc5353d54e16ad97682a1f29159a796a94d86066f0cb4ae2a878db32e36133d1ab6db486174b) (br 144 (k 4 7 0xbd0bd85d3454972d51496ac552f16a61a2b05) (br 92 (k 5 9 0x11b22282a372b5749f22282cfc82911c6ac242c0cbd) (br 136 (k 7 15 0x105488b52ed7e66c0c1bcb55849b33419948729c845a36a12924a942415152ad02b534b6c2fccda48d59ccac5d96a16adb27d2289042936b58183787b4dad5b646e561152e21e8297f0311b40a92db2566da5576990af4d8de161a6afa516d7035c4a4d4ca9a372b26f3f5f84dc0ca4afd7154ca197f3fac855cad1b42c33ca5459064dc0d9a2d4b5a2c65a174f504c329f2945445ccdb646e5ea9) (k 6 10 0x14b2fc65b6d532f450cc3a58a9a86db4fec227d3f54d371b266b08c38dc0c5c5b6504b5a491b9fc54157632668b6d8cd8195f0f)))))
(br 112
(k 8 14 0x4bcbd4d4a49969fa6b110bf5da8e9ecac565265189528d9e5da7b0310343d9ea3a7b05282379034acbd5d93554c54cfc4fd2a38a2c4c91665a7caca7a5cc0d9f1b25699a7b210c1999320e6b340cde32cbf3f89942853236bf2f4255665e95a4f94ac1458c12b4ab2cccb2f52e0f6bf91e8da2d3317e5c99e5995699578bf2f521117055d8a12b49509a2b8c267acc90aec9eaad6b0b1861163796b3517ac3146659873f8da428592199855a369511b4ada4892d65aa667115260b2e5715)
(br 96
(br 138 (k 7 13 0x28b354fd21524b585194959d6d6a56d863554532e82db166a089f5749bd04a0ace6a575495e9632cdb63564232c6aacd6b0b067d066a28e7e20d7a2ff634ddb636cbdb585dcd4bd36cde36ca35a883524a161c6c4ddb64a50b2526aaab5950547a4a4333189525aaa2a372b) (br 148 (k 8 15 0x2d2a9a247f2edb66f32c5a9873508924ca7ab7536d93fa18a5d4e6709109225b6296db9a884b6ccf9fc1437ab69a99e5dc0c2d66a5e94b5fd436d935819861cc8932d771b17a5249532d5b6da6656e070f19a425b92bb6152c356bba314fd1b723550584e64a5a6f8f28aa5a6f856d9712f563a98db2a46aa8b4b1aa43a484f4df630df3356d531634de8299d8606116659266d95b59aa74f2969ea9aa9c24a999659ad66b0b) (br 158 (k 6 11 0x26a95c6d0341509484424b9b093558daa5355b52e36a2c2c5c91eb79aaa2a4c8591b2e6069fa42cf20690a1333) (br 188 (k 7 15 0x26aa294b1b14f81abaa4aa65750329ed7abf535bd6139857ea6b0a2c4fa4ccb478bd4d495a6b41524a5a668a2dca6a34a50c2a969544a663612aa294a99424b55cc2c11ec9ad665d4e16264c32d5095c953a2d1c376298f6b5a2ccb85986a18b98184a94ab0c0c57cd636cf121ca911c29375856a11f0b4454a16b112957217b0b5068b33) (br 68 (br 76 (k 0 0 0x0) (k 7 15 0x14f1b68dc243569a829532a66ad3d9561d163088bae85e95a6a9a49aabe8144612257052dedacd68240c6a97240acccb5ac2c1aa8b15f4091f412d616908a9c2ca350e13470b556e066588b20ccb85a8ecf0bd355595061681a424ad498783ab2a679bc594262333)) (k 6 11 0xb0c24c322347223330a0aa5334a8bfa48a62a5494cd425a85b90459994532d4a184c2c25509208a63297ecf))))))
(br 94 (br 92 (k 4 7 0x59c246f4cc6595e7f33cc3) (br 132 (k 7 15 0x14341456ea6a58cb56c838da8661ca429e57aedb74715394ccc4c8732cc9aa0ac1a97532a6db10a4ab0a6ad746d933a597f4911e55c851229a23ea658d532ce6a90a24ca0e659cd50513744a6659a52b51d54256c2c19647c2d3346d12cf) (k 6 13 0x42d33454998678838aa8b41264b530e368185a932db52c44932cd8583c95edb15ecd52d2f8785a9330b26a97c5642a9))) (br 92 (k 6 11 0x12903dc24b59aa42264b581c2c55926cf082a653381a42bb256a38b56d54f85884a26664fd2153d5d4ce7a5248dcd53f94b54c3) (k 8 15 0x112aca5237a54a10bc89b53e52954c8ca102a7a72bb32cab22aaf50b3445a8e67a165748d28541948b31b69eaeccf37851c46664c90b2858d29e99c54cf196455352fd1250ca59aa926a828a11154e54333265056ac842a5474cd2a2824699ea99486d93659aec65935ba8a0aeccb4a5b651ccf97aa51233c5da253232d330a19a9b70b33c1129e8e2992aca16da6abb66c249a9324e43ca848aaa494a66224fe12ad1124a94212b0b33cbb12a9928622909352ed0b21699976cf848c2aaa32b6c8127c998718da168785d51b4fdb6894bccd88aa5212642ed2927d52409322cd29133a4b1ec2a52db2533513594a8f3f44c244d4a927e528a9154149990a85aab5)))))))
(br 129
(br 108
(br 141 (k 8 14 0x10b13d7fd34b4c451d10aa585b8a56793f572777f1fe174891cd7f672b667cfd176b03590639afccf27d6fb585ddadfe6f2cebf9675fd4b306226d75b4ad437f99e314a1a1e7e534d2afab4c4535bca9c1fca3bf84d94b6727a6fb78218ff572af6f5f8264734a972a929ca5679455a4c52a6a5a565d296abb46471cdfe314adb469597495b867ec32b6a5a76a18cd52cc8ab73d09520eb6a4afd5926a53d0eae3feee2fd613fc2fef27f85f734ae7f4126a2fc56c445697ea35a68337) (br 142 (k 7 13 0x26669d2ca7d6d3b2670b0c530c629e45b93c5da58bd34cbb4388b26d334ad435f93350d46ff1524f9c22646318269976877f8e77d0875298a4ed4b4accd28d4e14a8728ccd308ac97e51a15352f4a531586b911a66853a7d913855a2b72a30f0a5c85eccd5d30d8b29) (br 138 (br 148 (k 6 12 0x9f3844a96e5e99a335426295b3365429d3eb4942628a1569c35d13b2ed2a27d912f55b410e1234a12a52a5e98ac3) (k 6 15 0x10f4ad350d329d4130e7688a8e9993385dbc99861d3c9b9ddf48897aa0a6b4526687a5673053d734aa9582548a523511569a61e4ad2557a4f4a32b56e629864cd7eff26a56e820ffa7d067737)) (br 135 (k 6 10 0xb3aae9fa86ff05edd5fe2829da6aff9e89abfe9666cac30e225eae44ad3f282566bb4b256a5e95334a8c34cf0a4cc0d8e6c35758a1c35d12a43b0e6b29) (k 7 15 0x17b4d505355fbfcb92ceb7a6627ce118b339b937a0ca46185bbfd29135a7a83371a3c8975316faa0ccc53a824cd0c2b4c39faa6a7a8e9b8c399ae6b627eff55c7fd3d532e699ae47351c265413dd0ed61734f5043051a28a833350d761539b941b3a9f330f260ac74319b478583152a575694e57eff334645694aa6a62ca46194eaaae65711)))))
(br 112
(br 86
(k 7 14 0x12942d1b216678a0a52bb29c8933d0e4451b279a51b48735d9c4a63a96a563044daa61e33e374b2969aa762e63a968bb88a36a3176959a59983feb62f972bf95ebb33e3653c8785cf42ee229e99ea892b54d378588f2e63b05)
(br 92 (k 7 14 0x24287a22a5554aaa8a852f45190a9511424ca51fc97214af859462ab2128d052423fcf48d5d89567a64828812cd4a518a32a50a5ea9c4cccf4292a5eb0c185215da66176618591146c5dde59e26a7761561d08a728cbb948bb46d2142e7ab5) (br 80 (k 6 11 0x3da9c992bd2a52adc8a89ea9da6b514628c9734d2653b0c53887549a64aaf47fadea791d8286746d46bb) (br 68 (k 7 14 0xa74aa364cca752932b711b57932cf090a9299bfd6f54d1b5290a4caec8a88ecceaa454c28293245453a8299b1aa5a6b2922a88a433721e95a3a45d855346d2ac110b4a93e5b88b20d4e2555e20c8726d521fea9a2d296988dc8576bd) (br 50 (br 74 (br 94 (k 2 2 0x42d59) (br 82 (k 2 3 0xd32ccb7) (k 6 15 0x12961a2d0b1863f90aa724c8326c498da5387b20c9960adc9f1616099e4cacc30d524d8da8e9064f966971664d92624c995babcd30b2204f2348b754932b5))) (k 4 8 0x3046d214bd4e46926529)) (k 7 12 0xc261652454c2ca51a4a502b5049165295a902751b43c8ea34a1467a644ac9bb686a1870aa52522ca72ac8a71fcf290af424ca75b92946d861539d0c4a99157f9034f2c294cf47fa372b19e77608592a49493654a9d0b12946e7aa787b3bb3d6a27a3ba56c134cb32564d94eb7528a7a564da9c7f42d7a95))))))
(br 96
(br 155
(br 144 (k 4 6 0xa3a9ebb20ac54544c97b33) (br 141 (k 4 8 0x57899bcabaa0c2c9aa77512825ea771529ac5) (k 7 15 0x2deb529ca685f93c67a5b26ada7616b7fa9d754101a91a95ca972c296a62aa73332ac2a6a82d4429ca3bc8316fa9dca4a50b594cd6ba4169e296a488dab8bb5268f292966625235284c1ae64cd5dad9769da8e83154b4113339485bccd4f62a2a2c7771658d4d6b6454a70c524d156dccf3617e4495b3329d4122b4f5d860d775beb2b3aa6a7ccd2d5a61711)))
(br 92
(br 97 (k 4 6 0x90a36cf4a4c8911a7aeca7) (br 90 (k 4 9 0x519a627d4f2951d3309f29d670b33cc5) (k 7 15 0x9533466c14a51294451d6285daf2c582a6aca95a52a9c1654b4cdac9aa5694a2290d746286d5299a14a62c75114cd3c2954e4a53546ca5bc929ae91d4ac8ec2e9e611021654b4c849c7529444bb6295a468bb28d4a476ab33)))
(br 141
(k 8 15 0x10b63cbcaba5adbc53932af095554c54cad639862a2c7328d6abf30c2feb6178d62fec796e5fe0d6f56d8a4544fdbc06d163790661dfd4e32241afd7613d2ff66318bfcbab68b2b2cbadead9ed4314abb67d5c5aa822d5410bf45d6cc38a8b51869dc554e2b69d8b7b3aee8b34e1622446933915d8992fcb72eca762bfc11269ad49930ede17e895bc9935889264c3adaa29e8accd443ab31556d514f54e0715e517736eda35047b56d43264c3678cf3fd534ed6b29d59295110db22a658b3f)
(br 169
(k 5 9 0x266a1b14bb13d544ff9da672126a2d6fe41535c8adaa4a224465b0b2664ce1729)
(br 127
(k 8 15 0x222958895663b3314f2111d99d44655a5614a0c151226a8987844a1e952b58511b054d526254ad2668912a56a9e23290addbc679497e5b55253cbfa493b53d3f51cd1966ada9eb9ccd1217e51a24d627f5b5cc51d2d474cc568f651ced4e27e99a8f5b36d7f49c542b4891354930e95a794fae852e5569a085f9265996e45a54a59982796e95295321c4892556a15a4a90e8b1ac499cc309ec5bacd4f0b16f5de6655521ab92ba392b42d219d89929d495fc5fd6e9e15a5e91b3342c2a62a85a433b2a32bc8aec4f932528993d91e5f89512d8894b332dd5d26456a9d2616f3329d762d5a6c5)
(br 148
(br 135 (k 6 8 0x12ba0d2d3334e99a825d20a24d59538a19986724d152a6828927695a6611e61d2d33b7b0a29c99a26b2b5) (br 133 (k 3 4 0x1776f176cf16abf) (br 136 (k 5 10 0x4fd33049afd8f5a6ae55d33a38aeac74956e7f2b36cbb) (br 130 (k 5 9 0x1599fad4a1a8e95a7f4130c61a8218a579b6b5504c39fa5715) (br 138 (k 6 13 0x15760d9b0b529d8730efeb38acaceb56fd83adcfcada6747266a0b6cbb112c295abea833b28e236af2b) (k 6 15 0xa3a0b72b48f25092b37846a269695113c516799a8e9592b9fed5a511f851594499eb516aae9bb53666c5))))))
(br 190 (k 6 13 0x34c74a94851518b5913e565794b4acc569e5a88aa5b3b50ca7af2aea665aa5b0b216ada6b11486de5845be3a8aa234fb3915544c542c5ad861e8f) (br 176 (br 57 (k 4 8 0x1592a48eccd4323b2b4b46dc8453d4ebfadb0b) (k 7 15 0x3491a5ea829ada5592a429cd35e99a6291a890ea5e91ab505da1662c7521b48f219eb53348d254448b2614f48eb16b22b48a9c4c554a045e91a5a817b5924e2a90a24691e5691c4a911254b15025725608facb13058a8bcc164265)) (k 6 13 0x67a7a20d4b36d8b3b27636e3b3316914c61a7abaa0a669696b0b0a0a9759524a99d94742d3b56e671515b36e2a62a170f21636c7b33d0ba1a8f11)))))))))
(br 94
(br 92 (k 5 9 0x43d2146c4cabc9125c5faa462b0c30caf6292b53e16d3) (k 7 15 0xa09431533cbb22a755153512e22cbb67994229335346ab68cac289b2ed6a9aa244493ead186418c3265534cdb65fb1434cd24cd0b2c27fa6f1533d5216a4b9a6a13c8a72ed3333d51328584ff54d37a7af254d3799986a96293329c3fd534de9ebc90b4556a54d3799aa512314bf8a92251b30a84cf4892a22533314a71474cd8aa933d3321))
(br 92
(br 89 (k 0 0 0x0) (br 102 (br 153 (k 4 7 0x519771d42c8ea1f2b15f212565197711) (k 6 15 0x32975a7224a927c2faa5b15294f5752154541533790998ea6a29e0a4f6236b2224cd744691d4153288d3c254992845fda67f29d764f946b5)) (k 6 10 0x51d0b4b44aa964ed7133c69a66431d29430cb53c8994a8c32667b29152b8ac2132879750a4ac443c92e086a5a64b529da65d95f05)))
(br 144 (k 6 11 0xbb2fc46d32a4a72273613fd1b8e8a730e0ac502965aaaa658a1fe8d8ff46d32c5a686797e5ba3d7d3fd1b8ea6aa913222d3746d52152449331d11b4cd348ac158ab5) (br 90 (br 136 (br 89 (k 0 0 0x0) (k 7 15 0x20429552409c41d4a733d52ad14e5da84568e24a99e991374f532272451a4a7b884cdc43a26c77244ad1d48da6e149849ba36690debb9c6920a247d5cbb10a37936994a81d8be414e24aa6e994e4694084c96e67d241169b2dcbb4c99e95205124a49bc14cd129ccb62b4a728113295508bb26ca713661afc9f91696a3644b6c45936cd13267a5552c5)) (k 5 9 0x2dc8123440932ad254a11023a93e15a9f265b64d97625d3d2fc9561b14b3)) (k 8 13 0x24535449412255a7528a9a91250a048d26427cd23a99e5e421a964dc6cbcc3c5a6f31d4c9024551d43e663fd0f1cd9161b1417e715494e4096e5d853a9ea95684091ea38ee9541453e8ac2a0aad4c92942ca929c8aabc8d902a7aed421a666d24579a666a4448987294e4999a689116428e61fe8dd249ea0a8110a22536955d9224b93d69a64b5a9e99ada554612854e1bd612144ca529b4a89933c4da944ad164db0d7e1169fa5b331168ddac99a36c36d895d3c8ddac194a145a7f3366aa58b11))))))))
(br 127
(br 108
(br 94 (k 7 14 0x27ed34ac95ccd5312d19da629e86a9a668730c8a90e969744cd5385a562a74b4b516419867910f95a52848a54cd758d9494d5678aa5454d494d6364d4c59493b29d1b4ccc38a8798ed648d8c3a9a7646d53958c334d09a1cbc172c38da66958a9ccc45a1299c6e16bf) (br 149 (k 6 10 0x5fccc0e6c34a9170f21e43d16bb095618f64d89529c97b0d335d8a52dcbf14252b0c5fccd171b1171d15649a7c2dd7e5dacf0b) (br 79 (k 4 8 0x444314c12e67f1b23684d4c8da773526b0b) (k 6 15 0x14a62a8b1b0c39494b1547496a665f9170b2ce4254f1bca72b6a7a96c34a846e8697ae6ada9ea5b0d0bc78d3236a5b0cee34cc345cd41c29dc6e6b530adaa6a5a66a7a72c3549a73f))))
(br 98
(br 96
(br 105 (k 3 3 0x1054448296b21) (br 101 (k 2 2 0x29cb5) (br 93 (k 4 7 0x49aa4265262849924c5399b6c95) (br 141 (k 3 5 0x50d532ef3323cbf) (br 61 (k 2 2 0x27edb) (k 6 15 0xab8a67324c8f1525296c5694a6799888cccfe0ad318d73354d2f266979cc999fc99a4ede0e649a5e96266a9a86975854b24e7e8797edb))))))
(br 105 (k 4 8 0xa4c754d22482a3a87ae52927d11) (br 93 (k 5 8 0x15146c2d4c34ce362671b90aa44dd2f46d2d6d899c6d2d95c4430d494a952b9) (br 84 (br 141 (k 6 11 0x13d21eb6b0cfd530ab99cac8aa6749095ad686a09324193f0fe5392f2b57549618c35de67292669ec846194eb9) (br 135 (k 4 7 0xdb1b64a51561a673f61c36e232d) (k 6 15 0x6dcfd2b2771505aa9ea0ae6db5ac7354d2b1864caaccb9fc4412b968a79fb6e22908db8a8a4c4521455573325a24c4b99e670b))) (k 5 9 0x4d92e996d9125084cb6ca126d3f112423da166593eb9)))))
(br 112 (k 7 13 0x9359ccccb54c5266697a6abb2663f9772b09395a8669a670f415210a9a672b4d499c84bd5dc6c6597e16a99c6d292fd7a16ad32ec5ddbca9a771b4ce42242d3a52a1ccd6617ea3dad4343e570b09aceb0a2d52aaa84f666b332d1b9f8d314ecb42c5da1733908d346e6b15) (br 106 (br 138 (k 5 9 0x26632aa44fd35448db3486523552a4b04a12169994321) (k 8 15 0x5fb6d6b888b98ea42958db8dccc2dd4e5ca0a8da433d21254909444888ea91266f22677941521424ca4474246d2b4b50547499b2a82c4436cbf52d2d43e670944889167795c91d42511a391b4150f0db525358dc2460c844a966b9a888892ab9265219eaec5bd1b908b55bd1b8897222229e42b52ccb94b91b13346c3916e959d53d54c844f55248c445497e4aae576111525374b51d6d91d546b25fa433313390d2c6da6b0f0a1a5db65fc6d830b)) (br 92 (k 6 13 0x934a8da568ca828b34ad6b291a659c2c2569930d094d52a5490559aeca709aaa690b4e1653af53d) (br 96 (br 138 (k 7 10 0x32cc32666193330e92bd17b670b5ccd372833ba4acc8da665e844a7c936991b6196159cfc4dda6618b3858d330e369dcd46446523555998ad296821464cd665fa24449d56a4147711e4597659ab586db1962d5a6619b6296662ed332961721) (br 133 (k 7 13 0x75234a532c9a9352d6524ce2290d3c2d5b63c9359094cbf0ae92e5da56672b11a528458d65d94e7350cb334d2a651093aab2268c2566a24d5494ae52712f2268a9424ea1a69f28b4f32cb594ab4a99b590a5612adb54d21ca8379328d4b495a42b5c294b24d0f50cb334e6a89) (k 7 15 0xb34a94aa2c443a94b1d0952b622a5c2521143167332fd2b4a84aa6b0f21f0520b1d4255a475114248d1b65e911aea56b51d42d5b6549679523684cd49d99695c1513290ad61916498c35196614690ace664ce8ea704d59952328e22da20567dda0adb276b32369dcd553236a9a232b2369591d99c852a41495a54592428d994a9a6689142549c57a46d1d109a7ca4555133351d5a2a57932d475454abb))) (k 7 12 0x46c831b73350cc311b859555d66653850c2d5221699a85552562b2114d4bd5b8da6e2d4d32ee52a388da52bb99933296ba9b65f8974ac6c6dc3d2d12a2554753d4b9aaeb21858b316f44a5abb11256aa54f09)))))))
(br 133
(br 109
(br 96 (br 141 (k 6 9 0xa29ab092d48496b43153b7895645735fcccb9886d1ac625e874b106a185b97e5ddbc372be673704799767999070f) (k 8 15 0x16a4cd0c6591e5f961426be1975fbb953282a2a86a9d9ede3554554e8e11ea9a54b716ea9d243791e2db2e9e67c5b13f6f0e6672be6f33167173b3dbd772fcaf2da4a88f65d7e67931915fc95a78999ba8e57d6f089b7b234353cb79995f54d7f51d2bc9aec4fa9e5f96e3392b53d475d91622d4f51d5f6316a459599994929e45dfd5b15399cde524ce2a9697f53d4790d2cc1926b196611ecb2534999ab6253332676b504992d65624c8f2dd6309e5bace970f)) (br 132 (k 6 11 0x12946c9b27ca72a4cb12ab712e57a1e9988f2fcaf8da5a4153546e42bd2229693525487af6522f4b1c3e36b509b548b5236888c294aa48d389020e329185516853252c99c3c2dede8797f1b51d12d5) (k 7 15 0x3c9fc6729e9ba2c45a5c33916bb133b18b74cd170f19a5eabc16f6f27cbf5a94eaea6687c6c5d9164b92b879538d8bea8248ab48d1c47915a5d95e8118aa111b62a659a54d1b4dc87a6e8db156a14f54a5454936b520445a364d97e5b94ec510fb185ba6f6f2fd0f29e36891162fccd4de3657a85ab112a635666b7a9619733a396f1973352e9f21)))
(br 149
(br 135 (k 7 15 0x172bd182a922c2ae664592d22ce6599a6252d9ba8c122cd35ac6cdd7225846f11767c1a542e5670c63d967834a9ac22b71152a11b469a1ece791526a9329495a5a8a72bebba9b335c89aa9cb54cd4160cf45c9826c8992d4516525c9e4af132c154b34329aa40a865e9662ccbd5c8b522dc305) (br 105 (k 6 14 0x90d8c58742484cd58efa88ad75f1961587e2993e1426c972b714ccba795eb5e1c6585b99787a7ddc61e9ecda5a30a96ccd6bafd9c53c9f6591e5bd1c5ad2db395f93) (k 8 15 0x50d6b2fcaf2425f866dacb757d3c57ddd6717e355290cd658cd4854e4848f2996d45d840fe57d84b35c8cd1fcb56590ca991e53859d0c5323d7233596850d3a877d685479083fb2d9ba3af82ea5fdf511a19213374eae9619eaa60ff3d335975fbb92d6148b2ac2995659b2cb589f659565ad7645888a8ecb5ac8b3fd7cb707f659564fa3c45976bfb38b315eb712a5f99c2dc934ab46539728f5242eece57e4266b2e9f33)))
(br 144
(br 167 (k 6 10 0x13e932ccbb16f58576a99176316ea3ab22bc8bc3b2251d59af85bae445b55a7b9ccc2b297598f64d9672cd615d8bf96ed523d174b0bd2cd721738758ea6d3) (br 163 (k 6 13 0x5aabca993f0917e57d8c29d26b197fa9d2c426c25fcafa9b4c11e4fd7caf2fd721965d99a609735f2bcbfb09a359c3b93ecbb78bf22daa5bea733) (k 8 15 0x33c61d3dbf97e30e4bad509a9c6cbf99e0459feff7961cbf97667c26a62acbba19674b11bc399e5dabb3b0cb69d43678a52dd7f332a69da66d31531ac2ba84dfea7bb16a4c94eb32a6b0e8c54efac7d9e962fa84ac34b2be8654c9c9721ab4354ef2a8a2b7d065b857266aa65cd3d2fdaba117d23ccb5c9aa306c35999d7c2a6d1c6d6ab19435cc9ade4b3a5a7603892ab54d99641c6f0e17d53535a1c6d63ae97365ca6d0ca99674b8493b2c35954e662bc5793f09172be939d0aaaaccccb9d4d3b12e3f9435dd2ebf6f)))
(br 154 (br 135 (k 6 12 0x414b1b37675ac43a0ba324cd32e622d274b27a8297310594dfcb7475b3a5accb9c6c334b9364c119a5c9b2bd8d86cb34aecf4b388d0c53d825c9b33b) (br 141 (k 6 12 0x45a55a327c4fd0c1cd2a6334c2d4cd356124095213f0923cbf5ead6424d3ae97f2a6bf4583990647b4669dfd4f67) (k 6 15 0x305632bd6f26ea29b2d305ddcd532cca4d3e96b78bb4b8b7d2daf2974f6995e2134b5156329d4f2be8616636f09a9a874b2bc27cb3b7b4e6f290b968c93a5a86578d969c74b19a711))) (br 94 (br 169 (k 5 10 0x4cd095ad8f5fc8f2fc66a0a29ac6adb674dd6f292665acb547) (k 7 15 0x4a4b759973b1894d3da6a1a674b236bf41457ccad3c949ab0f12b1d46e960d32951da7abf4b35857d3743d1ba5df487daca5438a296a6aca44261f1b668af46d7f5d51c63d0f57ccd415024548299b0f5ba8f711a699856a9f4b15a5926d094a945314b5454a93c852a249b2b54f43a0a46d7e46d1d14d8db04b5a3ad9424848849b3852136f2a4bfbe94fc794f2fd7f5bca6bb67)) (br 164 (br 79 (k 4 4 0x9734caf09b4388da2d7ea9) (k 7 15 0x2673731f4f26684a5ab19098789526d098dd9c4a51599a5a63d678d9554561f5909b21ce62992d99926a9d2c0993b8992059ea9ca58a5696a29d72791765591650e664a515a594b42636bf1825d65296a2a3052d426de4b9375ad4156d5353d3b4252d4555e57caf6985fdbcaf33c57c445b9974f4552d998b9172a295ac14161eb3)) (k 4 7 0x2ec8b2bd3334c59d4f99a871115f99a872d)))))))
(br 149
(br 163
(k 0 0 0x0)
(br 135
(br 108 (k 6 12 0x254b317a4bc590d34b4458f4a98f2de7a2ea954f66a2ad9b2914aa6a769aa525045ccd6ea2229aaad292e6ce31f29a599b6128294a6a34e5e358c32ec4cd7661936a99e8f230d7350e962ed9b1b) (br 112 (k 5 11 0x4a5150c326d1b2acb594a2b4b09ad9d0ebb0bb22652ad8d58acbc5a62b05) (br 92 (k 6 12 0x1cc930d34c96a950a55d8a51b48162aa2c329c57952609260a70fb54735daccbd12ab393d8899a46932528cb205aa4a5665e8b72ea59c469b33) (br 136 (k 7 15 0xb529c9914e8daa48a93d56e36136b52ec8b0de95136a994848ca45b5b66684bb2c3529e7aada2a4f54aa91524aa26c2c50bb27ac52baaba9f156256954af24f6529c838aa569408575299ea5e6daa51219a9cccd154a522d50db2ecd330cb30ce49a6a9526661aa6522cdaac1) (br 96 (br 106 (k 5 9 0x76a1a66bb46c29729544bb455330f9154cf4eb3) (k 6 15 0x4d5055149ea2a99a3c33844cbd5732c61b6d352dcb50f8b6eac65a346d9873dd3865a4cbb14e5db0c5d99a5eb4c36d97331d8bb5b469d6ca7328cb36c932a51f290a994a6b1b)) (k 6 10 0xb708b6594eb32bcb515ebb06f36ec6264a74984b5a53d2658699b14979696daf45a932539269995e8d956cd))))))
(br 151 (k 7 12 0x115364a709b9494e6c98f8a8d92e4a7b19cc354bd2a427ebe82173afae8b1de55d2fab9dac9ed04e6bb0a7b1b6c94916d1abaad9799e8992d58a4f55bb596b6cd4c0a9889735b6298218a5290c2f1cdb22e460e445e9825c9ccb52d2a0b85762ecd953b0c2576240876c2b3653a42d3) (k 8 15 0x55ad5153646ca2ac350436e662ae9b18a3fb6ce63641da5aa7698b55ad41c7a7ccfa66a19154f53358cd3b5b0659d294d6a622c9f17669a547960d7517669aaacd484dbbb8b55af1ea0abc086ab36e66454bb22c6bd566dcccc1ad78f504e6336c18b5d9f0ed90d9abe3cb545586bf266a88c35262a6c8aec453d56c5494ea4c5461b66e2157332225e982709b2c334ed617a6198270df4abaeec1ab71126661b6c2dadd8f94861ca4bbcccd934e833f))))
(br 141
(br 144
(k 7 14 0x2d458ca332d6acf22d870c12e59ec326aa9a9a4d59f0926a70935678cf8ede4978409166aa8cc367a9c30ea2bcb149faaeaa8cf9d95757555b88c150d555445fcfc5f6cf3bac99733d3fa98b92fd3b33e9b332e21aa5ca9d3f33e6a30d334269b3d)
(br 109
(br 132 (k 6 13 0x26abd4484aa24c15a8b493fa096a896a8aeafabaa253526aa166ca409f44b5652b08a6ca57aa705de157d57575514cd948b5a6a6a4bc5aca53329dab51135668b55d94f3d) (br 136 (k 7 13 0x2ad1294a7a32aa45d9965fa52950a75a96e5797ea121e9982556a6aa6a8994821d13832b4bb6557116a754a62ac1056ccd154f54e4f5154a576cd05ad5266d9ec260c752645e53354e53619f8c2a671a14d54f1b3321e4fca692c5) (br 96 (br 98 (k 5 10 0x8eccd295e56b12945d0454d49a098443c4ad8652b531abba644c8659fcbba9886b1a874b) (br 93 (k 5 8 0x12bbd1c455d7f4df7a472b44f53354933912822fd0f9993289) (k 6 15 0x87150de8796e5f95eb5266de2bb29a8a2410d133d1154f4a1ad48b4495ca09674fd0f94ccc4a9aa9a894a829bccc838a9ac5a8da5e94b6aa6a58d3330c51906999873f2babcad65551d99d9e2a7f))) (k 6 13 0xb52bccb099a24a7b9adc0be38a24a75a95f972969acf454e820dea5a6a89584bf194adae9ab54e66bd05bad48b4cd124f54ecd18f6153f54ec2575412656329cc327e53986a0d0e96c5))))
(br 94
(br 154 (k 7 15 0xc10af84a244a99aa1112e12a4ad9065d9a62994354d5b20cd32ee124589526ca5618288cabec24c3a8b645bc8350cc36c8d9a8a9c6196f30db254ccb30e125c8c350cb9adb3c1a687254cd2fe1218257a24cf5a96319ab9a0c9fd0d4e59d915654b23ccf43d3f2fd8729282ae8c1364e625f4129d061bda62b58715) (br 169 (k 5 11 0x849c2b3cbc2e65ecf173555775b1454265ed9314b3ccc3167f4117665945409635bab329) (br 159 (k 6 10 0x4cd4325ea0a52a1933dd9c42d4d9175862536799861c55294cd5b6989998684ca68687156979062b25fd6d2f61a878f282364c1506b337) (br 179 (k 6 11 0x4a5334245f4b763e5252d7461a676b292aad642aeacd7652629b34d2522a2a2ca494a9c5cb1515aecbc2675db7894d74d997aff3b) (br 184 (k 4 8 0x454d916f295654d4ec8a9b32f252999b30f) (br 79 (k 4 6 0x9bced4d1b26299e99d04ac96f29) (k 7 15 0x2babb424cb25ec331e2b3414ee6e574d6438aba77736ed8f2129b5858566869ab5850b7ae906698c536515c7dce5e63137ae9154a4e623cbf43c8a98a9491b2f4189b584ad2fd7743d8643e668b2869dab2a581b3a3a4a76a5df5595fd6b63d852de536b7630e641dce5e77)))))))
(br 154
(br 79 (k 6 11 0xd7090fe5bcab34d6a35916d5c545bd36698863f8de45b64658c1424d969a9c26ce62be86a9916658b542546cf) (br 69 (k 7 14 0x12f334870cf8aa529e9cc5d9366582b94e5cd761d8d66593c6939a5460aa22ee7a949b253a0c4a6b6218d63f9b22a4d9538cb0cb27b0e9567a8c6c92f5d86ca5465cfd772a35767d4c3f8e12d57618248a559e28473295b2c3) (br 64 (k 5 8 0x186cf0b544aa4254b967cf55116a2ed9a70987291871508e95e9560972a7) (br 59 (k 6 8 0x13d19eb9b472f156a99a667cfc70982384c134e2a2ac7b32d9eb51826a9b267c245465e7099e4fe2a2847312aa0a5ee1295b2c3) (br 54 (k 5 9 0xbf39936255c2d9454609aa234d526ccb30d522e4d99fa9c5caa26a9b309) (br 49 (k 6 11 0x3046f4f4cf25e5192f4aaa6bb14c335527097260ad4669516a99e21db3091826c85691a3a96ea32ec8326d52a712a389424f5825a9724f49b1cdb2c3) (k 7 15 0x3b2ec66d3b5ad52a70766a9b3090a56cb0c519563d9063661220cde55d15346b5a96adb652f618d53642dd46218d639906659a655a9c37a9512ae1295b2c3b393c29d4142546212a34a90929d56658a732d0616acf36686304cf29cd9618a769cfc4bcaf5d8a495ea9678c3425b353)))))))
(br 169
(k 6 11 0x59d4b0c3bc96ab5cbd090c52de52a885c92a815aca5679b230688ab32954454b649eaa29da52cfbf894b3c446c2c528aaab66b64a4d933e873f)
(br 84 (br 174 (k 7 15 0x45a24a72b37931468c9b97a96878a0a9b7330eaf29454abace9bccc67c2451a66a18c52e7290c597d6d3dd2833e537356d3d14655c54c51328318ac350f1e22a67972a364d3330cacd0d0e2537d5c5592952fbc8e15666f3f) (br 179 (k 6 10 0x1772236b169555b2e39154cd775ae23590abe0c61e6d0ebc96f291463658684cbc4ccc343b4b3b18aa591d4edb229cb6ad4c394a2a4ed6b99a1349) (br 184 (k 6 13 0x254a15f95a8b18c9f2526ccbc4dc3cad8adb5e9eb84d9618e636506367269991556d3d20cbcccca5a7a7f29cd9b9911295593646cc76873f) (br 194 (k 6 10 0x9dc55334a52f424454d94f5296193d4a54622b2f4ed29b985f6b2b0ca557476865ace10cb99d666f3f) (br 199 (k 6 11 0x50559534d0c452f31462aeaa2b64aba5f292af15424b091d4a53d16b15365461b294d049941860d4badd044f6b7591b31d4bd864a4d9444c3426873f) (br 159 (k 7 12 0x1152f25bca53d0a55f9412650955a0c41b2cd9b6ebfb76d78b5a22ad26d61d19294553d36494ac379b991556cd99ba8caa91d32e6e20d09476b7330b0936bbc44b96285cb3dc22c29e9744db85b2384d9d7929364add8746c30cdb229ead359444cddf6521aabad663b43) (k 6 15 0x564335124d95b5743c4d946419872f0cd28ee6adafe4db2e56839a54cd4cd5e5cd375f861ae651d6d299793387a2c1b252e52c35ce5e8a9dc2fd36659469f))))))) (k 7 14 0x1153649ea2b8f1464d8a769dac5248929e2a6c95d5455599c746c9824f5335ac67cdd7f2674388d645255d5a622304d94445ff2c3db96816fefa66d3319aa5d0d7fac82d8e2dda04609c26cd67065cc51936b550d09c797363d6f291c2889b25398a28d9e948bbab5615ccbf99d0451b26365a61973334ece2d66a9c6e73b)))))))
(br 109
(br 132 (k 5 10 0x16f2bb5b19a931fc1c45fa5a5a2e75b97ad6bb0b594d445acf4b3894d9d495d8cd5252733) (br 136 (k 6 14 0x2c35b9ea9aa28bba791518655b16ce4e5455370a29eadacf29514aba4abb3355c30596c8a92a784492662d84b0e34c1adcfc6a9772f) (br 80 (k 5 8 0x112c50fe44af516266c5334f2578a9525352669316ec529e44aed8329) (br 76 (k 4 7 0x18a2929fa24c560ca52d) (br 96 (k 7 15 0x4fc0c249d05674b12fd1a8c9fe0cc1a2d730cb1bcb3a5a5e9e859d2e9e62d8c4a6929f8c5a7cec8aaa2a298b6b02ba246b095519fe526a98ab522a5db0c506522db29b39299f828d6aa0ca48d5169333) (k 5 9 0x5aa6a892ec4fe9652ec61268b2d6b699b1499b322d5334d67ed5051ad6c6a7a7e99b34af))))))
(br 154 (k 6 15 0x306deb30c13644a946e194a3ac318224f462ce762528ad2d8631e9330c2eac4a9329c7ecc59927a74749f91659a9b3bb98bf986aeca53b55d3f53d11b1ad6cb27ea7966d313b34d6123db24be7b43) (br 159 (k 7 15 0x4f4948ab8acec558d69d8a19475b4ed673314f555770a79ea5b5f5656b19b1d167b095b4154857c4995661b1553290ab2e5531da58c13351d5e8ac8a766a96a92ce76564cd4f4c51531d2f686cb1b25157ad3) (k 7 12 0x2f53d0c394a3aa1830553294754353e92cb1862cf295ad5953494d0693331676c8cd59e66d32922f4d33b85657b293556145cec949292452f2bccb34d7250a1215959d2f52e522d572c10c3558e65cb6692b3))))))))))
  · exact (br 149
(br 98
(br 96
(k 6 12 0x2bc6720a9743c909b24ce53030a741521408bf5494f57d0f414bf81852d8435622a2a5a829654b4aaec8892f8ba3687b4c42d1794a5a828b3b35058891b49e42cb2d24cd634fd1b2ee22a9a4edb)
(br 159 (k 6 14 0x14d554bcd26cb1116588d845854988ccc6ca068da1f51133b0aa21615259a5fa0b7762d6353e225463b294e42c2bca3aaadde3721) (br 82 (k 6 12 0x474578a1264a96698359d7e82a5f1122339272b929e5fabe40d41858af97e57c2d0346e66a8a5f2110b8299a445454aa5ed9) (br 166 (k 7 14 0xb90e2264d94a8bb5c997931b2a08db88a437710342e5253d5f4be424858359d0536e22970db888a1264b9908db6489c2996a2e4548ea82c44c93652e3255114f4bca4d9c28ff57d0f4be92350e2658bd5c92925f2110e6da0b1117ad94b90c2a49922549888a95a4cb5264232d92444c92f5726c94494aa2a09272bd038891b5450b90903649ec46cff6c50342d5194832b34db8890b40d1b90a0a6d) (br 180 (br 61 (k 4 8 0x25caf40cbf49d1b3fd2f) (br 54 (k 4 7 0x445454e5054848dca489) (br 40 (k 4 7 0x113112a48899729292c9364b9) (k 6 15 0x71254cb242a8ae47fa828dddc9086d9774f40d9385a4e8da1e52dfe97a5cafa5e7fa368790f40e16270c95a854c44b6a8ac936494ae47fa1f615252e3524e8d9fe87a5e1b27132c90ae51243)))) (k 5 7 0x99d3d5f1214469e2eebf03222ff141a39767f95f1b))))))
(br 92
(br 133 (br 135 (k 2 3 0x9cc14cd) (br 129 (k 4 7 0x930a749b0429d26a51ec73105a7aaeb39feb3) (br 171 (k 4 5 0x2ec5996aaf4cc90aaa82ad34f) (k 6 15 0x45d5f53caf0934b976242669b294a72971cc9f23c9c9febe182bba8e27c84cd578bb2ad7e2cdff33)))) (k 7 15 0x4853923a9aa92334a899b67889173fd112fccd9c94f46d3f5355f90ccc4753519ab3c45494e667650a7abf0346e422be97aeca788d1ca4846ef2a3a67499a9499690551ca54d63a25aaeb06a3aaa9ac14bf26acd4be220bfb6a92aac752da882960b1743d4b5453333672d92662d499166a5ace5dcccaf97f218193f51cff1778f8d95f63d4f2367b0bf3357669986c12cca5cbe2f29))
(br 86
(k 7 15 0x324bd3844ab6442dc242d92292bf2552f6cacc64af26caa264ca75b6524a49541622253c12355344487a5f93a4933366aa2233342cc9af2a2adb2917e97b6796525112a4b0ca4d9de933445511965392fa491bb6ca45fb670ac11494450581894a229c9bfa4ccd93267871b75758e1642cafcce2e3fcaf55637771113fd1b6ca8e45cff46e5369222a8a5e82a7217e66a971b40d0512a82c46533f)
(br 164
(br 74
(k 6 11 0x85aa225e8d54d1194b044e94eb5222a895344652cd0c194af499a16e1129545338b9fe81a1e85a4ed9)
(br 62
(k 6 10 0xbb1fea0a2f292369f9fe87cccaba667fa1f0b0bb3360a8ea72d90b530d4145e525d93f3fd0f9995349d1b43db24cd5743e16a1)
(br 56 (k 6 9 0x1471fe879219fccc538fe49977292ae82a1f0b19ad928e3fd0f4fe662675743e161927754c8d444e1949b289) (br 44 (k 6 11 0x82a5e90acc90b0499cfca2da48296a24daa4d10f85a6654e526ce145d93a60e166c94f6d0b55da06499a64145dad4d92693f1b369235115390b4cd9689) (br 38 (k 5 8 0x5a4859766cacca29aa5ab0494a673f14145e525d93f3fd0f9998f40d5f3fd0f85905335b289) (br 32 (br 170 (k 4 6 0x8da23472ae87c2c9fcccd9) (br 26 (k 6 12 0x13327e546d246a225a48d4473aa70a630aba5d8de36586a096a2a3691aa66c44649a68d538c31bcb50290f3fd96a1) (br 68 (k 5 15 0x264b50e13547517aa50b54b26d32228c2378bb5a9294cd961b3694454e1d) (k 5 8 0x2ed293642d582b4a7e2ecd9c290b2ed964454e1d)))) (k 8 14 0x4a50b2ecd9242948cd3057641583859b36d176cb10588a9c4cc5e4ccb52668b96b6d2f9394454e8914a9aa0a6a96a64ca9ddd694feda42cbb65894a66c88bc999694feda5a97d121b3694fd4f9d12f29e8e4853f99921444c9858cd224a76cd54486d22962244461478971b4859b2c11fe97a9499cfc7643cff4fc99a3d964cc858ab44532378c25a97c366d288a9d121d2d2355829f8bb364a7b689099a6cda4c14fc85976366d245ea693a236d449474cd0b366aa2924222e9d949335da16335b24fca8da48299b1116652a354e4a4d94cc9f951b491a88a9d1235)))))))
(br 80 (br 182 (k 5 11 0x242c95a499a82819fe8da2e9fca470a433920aa2a72d920aa2a72b491b90a2355) (k 8 15 0x909024ba0b0b2ec9cb64859b3551b37907f42c5eaeec2505454a5516ca544b94a9f9824fcc132929664a93652a2234d4e5693053f366aa25cc15a53fce87d1ab29253651830b2735136488994549b29513999ad2859b288d572222270c2d474ccd90e164ad2354c1948e19c9b361c290b3651121e9787f7fe8ef2a711785aa26c95f43cc15a53f1c2609b27d538bb3644fcc246a22a70ffbba7e3b328b4a7ea72be7fa1e3667e651b222f292ec60c2d473654e7d2f89cccd4742cd9aa911545693648893f94b32b49356cd852bc727e45e52b2aa2a397611e4fa5c7f63d632ecff43e1627f332ec64c2eaacb)) (k 4 6 0x24285aa485b8485c44a89054be22d9))))))
(br 98
(br 144 (k 6 12 0x17ec1282a54fc65b3c57a7e9499f1715e8dade159559a688c6cdb9f91b67ccc67cbd272a69dabaa3a6644529225612968dafd82576d303) (br 136 (k 6 11 0x11b264a72d56b1338d9a693cfd530bf414cd086bb8d99627eb9a9a4db35a71712a56cbb8b8955396a99c0d2f027c839faa4cd306362a4b5306064bd76db) (br 141 (k 3 6 0x1929f9726cc752d) (k 5 15 0xa5c0cab2fe25b6ccb34e52a2a828286dcfccf9cc5cff49c2bd33504bd36d5394a5a52e2f0b))))
(br 92
(br 95
(k 5 12 0x48426a4f12d2b178da5e93aecff14b9aaa652e2e4f97b0b1274846d29576a588324e1642e3703)
(br 86
(k 5 12 0x65c5d2f22ea9c2cff49c65a169f12f49d7649a1628d96a907b45eb6a5a7685a4e8d97669c0cbd)
(br 176
(br 41 (k 5 8 0x2ec7b4ec679a65dc6d272be9fa67033fc81a2f0b) (k 8 15 0x1334255d27e46ccb67abf172672742c5793e99abe60a7f033fc659a69d8bb45d3f176cf8d933938b5575174ce065ad0945e167fa2433dbf27d3f57e2e45ed65a93f84935536ba2bf172f503ad93313f1b3fd0b40c2f892a8a77174482cae93f23665b3d5f8ba4e8596f4fcb54cd5d819fe2ed054ecc797667c6c99c9c5aa2eaea67032d684a2f0b3fd121d17a4fc8f196cf57e2e45d534d6164ce4e15e3fabe9fc5d5d4ccb5819fe41))
(br 185 (br 50 (k 7 13 0x9ca4282c5c90c256b5744863697a4e7fa161ff774fe077919633e365d93393a164fe067fa5fc119633e365da5e939fe8593f81ea457726528ffbb91d4459e545114867f9d0ff49d66609293667e5459e4a551a6e449f9214a62e484a949d1b6c56a48612b5aba475114255d51539544a8a8f214bef385) (br 32 (k 6 11 0x14b22eb5ddd352a30924e8da4214657ace2e42d1b2ee064152f49d1d4857a216979feb318c6d40cbd26de4aea2e5761242a6a5a8de95) (br 188 (k 6 12 0x14a6a8cd7d335512061999aa894c819034bd762a636416161d10b4bcff5991b42d522ee065e8e1485510584eacc9f2a4bd0e9342ce2e908bb819527d1333650b8b91154612215323796a95) (k 8 15 0x33d0b3652916599abab5a246c939b2aa294a5e9092746d1d4e497c452144db433e365da068588bca4a5ce51d484859174fcff99aba54612b5d2512334bb33c9342c2d5052fa96bea76a89464759a90a5e8905e144fa4254a065657552c8da22cd4152f486da27d2140ca92eaa591b4459a82a5e90db7524e551445215149a0a3332d52a45d3f54d5d4873a19f1b2ed0342c9ca4242d334bd5d4256ba4a270a1d)))) (br 221 (k 6 12 0x22e9aa5e93aec99c0d0b2129ca52909032068597d7d1fe85d9c90b353b44894c5ca92f5034843a4e4a3c84824e5214a44fa065ea24a785) (br 41 (k 6 11 0x147594aed44d9206858cf8dde4aca7290a536d2764cccf34cbb8da5e939fe51d29365338187f2ee1689) (br 32 (k 7 12 0x2f48da2e82aba6ca548da0aae9b24d1fe8da1755242b2aa29ca22849b22f442e2e96a4ed92435d2174727e8b93f81c6ef3852ba84a6a49d1b484a940cbdaa95d425350e8d52d49a57488c246f4d52a2d47fa674b1666f0d94162e819ff774d4a8c270b49) (k 8 15 0x545392a3210afc5cff4b5276c91dae90ba396f4fc5db3e377921682a366cb625a91b99a8e45d53b5abb6d11d8ba06ae9294164254539266a8c86aa2a4bd40d2157499aa2859b355c891b21694a6a6ca0b172735d5ac99aa309a490924ed92170521747242819531bbc8bb365054ec425b299996679212a56745d771b267271b2aea67033fc4a582a89c288c2d2fc2a24819a627ca98d9358588ec5c5ac0d5d25282c86da1298ba427d09d8ba64b51b3095aca8d74365298b9479992184ad648539aea245da4e45d5d3660651e16485174fc5d952cf8dde70a5a45132499c6c81a1747574d9416921d))))))))
(br 86
(br 170
(k 6 15 0x17b27d5d4fcbd36c1931b24cab2cccb67c5c9f9b6a4a73334b46791159c2c99c0cff282849b299c9d2f)
(br 164
(k 6 15 0x22f35415090b7aa31b67a8f1108bb3d3f8dc752d297291769cadea0a8e94a1296ccc1b6bb8ea528ba969986d996c133e370b13f94a7282a228da5b033fd2f266819b28da1327)
(br 188
(k 6 14 0x1115052746c70a528492a549b25e99317182db23a8dcfd535744e5358ba06829fe253173fe1288a5a3fe3a45d5d2a50336d3f8d91d5764f61)
(br 194
(k 6 11 0x2d711415095655d10b8ba06a39fe93ce4aca231d2234512a45d275aa0b290c925339365118ba4e445393049fca666183174b4ff49d1b5a95f4fd5384abb61)
(br 200
(k 7 12 0x23a9c93994c5d0b3fd27272a2a5a84a4e82a373f20a96a4e8dc0c94a22a0d4ca2d746da7e849b2236dfb3c94a6a9ccfca8a538f196699775f8b8a5c5d5d4d5538586c983174451b4b606475fe4fe4f61)
(br 206
(k 6 11 0x19247529ca8cf4cef655c5c4a62e9996b0354d5d4fc4cd3541652939414ce368e83fafc9cabc9f1333f95ecf12999a72b4d7c88a733f8b98f5a55f4fe1249ebb61)
(br 212
(k 6 13 0x66a7254a97171298ba8299c0d5d272a8cfc9aa0a84a222b7178ea5a94873d9f174fd5d998a5c5d5d4d61645d054451b4b606475fe4fe4f61)
(br 218 (k 7 14 0x217294bd2746d054b545474649b270ce5111395a62e49ea645dc93354b41606aea7e591454e7324094554aba5ea8464aa232489888a923ab516466a54bd415359491bb4929335279c91b49d116c9534fe1361) (br 230 (k 6 15 0x5492d4452b9529496dd50520b450e12d72a52a0aa29645f6529ca3a528364bd8b9fe85ca52746d2dba8d95468ad2929334bd8295933d4742cd94a66b61) (br 176 (br 221 (k 6 14 0x63caf5bd5f3fc859b6e5b048bef485a8e7b10360e4c85a377726a6da948dda494a5a99a4e8da133f23693a7ecf) (br 185 (k 5 9 0x2529ac5cff22f0b444a2a6b1b22eaea6abbc7527) (br 182 (k 4 9 0x10567abf173fc82c0d534fd5d) (br 233 (k 4 8 0x10931eafa7f1714bd1c2cff22e99c0d27) (k 6 15 0x1836f20685ddd6957cff33d3f177594b2b4b394d53b8ba0a7fa1288a5a365114cd095452d8d8bdc5d5d2b3358e9333664fa3))))) (k 6 11 0x67ad31740d535753f2ba46e062bf5b33e2e9feec4ab5a54aba5eafc305115472a528ad98267eed3fb2a0aa28b336d7e592d68499a16b514e73232502515525eabaa1)))))))))))
(br 164
(br 74
(br 95 (k 5 14 0x9fa2ea8a8cab67a6645d771b4bcff266a58a6a0c9f8dc2c85a525496a669b3032525a97adb) (br 77 (k 4 8 0x65976d5294b533485a5267af4d9) (br 185 (k 5 11 0x2230b51d51365292529086db056a2d5358894a549854d505708bd2edaa4259a4cd2f49db289) (k 7 15 0x1827518290a7488d44d926a82ca446d55213754d582575525296a1fecb40d0b46cab2bcd37090949d214a4e15e909669334bd2d49db289109a89b29484463640aba84b04a9294b52f494b84cd3651385))))
(br 62
(k 6 14 0xde7facc7fb6ca90cd5d9b23061653252a38c12d4d5386166cafc52a7e9b176679a627d7e222b0a53654b49999f5525335608cf5a8754d4a52746dad4d3648bb1fc8dc0daa4a4cf668a940db289)
(br 56
(br 68 (br 108 (k 4 8 0x45d6b425394bd2d22e82c7527) (k 6 15 0x1414cc6aa5e819fe93a3a82ca539183212641ab2933e2e7fa4ea3a3685b244cd2930642a919270c44a3aa309)) (k 6 12 0xbb24cd959a7e515823693494926859b36d2165d9b2bf176859b2424a096a84db57e1ad845d9b29b))
(br 44
(br 68 (br 194 (k 5 9 0x2f4a9334d92529cb550917b0522eb5a1335129416429ca12b5) (br 38 (k 5 8 0x40e8e40b5490a12b529b0529b351095a8e1828bb6aa6b73) (br 182 (k 4 7 0x18264b8ab528e4b61694b549fd9470a2305) (br 26 (k 6 15 0x29ac92a76a84982b51d4a3a1694b5494d948ba9a84cd45ac14b5a2e8496a028bb65a6c575096a86ab25093056a9aa0bcd0c15a8ea51d296aaca9aa0b73) (k 4 5 0xcf30482cfd6919e5952db4a7ebf))))) (k 7 15 0xff5994a9f9825a8d430a125a8146c8c2aea125ae1442cd9599933658242cd9b493349e9a3667e14e5dccd0b20b51184a6a7f29367521b2a50eabcaa26cb046ccfc3a2cd694ff3a4cd0b4a4d9c294c6ca6c24e165d9b2bf))
(br 38
(br 68 (k 7 15 0x11b44509715755948493e28a76d519f0529b351b2668cd3a86697b551ab4a22aea2f4a93356a273175056b425aa33e0a4a66ba912745d0b4bcffb4aee4a527a6a7e46cab2cd0b67a6c2cd092a4bd3356a4451d4e5096a8cd2f60a2d5093366b852367fa164ccd98185ab04bd325b6bf) (k 5 9 0x297935dd692674d1b33f0d9598f62d5829fafc5da166c905515352d4d55fe14365663da7e9b))
(br 32
(br 170 (k 5 9 0x266679096ca1642ccf3653689055414d9599525e9b61bd3542506bf) (br 26 (br 206 (k 6 10 0x22e998e1304de4cd5da590b3feee84a6a425174da245a8ff59ad23d8db52a7e4cd0b40d273fc5e952051829fad267a0d1361) (br 68 (k 7 15 0x11149c64a22708b5609bc8ba5a88a3a859ff7722e99abb4b4d4bac24535115a9aa82a6bcd10b8ba1242d6a9b1b62f4cf45cc0e3cdb4fe3685a06939fe2a40a4cd4157461425076122e5aad62bd3f3fe663361385) (k 5 9 0x10b4a4d920c5992145d5eafa7e7fd84a88c9b293a6ca53851b29b))) (k 6 14 0x304a52a44d5829f99eb4a245294c9f99e9b1b65eafc5a8c14147b294b3b08d94d9293657e45d275ed5313c6348488b6d031b4a92426d952889aa2aa122f4cd82a6a2f4a95a8151385)))
(br 26
(br 77 (k 4 9 0x4a4d910b8b90b45d4e5aad6ae93f849b289) (br 176 (k 6 14 0x4a4afaecd920b0b0a3acb6f364cf4fe369990585a064ce4e7fa249f89fc6d0b49cff40cd30de84815122f) (br 194 (k 5 9 0x1332d5090d942d298b855c5d6ab592133493dbcbba073f3fe665461289) (br 68 (k 7 15 0xcf4a50b2369f9ff3313f99ad42a8ea52acaba9aa8dc5d6b2735d414d92d73528e41617091115a8eabaaca6a93345cde45d33a591d35505506ee9a95151d0b84ad619266ad47522284b5575223054d79b73) (k 3 7 0xd951d291fcbb24d0b)))))
(br 20 (k 6 14 0x9f92742d9eb493560a24530a92f512bf28e94a166c8bb4d86495284982b529457d2f5db5488d9490a5270a23051295a94a6aaea4460b614489d23c6aa0a8496a895fdb433c93ccd0b3651355) (br 170 (k 6 12 0xbfc6d2f3fe8e49d9e49e6649db24151136e16222cf1b70b36536892066d8d9598db51d364ccc11eccf478d9298cf4cd06bf) (br 182 (br 95 (k 5 7 0x103176db1766cacc6da6c6c99e8f1b2532664ca1283) (br 68 (k 7 15 0x355755948dad44bccd6a8b35aa0a6f0d98ba0a88a5a8ea167fddc4ce434b10b5aa0b090c94b5aa485515a9213851182f34414d5a0af2b5a2e849215aa6c40ccd6aa0a46d035ad843546d4c86a982992a88ad8ad6aea128291b4256b85) (k 4 7 0x51d2942cd928e85a526cea4949b3851b29b))) (k 7 13 0xbb3646ca6c3562eaead65aa1299909659514eccd22ecb1186ac5d094cd062f4bb192db34cbe890a5b08a514a5e9aa5a94ee65f89ab042eca38da16cf19e6ccfd6910b366d29f90b6793f33d069b09f2f42e33d06bf20a45ca72654a36cbd40ca95ae15121d)))))))))))
(k 7 14 0x28e998a0ccd4790aa2c11338ba429f9665496a51d83090bf9999e85b842a5aa4c96a33d831123699a5a97b648d92746eb6112bfc6d2f3fe8e48666859b2113114e521dd8609525a9c2bb51d0b3657e19abb365362ba99c85411a6658ab574bf9995f2d4bd5d93b6cc5c212a7b7a7ec78e12bcbf5d9b31b11b52f1e426de476bf0b141426526ca67272128ebfec2a1))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 0 := hmem (162, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 116 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 116 238 (0x800040080800000000000000000000000000, 0x410493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000000040080800000000000000000000000000, 0x10490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x100000000040080800000000000000000000000000, 0x2410490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x800000000040080800000000000000000000000000, 0x12410490493c764000000000000000000000000000) ∧
    ClosedState 116 238 (0x40080800000000000000000000000000, 0x92410490493c764000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 149
(br 144
(br 92 (br 141 (k 6 15 0x29c5a94a29d0254aec5dd43ae96a53a625eb4c25d6acb35212e9fa623d94ac5304bb274c950aa25bb0c558b1d35655dd3f54e2333) (k 6 15 0x4ccab30d6318662c9c7f326a895560aec59b4c274c324cb72cca7698d33f8b3b18c39f8ab30e4e2d4b3574a71dcc318253a0577051631529306ea7b3e4baccc35da66ff29e53cb5939a70b)) (br 98 (k 7 12 0x264c910b32d27a1855a3694a86a769927870a494ebb34ccb6091b49d5264d74948b1aedfe49ea616ea1917635ed87859a74f2529c852a85322531b143114555246d271dc8b34d92c31864995646cd53fcab57c538e24adce2333) (br 152 (k 5 10 0x17654bfd1b11ba6b04306a67f9570523682b345c5a155549534955493346d42d51aa7fa36e1) (br 158 (k 7 12 0x4a51122ae13249f8949ab11a187f4fd6e4a54d3fcbbd1e36a726649d3f4cd6e52d3f54e37490b55753364929294816698270b2c53977456ba44553998ff22b6dbc8cd268e135470de55d4cd96650b55753364952454b6c45824cdc28916d266e1295825a9114a59a4cdaa95) (br 80 (k 7 13 0x222354faa7764335052d4bd3554f552be9986d5d55f4ceaacb1aa54aaa9513346daa2be99d8593850bd35596c8de4555055ea2252952273615a8afa676166929455936d105455765f89999c82945432fd7a5496d244a52528db356a265892947fa371129729608a54559246dab49) (k 7 15 0x99224a96645a94abaa0a8a933aa9154145d1b4a52a4e13370a304b54a505252bd35469a9693a9e99b852a252c1334c93549a304e118249dc2952c8e12a4cd252c1354e22248893a7094a94b0470a52a92d4cd35452b24fb49))))))
(br 151
(br 141 (k 7 15 0x6f1dc8725cb692eab17c5ad24cf8434547b3392e13c975599f6cd9764ca75754762c67cc1a9dac53abab5dcd767317236e4b9575316b63bc94e2e6ba630731164d94f9f116bf1b84e9b26498a8b0eec2aac6498a8aa1c55917cf29c9e4a46294f113252ec314ed3) (br 105 (k 7 14 0x54c94a2b5b09326cb30fc4997ca7cf80e0fa8b45ca72791129d2f9309766e52a9d7c54d164d8b91265c9666f0fc9897ca7cf80e6bd172239f6ac8ba9f8f68cce18659a2cab29c9f630aed268a88afb7b) (k 8 15 0x1530c90faa6970c1d15533ff6e4a4c5cf862ca51516b314e52e67c6ca729713ce6c309767db25c9c2ab2be57d86a99314e6e6a18ff5f5435cef6bb05cef79f5d8b9a96bb29c9e03996b1d59d2d2f9304598c3b10ead90c530fc416daad9726f17d761fed785310e599fe3decdcf172635ef3e444e14c76ebb2789896e2fab6539724a53129cb74aa0a5faec5d94e4f1b831f311c43b2ba5a97eda4a45acc5c76d52a5a54d4c5722e6c8af3294c4b3adaeccf63)))
(br 102
(br 100 (k 3 6 0x948bda196e5cb4d1b) (br 108 (k 6 11 0x13253a2eab07354e369fa668b02dca7b19cca68e2add4c2a76b29a365bccd16444a54a52a4c57abb2c687a4f0b) (br 96 (k 6 12 0x8b93e8d99669ae4a95a4b4abe43d3fa785095a8b172a7b091bc38b92b6f261e7a8bca461d3f43e528d98757d4b64576b4aab4908b5d95329d9622d261028b698d346d324466731) (br 92 (k 5 12 0x972dc4cc994b8da8b89f25d4e35aac8ba4d0b1335ea7253a2e88b4c224970bf5acc52abb) (br 136 (k 7 15 0x4e66a1fc4b94a8ba48b222cdaa108da2d42771c4509e43e89ca528b2d47d50a0454d439485d9ab495a52950a548aa67170e26293132a569b4a54a93e2962e9907fd355f27e8dca51765899a2ec524d5649e16a9) (k 3 4 0x45d1b2ad0b))))))
(br 130
(br 112 (k 7 11 0x5553f4553d16a8b9171b241d096d6444fae7161872734d0f1a687cb54baf8b52ecd38ed842c669d34b339a7e0e6b34fe9615a44a2c8ba045aa2e699635ecb929e8a61e96b35dd24619275aa7e878cb64d156996b2d4a730d7731) (br 108 (k 6 12 0x322b9186c52bb3d0c5254b91c7022e48b9c4d0a9e9aa042a76316d0b30e2529b089fdad1b14c672dee22865bd8d0f52d3f0bb315164093f1b50d242cc8145c9f5ca2a9494d4a58a4551b4fe7b11) (br 136 (k 6 10 0x12912745d76991175da44d3081939a6878bb5765230cd38d9fec10c36093e2d4a7599a68bae45d982d5) (br 164 (k 3 4 0x4c5172f4d5) (k 7 15 0x153b4a0545186ff3542ec30d826990a992d4d54aa6a53ca74093e5eae4a29fe6a8b32ecbd5ca849893d2e4b515a5cb0cb1a1e9fd3d5d608bd13fa7985aeb050253d5d4484f9665eae52212b313145b5824084fb06ba5eae53218629d764b8972ee1e30e369fb054329)))))
(br 95
(br 141 (k 6 9 0x4daba574b9559cc1cd156c93a16b54d16335da7f330965c96e4587b455b2314b9398c55a8b9325152953ac3) (k 7 15 0x2ccab06a93b275ed6352d3f59936498c31f49d45d5673055c9c599573f5b8b318d0b33827a7ec324d0b49cf68b0a550c7b619fca5aa622c6a9b24eacc33966bda4e7324ed62cc4e9723fc987324c7fa22949b2b33d8889b2952a46cace86bb))
(br 158
(br 74
(k 7 13 0x1292944eb549a90b45e52c154446d826ad24949522a2b94a5495aaaa27ea8abb9954d291871b608bb45dab110ba988d218a59cc54930532525319a8878fe4b916a8b0c9b2a2bb2ce2230d5d45e52d9266b4a361ff3308b1cd871b549173fe96275a728f1b5162a46e4ee1)
(br 53
(br 92 (k 4 10 0xd3275275ba167f927b58bb3dacd17) (br 68 (k 2 3 0x8b27cb3) (br 152 (k 1 1 0xa7) (k 6 15 0x52492948d23c9326ab84c936488a52c11c29ca52889826c94ead099709924a582888e1444c136579568c12d4ad26db440a222d53f709116094e592523da3629d5a65))))
(br 67
(k 7 14 0x8d93ee1444d532443e864fed6304c98da9c385766493470992608c156a63b51c250986648891f583910e631a16498c16185dd0d6b1ed664f94b8bae44ccce30d530ab2e4d53ff0f334fed61fe30f1e5cd8d834cd7b4fd4b54c9f8dd245da96324e14588b2ee2e2cd3ecb)
(br 39 (k 7 15 0x22c4592ea92ac9f1a6559dd3114298acc893144b894d0d6b1ed6640a2e4fae444539386862a48b8da9c16661e1d2d4fed60c56194e8b1c26a98a5caac9f8dd248b87f13f5ad53a6956971872ecc18daa67fa2c45c3e22b483e97349445c23166294b2c5383db0ca745a2e4f9114ecff59a1646c8b69951284c1183294c4e10d5c3c459679) (br 32 (k 7 12 0x11b42c9326c69a2d171922ecad708791b58226256b85392ba61a2f2954b2c1b3611b264ce4b0c44fa98ed46a982304e145ca91826ccc54e304c9364ca19311365694e4549766a9b3293ee4460a2235489709294d5b22223c9f4b22d4c1364c9354a945c795095b491b29486c9c2c0c450b3fd664fd0234c7f28abb4ee2eb9) (br 25 (k 6 10 0x236a4b4cb92accb0ce4fd6b52d2e265762dda6b305d3e8ce968a11d8d92b49a266b769c9fdad4e304c9385968b1159998f3269717) (br 18 (k 7 14 0xb3304d532434dc24a565444c1356daa12629492932b2c3392d142bb4fed6306a5a849f8d8d52d597491152d5554ecd370929609296c9f46a9114a59621eafc4692c5067508a1264924a61e5ba764ed3e1a6a14ee2eb916e5495a5a9826a98a2b4b5304c518a44b254e1f531da8c135464982a7c89114c4c1385964a4c936511a48ab2167facc9f45d7279) (br 11 (k 8 14 0x55a2c932244d27c445493eacc5a9aa1f5824fdc2a70813fc9d64917949aa324a5275c23849acb1827089a444be102e132529659945293331126539121f489215522147b2c9a94ecb7318da24ca72dd3b408bb4ee2e276974fae4888c2608a99893b4c50f2dd721925cc45694c59632569a4b1429dc2608d930436b851230c44acc60986a72c82d5c26a9b2309827d32a62224a91b48145c9f5c881304b93655a22cb945d8a79) (br 60 (k 7 13 0x8da1f635cd5308b54d973334c69e227facc3f9a7170ff57d175ce6615d61a66a1e1c9f5ce369388ac453b4a53923665a2e1f831318d9697fa8e22e2f4b1264fa16699668b9113849f4cd1765870d85312665ab16b9da8e1305312ba8bae72215270ca470ce47fc454fbb) (br 221 (k 7 13 0xa94d6c2e15a53922f2912655a164fa2e69888a53a943d3b19cb7ecae49f8ff46e22b4889948d59c89fa1e8d8f7114e45a9332927d175ce44386529c9773fe224ee63b510258d95384b1aa7813fe22b48c5988afd759545e52cb) (k 7 15 0x1695da7f4914788a5222b634cd53a4c6c8da9c619ec30ed6a9e9cb5a36b90859ff6334d53a6a52cb10b54cffb59533fd96b305d9576b32e6669c5ca1aa61662a98245c44a48ff17999112230fb18a1c45479f947939532a7650b936579526234d2aab4d1d2927e37832bac39691c34d27dfe4c68e2a7455b62f4b)))))))))))
(br 165
(br 74 (br 108 (k 3 5 0xa3b0cb328e94c6d43) (k 7 15 0xc52b4b50b78e8894c499526526aae4bd065d34d57f85a9026aae561316521965a97262b6a6ad859d0c52d6525c9fe6acc63a1aaff4765a8a84751a474b55caa729a4b040a934f13612c3694c469abf498e88b96ab916b31526525e62ae1)) (br 53 (k 5 11 0x34cbb1274fe3aa6aa6a39feb721e4b9267b131d396e2cd82671a71b) (br 46 (k 6 11 0xd55c8c162ca5154b4d94e496a72e129a7091b3fe52a38d38ecc43863a5265a126b9182c594861c76624a67287) (br 39 (k 6 12 0x102258f2e116669b24d904bc78e1be8b334d93292534d23753186558c3438cb64c5c61976ff0f747) (br 32 (k 6 11 0x182a49b29ca849cab44e41db095a4a5533fd172b4a1a4ae42a4c194a72c50b360871225c26ccc4b0a9264a6263cc943d1b948e14a69aa98bb2accb7f81f1cc671fe2e87) (br 25 (k 6 12 0x384d9b4f2923b5f2534d54c5c93eff18264c5c9891b6cda79492938539b28a1c76be4c529a6aa632dfe4c4b9a3833b4c7f22e2e79) (k 7 15 0xf6b909649b8459b24499928788163c4b3263729262326529cd3463e37531968dbfc458b63988b338ff170b5599560c9afb2da72dd8631f3158e362c2c897160d7da4ca4d938494afb318e93126262ca539a68a4b1ed3b3f1ba98c332c98aa71b7f88eca4e14c68e06e33b4c5b1fc65a2e2e79)))))))
(k 7 13 0x1864ca5ab92945ca2e172bb4c9424eb54bd23a6aac219dfe43e528ab04949324497245489295524592208b61aa52e58c3d8a94bb0d53113335a8c55cc87a675362c9fca4524c399bfd8214e8baa49992685b05ab1113240a8a3fd4798aa2312b4a5b492d250b43319a861cc4b3304b93162234ec327d5d45e52d9))))))))
(br 139
(br 133
(br 105 (k 7 13 0x27c0e63bd2d875fd662b4a5498a55599c530a53054da589dd2e9e16635d2e6e2769568c27b4b62e9abba9e9dae460cdf767b13e13b1badeb362d214142e69b8dd666b3d9454b53b4dca7932d2bb982254cd416decf93757f26515555454d4ef0ecb) (k 7 15 0x5a95264982675988649aa7a714c314a639e4c4ea7aa985999e6f6b1374b6d6afaa619c7f67c5e9b2a69355298213d9f431052786e3f9ec9ca869adaec624c732cd430e6a9b1763c994368d9314c930e20ed8b5c92a41d8f0e2d6bfd8c96a775310982a962e6424d53b4aacede1219ed4da358ef6bb))
(br 105
(br 157
(k 7 11 0x13d4d51529697a74326c2336fa524c54f66e5597330d4f27f6129f494f57321095a48ca564a5d35b33267a2e5499aa3a8ab644e8cd5c862d864228db3392924be7aaa93d47539b093da985249982a72ad13a95a291d455219b8831fcc329d72e1)
(br 153
(br 151 (k 4 6 0x116c12deb1ae69ed34a2ae6b795715) (k 6 15 0x2ecb31b2ab11659888e0db324c4fa8b5332866b04b34fd02126c93053a2cd7255b2c20d963f1454df06d9956530a765966bdaee2d9775d893294b355a7f430b3304b5334b96584313eb3a5956a3))
(br 161
(br 159 (k 6 14 0x13928cc5b3670a6c6c8cdc5b36ab17256582649b270a0a9ca7a8eada4a58bc38a7a7d2c2ccbe0b69f1cc8328c9e1cd4ecb) (br 89 (k 5 9 0x17cbb1b244992659365d8dc1f2965dac6559b267) (br 96 (k 5 12 0x27ca30f6379263b94ed58fec9b0ebb08124d59326529784f9ee6f4b09f29d4b28c9e33b0ecb) (k 7 15 0xbb2d5c26ca04bd1c266a542f889364bb2ac5f33ac665d3753d632784dd2cbb3f8bb17f0e112e1364f7692529c92f52e4c14655a949e26c09ebb3d93649946a514b6333852aecff770aee1d56cd8f61056cb56772f576659374f6964bf274d))))
(br 177 (k 6 13 0x62d7b4fc4da9f2f64ca313f5ca6e142c13349f972c95189cd54c529ab99798b25e0dca31cd66d18a6c5849ca66e7b316298ac97aef274b) (br 185 (k 5 10 0x17b4fc8a97928d939c8a6a7361614c5948c52e5795565e2da7b28e7e212a7a8e7b4b) (br 189 (k 5 8 0x22b391473f0ab65946b2cf4b2cdc62cbc979454f54a4f545177374bd8232e7f53) (br 193 (k 6 14 0x9ea429bb2c65cfd8b15ab798a5a572474b78ceb328cc1454b0aa7939b85c98b39a28649b25cb26b3305159798729eb0b0462e156994890a725cb2d939f89b18261566b4a2a9fb2c62972519ee7b4b) (br 197 (k 5 14 0x9ba8a27e7ed5b2c670a982f4994e4f8f6c15a54d454a9cfd964dca6cb74e4b53f4df274b) (k 7 15 0x13d5fc65936a304f5d9572f15d5bd9b65cfc9fb465f4c95653f159448a8d65095b55a28cee22b3966d2d4fd75a7e8c5594a6093d8aa7fb3b78dd8ff9730ad5a2bb30a797e6d8f17297a53a3af89d534b94f54529b291973fc38cdb66d5b46671fc94a7b6f4fea74b12d515374fd96109cf92db6a8a3fa7f531619c9729793ea9a521ec534a4ff5f28a5ca9a5e6529fe1e9793)))))))))
(br 101
(br 93
(k 7 13 0x94887457661bd294df265bc7b53acc49a8c4f6debdabe19f093046ac449eb86d6305150decfd984733c6f49ccc59a6e51911386675b12199a22a28e196867db5999e95994d4c99aa627b5368d4b2deb34ce42386733b15b1c2669825ed2ca33389ea0c8728d4b19eb4a9fcf14e51a97b7278a593f264253b4e54bc3820f0f6b24e6743)
(br 69 (br 153 (k 6 12 0xa928c4498ac1334255523254666d145aa125e99a60a42304762d4921263799cbde7ccf17a4f2bcdc4a98a3167a2546b448e156a745496a5e99a73) (br 81 (k 4 8 0x19220b094a49f568a53256b4b296cd) (k 7 15 0xb354c9b98a9f8cd062ca537c1a7ec1183534993f0dc8629250a7b533984f5394a72e4f539afe0d930dd3f598cf314c111c870a54e98a6793c3705f159373f61d2c274c362d45a5e1c306c1334c554e977b))) (br 81 (br 153 (k 5 9 0x9eb0f110812755a425514ee7a50b244993e27ae488a421134984972d51124994ecd) (br 183 (k 4 7 0x5844fd02ad92a21d6624d3f4b) (br 157 (k 3 3 0x27b2117339) (k 7 15 0x23b8353c2b53d5854f64c3e55f2c324b9304949d4294d521c9f9fb37060b394a6e9fe0f261669fb24cd3070e19ebf4b172568aba5deca48a5a049d3559227e89275726698288dac4fd2d848a49734b94a235b2c29e864982cf36f934fe9753)))) (k 5 8 0x2ac936a4cd139a5ab290d8466e145c8e1485116096a485116a99b3d))))
(br 97 (k 7 11 0x14c81c9afe1829edbdb797aec4f5b264a8c3d9473f04ba586cd2cf64d816e969db04c9296559373f518ab3994f64c7f0ffb720a4e6978730ecf5dd0c6dd762ecfe6dcc5b06b1ae79f5bc5fa7ad59ce5e2ec731f871284b9159adae6d5a9645a76c113a5cb254733) (br 153 (br 85 (k 5 11 0x3549d2ded922c04e40a242994617a9456b3cc3c55b22c65519c8b888a350e4233e12bb) (br 81 (k 7 13 0x4099309486967506bb58d52d8c75128456972a59435b13a5a99e5fa2c908c92e49fcb8c73b095284ad40888b666e1d8c152ce64e8a52fc4c94ac15c96a2e5456683052d4ed13494f444a7a5fae5aabb) (br 93 (br 161 (k 5 11 0x223094e462aaac2955cb921b0a7a812421aab3536123f2fa9b9724eab55d0cedb841ae70ed9) (k 7 15 0x10611926c1454cf14eb3276a89094452a20c33d064f21c5b6d68aacc59a2a6b9e8c1454e1a58832cd5d1ae421728acf4954877667095ad94b27a96a235315b7098262a76d63f1776ed5f6be6e6a94c5f99aa58cd2fcc52b4a79308ae5d85172ad2aa8acf4ce354ad6153d27bb765c9e314ad614b5d24a9d553dcf8aad34a4e4c88d6d85166ad4f6df2f)) (k 5 9 0x15260ab24b1726c9ac56a6ec38d910ec1324cf33b2626f6b4eca6067cbabf535165e8b)))) (k 6 10 0x2973d5845c95a9ea9f490a9304d5a496d5c94b62a7b2112f52ccd27572316433902b65f6fc9b4628a8ac1521b19214f6a60c6b1b6e5393d9361e86e1))))))
(br 144
(br 98
(br 153 (k 6 10 0x3552f2e6565739dc6c22cd527eab2ef1b508c32ec45b2d6a0cf4fd571b2a6536becb328d52e5931113e2da962231b559262e4bbd4d7b5d986ff) (k 8 15 0x27c1e54aa9324528814a4bd5091b42ccb24c49a955234d928b116659a66f19650840aac9f5c95254d4342cd3648b93250b88ad4458549435d26c41a861735da9aee362e42a4c15d8ab5ed1b4594b4b8d554e4f5d8588b27c4fcfd31304509922ecab4f5735d6982febb1b0e74b17f4324c2ec9722d27aec2c616bad3d1a64324a64d91b0c9bd8c6d30d32ae168da2c859a69fae85499e4eee75dd1a9c18d52609a646c7f156498c94f9364ab4d4e34d27378cb1734fd071b458539371b17253b4d320a9111a1ae6b98da4eab22ccb098bfd3e6593655b4d6b87286a9a76182bb16e3db0eb1a2c9750cb1a874b858b907727e96b1aa6ff34e65c2c285ff1569d3c2f52907fe1eb2a694a94929565a92ff46a98da2a828584823bc1498ac31b4f5721a3549165fc6d15648bb27a2a67e97c6cd354e22c3))
(br 92
(br 95
(k 4 5 0x4ea8c2a636bb30c5da370b)
(br 158
(br 79 (k 4 9 0x1514eccd275471b24c84b2d0b) (br 89 (k 4 6 0x2ecd33fd4b30e93c2c8899309) (k 7 15 0x26f1b52c5594f0b2c6b79122177713d824269a42d099891b6793b42d31534cf2cd4c858cd384c9a99b4a18974c4cfa998c46d0bbb91b678c94d6d37b061ddd6d8da133f19a5599e4e8952d49d69976176c13258624cb7859dc4a93330ca72d5c250850ad4a76a8cb42d9aa9)))
(br 167
(k 6 12 0x9aa62cb4fc5353f274cf659865dd0c19dfe8899733098b2cd382a5e998699dc9f7fd2c5da96658bb275a614ed382cec65b4e52d87a196f0b)
(br 176
(k 6 11 0x2bea18bb85883525758d83faf47d444c969c24a5a7ea9a36699959dad45e9921468daedfe8488988ccc30a5242d664490b46d525e93ea712a598ee2747734c7f5e992c3)
(br 185
(br 32 (k 5 9 0x1aab32f49fa5460a7e651a69993f8da175517a2d52a23779574b54249fcceaa892ba9caa391) (br 50 (k 5 8 0x2ac34e966b1ecbb09d5195663d535dc6c8db0e82cec2dd1b50ef250e130b) (br 23 (k 4 6 0x2973354c5197655c6cb6a6661cec8496f0b) (k 7 15 0x52aec69a4c9d42c444a7425a64466616aa964e36426161465d927936b4a9e09092d75289326416d2bba7e42d3330eab9d129a6aa2aea739111b42d8254d1b4ceee34d0b46ed29fde442cc24d6a2425334490b46d33bccc42ee368589db6895594a54d4aeaf3051e4b5325122f45aa0b6dd497716a3cb04aeacb694ff3a424c329a6acce621d))))
(br 50 (k 5 8 0x574b54cc5ec245ede4aea122375550e660a944b057733ef2575094ce6397) (br 32 (k 5 8 0x554355665e8b5176859dd2a46d5d424c34ceab9705aacd8f54c619a64ed66859df2f49) (br 221 (k 7 12 0xae96a99a125ed545aa1299e74b489f3e885d0d3352d2a25ed332cc346d33aa8b542533236999dc1dce93952c85a968da6755c889993c5bacc9f0d38da167723699e749ca97912a699e2d3b17e5ca691b4ceaabf99dbc90b46d1331) (br 203 (k 8 15 0x4989c2957665895294c95193c4a9b4a92f4ae96a3fd4b99a12b326685a7c2ed33a5a863d8d32dca98f6a31763097a67b0e362ecc34ccff9d8b5859dca99334190959899a1642d6633c76d1db59d3b953276a9a16999df1629309576fe2768da16775ed53a184ada4a9a177733cb32f6f224c85a0cd1a2461e3c85ace621d09e369525e90b4ed664f8d330c9f216b31863b74cb499f8b2168d8c31d933d191b42cd36a59dc59796d4b30c26b98f6428e369da16699c4ee2f) (k 4 7 0x52579223331666499abc952b520a8897b09))))))))))
(br 152
(k 8 15 0x13b42dfe8d94b4d12a32d3b1d5fe9bc14456b244cd42651229f6952482a65395d97e5a48ad654927685a3653a66891129ba3699608859d4852948d987354555212da6a54850ab69c1612bd23699986328cb30ca9b4d0b4cd1b5087fa8e40b3a89112652542a655a244d69a17055c6120894ca2b5929452d342ccc3266969da17052168dcd582b511b2ad32455895e8bd456b223685aa66a2a655c2ca9956d34ee0acd099aed2a1469fa3699de44ab42754f5155492746d334ed324cc9696b1b14e5996b0b6090b14f1b1fe49ccd42d50612044c8d2754556a5297a6091b4cc29d529719e8aa663f94eb522a4994ed34a885a377929d4f237333287fccc52d337fd3d12e1)
(br 158
(br 74
(k 6 13 0x6597e46d6ea934cca8813847594ae2142b4ca69a46da5556229a896c6c652054ac1179525c2b50ff4a532228ea4094a9a85a9431b32c8dc2e22cd0f24093246d82555c2d5)
(br 68 (k 7 10 0x1d555166b54548a96b110b55572b35116248bf2a54a3066a264a12d53594b3499aba60845c6d0b1dd6a5f88529566c90a9274ca9a8a98a8a93a9322759222c7f065c8ad296aec32d1b1e52d99aa54ae1) (br 50 (k 6 13 0x16e4f956a92748506598333575529ca942ca649ca1254ad46592669a1659b2464b54cd1324f89d455925290a2656a324812959a32d1b42daaa1) (br 44 (k 5 12 0xa2148aa8a8f296b042049f70ad429d8649a16599a6c933464b545290a5a8bb669aaa1) (br 38 (k 5 10 0x304b5334d50cb549824094e59882a4b24215156496a4559a2cdaaa1) (br 32 (k 6 13 0x25aa513a4c96654b2484952b511b274734a5168a8da3b952c133432566318eed508b6093a409524296a2d4c1324a9668b31dc66aa5aaa1) (br 26 (k 6 11 0xfb35142a522a498a5538499f666a789d6548511612c90a727592b510b46c7727d4260952d51422858254b34148a535692e1) (br 20 (k 5 8 0x16ae12649f885a6b24d50775a8da548aac1454455925a8a9609aaa1) (k 8 15 0x81424992aa96aa41a4b31e58240952b5334d510b3a88a46c9d529aac915269855608a72ed6a8a99a6ad8422c9f608855496a116a54d52932477204a96688ab2d1b42daaa11525a99a6a8d5648b5334d5324a7c884a4eec1356c2051424dccb52442a6a66a2a52a85922d4a527481608a1304a96a8b5324c1294a95e45d2fdc21121288852b2515548c94556a669aa0ea69902c93045533460ad515356922d4cd356f2166a51d4552748518c77204a92d4205762b8c24994e3b952cd0a5599523bb55421d)))))))))
(br 80
(br 164 (k 7 14 0x52a2a9492abb2fc8494a27f6d2fc4db2aaa829658aaf4555155ea224aaa4528b2da4b34fc8dd3529415152daa55ead4348ff4dd32c49655291b42e22254cd94b04446aac291b52a2ac914f26d968da16d5) (br 182 (k 6 11 0x554ba8ff42eaa5553f82af511182a52a47fa52a694a8284e5fe85af6aab5102829894e54a88a2a2ca8ad3505aab343fd1142eaa5353f3290b42b0a52a2ac9) (br 188 (k 5 10 0x58482a224cb34a514a8292a66aaa4cad4a928685a662fa8aa7e695c499aaaf485a36d5) (br 194 (k 5 10 0x2fc416c2c11129c982a52a44149966ad42750baa90b9a99a4294a8ab2499a7685a36d5) (br 200 (k 6 11 0x4142d204a53044294ac9212bd3549987141575a7aba306128a99494a66cca129511142d9242d5221799217694c915446724161355) (k 8 15 0x146889948da777f0cabf9c48317a5994a295829fad28ab2caea1299cdc8496a54915669aa9527e46d0b64885b2512548c92d4bd336d2455119c91141613551095391b42efe4a8649aa8317a6aa54ee4d864d4cd5a78c35f93b46c549665299a6a91b60a7e8314ba7986c3d7c84a733308dca56584a0ac0a22529ab75456c3b517a49982649aa454fa4493bbf8c1659094ce6e6ac6aa8d111829fb2c8da777f4dd15328c13548da9699a16a729699b2c99cdeaba9))))))
(br 164 (br 62 (k 6 13 0x17669929a7ac25fb05052d460b54cd09d2a54a14daaa5a949d4291e5828a96a6687513ab52959289) (br 56 (k 5 8 0x17ed530c5fad4cd2f4a79293b97ec11328896a848e14a582254a93059a89) (br 44 (k 5 14 0x99334b517ee113a5fac2c1019a8113636b52951564a224a9523251160854a94c1325c289) (br 38 (k 6 9 0x304bd354e117a70a6c3063685986bf1a685d3c60a2254899305112ad6a25505709920bd6096ad32ed9a89) (br 32 (k 6 12 0x5a99b654b41d57a2a93b7513a85a2270c15150408ee59ad515649522d45d1b4cd609c3850a92f63699a175513235509565296096a35529668a79aab0a52c15e88926cbf53dc295) (br 26 (k 5 10 0xd53845e99a70d3c60d84669c29b0a7352b51d495849114a58253d337099a2ab3314a8ad3d9289) (k 7 15 0x1936d0a9264cd326dab51547093264a22a516d5e93a52dd42946db6aea2af344dd3f5e8ea08abd5a93a889c305267150b545592548409663bad45d1b4cd609c3851a98da96a9a1699905c291b42cb55fd546096a5e99a6a94b4ed0b2164721677a7894b06c213240a2294b04a52a482b8452afa94b3512334c32d482a9abd16adfb0ea7b8536146a9a671b2cd0b30d7e95))))))) (k 6 13 0x54d4b69a6622c834ccd330e36414e122ca954596c142c42dc2b50c18491b4cd524cb5442daabea9a9ab348d8424090b70932bd)))))))
(br 154
(br 152
(br 133 (k 6 14 0x14ecd2f48da1e43e9e2b3a56e45fa84ace45375a6ba27cb3538d35ab049e97e2d4a734d9b111664f97a53ae42d68da2d2a5f99ad9) (k 7 15 0xc34fc41566a985dc56c6166bb87a7e14a4fb045caf49eb84d9698b79615beb30f4545d9aca34f50561cec58da30bd41a93531826ca8ed62c775196575255318266a8cd35a8730e665e8c9f4fc8327e45a8cd35383296e4296a952b4d32eca10aca5506a4a5ec119e5f94eb91424bc8b3997d7094ad90b92b6b2c897d2b65e5faf5871b))
(br 158
(br 74 (k 7 12 0xcd88986b91112859aa914a16a41c6d0b4cd7244a9229f3b1871b29f0b50e52c10acc54ff99a8620ab48f68ab0cb54ce3646c6194e971cd1569b8430e7654ca70e6305c24db0e361c2c35ad5d53e8636a8d55470a8450b4a70d2666d9) (k 7 15 0xa495361aba53c6c4a4e1a18a361aa6cb0cb7099a6099232eb26ca93330ffa98e1bdcec5d98264a4ea4c2c136b58d94e1c2aab2e66364e12d4a11f5a685a7c8886194e4fca58226661c6d0b34d534dc6598669ca55110b54a9f116491b5cd5330cd37093323699986a96ca2c29cb953cb5354c938676544e1445965ced6619490cb356b2e12a655c44ff9986cc4456666e14a68649e16b3))
(br 164
(br 74 (br 112 (k 5 7 0x5fa5f3349c284c16189b5aa671b13326d4f3094f4b8e6d3) (k 6 15 0x5a986a797e66b04a7ae48d96685a9e25a87dd5ad6852f33496aab592046f9993328cd32cd4e1cd6124ebf26d4f61b6419f3324f1b669ab11)) (br 92 (k 5 7 0xa34bcbf3344158653af465a7c82a5e4152fa7ac2b3) (k 8 15 0x1ab352f17b052169bafc1d03b5fd54146c9364e1ac93346e5e196a9668858a57e82ab48299a4557e325112b282b855a4d1764ccd353e5e8297e414cd22abf26830481649c3593352f4155a5903a1dc9b1a88aafd4f26905aa88a94b592b2bf2372f414cd569c42fe524bcbf415c22fd926a99a4f9f428e66a9851ccd0645a7649936384d52d55665a1628cbf4bd055991b1b2cd23b2f2fd055e91b42c386b25f99b331a685d3ca74153e89)))
(br 170
(k 6 13 0x9fa4f050d3538d1a549fae55b99a9e4cd4f61850d6f659a695276a1c1456e66ff708e164d64217052d32f6cd442e4c9386b219a5fae72297ce412b2f27d058d99669a1711)
(br 92 (br 200 (k 6 13 0x8dca5692375113f4a93f114e423a954eb6ad0acaa889d6860a5f8a1abe85e1ca9d3e529c8894a62361) (br 206 (k 6 13 0x216b32049f2f422333574de1b288e957d4b5863e8e14fd6a9517988a726c992a3176a1a16bf2526c8b5444b3205c24f97b0513350eb6d0a372f) (br 212 (k 5 6 0x3851119685a7c325468293397acc4152f6194ebd) (br 218 (k 5 10 0x42c9994ecd09d618fa539024f8a71f65288c144cd435997b2f) (br 224 (k 6 10 0xc329c8d92665a7cb094614e619960a25b3350e5eb314332cb097e569971b4ed8625b59545119982bca469b856a95) (br 176 (k 6 14 0x13b43c16b1b4eb42448c361d5d53d0b94aa21bcacb0db288a5488929324d9aca8c33d865da16bf12a5eb3409d70b0cb51f52a4f97b05) (k 6 15 0x10f2dc4497e5689f2cf024897a416e270ca4c95a470b64999968da1664d4432d0b4a9054bd671125f39))))))) (k 7 13 0x1525eb345997b052668da169bafc3044594e51afe9bb64e1ac8cb196a9668b3334bd4460a46cbd4dd7ead14f20abaca9222a99a266a7d64cd6c9052fccd1223e96a5e9aa66ca46950929548a94a48936450c159f6445aa0b59286bf708e1354893662295))))))
(br 159
(br 89
(k 7 12 0x17d4a4c1cde3a325151125d69e56c7676a9b2d110b953d612b53d8885192a8953cad8e88e9591749382a22972970f61d0c4c5298294f5763a29682ab35d172b783f4f9d84ac7494c168641531a995388b4c366625c8bf28eaa2acd297e56d6ec9e6c4c70ebe9599bdac576d7778890fa9854ed655c469a263154767733)
(br 84
(br 141 (br 157 (k 5 12 0xc5c2ae6b0ca4d9324e115a57652b0d254d514989c315) (br 163 (br 169 (k 3 4 0x4f55517994da57d) (k 6 15 0xcb2522b5a9c18aeb2dc326d8b5567aa597e307875f7a6c3129454d92aac2ad311c1a8c575655558639a97b322a88e8c4a50952d8793)) (br 166 (k 6 11 0x5cd4330d77193531939b0c3629595c8bbad6c1e1d375cd099e8b5a875949e920a3c3ddd27426ab11) (br 169 (k 5 12 0x66cc44399265cf41150f2dd5952d6921cc9ae8c9bc95952e1329) (br 172 (k 6 10 0xaaa6e30cf44d986a74546a9c2892d6aa9864db64b593d21d86335964db148790615a4da7a5fe0c45892dfa1f9b618c3b35695f68729) (k 7 15 0x354b92fd61a2a635d4cd090c55b6baa195da29739e90fa484c54661d76960bfc1d754bb4ac3292ab9b0b99875d5165244575b4aab771022b4c5648c35b9554a45697262ac34528aaeaaa4dddd2788d94a4a7b6b)))))) (k 7 15 0x424668b964d6b2ad4661c754754c618a138465b063a2ac518f2b098a6687f3254d1475529b0f9eb2e23432b29ca96668e18a8a29aa55a8cc59974b3363b3b0a34586cc44a3558e11465ad0f9e99a16b5654d9bb0f3d1879e9954f2b706a9c45964767733))
(br 94 (k 7 11 0x5c9368354c54e1294d0c8ea5217256ca5154c6365ad1b5bc871614c63759253059db0c8eccc46d6f18a5cd648ed0cf238445ca4a126461932b93652a668c3264c14c4b582b4c4c52951cf24ecb5439290caa12e5094a91d4a4b9ba99acb) (br 101 (k 5 9 0x8ea2270a2c8eac6a1a22a9d3c445a6a1926a723a5accd2ad5388ccc66a52147434ce3b09) (br 153 (k 4 8 0xab2e62e4a4ae36b51aa650ccd28cab69c451d) (br 105 (k 6 13 0xa1b0511384cd3243151d94a928a91d525c25256354e223159222298c6d63157435cd53d1ad4988b588a2a8ede4132539931b4165298a722adb246c8b2ae235d2524a5619dac6a1aa74f) (br 77 (k 2 2 0xb50e6cd) (br 81 (br 90 (k 2 3 0xb932575) (k 5 15 0x212d4a7638b04ab2dca53342fd326696ed932466a76b92b43195a98a2c5c9aa7d)) (k 4 7 0x22270dcc9d3647093a6cd0c83)))))))))
(br 164
(br 94
(br 95
(k 5 7 0x1fd431362d6a6a1956274b561c6c97966618ff33)
(br 130
(k 6 15 0xada998615aada37515c5a6153515776343ccd30c51ea6d398a86122892e5792765a1025bc2d3133d1b9bc2466ca448a2a174994a895388911a69dd85125c572d9)
(br 102
(k 4 9 0x1158da66699968921264a8484a526ca54b9)
(br 151
(k 6 14 0x2b461cec11ab49368b2cd53a599321353bd87fa134bada869db4c0a64d95b092d6a6515294b49b2b586424b530c9b69c6ccb856c270a17669c24c3a7a7333)
(br 165
(br 74 (k 5 10 0x1596ccc5154746952d2d583292844e9b2b92522d63ae117185abeac92d4de3b09) (br 53 (k 4 8 0x859a6a9a6689099425a64a6a661a66ad1aab9) (br 46 (k 4 7 0x9899270a733b15329966a1c2c5c98b29) (k 8 15 0x10b4a53b32c7350c2961665acd330eec31426297229515354c544875454c5166d92a55a790999a68b1664fa1c599a7a9448c334d5a30e9e170d9b0aa2289094a58270896ab662325094a5423258a5c8945993e458ee2da89315851125c98b6116665a6661d3c449426294c60a125c8b36cab4f23303a269424544cd663ba250e21e62224352c844a1ce24548754d5a5c9041a7312cd451b3159daa61a6a1912798e90f1871b3fe5210e8965d6153e164f))))
(br 67 (k 5 9 0x1773b32cbdac70b21254d43426b31b1664c4cb2e545325399dccc5663783) (br 74 (br 193 (k 4 5 0x5bc974549d96685c9c8aa1333) (br 200 (k 5 8 0x42d1d4ed2922a8ea52892b294d849da3a85a534f1156ca129b) (br 207 (k 4 4 0x2531b25a94c2c3b95b33) (br 214 (k 5 10 0x2c3294b4a3c251512960ac28aa3a98a125c9c359) (k 7 15 0x13656a9f3b42d472f2c3ca4949732d29aa3c25152628aa3a46d43949315c94784945425c3592b2a89c2266b7a2b59b093342e9e116d32ccc34cd5a171a68d9592e5534ee666b0a1b4c73b7b0e1cc8b456c6939531dc8926cad65e364ee67d7276276c3213538d97d4a6162dd1b4ee67c9))))) (k 4 7 0x1ab29475153050922b31))))))))
(br 79
(k 7 14 0x28d27286418c9365461cc7f4d8a350d0929d971b05320ca31ce2245a6e9d85199b1165ccc3c88b20c9b4397f0b24e14655bfd11998e60c9a5a5e1620a8ea66d94e52928482c25112d425c734a86614c9ee1325a6b3)
(br 74
(br 89 (k 7 13 0x1feb0d349d20484a771d13ba78a1ae94e61ca443e6643e17110ab529029784eb4ccf2fcc382a52d914e4ead44e91d4a5a544a7ab09296cae42d5a361d09136d19cda632d0b04dd3d0255a12d34b8bf9970b30d434ee4e44666e1296425314f4bec46669d853aec84c9e16d5) (br 133 (k 5 11 0xcb136459cc5fa1ea5d0c2ec972accb279227f89b32c97c1a868314e93) (k 7 15 0x4589b3995b558aba18c13549926d0644529424ad2d4b935494b65471b24c2dd06a18d9355461164993252c4488b04d5365773313a5696e4a473454ff5854f2b43993b3d608b6b32c19fec15c96a26529385b229427b1b889b25d11b889b29962b0ca3a6ea9a124a6864a4e19d851a2d7b54cff4ee9627a4491656c4666cb)))
(br 69
(br 89 (k 7 12 0x2ec4cc814a576ad10550a747f9564ea943a94aa915a444ad1c531224ea8ab045390b61d2758cc315a98942d34cdc244ad44ed29415536994b21d052fe1661a66d92664f5154752f408a11c4bf1d8b5948a742dfec9) (k 7 15 0xe65ad09a987d27a5f89238b14a12b58668c6356c8327a5a9c2c355915294b5364c951c6c648e15595b28cb727a56cbc8361ccc4d8a9c6d7b4ce5e2b5a326d0e25f335faec9996a266569433d648ff47696709336688a94ac12d4c951b2c4389b24c839e97f0b))
(br 89
(br 106 (k 6 10 0x4ba252720aa9a7a94d2c4c5293057693cec5f512c297e1776b5ed3b56dfe8a8bf27a5f97d28eb3874de23330a61f8cea183d94f4b173051823eafd3d5d8a7d2cbf4f64f0b) (br 100 (k 6 10 0x216d34cc5fd0b9ea5e5163a8aa0442d022ab0aa2ca429d6aa29271b54a51ae499a164555942da6ff) (br 108 (k 5 10 0xb92b429553a78829f4adae8a514d4e84b4c554a5a590e2e60a5fc2c4f61e39b0cac946979c333) (br 92 (k 5 6 0x13a53ad4555542d67a978bb25d0e34d632ee0ae1) (k 7 15 0x9d3a84eab68a2fd422754a21253af30b4ee0abb49c2ed5a8298654a5c2672f2955a98ab29e94229ead82b4c988e20e6949fe8d1452d284fa5693a18699a128d4b4794f488a8531a2889275852b4bfaaa2ac10c3949328882fe16bb58d2730c9dccc9ea6250b4dc2b5)))))
(br 133 (k 5 6 0x43c871274b09e7f94ec1cf4558755f4b7418c6bf) (br 101 (k 6 10 0x9ca534352c9e93d3353b474ff27dec271114b666b5a9e7f91138613530a9cf4a3336361aaa33368663) (br 97 (k 6 13 0x28d2f2fc2629edad3342636a5a869dd4c8da869da2a6311b28d3b978a34bd5a5fa9fa305ba5b473fe7a46d7e46e5e46e978f) (k 7 15 0xa198c531324bcff51d3bbd8b529c99425a33187f364eea30c12e4b784ad75319e4d9cc29d46832a618d932774316a35613538daec1726698a70ad43ea646ac2636ab24c314bf29a862d697a777b2b7531dd462ace643c3ba8c63418add4d7b21e51a7a5fc449c9c33b2129ea7288cbd7733)))))))))
(br 94 (br 184 (k 7 15 0x2c28aab430db2b9314848b9364a9a593346eb246e5e5fcc463d0b98a0a64d541791e487a5bfca5a372f2fd470a9384b52e6970b98aa24c551828989735d2f2a3b0d4f2d65228e99d841b34b4aa0b3125ac8ac298ae61353) (br 189 (k 4 6 0xb0aa30918aaaac3394543865a2c25ccb61353) (br 194 (br 98 (k 5 12 0x48d7452d5998a0a948ac97f31414814a551aeb65390bf4bebaa1216c9) (k 7 15 0xa9426526ca736114f12abc94782ab652a6a8b535546a8acb4d2758c69c6cbcccca599a8eb2b0b6089bac27fa533b29a94a9f0b6c92f2965faeb29356121163f9fe4b859d7d974b30c61cec60a0a26da332e9661a77630c35d889254cd2f27fc16124a542709b2d30b732e1661c9c3652961ad6ae841a24ad256131b2125fccea731)) (br 199 (k 7 13 0x52cbf98a4ea388349e6e9cc2cc3296acb4c26e659727320cc398a2b1b212a8a734314f1095754fb6ab652a6869cdd4353ec2628c353cb93165aaa9092ccad0cbb1b0625e965fc2cc3084ad72a6a98aa2c6e6353) (br 169 (k 7 15 0x30485d85511612fd86ae97d58ed69991b19661936b9d2c4eedea5a372f2fdfea38cd179a697e995754f2d6173113b34d272e6630525a15a65d2c96a5497b6a4aad4d533451e166194769c16630916e6482876184932618e2bca55452f30556840e455138461d85722ddb33555951d05988c353d8b29) (k 6 10 0x1ab293253914545539b0ab4a889fb0af250ae494b155511655976659861534d15329354baa2a6ad65824a5371a661ced3317f0b6c8d332c9f1a6b35c9452149565465b561331)))))) (k 8 15 0x69a76a1ca494a128892944882a5f1125f295669e53d5196929297094cd11b0ae424d432776d384c9366524bd2925f114168a2c3291525870ae132499b665aad12d4161288d5469a8687a2297a762ecd343e1642d3b5bc9dd8c2de1661a770f02eebecb5ae229dcceee414b7a1f29544499771112e44926c9045c14b7445a69d85dc4666d9222d52a296adeb1a96e1c28e11b264c2485ca499a8685c469a354a5a66e167cf4a7a664b9a661870bfd1141545095a5a4ea2c2c9314b17f27859869da667521261a66ad60893c2c264a94a57667b856a2d4c312a32a8a8296ac15c888a12a5ccd3b17693c2daa2965fad6a7c2d094ccc34edb331))))))))
  · exact (br 149
(br 92
(br 144
(k 6 13 0x1566984abfcaf1dd765393f3fd4754d0229c9d4fc6d3b49c69927bc8b5ca859d5cbb34c9f5395767d670af23eeeb1a4ed09935f2fcff99c2c28e9da94b8a529da8ea5b070a16ad5386d303)
(br 136
(br 187 (k 6 13 0xa9364a7039a561ea1aec7b24c5a8bb5acb5548f70b10f4fe665a986cb34c509332d6be2d595575332ec93364c3879feb321e659665d95e6988f29caf8dc5c9f) (br 159 (k 4 8 0x85584c1abeb5c0c25ccd4995665966ff1fee1) (br 96 (k 5 8 0x574863794d56cb363133576c73526a29b632ce2c1870327cb36871b6d) (br 173 (br 154 (k 2 3 0x99d8d17) (k 6 15 0xc32d4a8abaff58c87a360c622cccc3266dac092fb1a14598c3b0ac62d2162d49930d3381966430a953ad62ccd39993261964618ff5992a6f1032a6da46dfeb1e342bcbb336db17)) (k 6 13 0x2549f2a4b534c364e13352a2ed0f2bd522accb4fd344f89527e9a9704cd754b70b5f10a6aabc9f4bc64e86da3646cc0cbbb18971e5feb3)))))
(br 141 (k 6 10 0x13553461c1430d5d45d423022cb14d9408cb40c9f45d83295444bd8655854956c34cdb214a50aa5035db84c9) (br 135 (k 6 12 0x4154d0b545d4234f5d2d4c345cb340854a9ccb30cb50c3a5ac2a2c5d83290b3a6d444fee2528b340e0aa68c23370245c7fca6c2a8ce42bc8924d66c9) (k 7 15 0x5db842ee64aa35f5997e4fce434d4e193575aca434c69abef6a587f182a1abc8f286bf57e671715f5993e4e54952e2f054fcff14ecaad65aa67030cb276bb133b0c2dc26c93345d4d9ca062b650a729dc5e0b27)))))
(br 112
(br 86
(k 6 12 0x2cd3f1a634e962fd5b99a771727eb09ff031972709f8fec334d034ea66529b21a72f1fc54bfcbf5dc6c27cbf3fd664a58515377608c932cff2feb70b)
(br 74
(br 133 (k 5 14 0x53d7c7f116af27ec219c7b50c8f378ababd33bbb04ab2d499afc93b2c9b) (br 138 (k 6 15 0x46d3b5e428e52a22a6aa481b0e2423d7954964659a46093a54a242949ab06c2d926aaeda444d4521) (k 5 9 0x18261c0c4bda69995f171666a997270ff81c841964fb04b52bd3a99854b0cd32bca5305b31b)))
(br 80
(k 8 15 0x42ca945c85a2e82a2a888a922e93acd151b6b656d4d1b53f4578e4d29a9f9054450b2a517ad8a488961505114a6b626a54a2f5b14e444a5418da0a88a2e2ecd5324bf85861a6669c6d1142d17ad91b10f03414a2a371549d1742f8e4fd0b49d0545cb0c5511c897c4f95624d3f2ad5224d332ee061a70b4451759cdc534a54fe36939fe81852a7f1b82854aa2bb4a6222fcc934e174928a949fe2be3f9febb326168ba9c8b92746c8b1fd5269976cb)
(br 50
(k 7 15 0x17e6497c2956ca732c9087954a746d08b549d453932a8a528d15260932d52828b92162d29152d69029ad8490a8294a2e8922a6aa0b79252448a920535b0f1c44b7237b829a82baa5ad20535b0ed42a5ad20535b0af2a0a5245643912f8bcad53345d419b890c0d054544f9ff0b45d4e34c8ba4282a235f1fc6f27d3f3fd967d)
(br 44
(k 6 11 0x2ecc92fcbe53a94c10ff4bd765f93252582d518220485bfd1b528aa3266a16e5fa960a305aa136bb5a873204d546e2a7d)
(br 38
(k 6 10 0x1354146d1d45b91a4bd765f88160932d520a8a9554fd354555216e9d235aa4547b5a9922aa75355152d5827d)
(br 32
(br 62 (k 5 10 0x12719653a6e9490347d7c6f24f3f0d988a168dbfd2f) (br 106 (k 1 1 0xc1) (k 6 15 0x29d765b99664a9555454075351dc815289d4c983050611e54a54932649144d50311477196a9529742cccb52982551b4751023b992609528d)))
(br 26
(k 7 12 0x2a52922e2acc34d49b5489b8193e2915222f5f4ceb64cd5f9b91753d84182a524a6a1a5aa354ea4456e9da0b4907fcde66236699669dcde2e5a54da09335044e99317b694145eb62ecb71aac13254e57d3f3fd9689)
(br 20
(br 62 (k 5 11 0x5a9a66c9926094a8b14b1722a448da60855997334ed4aa91862ecc3afa7e2edff0316a5597e9f) (k 5 15 0x10b32e66a19a681a955514b1514a5f9830514a609546d1d42ad528d15f4bd765f982d5))
(br 14 (k 7 12 0x3ca95291a4d5324b522a3caa4c114a648d560824a94c13256a54d248aa0a6a8b345c5aa7c5aaa66e35454a7f37538b52a693791aa5f9826493350459c5e6e6056954529506b6354a52a4af2fcc1326922a47516e64a94d55382e8f2a93248a93e82b059689) (br 8 (br 101 (k 3 4 0x13a6097505) (k 7 15 0x4c9ad611745498264a250508a9aa42318a536917193332d50254cdc54ad29495f15ca9b0845a2e5f1b4a944d6cb5a8299a2e25e2e97ea50bb324bf529145522f85152d522335414b5514bf490b73254a5a9564f9523b)) (br 68 (k 7 15 0x2ec99274d534cbf304c9111545219994da08bb2ce2f3722e265414cd172fd6c42c2f9a71b445175282fcc92fa948a2a8c9c29119a8bb1cc8b2a4c16aa0b4915f8590b325fe8ba9c4f911486be9f89d325fecb) (br 176 (k 5 9 0x9d35529324d91926927e5fb047918257c9f8a8f23657ea9) (br 164 (k 6 15 0xbf17c27e7f97e3693a2e82a747f24cc69370b3642dcc9528f660a7e3b09b85a2ea714a2aa6a6a8a51a60acb) (k 5 9 0x115414d513e8b9523049d34d673713a6aa521d8513a917912526aa9c54982949aacb)))))))))))))))
(br 108
(br 138
(k 6 11 0x8120a409937130458c97a8f6d8dc449ab126091788cdcb8da4b8a9a4dc61a2e87ddcd2a0b6d88d854528b39)
(br 136
(br 127 (k 6 15 0x8b3255a3b9025498a4f85d6449f4aa9426533ad98a5f992892b664a5c5f9922949b29c9f2a4fa9b8a9334bf4a8a74dd8b4d0951ecb72a5768784592abb8d93777206619564498a4aa6f3f) (br 187 (k 5 7 0x13334c5793e699869fc6c5688f46c892f92923d2b0f) (br 159 (k 0 0 0x0) (k 6 15 0x4dcc8830cfaa5324a9334c520a3ca56db4d25c5292a56accc6a6ac16bc1a681c6c8daad534a4b2a0aaeaeb61b68819a71b2ad29ca9414149bd8f035b))))
(br 139 (br 96 (k 3 7 0x6494a94a93774ed27) (k 6 15 0xa1926504c96989561a72a8a94b5a6e5aeeeb3149529929aae294aa3851929a93ba0aa294d6c29699b02a51a50532682949374a67293a764a44dd4b412884adb6a34d)) (br 147 (k 3 7 0x534a530cc18dd0539) (br 130 (k 6 11 0x5ad615745ae368128e97a6e2ecd32dcc129a60b0d032ce1f411032ed1b27f0e5a682aeca430dff39) (k 7 15 0xbbd044a89acce92ad95ba8a73532829ad84ae8c16292a9aca426f495de6aa3863d4a5b9934d56cb5ab669cbd3751c4a93e53a6f77a094194c6c2944d2aca96192a254a95d8c94d4a6a6b5114e4ceb6b484addd2f3269b418d94194bfcb294d56e829a8c1575419488d4d6c24d430f0f295063703))))))
(br 100
(br 98
(br 101 (k 5 9 0x24c7308f24d4a8aaa44a61e90a2a88a369734c49c874ed2eb68d23da2ab5) (br 155 (k 3 3 0x42c8db4cdb) (k 6 15 0xc334c45ca961926859b6187a96f46da954527ca12b52e12e449f5815a9534cc93579a7491428aa4288949859a76d0a5a1a664991727da621e8aaa4d345d8616a97c6db6a7)))
(br 62
(br 133 (k 7 15 0x698af5ed0f34d2f7721e14e26a929bd5d6b50d5e93937515a6b310f598b349b06485a6a1ac76915d606eed0ae26a97788ad219a93b564255d0f94a82695655c5412bb212cb29b093b9ab0459a4ec1ac6a99a75b) (k 7 15 0x17eafa8b335ec69d2c32cd34e93b514d553c3c284818bce424c1ed2f2dd4e49accc30bacb87ca42d54e6693aff49c132a6a2e28d2586a186daaac353a666989b0e6a734d121cd5350c5a8a2c394c6c4fd4e65a6f2127214b3f4bd0f45d6d059aa56a66bfd4e43d2711))
(br 68 (k 6 10 0x1973324d4323665e545393649a36658c1274b529288a431520e04445aa8a93649996182d516db446d5e6993aa5216939fe87a428aa36cd) (br 50 (k 5 8 0x56cb332c6094a9fa9c529669fa4c9d4543f8a5354cd539114862a4988ae056d5153aa1) (br 44 (k 6 11 0x5ee8a75237152d45299b355947fc4452d04a296b2918269a2a3fa5222e9491745104694e945454d52944d4989d354a53354ea1) (br 38 (k 5 7 0xd51d4d2a10d215e6950e541d542412168a93669a36cd) (br 32 (k 6 11 0x515373fd2745d1b28b294e446e9315302368ae7f967110a0a43813aa8a8a89cd15aa2bcd35299aa1) (br 26 (k 6 10 0x145294cb11753a5285a2a4ed243054e8a93a2911153a52204c18593b6108d294cd53a2a34d2606ad25514a517a28b53aa1) (k 8 15 0xa0cdca714acb115c085a305514568a1a68f46cff5291546d9b4919aa29514546db3692514ff52e4485aa29ca527fa2e8d8a52cd3f88d845793669a2a26d1b36cfe948cd34d2628a2d0ea694e81d485a28b5151a4a56586907516ac2a8a728ad14a53354ea11154793a9496a4d6a242e829c91b4a4ff8891b45d11146c20512e6094a8a9415866e658699b67f4a49328a9d32d42110ea949261a53a3354e10e9d214a565874529824467e4fcc14e9494462a4552914a66a9c3045a34a754229)))))))))
(br 96
(br 136 (k 7 14 0x2a66ad24294692855244af24dcd5a4ddd291770b4f24c952264a9524b22c7495e66a4d51794b346363615554b12bc9131bbb852aa5796a9795dccd45e53a913fa4a6e113b564494d2537bb84c952a56a4a4b34b24a4a4af294b3446e92a59ae2c14357896aaebb87c6eee5e589a995d94e04a49158da6e22b8966499266a0d2579c698d30d5d9495f2fd8f43c87b55294dc4f95e4a61eaec6eef6d) (br 144 (k 6 13 0x355614a6bf7715f4edaa574b594a9b5751c57d8b52e52abac25066ea39619dc0c9badab0a97272eeb6c6d15) (br 138 (k 0 0 0x0) (br 168 (k 3 4 0x4bd0f42d17) (br 164 (k 6 13 0xa1234c32d4b1a7703574aea8b0b05ad2d45bbc5c19aa5aa6afd8e1e9d91b9390f818a3e34d2acabad85294d61649d5356e2e34cb1aa619b6394c3d475aeef41) (k 7 15 0x15234a76b2a05352b753276b1966d5286adac6538bb32cd39ba8e1795dd8cc334e5f1b0694c8f244c146aa37031962eccb316372719134f5b2a6cb4deee236cb93c5c2a579b0a6a5e535a9c2c2bf5daba8a177636db795063651d5f4fd374ee064d5451024a9534130e9aad45a996c319aa298db6de61e29632cd354d5b87a3663c81a2dde2f29))))))
(br 136 (br 106 (k 6 9 0x14ac2a7eaa8d28ab1454a522d4ab2dcaf539262aca962a84ca9fe18a5bd6cb3615151568ba955289) (br 90 (k 5 7 0x972246926e4aa92990893fcd2a112e40e2a5288129542242a4a84c50f64da5532cd) (k 8 15 0x9524a949b873391155da726912e61a2f291814b8a234a7e142aa9a47d8a92d52414db1d85969bab74152aa49491529552811029099628252cdc52b2d524aa245d8bda547722d4a9f8ff4b8a554a64528a2468ff1449ca95422340dd21a4b92ccaf29497758cff9ca84d214a53aa579a08b2ab4a13c852a2aa91e5394a5021765594e5f8bb2fc9329d4aa11d442ca752ab4295362c90a952b69f8a24bb1532cd))) (k 7 10 0x4492653c3d0314f1b45c4a885a04994b881225719f8da8bb142d51750a82d52168196a1378db168227244b14b5a694d4fc8da06c5948bb25c7fa3681b342958aa918ab54c8951965253781a369fa2aa1265ab21)))))))
(br 129
(br 144 (k 7 12 0x13b2da9de34b9141b1a773531f4b28e8ba76336ca70a6a28f4b63454b1294cd5822ca9ab04aab84cd44e1416e9d276a724cbb709424d49aa97a160acc295823066a306ca336525c8a5936a724c52aaa9a9825a972bb7085caedaa14b654a58b6914160b120a560a2379625699a85d9825ae25694e5c2272a1304a96a9174ed8b15) (br 138 (k 6 12 0x44c4453d3b5b58262d25895a49a94a45d4f312c18896a445aa62aa4a7aba99ad253d6346d3ba0b646aa8f3915d4cd6e364d52a49d5d9515854b1b254cd47d609695aa72e1) (br 141 (k 7 10 0x14d4fc9689b5867eb1ad431ac1ac985a28bf5fd77170ae94da4e3482d848bcd5822ed9b4116a4d8b55053a2d260941a6917addbc5f2bd76e128e334c526abf34cbb8b8acc5d3551d4d4ed4e2ecb7b049f2fe82d9) (br 136 (k 6 9 0xe1354c12b2a69666098b9f94553d3f31a4da8c5fa9fa7adc5d3527ea68ad9ec89534b33056a4e62f29) (br 147 (k 3 5 0x305412e5392c2e1) (k 6 15 0x4e5691594ed835d5045354a5466ab2951586b226abb2d55926ab0a96c12caacda4a8ab35b2ff3f708a15a53f5367256d692a4d9536824e49cdb55994c5c69db25ca7270ccc565c2386532d))))))
(br 133
(k 8 15 0xcf34d4dabca4a694fa59a652c678e14eed37328284e0cacb0aa6cce4e888a0993338a867edd7f282b5aba84a0cbdacf338dd24c7883b5926166cf57caf0fcafb7e6715e4f97e679568f32e6629ebf93e57deda623e9632cab0bb708c984a0c849c2a0ccc4fb1e57b4e371725288976bda2e15bae96b2904a96667dcd8266c2460993419382cee729a5864c2464d05118d860c251518329444b9325a62bb57a9cd493a2a45d1ba0941a8a724b4a6c6e225356956d4b49e52db)
(br 127
(k 5 9 0x1a64d6965366628262b25b7154b52913f4852da5a6709018b3f6dc54454b36dc866711)
(br 147
(k 6 12 0x58d6b415655344872ab5a0b3b064cee4282b6c324e130682aca9a849632129f0cf56cbb609aa64a2e6a9f8c1d05b71b196909b733)
(br 151
(k 7 14 0x17b69b573b56cdb09b42546e1b66336bfc255915636467956a945909b3d8dd308b59ec7c308bb1eccacb4e6a2bcad965bd8c94d8c6a311131aec576fecddcc51ae7c3149554b5ab2addcd47b30c9b4a2a60a9ad38b963445b71b)
(br 153
(br 139
(br 109 (k 6 12 0xb699a5372ac09152ce8b11565512de2aac93555e5fd04324d557ade5fce42df775662215e5fdde82c128269d1bbbb0321) (br 101 (k 6 10 0x2ec518e68f2cc1064fe78bb28d67b7b3c126d328ede9f212429bfc1ae627f56bd870e2d7b6aeef3f166455772cd3e5ed73356bdddca98fe7f9f13e1cc8b479775f) (br 71 (k 3 4 0x5bcab33cbf) (br 141 (br 105 (k 4 6 0xbbb5e9f2bcdbb1aaacfca094a95) (br 93 (k 4 7 0xc1454c6af2de7f2d622eeeadb3cbf) (k 6 15 0x6714a6b1aa5356c274a70dc6718d5e3047e454fe544cd6797e1acbbab3734f8ab0ff7354a8c6097e424bf55a0c3f95e324a72559e5f9615058d5dd21425568b))) (br 211 (k 4 10 0xd7dec7f73d765599ca333c9f) (k 7 15 0x1d5665186bd8b59abc7f2fece668af19c9fb4d176b1465f99f4b146b795e33d6c519aaab0fe5797eaf8cdd6d831833fb3cbf518578feaf9176b33aec45a96534adaceaf1fccf0ff5f0cd67abecfa8d77bb))))))
(k 6 11 0xbb595590d3b5b06bb977b2cfcd0a2b4113ebd9774267f4d574bb85167e5fb149fa9cbb88b6c2c777a0a7f21))
(br 141
(br 105
(k 6 12 0x15629e9a9dcd46c8c1ddc7b5d88153936364c95a464c554d578810813fa9cab2f866c44e19f8d918a6c90c5796a629fca08c1888c56ca12a74fc5c5791e2953e27d824467f21)
(br 177
(br 109 (k 4 7 0x22ab4983314bb60d04bbad3211415ae2b11) (br 144 (k 5 8 0xc2d1d354ed415dc5da9684da426cbb31946db8cb334a3e2ef6cf) (br 79 (k 6 15 0x2bc7320c3656f2e6cf9aa8c67a2aab28284b2c364c9314c1a09323056ad8b2a84e64b5b2a84e14cf99e4ed6bbfdec84d9c70a135d) (k 6 11 0x165565474ed794245f8cf56f6f3515284e142a4431524db5e6367b3e5f96bbfdec26b0945d74575099aa7767))))
(br 65
(k 6 13 0x4fd5290b14e1334849c29d27e9ab649fa6a8b972849c290aac2e53a669174fd8acb0b7c5c8bd9d21c1aec307416099290b6c15f171f499b78e6429354fcc16c917575418a9172a4db53976a3)
(br 49
(k 6 11 0x4daa4d91928b30462982cb15290aecdb2de2791e579726a8c0b2aa2b249aa7ee18a8a0b05214245a8fae122e9aa4254916c967864973172649ad05096c91722e90ae6cf36d76a3)
(br 41
(k 6 14 0x54c5c3f97e57d9c18254a8c7b26ccb8bdcc88911b2ab2a6a0a9acfc2bc7f51ca733d46b3aba304d99f8cf2ee6a8b064a24c127e9a98323b3c238ca3ec55469f18252a7e67c84325465d94edb)
(br 33
(k 6 12 0x19e5fc5c8b59c9f2b282a9a4fcfc9f97667c84aea1250509576fe9f8c1a765dd3bcda8cab26e2e66cbb3164214957737174ff8a1822c97262c5c5dd469fc6dccdb)
(br 185 (br 25 (k 6 11 0xdbaba8b27d6704726d7f51c5c9a945dbcfc9f98b2136c4266a36ea38b9b7c51464a8a34f8d52ecc5909b78d) (br 17 (k 6 13 0x2bcbf0fecf51c5c524bf33d464f0a38bcfd2107f19c9615aa414f172a521285468b0c93162e908559cd529b116bb18a5d94edb) (br 9 (k 6 12 0x4f27c4aa2c33cc139aa427cb9302a6edd46324e1284c54d8cf22c9f65c5c6369a4aa6b3f277210e6db1b74ee6a29ab3a8e2e6df143062e909b632e7f7f) (k 7 15 0x2f67093e9f9169dcd40d99db3c9f2765dd3f65736bf9fcbb951acb36b58cf30677b32da5bc7b9dded46142c91cd362e47355c5c33c9f4fc9fdfc962fe459776b22eb3a7f8322e9aaac12d46459565de6ce6a90a332d8252a7f2118a4e8d65d94edb)))) (br 109 (k 3 4 0x2429d29cbb) (br 144 (k 4 5 0x29cbb192708e14ab3d3f) (br 159 (k 3 6 0x11756488d954d4149f) (k 6 15 0x17b27c2fcc13246a99260a2a6563555284b9c084599a6b15f5b26cfa19288aaa6b597362decf27d971707f5ee2f67)))))))))))
(br 109 (k 5 10 0x22260aa3835cc57a236f5ecbb05393c8f519665dd2c28e973b) (br 157 (k 5 8 0x5af5e5656b486dea9aec2b2a8b648ab84acd06ded30ce2ec6cb4ede28cbb54d9f4b) (k 6 15 0x9f33d2624d6b20ab5921b2a538319e4d53fb35188b598cfa98a32136b08b24d9624d46b5a8a9f17c4d5293254d5197765ad6c5cfc279836cd9f4fd3da74b2bc34cbf54e96bb146599775b)))))))))))
  · exact (br 149
(br 92
(br 144 (k 7 12 0x25ea5aed33165628a7e4cb755e8e1865ab05572cd93948abca4ab96f4799c0c54d3f58eca948bcacab0c758b6068e51d374fe671b0c340d8a40e67271a65796a57d4e153aba8e5babcbf3fe6669cb755c81c169f0b) (br 151 (k 5 10 0x2a6afde55d94ab70f2971d09329da643d769a95156c5db04d3a5c5c2d6a656d47619a71b) (br 130 (k 6 12 0x45d4742d0f4b450a971d0bd0fa4a97a65ace1e8da172909d2d6b6c18d9b29454b616a3b8429cb51a6b1d3e160b354e1eb1c2d835962f3916353eb6a395b2ce5311) (br 165 (k 6 10 0x15f5da67171b2abc0c9aa67272529f9ff1b2662c68dd14bcabb7527e60b1464ad4abcd6530f1335a62e7fa0739) (br 95 (k 5 8 0x2368eaed0b0ab8b9fe8593e931b2948c242e665a8e7031176c926c3) (k 6 15 0x10f40d0b112628b33781756a3eb16c31151430e528d97b353652d0c52d61e8b8d545c991fca72d445c81265425ab16225de8a544b52068da2e5aca66a22f298e91b40d1d6c99245e72cd))))))
(br 98
(br 136
(br 151 (k 4 6 0x5453f0d343ed36d4754f) (br 130 (k 6 12 0x24425ca548925390915d9a65912252984adb2e45706bca8e949a4579a67127eb48b534e2a4b94a8116a69a245d94f4b8a24494a99) (br 102 (br 90 (k 2 3 0xa11ec97) (br 160 (k 4 7 0x2947b304bb8864d94a290e469) (k 6 15 0x264a906d952a753c8b45cd21828a9a4c21c87f9654a4085292edc90d77206699649b4ca841b4a545542290ff4c953a794f69))) (k 8 15 0x2d4a91a491294619bc5ad84489024ca6c4777254c5dbfd1ba684f559a95b652586bf210993e8a1528c3264c1112609924c9f4550a250992a51871d909746087fd346996f5f4a4ab909aca08cb37936b092742cff40c2956150a82aa96a9590850a94304afb68aa284c95293f8ec84ba23685926c1324d7830de4d91b4fcff9091bc1a1c998fe46c868a8a55d894a2e1640ca54d8f64995661afc48912288f64b9760ff49e6649ea582454c12a84556a913244baa4c13e9694548aaa449e9eb58faa092745666c1b6a3adb))))
(br 148 (k 6 11 0x11d15581244cd2546697e46e4245eea97aa4908d6439b65fa5ec9151268e24ab646da36699764ccb581b043354b4be1e9092f5154756e36828b2b054d3262f53) (br 96 (k 5 11 0x8ba36db5d54b3544cb42c4902193a9c2e8225b0b46dab2129e8590b9390ba0c75454548ea2ad9) (br 144 (br 100 (k 5 9 0x40cff5453354c5a68eb1aa299aa71b266a0c2d15) (br 76 (k 4 9 0x2ca6a90b54da4a9ddca995393d353f1ec89) (br 72 (k 3 3 0x1dd2723753) (k 6 15 0x57a94cd2a7890c29996a515040a2a0da57723693d350b8e97a9f8b4a5aa5369378a851295aaa9141206a942d51b49059fa2a29541308bd3554193aa68123a17b6d474cd2954289)))) (k 7 13 0x1853a9752d152071d34caf21657a2a8eafd2f282a890366a5e5f9710ef4128238ae2b0da485ab7538289720abb49cbf52d5196864a0aa12457116982b12a6d862ad90db1b54b6492f364898ea2aa92cac49534de0a2469a2c6db45d4d4ed4b4bd9339)))))
(br 74
(br 108 (br 147 (k 3 5 0x22e46e9666cd52d) (k 6 15 0x11743d0b20aa68313355fc54992f49f92f05a285f1ec9725296b04fa0fe6995ea1544813054a45d1b40d9a70a3442e6a46e8a4165a534a2dc62b6925e19a97cd52d879fe82a2e64cbb2a5832fe1753)) (br 112 (k 5 10 0x43d1b46aa688ca52717f331416096a5e9962c9368297f0b) (br 94 (k 5 7 0x14742c99a2b210c330e5ba168d21e90a168bd4d8329) (br 96 (k 7 14 0x11d266b4a0693a3690a3a5391da391d4d61741454499124ea6a296a2a5e66c3d0345d1b0b5a599a97c750b46899912a796b0f4850b12717a9ca41fe6accd7653a8e354aedd4b5858d51448d2d6524a62a4cc409fe225ab0b10244c545f6db293787507d2451d3ac2cbb123510df1500875295851843ca82895446466e50c54b2059669b6ba9d49bc545299a8aaeaa9225294be6b11) (k 6 15 0x9db34949276ac842eca54fd2254822a268c2a8aec2062a4ba9b299a8b2a112653aa499a529966c44ad2224693254912b5)))))
(br 86
(br 108 (k 6 10 0x45c81a2e879a71b21622dfe8188f8ba3611b29474c92f62abf23a96a2a40d7e7921e8ba372f09f52992cd) (k 8 15 0x1152d4b31172ce527fa0693a368ea8e1b6a5a045fd4466a862a15e4bb6e16c917643e664753521e1622f1b8a8db1ac79334bf4bc5a94b3362a9aa8bc10f246d7e2d65e8d0abb6c793352f878bf85a2f5394b048e922b69552d491c1b225292997860a9c3aa0a5aca45292e1d582bb093508ea32c935488160c559a5b4a52367fb352f64c442353554e529988f3fcab46cc35f8599fe94aec699669d29d47978225028b94a59aec81ab659c2e0ae1))
(br 62
(br 80
(k 7 15 0x176998bb26a8d2062b114844446697f299aa8a3fc85932733a81257e66ca5218a94a152754eb044f9021a45d1d4a560ad424e22224a7a3a16127112365224d1b36d0b29d82d50a799890ccd3a29c7f24c9d5148897e66cd44eb56520f6af2752134cbf85b245f92934d4797854eb6bb42e0ae10af27cb316646ade0a28b1d4e459a7f0507794c557e0d3a5b47179799ad9)
(br 108 (k 4 9 0x5d9225f8814c99b0514a2fc9d2ce0b1d4e515) (br 100 (k 5 8 0x1aa539034eccc2355e6687b2dc8f5a9119a9ab2913a53d614a4ff9097f0b) (br 102 (k 3 5 0x22a4a51590b0539) (br 106 (k 4 9 0x16e479224e94ec12949914a48982e1) (br 90 (k 3 4 0x4a5111a48d) (br 82 (k 3 5 0xadaed3342cbf) (br 130 (k 0 0 0x0) (k 6 15 0x10b5351d90a2294b2252cdb46a5a4cd4742ca74a66a46d474ceaa1b729485558ab042aa528aa7446a5a4ceaa99)))))))))
(br 56
(k 7 14 0x11d17a828a56a99a8ac848ace42f4eea99535a89342d5329daa46ca4152a72acbf24c6166abb66c4452cbf99a52334bf8a8a936cd385b244a54797a0ae10aa8a88d828f20d4554159ad928e859331aa8dc550b64a7209d609dc6493a6ad4cc0a365242d322d4c1334a54e55223a8aaf48ab0499909294cc60afd2f48505708bd274794bd05335b214ab52a46d94a979a6c93862289)
(br 44
(br 80 (br 182 (k 5 8 0xbba0b294846aa8a8ada490c9c3796a61932414d5149dc4bdaa828d51fd9b11) (br 194 (br 38 (k 4 5 0x46c546697b051c266b54b5) (k 7 15 0x1926aa2c4eb0c612d424cde99916618d9ae8c25a860aec93364a63b22a599864993a27576335b21fcd524c9d19ad91d8142ec93274d917669a240b371b6909768299acb1154e521d88a5888bd414c25aa9c5a8c24e4d91c26ac454e1d)) (k 6 12 0x414cd19a5aa0a529aa2922a52a7e36d0565cdc6aa22a72226c8f22f4d597a42828d56696a415c23520a6a9293562a384c1a28b5415151a86aa5246a0b1d3645ab3446a4545296bb90e82b873a4d))) (k 7 15 0x7b42cdb34c9312d5d9b6499a65a97c889c29099a82b2c96952499aa88a9ca7ad6a090b8ba665a8a9444e1484cd415963049124d2d354a93844b23511538d4234bd8e99a4452235521415c24d15164a722d299b264232582415b2708d530623851614b541649229c88ab26422d5853551560866a9515415b2415c225e82b56236d))
(br 38
(k 7 15 0x918aa16c92da16a776092230532a991b294e45a97a66c8460b225a99a9ca4248aa45fa5e8291a66b64649225ac443557e4d4d597a423560ae11aa20a6aa2abd909215a92966a7216a55976cd236222d449e428aa523546d2d622432426da8a66a2b770d21aa696da5e4563aa29bc5da2b4b608550945fa43151d4b6b54cd64849afc94a8f2f217057082049f2dcc382a346d192cd1d5b2a1)
(br 32
(br 170 (k 6 10 0x182bb4cc70a0b0b19290a231519ad9029a3ab64161652d35998551b475335b2052c9484d94462a4cc6ac2c90a2315364be2f475334b5354709528d4454e89) (br 26 (k 7 15 0x6119a8b1bc54ad442e2e5aa67850b34ccd38b8cd499526a896304a93870a46a22a7116308de2a56a22cb54cccdc281464952889c2ba9159099a82b2cae8cd52e6634cab8b8c9364e1618d5a096a22a6ac84792163fa52db38505335965055d2d44ce2e5ae14afa7e7fb2e6e1b2609c290da45aaa493354668ea5a9c26ac4470a354ea1) (br 80 (br 14 (br 83 (k 4 7 0x2078524ca9354368ea5a9026d9ab11) (br 101 (k 3 5 0x16a8b2f43fb6ca9) (k 6 15 0x6ca949d2f4b535488992709b2668c18b88b36cbd5f9526a8a52a4d92f4cd3556519a734e4b5384762f4db45c5eafcd52a45e99a5a9aa708ec0b9d1822950bb4a2a9f90334d122672754f0b37))) (k 5 10 0x8296b0b2752919a6a96b1519a5aaec6693ad90d952a6a82a2a6a96b371aa669c2cb)) (k 7 13 0x70a352754d111328b8a95a97c889c290a0a66b2c88aa6b48669cc96ccc6a9763dc0c96b4c521d464a94cd3542a62a5dad4be1e57548505335964b4a93551153905266a5334d52d48299acb222a7c28648f2a545505354b532c88a9c505b24caa294a4254982708d588e776a1d))))
(br 26
(br 68 (br 83 (k 5 10 0x18270aab1724ca928e85a2a6cda4499a64b15270a347098311) (k 7 15 0x85a2d33282999bc85a671719254982b51b299a2a6a51d295b63ca5e45642828a96684399a97a5ac9485112a4978f28299ad93876a266bb42c8895715366aa4ccb545c6d8b54b1bc82d4c8ada4909b327446da2910e13e49b05112a5b6236b545642829212ed393059acb)) (k 7 15 0xc14e51109d6ac852f4146a93a30976b52429ca0abd25290b344ea2a85b243ca0a66b64e116a8a99a42d92608d5889c2335b35514a6c9c28297a36d2f415aa3659a2ed6a45466c454f6d0bb275822ed9a5e9c24a50b6485b967053349d6c9174ccb52668b96a5f9b90b27454aed9632521364e10816a94a36c446a97a949c26ca354f85))
(br 20 (k 8 13 0x53b34e13647099a6714a368f660c5c3662a3d98252afca914ed51925496a6a99a5d91560a2270905335b355115b48c293a2218273a98a5364e133666334b5324c11ec66aee0619d174b5a62229ca42bb2433342c90a2255c548299ad9aa8cd1c266d4ca519b3319a529c30325ad30cd4bd9290952335b2889c355daa24274d999a8e3fa165d915b48d99386aca505a9875356222d45d9669790c549b22d1b6699bd4b23a82a7290a2b6911794a0a90d4c6499a9ca426cc9c4bd056ac45136d) (br 14 (br 68 (k 7 15 0x4fc8aa17692672754c52c4442ed225aa693a226b2ba8ba66294cd5a9051b475192a519297a0ad53342acd38a976b5ce86f184992d4324cd30516574de4c8c25ae776a5dc4316e5f9bd4b22f6122e5aa2b691269992c82d4c6cc9d11b68e1324d9446aa5f0b5908c13c864ad46f185b68299acb16a24cd340ed235622a7) (k 7 13 0x10b2ec499765321699a52498c15d9454e9c2182a5275b214a931c2bb1c29d19a4eb670a40cc34ccd322b691a6b492c609b32723690a2e82d4c3a9ab11b68cd2d4d530511384d9aa8ec1ee2e384d9b48a51d4b538460b5622a7)) (br 182 (br 83 (k 4 6 0x147365150368921c90d9b11) (k 7 15 0x8aa4cbb4cd4742c99a8e85f5c8ea428ada46cc9c514d594a0b531828a992669ab112663fa8e4862a6c9175d8bf85915b4842cbf6096729486a63664e354c3888148a90b93aa6334d588cdc8593a41576cb27290a2a4ee4ea9a222ed0b40cd31328b96a8ada449a664b20a326168bd4c6cc9c549ab112f92132466b04e14459689)) (br 206 (k 8 12 0x70aec82c2c8299ad94548aa7f3720a66b2c6c8e1b48e146a22a728e85a66275412830b2d5174cc82a23152f9053359620b692351153a244861694a2a5d8e14e9b22ec90a0b0b13a66b6515aa9154fc264b517e166e4850533494a165d8bc1846d1e70a3b22a94a168f1769b6590b4cc2d7027fa67852169985ae04ff4cf0a2322a52a7e2f1328ba66454bb5a8c1444d93548ab351d20ae1aa97c94a223c9c290a0a66b2d1205) (k 8 14 0x3fc66a4c6a96a70a745e99abb20a6693a8a94ad90612d53a34ccd2a526335b28f1766c96b2d4be264b5178d917d1e4fc7b0bc8f3722a858fe33576cb0e15d905859458a861aba8d335b212f0b19ad928a5ac551e22a5aa2e9997c8aa7e2f11c9b9b882c550b364a6304d910b4bd9253642709b36912f649b28d1ab115386ac8490b251138597553063fd7685a8e999174cc5e3654724f3342eaa49c991336b1a631c5d333025299ab52225aa6632616444ab8a8cd6cd548ba664c96a444c942c889571519ad9aaed4be3051138521414cd20a66d5596304e13646116669a664b1c28d4454e89)))))))))))))))
(br 129
(br 86
(k 6 15 0x42c45eeac2aca9a98a9fca5390c93862f2d4143148f2e62f1121727182a0a7eaec6c5496522e88a35352948da234160a72205293fc50a829d64911324c15a58a50529325b315)
(br 98
(k 7 15 0x4152942d2746c90a7293a5a8da229916e69976b503f4f91e4997717117c2aeea6a2a9fccc9cac652d1ec9afeabd3cab9172d46aa0aa6d754f44d84253332d54f88a8a9ca0a9690590a2a8b9172d55d8dafc548f644539484c98b94e22b11484c95a91145d154b452a2aabc869eae9b29b)
(br 92
(br 159 (k 0 0 0x0) (k 6 15 0x10b51d333644ccbb90a4e85a369aa5a45d4f88b044ec9a99a89c2921b0ebcc697ea78bf2cac39326696a5285894aed0b88ddc2fb4790da457ae6b087e278be7f8d9a7885abc5f3fc82b3))
(br 74
(br 112 (k 3 7 0x23512a7b049b2d4b7) (br 108 (k 4 10 0x2fe2ea0a17354153317e4dca52717f1b) (br 96 (k 6 15 0x12904b4b5246b22aadb0b94a2a8da4288a2499a4e969115051590d3c42e528a88b2ee222ed4b90a36bf) (k 4 6 0x66aa426d4f2fd9b11242b5))))
(br 62
(br 68 (k 7 14 0x4b45d9b6a58755958590a4e828e13047b2ecdb88ca44871635af6485b68ba9733222969424466aaa94a5a952829114e5aa70c2c0d32918434c448114f88a35825285093a4089da8e82c16ac548aa4ed9) (k 6 15 0x8db648a8c98b93522b17d194e5ab6245521ae9155153f999153043b6114d1b3174cec3851823fd3f17773298bc8ba6693a434f22a6ca6c46d82549926691545d2746db2bf))
(br 56
(k 6 15 0xb54cd415b46ca8e85a0a88a669390590d3c29d846499a5d9b29b24294890ed57314a36829b2bf040b2499485112ed6a4e94a54911264c96a8c97081b4818aa4ec9669b289)
(br 44
(br 68 (k 7 15 0x88c54c14fd69176548d9528da304d94e91a3659a2a56a45d332f94f850b72edaa5295d4cd9a5a8b2b2511244a9304d93854e19aa72d5335770a274cd2d40a304d9335063514a6691b45daa828a0b24a93056b6d16a469aaac9224a5354159a6c9c24d) (k 7 13 0x5b45ddcc5d88c6c9aa66a825a9114cd274869e2974fb68b51b34fc28b53545a9ab6d14a4696a6a82f85b994ca096a16b61c29b5029054453349d21a79454d4a2a6ba92f217e173a4110b6496a5d9c2669b29b1525a982669b2bf))
(br 38 (k 7 12 0x1b4669aa575174d8c10e8c1178e151483730cd365378518288a6693a434f16a6a8bb66a8abf22a46a6a828ea0d2992344e966c95a9523044458269283596a905709271d5156c82d62a94a66c92a42fe52c13659a89) (br 32 (br 170 (k 5 7 0x51d0b4548aa9733364a3a2a6ca6c8aa66859b2bf) (br 26 (k 7 15 0x141575330c1336c25aa9c88a6690a4f4f36a9b0c98b8cda0a662bcd32dcbb2d4a9304cd3654e89115a78bb8ba6622e94b24e1364cd53e14324d98b916aea8299814585738b90b51e82998c12ee9e45c8b57533c28892ed6a1722e9996a4cf0a5f) (k 6 11 0x1ac6f08c834d46086b5a9774f14c8aad29fa6c3694a334a52a512bf27eb499b610d9529aa5a8e13046d22e99932d5234cd22a85976b516a54a665f29d1385))) (br 26 (k 7 15 0x1aab6d862e2954e52e66a096a1828d334b5ceaaa19b5d2d70a455114cc5dc8527a794c669766c85e9b13556592183815651a5289d96ec92856a54860ca5392b282c445b96ac96a885c5ca7575414cdc228254a4315545332ec60a6a5a95282a43296691b49db289) (br 170 (k 5 10 0x1058aa16a3aba486666ca248baba99e148aa66859b2bf) (br 194 (k 7 10 0x3676222c5ca72d452a22a9a4f330da6694a364e125a4eb4d742ecd94d8c1478b7418be23d7e2d4668da5308c669ac8b8d99997c2ecd58ba668344814478a52d4d5298b5276c22d4a54d8532957e304609525da0ad5334608c654ad5121d) (k 7 15 0x8a9829fd3c60d843346d8a98252afc6a9b2c086dac9c26691146d272fd4a8914f6354b584a6177175045da2cb54d8c113a52b24cd3657e53c6c9c31718b4ed0594a5a454a5414e190a36a310b649526c9c24b5a490d4c859b28dc9c5493345d416ac45136d)))))))))))))
(br 133
(br 105 (k 6 10 0x2dea79768b93e27d674b1c25c9174d52d4a515449294569e2ba5db04b34555a951c25e9722f44f8ff172cd122f45e112bd2e4a61674b14f0a297174569e87) (br 153 (k 7 14 0x314ad25ab321317117ac97aa396f1fc9f25acf3fd1232c93178baca541425114555a4a4bd4569e950cf94a8a848cf3fe5a939298ad2c8a96622a56acede22515095d4d84ad67d9c18c629923187629a2c832ad5222c934f91533ca55e8b759afc4552754d92196aba96cdc9d53948c6b04b2a82b3ad6a2c55771595dd8d60d3622db) (br 141 (k 7 12 0x53422d7eb390f691b26a9931508b5fb04889aa5e992db117b08a65fc53b9f4c4162ab48b2da51551d7e45537c311149e9a112528f6bf59c87b4a2a116bf60911325b7a31122963860a6da26e627ccf2994b4153622b4b414dbd994b4172673) (br 147 (k 7 13 0x33d69459777334e2ad6e49ded9329f53185b9a76a9909c9dd44da1222d0927c5d8f6bdb265bacd535fe0c55cb7598aea1385b9839acc93c9a7619f8d556a69ad6445569159bf976bf27ccf5990964d26a9d2ca78d1b16c12f4c952d6649aa6db) (br 165 (k 5 9 0x23a1cd7994a2f7322f8304fd3b26bfaae4a5171292786ebf33d1622abf5a4ceb322eb5a1353) (br 183 (k 6 15 0xb5a524e4cb5fd112dd29c18aeca6e6bb23a8adec21c4f255665f84149b2fcf6bfacd5f931265b2229485eb9b2667847a550536d5e7310536d5e9aa2296a2b570835d9267f) (k 5 9 0xaf324829b61b682abeae0afaca0b57c9c744554db9b2650706a9ca494cb517)))))))
(br 127 (k 6 12 0xdb576529aad7151b6aec748ead64cb4d091b628c54992db34c949926a97ab38a8a351c22cb35d9566dc46429692184ccc4ce435308ad0642978a7c56533b) (br 147 (k 7 13 0xdb3646db07154d553424396db5ed4bc1b3636d9bb28db5857b53e9a5ed532a4a32542caf655acc58d825bd7b58e2a59b6ccb889591974184ccc2dea3678629352f4cb36d83410a332cdba0b255d8a84d5465dd05096cc6c8a976193156d86dd06373b) (br 151 (k 6 11 0x64c615935a696b5b4c5db6c53585a397e628bb36546364ad28f853054d6988ea8b69534698862f94dc994a60b66e6485172a49b2fc8baf654ab44597a1b366d464ddbe2f7367c6d53) (br 141 (br 153 (k 7 13 0x19e6da7f114b4315755b622a2a1296d64616226852167888d667ea2d9458d6b62d6d889b3150c55b58b426228aa5b4d1119fb26a686dea5615ccbf8a93f4578255d73306bda8cc1b2c65aada75ad9f4117a8a95a4452dc28a33359e2acbd5f8b097ecf909b747) (br 105 (k 5 10 0x5e851c5cbd608449369528e9a9fb64b2aa253a8e56b14505b22f54564a231509aa555e908bebb) (br 81 (k 7 15 0x14d081545658b864c5d099a8a527e42182cd45866a257951d52425113249da42e1388c127cd5276e1424fa1aa4dc844fd833a93abcb84bcc4488d452acf212a094e19e4adbc7352ccd5362e5be7e14b354b552d90f60c69daa52107fc1afeb5ac7176797e6daecb097e9d853a2ec12d622284a96a935182669765fc5ca76c85f95b174fca394ec2ae6db28aa922e53a859315) (k 8 14 0x4d52a438d982a42cf193150f290b0457b6cd1a2a13e4ab3cc5456e618acf544d90c567d8c6cc553617a890c567a8ebf14c6794e33ec69b458cf62c3b14c9b1093857a54a43732fd7609b45b3cab1052559ea8a2b73658c1324b9b14bb51db67331ab08c94d8bb27e9b6c8b4a7f1757509a896126cbf53585a384db64b694e8ba8b11142c98a89f936d9276c51371509b1ed73578af278be3f97ebb17edbd18bb26c6ca2264c54a0ad684d1d51c98b9444a8acb690bf5d996c1179505b232d9229d1788c56c683)))) (k 8 15 0x484a6bb52c29976ab69c3f2d6670a5b3cbf5da8c8f05ca226b2ac7f27d3fb58bb29ccfa7d8f115316d6498f651cfc4da9e30546598a34fdbe96d30c54996623c9f18284992cf5188b4fd3914c22f66892b4678ad5bd3fb5a8e6613d335d85d93c49a7c274ab4485e5696b5867f3369b2c13c8f5197662813d46b5cfc5f2d6af30615ba31ad7332ede8f2fe66db14b6999e34caf1fc8f33cbf99d4c4850528c67acd760c98adbda622a1789e4859e57aecdbb18671763f9a76f176a9b3e973b))))))))
  · exact (br 149
(br 98
(br 170 (k 7 15 0x1534d29b11152226ca42d736922299cfc88c54265698ea0a8a8a92e5771218199693d1d1588b049baae889618eb06bca668b92185a2ac923a8aa1e8bd444be22d912160d4d85a7e5162a99aa3392ee49e7f41) (br 194 (br 144 (k 5 8 0x58cc34cd152c6c18d3b178799c2d2d0975dbfc7f9aa3069de4d575cada4ed9355e6f03) (k 7 15 0x1174cd1505d9834b414c09825bb6e1e8e85db6cbf414d3858c98bca46e53782992c4a9a414bf94b6452cdb94a2ea39fea2a5a81a2b51136b8ada50ad2b0a2aa88c326d0b32ece2d7032730b30d7e2e551595612a4d95a51547539668c3455394a4cb829514b53f12dd1969dcaeec16d82d4c357ea29cad2bb55e5f11)) (br 176 (br 92 (k 5 15 0xabac70b49d0343d172d294c7490a2ec95452d3644b87ba6a7e52c454522f39) (k 7 13 0xa93054111545d53294e45eb64c91fe8b8c9365398199f60d75416166d9a7371b6698bb42cc334c88a7264b6ce35b04bca6224492150529549415446d97669ca582445755752d515154a5516ca54446529c8f24452d45db24848736d922f461a5d3f10d5240d82a727e42cff4fe42a2a5a45d059ca82a886daa62212edb52d214fca51ed924a51d5152d4555148582cb)) (br 206 (k 7 14 0x151504c144460aa290a226ca546c8c136511ad9c430521b4b56484c24a622a71175da1669a0737242a8921545824e62221d1164b2c64a5aaea8a8a836ccd549b264c3d1d42d179493b45d2740d0b3667242d154a553908c9c9d3340ca0bfcd525a90acb534a6236d) (br 212 (k 7 15 0x444224d58893aa291194a42549b2951b26348534eb67124288a52a72a28896990ae494982649293fcd588b2c22b711723bb055194ad24a682544d550672282d525aa0bfcafafa64a0b29888ff42d514544154185ca6436d) (k 8 15 0x544c113642c4481911506166d9a6505510dbccc455b3712181a16699b6304d9446b6710894a622549116ca4295252888ff40e6ea72069f9a654511adae436cd321d925c88aa0b292955160a426e49b5de22cb11506f87a3a68e16bbb0482aae97dc551948336530f49d0545d0ba08d942d2740d171b3159c90508b6697e97aeca0a730b0f62f3276092edb24e8ab0ca6a5a9cc0e2240d0b49c85a6e40ea36915399a534d4fd1590db4489538895324642545214466e24596608a0b24d90951952e529518ac45212526cb04e2217415446dc44649b2889c4889526ca546498288b2d122168bca52d2532122f39105adaeea6c45725c46494b4110f52d0545e5296a2ac13645353fb8a833922b512d2bba7e8ac846d99a5a51d545295052a546e22a7694fdb14bd1590c46f3b5))))))
(br 92
(br 170 (k 6 9 0x90e156922293a3ad9121365118199669d1c55e06475453664e9aa7287ccc909214469a446ee4e6d30b) (br 176 (k 6 11 0xbf4150b1764eaa285a0b21242a6a8a96a6ac90cd5d8cd85c4499ce418259cce1618669a54a5ace1e2fe2f2911157caf82a66ba97ea599ad9) (br 194 (k 6 14 0x266aba7f4d5951d1b25dcb46cd748790f52e2e8ea172925f692164c94b99ce4a39751872f88a5b512a294a17211b244a5aae8979b311a8ad2a29339c90b909b910d8d5dd212fd054be536d) (br 200 (k 6 12 0x955d94f113856948490d444e62290c2c4d61e90a3a34d6385a2f2913988ad2a8b6485a1ea2a728290b41642272d942e22334bf4bd0548511474ff1a687c5e536d) (br 212 (k 7 14 0x1390db112eb2110527d0b476526caa232e22909944751794ad2a8a2247870ca4b4c8452c476a40d0b2ecd39b8744d622a2ad220ab327e52909f4709b2a8ad24a64295252b4a9aa2a0a9695140d2742e722fccd4bd058893342d054a6436d) (k 8 15 0x2e2c0ca49c90594c4494c855112da8ad2908bf4bd05948af35673a30cd22616998bf29666c3d0521e579a71747652415b245d0f4b49ace6a24cca751d2942cc319ac1aea59a5ebb32e2251c60ccd2942d3f90de426b0f414a29aa9ac5d1d949b24e6a229d474a50b30c66b06ba96697aeccb8893f9086cce51d414aea72a8c45211aaa2a0b29b6f3488aa29099620a8bca52d3651d197115449fc84ca22f2936465c45213e9512064fc44cb56882a5e43e2f294b48ba4e81a173925e82c4494c86dbc1066a970f41517476526c89160485d46725c497d7496aa29512fada9b35889695dd3f9088bca54d515054b48ba0693a17392a29ca5a97a0b1121694c86dbb5))))))
(br 86
(br 170
(k 5 8 0x26b414e50545c70aa2a0c2d1522a1febf4bdb311)
(br 188
(k 7 11 0x66ca4912168aa4e96b04d912f94a0ae122b39544597324a96541652415fea9c4460aa2889c26c8c1544e14448aa227f93ad94a8d90af2954c94a0a85a3aff1b29d388c924511384d92d2c1538abe7c85a078336d754154b9b88aa2f294753954425db643b25113859761)
(br 194 (k 6 12 0x2668ace55116aa2a2a4a97e82a5f2909ac3d1542d176090f4d5174759217e66b24bb8894b415c2324e14567240d6752d75335b361) (br 200 (k 6 11 0x94a730f40d272531741494a0b1125270a2260c2c25e4aca4a5575b260a8b150bf415c26692945d9288894b2511386164a5392f62a6085da06bf5d54b335b361) (br 206 (k 6 14 0x21e82a2a8bca51d4b48ad448ba4e81a168ace4546ca8aa0b1108bca5995a582a89296659a9c96a52d0b2fd0570a2242d296488aafc4ad9d4b335b361) (br 218 (br 176 (br 112 (k 3 4 0x2169521661afd05) (br 108 (k 3 4 0x59d4b33575) (k 5 15 0x4155d45d154d652ccad2c1252b5544cd10b45d3594b2464a0b390a964a0b11))) (k 6 15 0x1394a43256682c4488ef49c9b488a5c9c9b2a522294b04a0ddc6ca22a8a8f694fc9ca8b152528ea5aa8a7288a2bc120a8aa3a6ca5a326224a6a2325113667289)) (k 8 14 0x13934b114151525282a2a8ea5a42e82a88a541515889c442d17948b59ca0a8a91588a842551541652a9a242daaec3c954d652829298b8b2a0b295445159282ce4e1859298a8cd171b296ad2a6ac988881afd4b59ccd6cd8460a22415c26c91533567414db53905334db1926c945ab8d933ad75b389294ccbb2751525ed9105948d942dfe4e9c4a296abaa0a8a934456d2d589688a9eda252c10976d90ec938597c1)))))))
(br 80
(br 182
(k 6 12 0x11522a6cce5211826ac444550f45e52a8a72294bd414b53364270a2217e66c2d471ab29649392bd335d5b361)
(br 188
(br 170 (k 5 8 0xc3414d9266859b3371b2950d930b2a486d246a22a722270992cb) (k 7 15 0x5dd4d1b6a54fc7b1865d9b669d6c61a8e82a6e6c9c44eb261f97633aae6c86c9ec8f55cb71d8db52d754140a2dd571b2719bf646c9a64549d2ecd99b8d938bb2291c26a8cd4993a5d9b29528e6cb125b8db1b90a698ff40e6e444d364da70fd572dcc9b4e5baaf371826ca57b2a7296909294459a829272170f6d860ca5514e4e1325114873a304d5384c93e9113852acb))
(br 194 (k 7 12 0x22a70ce4c11ab212a66ac44d91925d9b24a4c92253920a44b84bab66b6274bb36449976295b23b9b8baa1c9cc146ac84699769c9b2cd36d4e384c1545111825a97a70ca494b652a1056096a5eca4c9445393859761) (br 200 (k 7 14 0x1292ec9d3649c9b23b0bc36ccd549263062e6aa9c649b2711527092964982205376655d2a5b27d1924cca6a2b0b2ed9632539ad86da0acb9b8c9029b24e4c92b638952d91d88d1931153994356526ca54a8a82193159c91d6ca2355) (br 170 (k 5 10 0x709826cd84ff354939158ba17371fe6a93342d47414d99b9c4549326ca54908e1b48e19c992cb) (br 74 (k 5 9 0xa5b84c10af52d3560a2270ca494a2a90a226696a70aa48aa6ed9) (br 101 (k 5 7 0x36d754cc60a2270992652ec6695226b2948582649c27d) (br 155 (br 50 (k 5 9 0x324d916b8aaeea6a7e21d823d8ec4fcc246a22a7) (k 6 15 0x6da06499a65d86f331b2859265d9b66f216499766ca2c5dad4a59a7170d309e2aadaee34d4a3da7e3b216699766da9c819215d9b66981494a725499250582709b27d)) (k 7 11 0x42cdb2ecd3085549266aa2ea70933d911abad65b8e0a426c9846ca3511539948284f9b67b5ac3f2dd4e7d1b25d8d507e5b9f54e364204fa215526aa2ea70ebb229242829b64e4c9366b61926cd6cca1ec54d6cfa71)))))))))
(k 5 8 0xd544b849926a42d1590aa5412168ac443fd6188a2ad9)))))
(br 98
(k 7 14 0x2793f4b8ba7ea9b4c04f2e5a717a5a76cb36d3312199aa62b656e6711475b727099dedb636cd3a98d352e2f0b09fd455b51d5788a16999392e5454b505938c18a8ac9514cd47889795dd9351cb982b04c6b06b7b22bcac699a7223e8ea520b159091755ca2c9db303)
(br 92
(k 6 10 0x6cc5e96adb4c364cf8bcec90aa69fccc99c9c599a62ecd39a8d352e2f0b139276d98ba66858d94ce4e277472bea9a8f3352e4303)
(br 86
(br 170 (k 3 5 0x67c5c67aef0b45511) (br 188 (k 5 11 0x36d5334ca9ccc6da2e9a917a9c2c2c2d942cbb1249d8ba6693a5b03) (br 194 (k 5 12 0x22eaea2a5d6c34b4ec94a22db1b7334bc8b9b69aaa70b2666dc9c96a4f03) (k 8 15 0x69ac6a5a23172528ad755322a99a4f3f22b031b69d953998db93869d6c99ddd158589cc5607612baa9a7e456061398ed2cdb4eca9ccd2715345d6f52cd3adaee8ac2c8ac0ec3b516134e2e9fa6a45d414152945676979116da4e45cdb4d61699870a0a9aa73174cd274b607a9034ec31757535a5a766d95d998db978db9391736c69cd553858888d9b0c5d3349d2d81e744552957535a59159d9b654e6636e5e93917575534d6161b3174cd274b60791))))
(br 80 (br 182 (k 5 7 0x14b4ec9fccca59b32722ea9c2c93a43032a697a768191554e2e475154461755) (br 188 (k 6 10 0x2cb211769522a999fe4d553858fc8aa6685a075d2170551ca5a6693b6436606659b6a3aa6999154461755) (br 194 (k 5 9 0x49d1d3052144499c24d92ea6d91d9daa654e66222db3664e36d1754d35859274860761) (br 200 (k 6 12 0xdb27ea9cccaba9669a66a9c2c6da17271929c9b303216a893f4d54d94a2a4a5b2650c154b32aea424a66a7d252609524fd5d849296ca542970332d3b8aa4e45616999b355) (br 206 (k 6 12 0x252adc74db54d3b27ea9ccc999b32722e9aaa70b1114e62e99a4e326430309ac0d534ce426ca3a97a4e20665ad69dc562e4561755) (k 7 15 0xdb2a73322a6cc9c8baa69ac2c93a430314b36e2e90a228ea2a54e669391754d3585921819944ee2e9fa066d88140f5acc8d92d4cd454c1549299a94b4ed1740e427d1c26090b216a9c5cff948c1485112d4cd385524cd0b848bb304a56ca5440d534ce4236e228ea5e9391532d6536d3b54e2e4561755)))))) (k 5 10 0x8a932b4ab2e154452e0665aa699c848aaa685c4485c244ce4e96a5ed9))))))
  · exact (br 170
(br 149
(br 92
(k 7 14 0x10b1513663a85a9a879614166a52e5ae13245a62e7fa0682a4e14e8bc14bf85ce44d52d5353951c4ade565545762ea954bc9cc158a17ec329db2254bf85c446989334c24d4e5ac0c4bd3fa38a1124f65bb0d8a177a3a7297099a394e61b054d2cd7651d2f304b34fea21669fc746097659bfca3c0e6628e7f94f692d4b3534536be7fb265fcce1721)
(br 74
(k 7 14 0xd52642663a315794d64e90ad28ab0440d5f54d4d4552f42c85d049990aa44cd6942c90ad3154490f117b0c550b54932e10b52ccad2a28aa6ac138512182c542c619c260c555229a9f8a254b14c14cc4420b0ba0ad242ea2a294b968ab2a4ad2bc6d4fc9715640accc31124b8dac518659a6ac18889bc462ad9)
(br 98 (k 7 14 0x45d0b11d5a8cb5b586ae93fbc96d5361632ca74fe664dd054e4c98ac8440d1590ab7512ee4fc7b64d044489729d3226491409853688ab248926e99908c9266e22369fb6c61c848a92e9fcbcbf54c4454af22a49990822a4240a658930a90a24a988b049c95122539ad91138860d05115466e2229cc152f3354ed9) (br 68 (k 7 15 0xc9264a90cd4be82b0b656920687a16e14152d454859b28a95282ce45da2a8596a9c99226a54afdb31120a9b94e6597e5a4bf29d7a17e53af4995a885c85351fe81a43392428dc55926a88aaf55224e53d0515608c12d4d5888a0cbcbf415c2334a0ac2669830526a8ea368aafdb2a1) (br 62 (k 6 11 0x88b2488a2ac136442d7e978b34fd4782b84242c9444e1a3a72193214d53938666334e185882ce5213362a4150f46d15475b2a1) (br 56 (k 6 10 0x4e4e14445ad335f8a79799ad92168a9394149935642889472fc87415c222aa93258215339545b2a1) (br 50 (k 6 12 0x19ad93844fdc3390bf6cc448aa22335b3611aa2a5c2889824cc9ca36b8a2266a431522b0b6493223ab0a728aafd6d29c29e8305335b2a1) (br 38 (k 6 12 0xe1245695c46cc44c1544548d9889119ce44a09224153f709822fc8736d0588de44ccbb42d1590921a890b2ee822fc8aa82a3a3b2f27305708a72ecb5356222665da2b215058252ccd41539455b2a1) (br 32 (k 7 14 0x304e11c26088188cdc60a226c8a4a89c260a222ec9cc550b3666ea11b29fa2a608d95a55130511ad8909833342ca0b646cad28a8b5334d54d6726498288d6c609926ce8d42485114e4c9088afd4b3355ad9c897c9c8d59090570a22609b2444e13055aa7) (k 8 15 0x282d95a4e119270ce4c889bafdb282c4460a2a888bf335b3611039c83bdf5658a85eaa539264c9216d5908a0a9cbb45582214b53562228f2f126bf26a4cc15c219aa9a72b4945a8d6c668a48acdca76ca842fccd6ca72216b2aa533445513854162422aa8cbcbf415c29099b391174454e336164dd4546e2ac91395f94e66a0ad9509393646085e385894e485b24d953a8490a72649b2445894e4c93654e44539324d95697ec235))))))))))
(br 86
(k 7 15 0x282bb31533267392a6141adb0b174fd47999a7093fcaca129aa821c264ace2e2cd9f0b26a4fc9db0682b490bac9b226669c5c6ccfe131d14669851b3e6a8293540db2193410bb3654669cd499cfe131b1526498a176c13666a3667e1c2bb314d98199669881aa6c529cc96d8db4d4cf85c445e8bd54af236d031b681aa5652f5929c89fa07416c893a0685aa4811b285a562315)
(br 92
(br 95 (k 3 6 0x45d771b2f50b1b303) (br 176 (k 7 13 0x236cf5348d9b284b0467a166cacc51ccf4ce4233d0b889336ca72446128927669a165a5335dd3f8190322f0b4ed6651d0b24288b15960b29a46cd3609339f8936791b3fd0b658bc8b8d3909524fe065e8bd3593342ccf365664113f53666a399e8593349d5d425b253) (br 41 (k 5 8 0x2733351ccf42cd9103a39399991b40db2678873350585a24425399999e859b3bb) (k 8 15 0x1511b267a17110ff59a5ea6a7f3919e599a6a3947998b34ce07212a2546721b30342e2251ccf28e64cce42273174251b23651cd981a171147428e36599a62ce063266721c290922f390d951d3581aa685c451d08da4e81d655f3fd5399a8f21e68b5c45692d3092233928e9999f21dda249fa9a26721424d94458224d9e28c8da6a54aec9ac2c5eb4c8b917b4a7f030d390aa68b97a4fa060b276859a64fe078b10b34e6a4ce062ae2e5ed6c858d38bb2c5ae22b4a12446723153333e43bb448bc9f9115991b909525e92745cb5575338189999f21544d94e445e0685c4440a23094489999f2136485ce48bad71113a6cc277641))))
(br 98
(k 7 14 0x4445eb64c11826b0cf45642a0840e15211b4a988941609b26512164899c7552a09416088da4edb1cc9354cd322e548db5ac0d0b889b28908b8e669c6d0b12b03152db8893f454cf9088dcfd036ca6c4452f45db658d338d9213644ca4254a2f11818d944616bf)
(br 68 (k 8 15 0x22270c5488c2ca0ad2b5a12d91c2b292140e8e4e5218a909545394866642539446166cea48da3a42e224ce124553390e14425394866642511a3911859394462a6cd847f88aa2eb34cc93859113660640e362ed0b6d8bb36c49e2cbebf07fc852d4742f64296ccd5b1338db3c2a5791bd27a0c54a0ac35160851e669dc552f3fd27266ada771d42dc216b384d58b9fe93ccd5151c7096b0b84909265472a414665cd46f60b3c37c550b2d4e18891b425334bd2d444a0ad288c55b295) (br 95 (k 7 14 0x11b2ed471663dc2c889c29cc5481b642eccf454d98da0622ad944616709b6952124cd036c9c23fc5d9b3031b31b22a3dc2c5db6d424d13a5496a6697a445156c9c21b3031b31b1663da2b0b36d426522a5d9b214699c6d0336d2a711fe22a64c5d35486364560640d35859b67d) (br 77 (k 5 8 0x1c2d52d4cd2f459a2ad9166368c922f3944481997218a8cd5d9b2a1) (br 41 (k 5 7 0x22b2138511424d913f99a8e859111c25a99b398a9b361) (br 50 (k 6 11 0x1c288aa49928e85c2484a5e96a228ab646ca4e9aa368e8d984947456428886cb04609b31532c475033fe6685a2a6cacec2a11054d64270a22849b242d1522ab3366c27d) (br 53 (k 0 0 0x0) (br 56 (k 3 4 0x365092a4b3) (k 7 15 0x13936425642849b2c111b36e2b3f22a7b0938a8f69f97c2f4d98a909324f646d0334d82a70d936d8246d0b36e2a8f216cf1b20b0d960a7e4e62a67a0c45d27425592a5c290a226097a649b2b3182152e1304d98a99e304c9454d933d667d))))))))))))
(br 176
(br 149
(br 98
(br 96
(k 6 13 0xb4a94256d30524e698d3b4c74a99720ee5cdf44a916a1998db32cd35a869c3d1b42d53a090f1a6b9539538bca45096a53a2eb4d442e5695e54e294508a31d4b66634d6b21282a694a8aa8a96aa2d9)
(br 138
(k 6 11 0x1228123ab692c4a9dd6928e9ba4e85c85511215c522408a144ad212199d3490d1cb1a5293a433f54c442a65282ad68bce441569286529cb6545)
(br 82
(k 6 13 0x254bf4153f1534d4741e4a127eb99998653c8545223510ff42e42c922e85a0a90ce4334bf5490f42c69c7511649179cd04a0853a6f41829754154b96aa2a2a72d9)
(br 61
(k 6 11 0x10b45c9d8b9a69229f9132122f395042d4c345e5230d175c8b545d12a0c4488a1657b2496a2285a2ed9)
(br 40
(k 6 11 0xb5284c345ca693f536662d51744a3a2265b1122296ad29fd44222976da965fb244ce9a4ce7e3e99261c8452d635d43352f114fd5341)
(br 159
(k 5 11 0x13b3fd2f294b44bb16b1c4488c15270c319b775b65282a826caa2a2c6c2ef332256d8da4f21)
(br 166 (k 7 15 0x1962a4e24aca5512e5054b4d915311192aec845092232cb4922a731eb990aa26492742d05a084faa491224b9414c98894b6ca5c64889888a3a4f3329d5d30e4227152a08b9888b9649116c91132521254b9448d494aa2a0933506226c8c9544a136511484cb2e51243) (br 173 (k 5 13 0x23685871254a144ca5454152d27645d12b90a144d44d92a2a0a8f1129681a0b39) (br 75 (br 194 (k 4 9 0x1214754b4b5454e551364a3aae96aa311) (br 201 (k 4 7 0x11b55c6cc9daf12ad7abc88c3c51d41516eeff) (br 208 (k 3 7 0xa5ca4b94e55136511) (br 215 (k 4 8 0x444d924296a769caa2a2ae49499288a42cb) (k 6 15 0x243474b53b51490ce541364a3a83111724aa2482a9632a65ca50b4ee3aa8a5aa2a72326826ca23692429da968ea5aa2aa2486726ca23bd))))) (k 4 7 0x121283115b4d91c45aa54b9))))))))))
(br 92
(br 108 (k 6 11 0x22f355152d252a2a5a88abb7560c8790327cbd53a368594556d5f535118bc1445e529ca8b4b0952a576819174fd5661afc9994ecd) (br 133 (k 6 12 0x5eb35054845465257ece9c8a6aaebbd7caf3fe4253494b059a5fccc6697e82dac5f9454d55b5360b17) (k 7 15 0x30e8ea75446a99b11266e14e4486669ca74618b3a97332d4c3274a595266a9e1e2ce4230d332cd514ee3a267032acb532c7f30c2a4b5819566192e3fa9dfe4ccc3156a78d869d2cbf8bca49ca4214e61a2f29608819667fa1cadc14bf7092116b0329d9abb)))
(br 74
(br 80 (br 108 (k 5 7 0x609874115b3368270cd41f4ea4091a70ca466ada2ccaf34dc315) (br 84 (k 4 10 0x1aa4756d94b05151ab21444cd2d45997ee1) (k 6 15 0x334b52d2bd5045a8b4a4e3bc54bf6654144485c14f2c48b2e13045e9aa14e49c74412447d1e44f97eafa7e879ff4b12266cd5822d62227459b4caf2fdc329))) (br 108 (k 4 9 0x1412825f99b352342cd7e66c451513f29296e1) (br 136 (k 1 1 0xe1) (br 112 (k 4 7 0xa596b29252d2d05454d505) (k 5 15 0x5a41968d1e5415a515414b58e91d224b52a8b48ef1db692229d1566ca49491a3496aa9)))))
(br 68
(br 86 (k 6 14 0x2d48ec15354542d4bd94a6ac94b466d44911352f652a8992a12525a99aa914a42a6a5fa0ae110342d93394444d5155f8f25399ad9) (br 101 (k 5 12 0xbd16a82a3a8ab04d55453917a60c8490b251120ae1) (br 83 (k 5 9 0xdb0d5386168be544a5826c984438d9668bd909b76923511) (br 47 (br 182 (k 5 14 0x2969ce7d0f4fc3e99a5297a6a9c288a726cccd6b1525ed0517182b5) (br 62 (k 4 7 0x3243b916c1364312a521) (br 206 (k 6 13 0x9088f19e66e3ad68b14c459bc88d0469c5c88ad44a4d93851148666b5911a0a2e4456ba317a9096b91) (k 6 15 0x90a66b5a2c6f45cb5133bcaba1b8c236cde4468234e2e5a849d539ba23330dc611b66f5ac88d05172d746324c1485113672265)))) (k 5 8 0x204a9484b51525e96a90db430642889926c9c21d1aa88992709b27d)))))
(br 62
(k 7 14 0x28a9cc549707b25cb39493a85b2454a4429d923cad22822ad95854d5152d652c1129a5a8e8597e82b84ae860d9471215454557e3c99ad9252454498695389714ca541668f29c9522caa75e4750af3354e3fca493275922a454a16870695d952bf415c20db1dcd24d4b524ca4790b723652a913594b249ad0582187051c246ababf334538e266a045faa5b2a1)
(br 56
(br 86 (br 108 (k 3 6 0x11b99a2ebf1e4cd) (k 5 15 0x85aa294b2429c5528282a2a5ac745ea44a9db652cc929b492964935a8b0464c444a6965fa0ae1)) (br 182 (k 4 10 0x1211826aa2270ca599222a94e466b24d9) (k 8 15 0x26ae12f4cd252c132466952d92d68887ed38c93da36182cd1b305272dbad8cd21d0536c2583e30a22a7d186096a6aa2270ca59919aa94e4c965894b05513353948466c44e1324d99b87494a72609926c929324d9385392d6b61926cccc64a73171b2c313ab5c29291e4a96a5393245fa0a66b67460d9308d945ccc649826cc5d412d66e4a47919aa94e4c93654e350bd20541384d2cc85e903214a51154882b84a93367242d922fc79335b265)))
(br 50
(br 80 (br 83 (k 4 5 0xd91826c9846da34649c311) (br 101 (k 4 6 0x9d19a9ca431510f99a2e37c2cbb) (k 7 15 0x22c6f30cb5484618bb5aabbab49d534442da48b04cd35652a8a726488aafcbac14cd6c88da16bf21d057090b88d6c42d1b4752149d534446c982616c6664a4d96bcaf4feba446821b68d54d118b89d2ed6b37))) (k 6 15 0xcd2cc42cf652966c9244414b51544ea456d334a794b325492964b044a5415499311296548935fa0ae122e8a8b34557e3c99ad9))
(br 44
(k 8 15 0x3853920a66b64859265db2c6ca73910a5306668b96b371526d97aa71b2366d2324e1ca8d5308cd888d9304a54553f1663d89352982a79b90536c5ab36b6384c1325961d0bd5f90e829b66691724cd519294a72709b3851393672a366d246a239120a669b75b538bb2748b9526aa9c522a43b24cd52529c905709b38519a829b7a307f24cbb5f90e8299a6dd6cbe1826cccd6b5055d0bc8b9266aa9cb522e5a9213350536d4e45cb517e166e3502922e66a0aba52d058b89d5a9172d40a1761dafc8736d05336b61aa4ea2c4e97ac345c4ead42f5866a8de668c15a8bcbe4550b2ed961b682a4395243691c31153db426b2964a7209153b362227e52afd057090b2ed51455824a515166bf335b2ad)
(br 32
(k 8 14 0x13536ca9153371526da9c2d552cb2f4304bd828b5669b61b690da464a43952426c985115390521ccd36c36c960f8c130a22a7d18d945cd52a43060a6d99b5b1492144482b8494952c114ac96585a94eaf19a6dd7cff2233f17953a668b93fae96a57597859b874445162f682378db8b8db6196a364bd10aa924c43d5f1fd0e829b7173554e1b33327f5d17b17504b527236d528b9266aa9c909b65497a059b8d47f91e4d8c92f4a9384596525ab045e952d91d8a9304c93645220ae133470b05113242f57e3c99ad9192608a96ce44be204a921c54b350536d4e18266ca5413251138596ad)
(br 26
(br 86 (k 6 14 0x4546488a5eafd7536ccd414141b2b04b59499a8890570a7264845666bf60caf5d479335b35b06da0ac133652889c29c99222a47afccd1e5b3371826c8c9438f2668c138539829b6a7) (br 83 (k 5 9 0xbd36c6d99aa910e829b71724c55b54415c25e99a4a582649b3850e1414d9ca8cd36d21b4a236d) (k 7 15 0x3853932466b648299a6d8c32d4312f57e5f20aba90e6d99a36ccd2d552188a94e4e13257a05116999868b96a304c92a4cd2f52113ab52fdb44e8a95d9b2444c13249ab66b6290709925e8df95186662bdaf4feba42c9d4a4d9a08c12f4bb8b8bb2756a22c5d9bc612d44726c0a2f52116a5ea439d1172a5766c94c5d9b29b1489c9926cccc6ca7f5d17a64c5c4ead70b37)))
(br 86 (br 108 (k 4 5 0x45459a2a2cc8f9bafc4594e81952cd) (br 112 (k 3 4 0x94d2c49afd05) (k 6 15 0x454514d44525cb52cc85a8ea8a5253b241029ad94b527c8bcdc8299acb2d28ba9e5229cf24a52d69535514b1adb15549296495d454b54d6a2c114e4555229d9311))) (br 182 (k 6 11 0x34d6b4ccc345cb51212fd165a8b5478bb24cd929cdc948cd90a22274f23548554a7264905274bf334a96c97c4ea2a85976cb192609b2668c92f6426da0a38622a7) (br 14 (k 8 15 0x6097b0516acd36c2a5114e52120ae13248e0886f2d4c317893152bb044a64550b47b2c304c94853a5d9b2291b24544b10a25e16d20ea37accb4a5c3e17b2120ae13242f4c9598764b87f2a32433652c1364c21ecb3296221264b1821f182614451ea727e7f94a10a3ca2ca7184b545c1854eb5aba5aa2e3fd978523866926829b69f1bcaf3fd3f0c12954e85976498ff65e14d9298218a3155344e96ac11a649a951f37) (k 6 11 0x20a4399b35574db10a5aaa45daf44849b4589d5acdc4ea165db2c46905484d2428aa2a51736cbd178694448d19a2e98455214791d897294c10ba2a97d1ea7))))))))))))))
(br 98
(br 129 (br 96 (k 4 9 0x15917faea661f4b529d33908352b62a8bca4d9) (k 6 15 0x891115e6528ba3696a8aa92e4c93653912d2e56aae9929c9ecaec846a899ad25aca55222f29665795a427d6aa98888bca5454e5b315)) (k 7 13 0x4fccf446665db2c27ecb5ae66a5b4c4857669cec2fe66a589688afe5db6c534d38b945564d39f93334c82b056933c99ae6b6a0b3f908609a71757488a0b3f2f4c9a090526669c5db31b1b6a08a5c855399a7636637270db99aa69d9962ecfe9f9212f5a6ff1b22ed4b46cd38baa68893354c93aa729252a14e4bdaa711325b70b))
(br 92
(br 129 (k 5 10 0x46c42cd9ad921609669fc5c3662e93a375d2969d976a3ad485a96ad90b49d2160a7f33) (k 7 15 0xab0ce51aec8f0a34fc939993f13d9e5db2c5d8f665a96d3135475212a290dfd7667cec539174b459204d32a4bd1a637cd5b2242ab157336785492b17575215dc6c446669da37272a627f4b65a76ff2a2a6a5ab5a222ec7f2de99abcb9c6cd38ba6b0b))
(br 74
(br 80 (br 95 (k 4 7 0x9ac2c36516859770314681c6cdb) (br 23 (k 5 12 0x10b2ec1f5172d65248612a0b04949273f08dadd0b2accb70a4222f29505825ec54d91b2a5) (br 14 (k 5 15 0xcd30411d1cb04d5444cd384823cca494a82889246a9c2529a460aa49f99a58d830919ad9) (k 6 12 0x94b34b52f45995e5b97a5ab84266aea2e65906522cb042bc69709765a99a4a583690fa8b9aa5d96a66982a90c18b911a9894b04cd90a7f091821fcff5d99ad9)))) (k 7 15 0x4491dacad25489ac2d2740d052d51d23b1794917416a2c126a7fa169392745682a894145d9194b64454cf5491b3fd0b167036c96b110d326685e94878b9114754e33d6ae12361ec8d959a5b062e20b2d444ff49ea646e7f09))
(br 68
(br 86 (k 7 15 0x15336cabaa669cd45d956478a32ed962ecaf8585667ea5aa2c125285b25116da7652da71726a454bd4e4c9445b69fc9c4d62a9c9b2649c282a1288a5a8ebfc27ca94fcdb5186da2341575514b66669c6c4d4b5949c26ca7282a5a9389497a82a6ac1335514e4d98a9354552d8da2303) (br 108 (k 4 6 0x22b4119b3554493ce509) (br 133 (k 5 11 0x82a6a4d682c113ad554494aa2c94e45fa0ae14443360b09) (k 7 15 0xbaa3b4b0ab90aa628d2152cbf2ecab8bccc25247a8caf2ee2e88b6d3b252828a5b062a45666a88a352d0570a7264836cea4e96a1cb12c1414a3a664d62abd326422d5213262303252a0a2284911426668ac9c84a22334bd5d911998e12f4b5335514462b1b))))
(br 62
(k 7 14 0x79505394a50b13e40a6a28cbf21d52e109359a1652b244862acd22a45d3b40cdb42c312168bcd4aea8ea994a8284b04304bf3262e40d1794a4e2cca5409152cd52d9135594b594a12212c14fca5126b333d92614815751b4fd3527c51aa482c0dc2304cf0751a55260a7315669172cc88b0b0308d8aaa48ad75b2ad)
(br 56
(k 8 15 0x8ba833521266c84bd0c2caad65aa1236ca92f6b63656785109c29529097b6d1112a4d53262e324cd309152ed6a45a126ca6c5e99a5a90a4d54a2739916aa92f521b688529494db453976b5424d9c294c0aa8e9c2bd4d48194b32305522a4cd9c9926ca12651173fd030a1579a70b46d926685e9a95663aa91e5691154157a54a6b293248bd458222a67aa45994a67b26222524ee149fa0682a053511b4397ebd7085eb3c4a5358ba2281a4eb326a93a52c12529ac55b218240c5ca92367fa4ea5cfe12ad)
(br 50
(k 8 14 0x1038a99ecd2cc8ba067fa4e8ea36c92449aa2a549154d4b54149ac5e524a5275151b64aa2c122a678cf649231109ac54c181935598a33355246d7ad91034397e82b842f4659a6b317c7b20ac18b8cfa99334a52746d059fc249ca129085ec2c9d24c90952bb599294152746ca2c245dc858225317213214151140d2746e7e4e4932ed4a305211aa4e95a5a9c22a493c859b2913f70a4266ce62a19b15304a522e85a6694a129394eb316666aa5b2a1)
(br 44
(br 86 (k 6 13 0x4ec5197a69c6c214b5598b5679114e54a609294462a66ccc1971799a4e45e169a88accd172d6069dd7c2ed0346d7e2cd035199aaf0c13862e9ac748aa52a8a7233622db) (br 182 (k 5 9 0x2ed0b46cdb266a3a16948cd484c18a9266c94c365663da2a9b) (br 194 (br 2 (k 4 7 0x16a8b2a4db2f49b216819b640cdb11936bf) (br 95 (k 4 8 0x9a97b0b1471b16a60c0c5db6c5da366d97c2f) (k 7 15 0x1eca522aa68f65298284a0c948c24993a6cacc70a728496b5b1154a54e3f926335b22947b305094194c354bd8baba56e66848bd2cd4d4fc4346c7b3041c9b2a5538bb274930b8a742cbb24c9d658743d94a36cbe16a5ec554d304a50eccb298bc8ba125a9969b))) (br 2 (k 5 10 0x51294c10b5325166d8c12d5525e8bdad86cc54a54d8d44fa065e9b6bf) (br 26 (k 7 15 0x5497a6122eb5abaa09bd091828b116a08de8ba125f13ab50bb1ee2e2be167f909364a98da9c858bd30576498cd2bdb21825ec55064ecdb46c8ea666dabf0b3fd4e530c12f62e4855b99aba36e8284881a765d8f66dc5c4fabe3f95f0b3fc3da2a54c6d4e1bc8b424b50b8743796a4fc5ec54c12954e2ec932f8bc4d61622d0b2ee068d8bb6dafc6c87b578828e9b64185e9b) (k 5 9 0x5a93ab31447b2126cb04669b6a514a2f0db598f6529969b))))))
(br 32 (br 86 (k 6 13 0x13532491678f652a2a810798b9828aa7ea90609931799a766988157535859feb32165793393a3627e8da2f4b69af44151159a36324f6444b54e62a385830319288982db) (k 8 15 0xd53347facc8a944429ec94ad2549925aa126cb045e99a6da942a4bd30a66242b336c812f4de36516153458496a48481156a92f4db176499b25313a499766caccbe36d2122a5aaa4bd1393662a52a6c0a1765ec5c2f62e531025e9bc66a43331b28b425061b62ed464787e3dc5c47abe57c2c45521549aaff1b254c6d4e3519a155aa4296a3654a26a54a43b1121d8a9d9526a88dac949b35d42488a12b51a8db182a92f40b85)) (br 86 (br 129 (k 6 14 0x7b2529aa5a93a0a88acc8b9179a96a82a5a93a36c10bd9484fb23292d5654d48d2f54554a724d5b2266a93662315) (k 7 15 0x34cdb2224294b5314e69cd45d83593ab3519564784fa8cbb6588b5bcaf17ebb8594b9d894aa2c1325116d8a34d5a71710b446a69a8c12f539325116da7f2715d4d62a36d358ebfc8b917408e1ae8478bf1754830552a334e6a4ccd35e9b71b)) (br 95 (k 6 12 0x5aaa4b5a83352372113abd2066d849c2c8d927032ecdb2066d9275b1b2b32f8db18303478bb26a93364a7851b22ed52334c99097b6d) (k 7 15 0x2222f4cd909b3152944f9feb31821e4db355050b4555e99a305095a90a4d4db528b516aa92f5214d46da069da367f8db85a9c2acdb2f8f69f94a2f12160929bb90bb48f6a6939529299f885ca4795a5398a8cd6ced46a1a66da7681a36a718266a0a6dc2c60a4266aec5399a4694a931825994ad9c28a8ccd474a452a2e9319b0b22e90c5454b66da53)))))))))))))
(br 98
(br 173
(br 149
(br 194
(br 156 (k 4 5 0x276a2c3c4fe229dc9c5797f0b) (br 136 (k 6 14 0x51c99aa661aeeca9fe8e85cc144497254ad4c9c0ae34d5a53f133a6ad2a3a7f2921eafa5e9f9ff51) (k 6 15 0x9da7e43d1545cc0ad230762d0ae31d5169612d71544c12a2b8da5530b8b4dc5511692f1134b24571544b220669c751742cde4142fe9acee045f8a297f7d2d583b168571bb8a15c5513653729)))
(br 206 (k 6 12 0x968f69f92e44aca4151d609934111d5b6ca304c96593345d51264a132513290d92961e93a068aa0b390c4aa6829c8355166da065925a6d2a2a3a3aa0aee94a56f311) (br 212 (k 6 12 0x173815dedab89771a74b60987a8ca5690669b74d2fa96d5e66b4929a3a5e9fc448d85299aa95e6224448dcccd360a534122339) (br 218 (k 6 13 0x489334fc9b685774094552d824bc9ba8ca52d0a94fc7b94a5a8287b4fc97225b254c615a5834119282ad2968a9a08cd36cb4a823653642aee955c6f31124e81a0a8aa2339) (br 224 (k 7 13 0xa3a7e4cd515c4b2544d94daee13f2251554972b8a84a28d3a5b06f32921e93a0682a2aa8ce496b1243d2f4b67220ab8a2cdb105334b30312f45a066dbcc4499a7e618a525c896ca7243d0b45d1b64a2341) (br 230 (k 6 13 0x5ab4e6582e5c9712caee365362e47152db126ea5b0571bcca417e6d8d94aae379a697994a7eb497b0c4cb2d6a3111a699a965e47b304c9bd8a9b051132597411534fcd387a06829052fe163da2b39) (br 188 (br 136 (k 5 8 0x19a8b25e6d0dadb20a5fc0c5f99a82a5e6da2f7116a8294d8ead25d65a9497d3568295) (k 6 15 0x28b815a47754d42d896554ee226661ad2a9aa47ba0ca4b8ae45de522ef29a6a4ea2a5a8ab04a9b655112954d4587a4e81a0a5462b39)) (k 7 15 0x414a1a6a3aa8ad2c4c45451b244b2a548a1b49922a62238d044aa0a1dd426ad53444ca51d3f2557e0b9415445a283652d45244429255125c9415451125eb9224b25c541bb88aaa4d944488a2537290d340e1e93a1739))))))))
(k 8 13 0xbd54c85c5c94a8a88a73032065db6c60953a0aa28887442e2e44539818bb6de443057794a82a8a7288904a08c950aa29c8db5e6222f5036ca6c1773354c938b91742d276d9a62f311416062a4d940cd35eab445db645e062bb0345d4b85841c5cbd40e36bf08aa2ed0a849127e8baeec194897a0a7fca6a20b593a5e85b6c564cd36c954c94d32569564a95a97763667031338daa62fe06659b71788899abb034bc6dc2e7385))
(br 149
(br 194
(br 136 (br 168 (k 5 13 0x115334a534e2e81cdc8bce533147c3a6e326fa96ad36d62d810b511333c68d95a50a2d536ff) (k 7 15 0x2cab8d1c24266ccd475c8b1abf3351dfe324d94156536a65de499c8636be855ef3031835d4db2def236f333334e6f4d1330b93648abede465afb71a6cfc3fe8e9fda4b2a6e59da1414d932499a17995e69ab4d4c3035f45d632c73f4de9a536a6a3ad3292d6b396dab9375a573939294dd2fb1a7e2949732ea739)) (br 156 (k 6 14 0x22a81a16c93648ba4e81a16b92668a9b2612524494a99a1693a0a8b9718aa0499a5293a06829578aa4499a5282a069390585a2b811631ed293653b8ba068ad4521) (br 108 (k 4 6 0x43c5ca6e5f92a30e0b29) (br 168 (k 5 9 0xc929ab6a531b1830f192b6c5d450a2ca59260c552d) (k 7 15 0x29ca6e0485dc4b4ada204d54152914a44a66ba2a5293550526527a6a5b2120a2434d948a6c86ba2f3215c63a11329b48a15a5714fe8a5e4a6cce5ab912d9996aae95d49ef22bb6d32c34d755c6969da8e34e9aa2ae447696b8a8a5c90565945b695d5b52f5153b219dc87a2f539490b296b8ca44a6bb1d5152d5aed2c111748a2a5f92f36cbf5090f42d17b8812e9a5ca6f1b2aea6c0d1542e42c9)))))
(br 206
(k 8 14 0x15d5454515d5f541bba3a1d51d2f68b29364a8a52a9c4414b415452128a6caa290b06d2304c2d5941595294e622a7066a3b69448c93d92149d118a84ac454a18553604ff49d4560cdcb4a7e8aa42515154855160939888a99a7294448764b2c2e2c12a682ae854d065aa29928a8a0aa3692a315282a89b2546d33f1531deee4145a1dd5337b06522176920a94b0493cfd15908d90813c942c948672103a8a736964c94acaa3a7377456236d)
(br 212
(k 8 14 0x2953244c443ba232912760943212a454622a2b646ca729490536c94a72a89b46ca52955c52188a9c3065282a5ab4a72256225452d5a53990ae44a489889715444fc4569485724a52160939549415451164b2c8e91d42d27608ff46c8dd450b90a2a4fd1532440cafc869a8a92c992a29da8a1bceec10bd4869abba7eb994820542d299282ca52d49d696c951505219c894d1c2fe36949fe28f293fd0f57db95f4c999d34a6ad290aa3392665356951e36559aabed06236d)
(br 218
(br 188 (k 7 15 0x282b8a2a25482a1e8bd4d8228ac11834125ca423682a16c194a5a8ada4574a96097ab8ae421697224a5a0b248eb655114d4fee236571a0aa33914e5aa52668a54fd1d455529c91530512488a98eec14c9474bd334fd2d4e5515cc849f94a60a2a4e6e216a82d357d474bed052d4a4a8a2a94f55714a8bbad29fa4ca8ec52f4564311) (k 7 14 0x44464941549b34d1b490a72a5152506236909d64911485526cc54a8a433f0d9a0b0425d15949395a47b456224a541445924e5b2283295acd9609c4a8a424c9b249d821b6a948622304609b2a9755ad664bd1b521388c12d31120a8ab652a32490b051165a245c4c12166f5dd1794a5a5a5514b55d90a724b52f4e622b9))
(br 224
(br 182 (k 7 15 0x1175c48bd0581115949694fca5455529c8a1449225a50b49ca94cc848e8db2fd2f9490f42e72216ff54e42c913f2e377948a940e42b912f4b94a9fa2ad929a30e999bc5759a90a0a5fdde526cb04a9854cdd0f5f54148505a6899d35514b5822734d4bc8b9875151e2b11) (k 6 15 0xb4ca4c120abaa5e909b711171306526caa22648e9829fca64245e22b925264a7e8aa3aa6a5aa2915486726caa2a09152a29c9b52188cdc3fd3f5c4c194aa223ac9a0905888c145642cb))
(br 230
(br 182 (br 92 (k 5 7 0x4b485c854534642d1737971536ef2929a96c4442e9ab4a7f39) (br 56 (k 6 12 0x445212154b27248511949b264a5c9ca8377082b65213269aa5aee7b27290cfc88a72a8a4315192a50bcda47754d77949b2c1) (br 80 (br 83 (k 4 7 0x9caa264a43951fe455526ada4a0a7311) (k 7 15 0x111304c922282911324d94b9113d911bb92149e7e8a86d48445aa5824d2221b2a93552eb49113da7e4862a354a9608a42d31d6f5453352ed08f6bba2a49e7e1b4a9608c1444c9658ec889b20de971ec82c5481b053f5de5295)) (k 6 10 0x29a9fa2ad948499222c922290aa454b049c9159488aa0a454df2936551608a8a5a9ce644ca557188894b064379)))) (k 7 12 0x1455352d544d92a290ce5111151b6229095d2a52160cdc3694a60951445219b9c460921549416c8d9445729527e44521528f660882c0d172f4a95ca9c8aa42a8929545215c8a54b51554521609392e622505514e5115d592cb))
(br 182 (br 136 (k 7 14 0x99d056551d574a436eaeb3ce45c9121b57125237a54a950859f2b99112a9be992a09715060a4e505506434d137a6b0e5452d998a9a0b0426521bca72484a9a094761da42f26c99333a6a5e4a5994dcd59caa25468f15) (k 8 15 0x44a0b4d3259929b0b5e55d454258eea99722beccb434d57642456e217290d370251437ae451cde7754d83291a322b5dc0895575816092942d2d90da42d587b4af268d3f2431530487a2a8b9bc9b94a5b5112f8ea1e535774553f5c4b4d4499b0652d921e9fa3a8b9895e56954d0549c93c2e424850b45d9225d79225b22671b2d30f42c8d8b587d4c68e16b2a666cc9d83410a54fd692e4d987a4e818a0ae34d8b8c9365698a85ca9aaeca52742e4339)) (br 101 (k 6 11 0x8ea5c915c53f4548ac84c0922a8a42b90a9255059494aa8a42c127245652449825cc440f65ad05516d8ba43a22c9) (br 155 (k 6 14 0x8ab6260a83293648aa833954445d9a829b636d0345cda182489b244afa5cd3529505517552b112d2938ff49d829fa2b21) (k 7 15 0x2facaa9a7fca52d47452ebabaa7ea0a5b2154454d7d4ca531117588a5a8aabaa8b64858d0a8652c09454fd2d488d360aa228f692945952d4c96ac154d334e5514fe424e5b227ca6a5622b92d29f91757d8f2433fbb8306d32928f117fa3a13f0345cbd2a572a7))))))))))
(br 194
(br 144 (br 95 (k 4 6 0x2671b15152d8252a2b03) (br 77 (k 4 8 0x24e3da7e67a64a727eb519f17) (br 32 (k 5 11 0x34ccb36c5cca7574e64fe6669c6c5d99669bfd274ec8289994a226a95952a72b4a2b03) (br 23 (k 4 8 0xcb34cdb0cfb18cf999a71b49d3b22a2d51303) (br 14 (k 6 10 0x12d4e5511535d10281ae4548449ca84698b2a951581de422e8334e3627f1b99a764edfe4ee4e222abaec64abe0689) (k 7 15 0x999a65db2cdb14b8b87320e0a0cf99a2f595754b8e8cfa3c6c69cec699b65a421a96a533e372f1b69dbfc52d1599a772717293a222cb5d45d33529050b5aca644ca2e99a9512b49053562b030a9304992d4b28b8c12d5334fccf5c867b04b92a6f25752f3fd27206b523a819fe93ccc60c5d120b)))))) (br 136 (k 7 15 0x2e6999a61325a9cc4318c8358db71b4bcff29aabacf0b1fe9fd4c26e362ed9646d634bda66d897b4ccba9c5c5fab26d99a4a9294552d4e4952a56a4b54e15fb1b02b6d454d54ca8d65458b845516bf1ac955ec3396edb2ee6703) (k 7 15 0x14d4fd15685420bfc0e96a695b0b2bb534fca9a9a206b256c5d1d608699966dc5d053fd2748ca41b717414ff94d4434d638baa69f9b645d2933d1599a5e9391581836d926cc5d274885da064cd032fd926d94b6cc5ea339)))
(br 95 (k 7 14 0x93a5edb2a6ff16a9994a82a2a93844952db5ecbb24252a64b588857982c9a3e2f03222649b2908d9b18cf99a071b2826c8bba968bca5416085ac0ca988c2c6d9fe444c93652158d338d91b4cd172f61611794a0a6ca22c14fca5456079d1b654dfe485152d490d7447a7f1781929504c120654c461640c81953114863791) (br 86 (k 6 11 0x28a24cd3cc8c1ae9031727ea927e49aa631b6c549b24bda6bd0db94a724a54566a2282c0c455b25058240e23bb) (br 68 (br 185 (br 200 (k 5 7 0x4e515272b4c8499a832922f11236859117fa4eaca3b79) (br 206 (k 5 10 0x4fc9cd74b5217411539fa228a99f175ac949b28da2a9caa25a53f4551b9088ac849588a3b79) (k 7 15 0x22e82ca4d949d1b475152a33911b4e5279fad25462b2122eb5c44a09b25c92949d1b3651560aa25a53f4551d9085d9a65ac849588de494aa28a9519c915306424862250493a366ca2ac154521446f3cd13f998d94e6ba42e822238b29aa9a22a13562e446d62431b54cff49c88c2cbaa9a8ac0ef3c113945569908db64929609b25ad178888bca5053251d365392829cad2ae93260c855111d90c46f3b5))) (k 3 5 0x8ac8485a06c9444d9)) (k 7 14 0x4853f33c4469a9f94b8a99f17252b511590a735d276a9a17412236b09150551648db40c67a2aa9152810b2912664222a67c5d6b889036c81bc5cb594a36a2c992d5429b11590a526ca7ea69823054d5ca4ea986de65218899e4844cc44c927ed933d3779)))))))
(br 173
(br 92 (br 149 (k 7 11 0x13b2173528a709931d23ab194d4dd47bb8b340d1b4146ac5e9640d0542e6a4150f42d172ba414bfa2aeb772662feee6fb6ca4264b530d2a546065462e5755126682a8f4db6c444bd4b8794b81a4e82a1739) (br 95 (k 4 6 0x22e9fc6d0b1b29cc0cbd) (k 8 15 0x10b46ca8a8a9cc0c217356656642d03369525e860b0329365513851d4452a89085a566a8b91b45e0640d7a2f0a99aaa68b9454e6065e840e6ab31b448aa4a8af488911546129544904217738b97a4ecd34bcff42d664e6076d1114a62e54aa64e5299f917575338193f0cf4ce3685c5c94a4e64da723e2e8dc0c84aa4bd11b818c1a562e5497a0b206859a62a6361dbc93519649c5c2d6228da2f032f45e2cc85c5c8ba3703212a92f483850cb28c938b952545398197aad))) (br 149 (k 7 15 0x11d0c13663ab2d04a0d150545451e5a8a905a0985456a311216938ff88a2aa2ce460ecacab0a8a92a979b654eea8292f36d754145a1b6c9444bd364e14d8e125e8ba8fa33794569d894e4bf55d055d6ef29) (br 109 (k 3 7 0x8a95266c44bd30529) (k 6 15 0xa35ac8f32d4b998d92f46c98e369da17173fd2715f99a16979fe93d4c4566693a3669cfc5de8aaba8ecaaf21b3174cea2aea825454716a70a6e5252e7303))))
(br 182
(br 80
(k 7 15 0x153b2b2ac285ec3cff40d0b45e8a5aca5050cd41653151b293a0685a2b390ff9ca831122e81a66a390321e169492951ca54544eacea59a70b6496a22b114259a4e55146d094a5156c8b5c4541425825ecdc5d9b240d0b5395d5454519a97ce48bc4521b98c12533f29a4a67f8b32c5e40d7e34d1740c7b1291ed0b599a655a9c4a5824849566952930952958270aec94a8a9c8c990a74416529cb6656b9)
(br 74
(k 8 14 0x25b5122e5a8de84ca49d1298baba84b644c92d6a50ac6a964ccd346d0b848de5aa245da168184634d0b40d121bcb5658bc42d3b40e528ea8a4a55190dcc2d606bf093ca5824c9724a5454bd1b475c2565296ca2a2bea0ab2a9c5cdb8895346ca945d3f84ab451c911dd79949524c8aea5f29415c2504994a5156c8a8a52c1334e1888a8c455d365055a44cd7951d5188cb5452664ee172127e59870996c332232afb33264b545eee54d475471a32cb324d0b37ca5732b)
(br 68 (k 7 14 0x384a93262f2d25e96c252721270c7485a12424a95aa0b290c98ba528e95284ce4819b66090254c446092254a226cc5440922608a570a0a30491264cd2f45aaa4e141652183298a875102a545505888d9253119ccac1762bd671799917445a6476764ee5e939214463610248c5c9f2f6164e5214a60629b115a4999b293a0685a233911199953546172119abc9328b8cd325aaba9212a56a82ca656b9) (br 149 (br 92 (k 6 14 0x14b25e6cc75453341671799a4e818cd2ce1739414a8a72a6c4453553446662af3985c844fd672fe66bc93261a2e4bcbf3356a334a9ba8b340ccb2ec936a92f2fd0342c4bd7759c5e8a54d475160b29) (k 6 15 0x2ed0b3649690b5fa5ee14151502c8da38d448a96681505925e922504916c8a0af2770d5535a582304bf70ca42962eb4a0693977386162a2c9244d98ace4c9aeec28c132466b654a8aa0b11)) (br 86 (br 138 (k 4 9 0x193175ae8a8ea52a3c448baf2ae98351) (br 159 (k 4 8 0xa5a066dc5cff4752720b1b) (br 103 (k 5 10 0x99ac63f95e85a77170849b2a34ce2f1b49c97a4f53) (k 6 15 0x4e4c2a7d5d09988922a0a2c8ba048ea82bd36c6d9a62bd262be579a65193b174bcff40dc25e92922f094742ae2f114bd2740db2b31b25454b692a66d92d5a4bcc4606c1)))) (k 6 14 0xcb8bcccbb17ad314b8bd4d3b4bc9dc9c5497b1b0e18bc2c2ce2e9f9825aabb0309999e85ce51d4a62e9faa646e061829fccd2990dcc85a06bf))))))
(br 179
(br 149 (br 108 (k 4 6 0xa6cd51d2a296c456922e7fa1f39) (k 6 15 0xb34fe666e70640cab30cd630cff2925288d1d510515670f474ff46d032acd394aa2a3a9c2cd0540c9ac5d1d949519090548672bb157536529694d88a430b)) (k 7 15 0x1331531b3fd0b0d659907031332ee36424bd699fe859775a53f81882c2d6642d1b65e148da5e7fa1642e0640d0b3e90b46c8dc0f0a5326697a1626a8ec5ca94fd218d97b4450b46d458190346ca2a3b0b0e8a32ec8da2f03179334bd0b2429fc6c90a228ba37032091b236a2c0ca77313e9f9525ea06ad2367f8bb8597a304a54fe06bf))
(br 149 (k 8 14 0x29b515957609527e9acd29e6629acd2fe17115a41775d57c4beba4eda68ea5933a9a7e47563a897123b5158d5385c84a5a42384cd2fd2185963a8a7f3915351d455a52e22e87d2d354dc9bd5c576369ad1c6593f45609394d497d1458e1e4fa434b5984ccbad5e8abbc3c8dbfc5fc2c63d912feef174451da692152d632d42ca96952428ea3653b55459fca44169a9a8bf9691d4d52da8ad22950514a82cdcff51672d9) (br 95 (k 5 9 0xcf236bb2f4a993e5ec2c2ed1b42d513658252a7f03) (br 86 (k 4 10 0x1515152b172375d54c69cfd032a469a06bd) (br 185 (k 8 14 0xd6b75f4cd2435119a710c16a8bd8296a4d13e216b712566549f48d91b69a164d4b58191b42d96951173fe66a9976197334bd4b6992127e3620b3554e1642c28d3252a4ebb46c9ca8b934fe06650f65da4e24293aee064ccbb33e364d4acaa31754e161d2668d8d38b93e1a71754e165ea062f10b598c6368b31b4a9819215e90b46c631b45dc0cbd2688ba0b29365094455128eb4aa29ac851d4a8bb34d0b2431b16652d3560a7f03329045d9a6a9a162a5218d8bb46e0653) (br 41 (k 5 7 0x46d0342c88a427d0d359a1652d1b8191b40d0b5497b85) (br 32 (k 6 12 0x1b4a92f4598da5497a4d266858b581a54939279995322e8eaf5a645cbd2a535858c5997175753f4d4a98d855d76a5c852746d5d33631c5c85a97332d60785) (k 8 15 0xb5354858a8ddd3f819946a90b40ccb9d11749e66858b581a544f9965490b599f45e93354d0b40d2a40c858b581a54bd3590b19aa8c0cbdc58a922e42d518493237a5506216b725e90d45664cc8d9fe85d44b73359619693ccca5aa65eb4c6c93e54c6c46e2e4466b0b176698d6c58c14194b59a7f033291b2527f97ad3176a5a370326aa9c2c8191e5e93e231521bd2a2a4bd27d5342c9fc0cca8322e4f97acb21642d6e45d2f486a2b305e1481a164790342d0634c8bc2c5dc0c8f0a92ee3669aa685935215694fe0683c290b0bb8d9a646d3f81aa654e1785d190b40c85a6647e8c858a98d9694fe078511933297031b282c2d661d2168189f42d031f4bd358d342d031568f266a993e85a065e9af0a46c9f42c8bc0cbdd189aa55032f5a32168da078511869a0b173fd1b22e9ac2d962f)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 0 := hmem (159, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 0 := hmem (165, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, false), (167, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 0 := hmem (168, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, true), (140, false), (146, false), (143, false), (152, false), (158, false), (161, false), (164, false), (167, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 159 = 1 := hmem (159, 1) (by decide)
        simp [hcell]
      · have hcell : c 162 = 1 := hmem (162, 1) (by decide)
        simp [hcell]
      · have hcell : c 165 = 1 := hmem (165, 1) (by decide)
        simp [hcell]
      · have hcell : c 168 = 1 := hmem (168, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1
