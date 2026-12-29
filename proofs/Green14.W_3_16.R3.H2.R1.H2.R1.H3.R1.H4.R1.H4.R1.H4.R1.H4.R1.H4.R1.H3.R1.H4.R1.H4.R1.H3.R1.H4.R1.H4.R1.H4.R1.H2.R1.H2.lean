import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` into 2 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 1), (99, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 1), (99, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 0), (145, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 0), (145, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
  have hb8 : c 129 = 0 := hmem (129, 0) (by decide)
  have hb9 : c 97 = 1 := hmem (97, 1) (by decide)
  have hb10 : c 106 = 0 := hmem (106, 0) (by decide)
  rcases two (c 107) with hw107_0 | hw107_0
  ·
    rcases two (c 102) with hw102_1 | hw102_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 84) with hw84_2 | hw84_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1, hw84_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 99) with hw99_3 | hw99_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1, hw84_2, hw99_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 90) with hw90_4 | hw90_4
          ·
            rcases two (c 145) with hw145_5 | hw145_5
            ·
              exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 0), (145, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1, hw84_2, hw99_3, hw90_4, hw145_5]⟩ hp hq hsym hr hb
            ·
              exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 0), (145, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1, hw84_2, hw99_3, hw90_4, hw145_5]⟩ hp hq hsym hr hb
          ·
            exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 0), (102, 1), (84, 1), (99, 1), (90, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw102_1, hw84_2, hw99_3, hw90_4]⟩ hp hq hsym hr hb
  ·
    rcases two (c 113) with hw113_1 | hw113_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 109) with hw109_2 | hw109_2
      ·
        exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1, hw109_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 105) with hw105_3 | hw105_3
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1, hw109_2, hw105_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 95) with hw95_4 | hw95_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1, hw109_2, hw105_3, hw95_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 99) with hw99_5 | hw99_5
            ·
              exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 1), (99, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1, hw109_2, hw105_3, hw95_4, hw99_5]⟩ hp hq hsym hr hb
            ·
              exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 0), (107, 1), (113, 1), (109, 1), (105, 1), (95, 1), (99, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw107_0, hw113_1, hw109_2, hw105_3, hw95_4, hw99_5]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
    ClosedState 116 238 (0x100080620000000000000000000000000, 0x5c760001000000000000000000000000) ∧
    ClosedState 116 238 (0x100080604000000000000000000000000, 0x5c760021000800000000000000000000) ∧
    ClosedState 116 238 (0x100080600000000000000000000000000, 0x5c760025020800000000000000000000) ∧
    ClosedState 116 238 (0x100090200000000000000000000000000, 0x5c760401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080204000000000000000000000000, 0x5c771501400000000000000000000000) ∧
    ClosedState 116 238 (0x100080200000000000000000000000000, 0x5c771505400000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 132
(br 144 (k 7 14 0x146b30553e8a6d2d27368ba4c61a48d312cc65aeac42e569aea1a8ea0453e46146628388ea050d5ca44102a3368fa5343cc347d58b2448c63d34fa328465664f9174d368c91e555196ba2cd078ea6483a461ff2341e3a2cd1f86ad45a91d2d502309720ca28a334d4753207fb482abe96a7d2e522bd) (br 137 (k 7 13 0x13329c913248f96a568ad465079aacc4593622e9e2fabe24eb12ac53ab53e8fc5c56956479360c293ab5225748113693a2aad2ad322b56ac71198bae2a485991e431ac572be839fc83ccd0b9a891a6b415b41ee949a9449aa0e65646ba5255d14f58913358aaf450d2949c93cd4a5ac6abd05499194949ed213ead1477324e9b988ad5991f49e2b0d) (br 88 (br 134 (k 5 11 0x8ba1f310a5a4ecbafe77c28a30be8b27d5a0f4bb49d37232468ba4e8fc5427cee569165594eb3) (k 8 15 0x31a53232629aa8a8a9312ab23456ba48d69225074555a246cfa76772469f52e9b1716d2862a87b5d2b6620f6b64cd17a68b793d3949e4623f238ab1c2a9923c8ff0fa9fb686d168ff27d0f0b71a1b597082a2e1573ae89fa68ab1e89f0da99268a32ac1e4fa70a7d5ab30de54d4991ab213f2316aff4cd0742d0f4a459ab3274666a24e48e9b4114b9adf432e4569ae8368622a8525a9f4ad8a893a964c52341d6a8ad4c36a325acd45a4a2d2afa32d764abd)) (k 8 15 0x615696ac71125a8dab309b15c6b244815696a42c349394f47cab49e2e2acb55e9661565d95a31c348122c26d5a4c9c2489569f13eb33c83cab4c92eca72ad1727cbd2ed2ca59431773b13e59d2e4e99a2e83a1612e25e9ebfabe2f93f1741cffb3a1c6487d2b453cd45696b49599194945a64a32afaa0d75492824ee931d454939fe3fcd57a049bfc8f27eceab937231724dc7c4eeb63253e8fc9c50e468fa72ada4e2ce770f868ab2b49115a4e5271d5224caf58e1ad9742ca7286a78c929e764dc7cc1acf0f27e2ea3))))
(br 138
(br 137
(br 134 (k 5 10 0x4f539485315bd0f47cb7aee87afe8fa733b4ad27) (br 99 (k 7 13 0x13916a4e9333f95689464509649c87d21c734ad128c98450916998de690d2a6a32449c40ff48d3a59224fa1f4d21bcff438e6b11194e9392ac9d5887d22d42e111d1f45526ce11c92b484de1fc9b386462baa0d1dfe99) (k 8 15 0xbea828cac4589e4a1324e113d5349d1f5626294e5b88726d3e29a83ac4ab2d4da29c9f3bc84878a793edba1e83a9d1624e70a7e8e1f48722e672b08799887a094e5a88f17c9f47c87246ffa4844d24772b507b38b790e7fd26ba2770f28e91bfd1f9089f49d075fc99a770f95acc27512509395a8b50da5a91219133b5a0e4926339a48891644cd314c9c221513810ad27512508d24caf26107d4c512509c2348c6ba0e64f936438fa992671918a3eac64223b3351e56bd)))
(br 112 (k 7 14 0x116599e43c92569465390e28c8619c84f9f5173ca740e2691e53a2ca1a85262aea9a9e9694d4793e86d4d48b31d174ea244e62e45a34574fa92895ac5168b91f3fd661f48d4753e166791a61aa11421acb1144308a48d2851221cb1b4af214643963695e4d220d330fb750c246cf6725653d49632bd0ff4f94653956246959b5710db5d2728e8c2595982cac487284a321e51aad8e48e2e99) (br 142 (k 6 10 0xa74ceb2bc9a4248722c96b490de4990528d36348d64144f1ad3b3990e484b37fa6445d07439fec9) (br 127 (br 145 (k 6 9 0x2bb595b4484bd4c95b1ac7f449427d15b574fa1f69e9295427cf2358bd4ed629097c8694f9fa4a939259ca6a69) (br 165 (k 5 11 0xbaa2331147b3afea7a72a6ced350bbb5a83271475ec1c6394f5ea1b1f) (k 7 15 0x2cc53e42aca629ca6a8ca833f2329ac7c90a0a88aeb2726aa0847d6645c8490cfc8faf45656250af30d92afe20c99526733b1475be7e9c8bb65d6f9384f6fec5a9f2159c90ab2b3a9f3f0b190a634924a93c36776b2728fa6a4fd394ed7a86d8c92a6a16b594164e839058f8a4a9a5ea1a9ad645d16686a6ab14f4a4c16775b))) (br 152 (k 5 10 0x23cc9d3d7f4944fa7f110854f91e2fa3e4451f95a7654d1f4ae2e2f52b45e0e9b) (k 7 15 0x27d0d1454fc5c9ea2f2b1532357f4e53f1f21a2f4a3314ab47a3e07f3f192429624c89d2658a2f54286a7c5a9924ca3d0e22d17266bf9764ad17a791e2ec939fa1cbe23d1f29e47932873491f23c873988f2429f13e27d124fd424ca1cfb27))))))
(br 144
(br 72
(br 131 (k 5 7 0x4a56a5b9628b0a1348974ca522c572bd2ba5e9355153f4ae3a81) (br 145 (k 6 10 0x1dc9b4ac4c8f25c85aa64b98ea6a86e1c9c85cd35354370e17293c3cffce94c5ea1a690b9328973b93f4e4bb25d367f) (br 152 (br 149 (k 2 2 0x47545) (br 167 (k 4 7 0x595755753551434972a2d351d) (br 77 (k 3 5 0x44c9727f1f49d17) (k 6 15 0x44c93a7e49ca7a5a6616ab125ca33b85aac4a31741609c2facebf9169fa2f930d35f2ad450e89f31c5e2f4b520dcc093739c8d3a9)))) (k 7 14 0xb9524791a434972c88ca2acf23fc7fa3abf972bb185392168bc9cbe3fd27474a33f1871a4ab1fe7f6927ea78ee24d364351d5353344f0a14c9b1ded27b27e6389f8ba562f481514c727e3e23c8bcfe4e97))))
(br 92 (k 7 12 0x6f4fd0f0975193225c8f2c49b234da234f21b4a127e8b8daa35aa04479024c897264b13687d284b151899234b15d84f67e972aca123c17c6f4b91e5da34f206b9ea3a992848d2ed6ab32569e8932849b5a87726d2b92c343f902588fa4c825cca828aa8f59159a64599f44b9463f90ea1102b712e50aacc2bd) (br 127 (k 7 15 0x15513b454744c8bd314b13693d284c907b3997643a653a2aa9ea64bd314bb2dcc22748d284bd1665d97a993e8bb4e46498a5d93e6137dac0c2995994627a83acd3a262996296e2757a133234c5635d13a274a15e9234c562274bd2c4a15bd3c598f6839074e8b12a8a1324c2166991e4da2ce8facd3141e17252d248cb3ac8b19c89b2cd924c46d23a5d93ab341d2320e918f663a6d32b5) (br 77 (k 6 10 0x3f91e8b45d2518a8fa2655a9c48d0745a1a20e3da657a63ad413a59588b1234d28c9532348fa8c191cd272ed326d0f64ba8a89a0e79) (br 142 (k 6 11 0x10ea12f4b51946d1c43245943a0427c8f1fca8892be9bc9343a46990da192874e9a429c612744e91e49b256a3898a5e8c9274b5508ab285327d) (k 7 15 0x4facc1f53a4b9324d61649cfc6f4510bc69b0a568c84ce569ea32b30e66da6887a3eb3166559ef0a21a69b493d2570f53c5327c7f918731335d52e0e0ff072be4f8deb343c4c4c92b41e2614650964995a913164899a410237cf48789a64c331))))))
(br 135
(br 90 (k 6 13 0x4ca523d14c63a1aab1fd07112649f41f56691ce495a0f4517a9a8932658e869134953f39bfc0fb3141c89588d64ad0d5150789a44918da112a323499285664162eb9) (k 7 15 0xb9264c22e50a93912a32564f98e2c5c214647932b35c9fe4ad1756c1dd2b2b56251cfc7b41d23450fa9587d4f4ad6397a869352f50d7f81bd4650932b3146bd5c83c9f48d2b4bd7085eae47327e86bfc5e95ae1308919129887abea9a5543d5ea1ab121a6b26a95a1b1321a2f55b91912a348ce45196224683ac4a322f057084caf5072cc61d3591b1c53a672b2576916663d162624b5d24b3f4d5fe9d))
(br 156
(br 147 (br 72 (k 5 8 0x224871ad2309f4ba4644b22a31754c44ee44be2f4ad44a46b123f13) (br 90 (k 5 12 0x434992f517988b921cff5991744a478710d4450e435362cd735b1724caac3fd668ba6345) (br 78 (k 5 12 0x2cdc228b2244936a321c59a46b122e8ccf4598f64497a95a2f0511f59a4713) (br 48 (k 4 5 0x5643ecf50527a829e48ba4b0d) (br 42 (k 4 7 0x8ba333d51535434a489f3e91a56a1a79) (k 7 15 0x4f50d2b289a0a16a7a568a35261b5d26a4d6ba9ea1b750fa3a85a4695a1f4be3dd146385951832c15355e87d9e93d2691a86a142051a5e9174961a5689482a7a868fa2b73355eba3147ba28bd4347d3150a310b9264ad9e926628b34c5235893182a263d11a92a0a9ea1a234812f48ba573d4350a49)))))) (k 6 9 0x45c6b23eb7ac69da9ee122e9da1c31c8b1fd45a689f47d6645d494ae631308f13c5f57c8cc7d66264b128c8ba457ab9))
(br 162 (k 7 13 0x14b08729c9922d3a45d0ae14ec7d1664fd5f8ba3e5a9231d0faa6a628390748c4c12e6f17c95a331f57c8f59922b9051a7a3dcfc9729294a7b316393510e48a5c589469ecfd314f89f4fe2e1427d1fe4fa268fa648b05f4fc5c45932928fa5052522dfe9d23e2751e7fad56727) (br 90 (br 159 (k 5 10 0x598feb906d48c7b1f89e8f8bb0ab86a4d1f2f83f47c5f6396f27) (br 147 (br 143 (k 3 4 0x252c74345c9feb3) (br 127 (k 4 5 0x112c72f40f6869dc3444aea3c97335) (br 167 (k 3 7 0x15b4c54954d354ad17) (k 7 15 0x22451d0b559324eacc2265f988891eeb61324ea3d675f0932ecbe5983c59a264f45c933052c513af87d231661ec892cd17af8bc1564c8be4393a8f59a478f262918fc4ad7344ebe9193c0887a9ea0a899576f)))) (k 5 9 0x1321395647e6283ad31326a92a3a9111f17ca159a9eb9))) (k 7 13 0x21c4fa8c7909f3fd1fa590dacc9c1fc9f47dc241d0e4752223ee1244879d847acd07898949935d525354ac7093643a5c4fa3e399fe52529ad8e112c5f1cea2b31414451daeaa69aa2f2325627e2ea48948d2c7524a7cacbd45ebb6993a7427d463c81f926449fe4fa8d5993845d0e51962e12453b27a5888724ab14883ea7c8751925296aca7b5db4c9d3b3f))))))))
  · exact (br 138
(br 87
(k 7 15 0x11a4ec4c4ea1c4ec843597a4692e4383f1ec43a2f0737d3a32439464da274aa11989b7d0a81192712065993350436a6681a42df45d02790814d90e4f956478e245d1a25c8d24c9f56b6411e87638df4082ac4c9b4fa844f92e1e4348ce3c9026d4d942b1)
(br 127 (k 7 15 0x4da7c27c976da6a8698ead20a31a764389b1f4871074ea9a4851a89a3a7312e4e90a9f48d3221499132ad64acc99882a3255166612153227db2bd17aa107d4d95a639265092e25cad4c92537c99248994282d73b4d90a4c926db2cc92c34f2b1) (br 137 (br 57 (k 5 11 0x2324eacc4796664a7ca10f23f906428856f9164394249d32b111636d32ab) (br 67 (k 4 9 0x1364cac44facc0be3f8f623a2d423e962ab) (br 52 (k 4 5 0x2acb11164c8c920ab1285be9b) (k 7 15 0x37c6f264cf28b272345693a5e9323c88b2149f265626c9f4589b2231922d0994f9561e49d4d8dc275364f97a589044697a588f26c86f1be8b4d92c5693a4f97a508124993f8f29b58954598f2589561fc4094258b7c939bd365f)))) (br 142 (k 6 12 0x5909b56b64409263e956790813c87d8289d9f642991b690b24a10f2649425f0ad23c934099241532509a4429565e942732b622f4b56e6e6da6652d0545e561574b192b4cae0e87) (br 152 (k 4 6 0xd90b13e8ad285b21a4d9368df2651f45d0a9b) (k 7 15 0x2d6339bf2b14c5f11a4c92eb323c8ba4e2723647f6dced212c72a2c49aa73bd20aa5c9c1b47f58933a93e92520b271254de771724303c09174ac8752d27416da56d3b5fc2a72557490b7e771f0df4964f2b1219dc8d03ac86caea509567921c5e94255c850524220b215a493c64dab1a78a9a7f25162909425db7ca4a6f1723f2b0ab43892b22b345cf20e6c8acc9f45d6290c9c9ba5703a2a0e9b))))))
(br 108
(br 153 (k 7 13 0x11753cff14f9890fa691943eb6b3a3d3729e98a7e23d2f2b13e4b9425d9565cc7d132f6254ad57895264af8991d44d194397b4e442aac9caf6975cacc2bcb959c8c2429fd3d5e2bd2353c932857215e5093a5ec8541515117f8af53e2707) (br 135 (k 5 11 0x156b93fcb3a426da568fa273123e7fcfd2308793a2622e92a54ab5cacd07) (br 129 (k 6 15 0x6da432522c9907f2849f2f4aba589e2e84dab49f284bb1ccab6da431d24a1424fd2c83b6e3a910a12993f22a2e3eae44ca4a172b353d2390c9c2651759a0f13) (k 8 15 0x136db21d050af47d66556624d6471315e4f9725d88ea7c1857a27d1aaf1314aacc40966b9274fa27c9d44cb3284ab4c913458ca8c246abc4695650ae62e41d2b262af29a95a2e83a62b992c843fd1fc089b3ff26265174957623b8d2626d2769647d239ccfc4961a9196627f1d4649fc9437cd52b0b392c34f226c8f1328cacd0e13f92c7d3548c4ee4b0d4652a131ae9f427566994964231c266b6bba5c8fa8695cfc8e89d9f68221a950fa38af49d9289b21c9d4cace0a2bd4b4ad4f8b846567412651753c59c8e2727))))
(br 144
(br 78
(br 89 (k 4 8 0x23b174cc8b09984f074651d155fe99) (br 85 (k 1 1 0x99) (k 6 15 0x9b1444fabc9fad291a0e9c9458ca042bc8f64a726120e3691d919643e95e0df45409e4710ee8390e40c955793e9126440a849ca0e1c6528c90721d32bd)))
(br 54
(br 94 (k 5 11 0x24a998728ba343e892b1144611c455420cd6329889b5ca042343d2c57291) (k 7 15 0x30335595556f979545555962e9997192ae45ca442555e4f949515594a53158971595594a494a4ba5195915a5555c846b4a32ad2aaae549408af162b964d7448cac92aa28faaf0aa1e4fb134c5624681be97468b14d956b3232aca5258b524a5593c992594c91e6ea95136588fadb5c8546068babcbb4a44d95e4aae5234d1625d894a16b92cdbe2ad1613b46b4ab4ae64b0d))
(br 48
(k 7 11 0x9508d4355e474b29111aa1264245325d95ebd07b5c4c921d2e254814344aaf55e24a0f63aae8bda6a5cbb4cae44b927434714fa624a97a12e8ca047503daaa32955c8bd1fe89a34b94cacc0fa971942ea54752844a92e395c932ab)
(br 42
(k 6 12 0x7d1364787a26a9a498fab92843eabc67a462e4afa6ac41e4fa16a1a4a48b892a12657a09982942bd24b0d5c9071444c50782af56291)
(br 36
(k 6 14 0x24d724c9f42e499a28318ee1fa0a8b9b6b926481c6a3425c935c902509331d17220aea929170d00f4bd2fa0e4ba6d765089541c5e895755155e26ca117a995c96291)
(br 30
(k 6 12 0xa107524d72558ab4c9431d08ea646321d66558935c9627d07d3fd135995645c3ed1441f429fc95728d0b92cdbe4593f92c3425d0d255725e9424356291)
(br 24 (k 7 14 0x196bb2915d2c4ca3eae4ae9645ce345c9634510d5c916488fa11a9c9224147426cb12849340c499fcab5c974589f6ba0ba26a3a86ae49112846c5d2522c589f45d0b19ca5223592a48fb5d1172e9163ec768a79) (br 18 (k 6 12 0x11eb905449572b4a84674825795637c355ca344d156579132acaf2c4a1a28334d0a16f8de45c345453b4d95e479569992a459331d12a1686a328af284b9468b98e97a91) (br 12 (k 5 8 0xbd254791746fc34509621d4a11457a8685c9f45d3cd744755d174f345) (br 60 (br 186 (k 4 5 0x7d1723ed3426882489170d) (br 162 (br 142 (k 3 5 0x45c8b2647d1725d) (k 6 15 0xa3916683a7e7d172210a4710fa9f96459a0e4115e599322ccfa458e228d343e81a1c451a6a544c8d455932459d43fe9a535723e9342e48d8b8de458fa5d)) (k 6 10 0x142459331d5348d2447d16655875166355c8af2ac59ac422ae4fa8e9424948b8684d9565893549542b9474bb5d))) (k 6 11 0x2e4992c4950ea2f48d19652414a12347d1957213e5c902bd2c5324750d33cb35d0b93eb3a3f92a86dd4a6a3a0b28d475725096345)))))))))))
(br 156
(br 78
(k 5 8 0x1132bd275a493cfd2325c204793e93644c794155eb3)
(br 66
(k 7 13 0x45a0443d278b8b348e6630916d0cd42acb38991f4d6b22e49b6d9635d159ae9a19a9f4a0889ccd0f4c527aaaea234b150494ad298d56da5048b266ca1626dd56babd0314685a3e86553d2b1626dc3d035ed3493a0645a830d)
(br 48
(k 5 10 0x2e54d1f4ad2048d2642658e4b93e5d8204d71323c41414875797291)
(br 42
(k 6 9 0x5090e3e9744d5342849724d730d2b44f9164088b0c4454955a24e87c157a20aa590f3f1be87cc493a5e1a91)
(br 36 (k 6 11 0x40d4da2a6c46abc5153543502411f4a688a3ea1ab9105c6856a6a25a68b905a32e361a234755e8fa15e4baf43dc347a2f56d5554d436ea2342d0f4751f68a91) (br 30 (k 6 11 0x2c4589f4990595ca6a8d13657ab4348825cc3449d131364692632a2d5a50972434ad2355e2c437abc59234971d57a91) (br 24 (k 6 11 0x15a910b358a0a6d9361725892305938408ad48b3c4dace2698d744cd723e94d48d3325d238d0790f2ad5759ea68b10fab959a6345) (br 18 (k 6 12 0x5355d4d45d16537451044d9424c91a6921c574ba1a8ca268df2051ab9162114352057a06a790b4451955a91) (br 12 (k 6 11 0x5350d0b12e4fa2e4ba56d743da624b86a3285cd74fa1688131c8b5695d204589d47d1657a9115a489351d69b45) (br 6 (k 6 14 0x162af1755744d409050d18d8691aaeae4589324b8be7d21a14a9a4697a16857a350d2c8fa17cca2bc9927cdb2c4a12e4ad434bdae8390754d0b4751f4bdba8ad262ae9054d0742d1f4751668a91) (br 162 (k 6 11 0x7d0b4591a4469b6752c4ad15a0a88bae48b468ba3e8ad408ad1041bd725d1d47dae8394d4569347da48b279) (k 7 15 0x4342b2b949d13414baa685891a698689920d74ae88157ab426c93589327d0d23283a3a85a4d55b5347f3e8811f42d5e833c41589765c9f4229022c4ea3eaf493a9a92ab49892f0daea442e445ae8452e4593e94d554bd0f30d11a3a8fa434ca1947d434b220d7523a521a5689a8b214ae4451954d434adae935494fa0ee4f8d4811646511422af50d1f4348f23e82d32dd5238d))))))))))))
(br 78 (br 168 (k 6 9 0x4ad1f15e439ff330913252a43949264c9a59692649fa460b272b2b391718f1d4ee96475b7032ce829b70f) (br 180 (k 5 8 0x89a0e918ad41dff3328a48d134ad222f54264c9c49e8b0f) (br 186 (k 5 9 0x2b2c4993355550552493ca4349923c8e2509324fd4d41d2345) (k 8 15 0x4b1f48d54e662bd138194993a1e79046abd138188d54e668792356da94a64e9112240a063c93243d9261232acb6224e7fa264910eaf648e21164950932176599bc7d264f24fcac9330728483a7ead48d1444d1d999234752526549325299382c9329131e063261e2bcab15e939be99a5c4aeb26dcfc4cc1c8c8f24cace8b99122414d24cd2743cf20f31d4c91d2bd9224f1d556921fe8995ec91c4a12644c9e440992312924ca468b8d13e5095e598a795b4d25d3f2cd0799847a0e59c744889e5092aaf2b659c4e0617b5b20b3f2ce4f81)))) (br 162 (br 60 (k 7 12 0x267410f5290de4c8a0d664e1757b53d4399c74a09353ea5226db44d61e99a3b4d22e999164ca342b4a12bd8e4a8cf4fe2e49c9aa7e9ba4f172652909336ab2cc8b24ac9606176939b4ad2361e25d075ee6691) (br 54 (k 6 12 0x44caf15d4aada4692e559034dae4710ff25caf24d92349728cac426d72248a214d928ca0440d7231c870b234a555e1722c98e34a92512ba3d5893e1a55a91) (k 8 15 0x811c5665c9571d5b421eb36496243d331bd728c8fa312ba16a9a2863a2849946e04948bb2ac938de99ae4a18e91ab695d5c69b691029aab24752b511264392e25559579760b128852188b2b93e8af4684c944811c4589a55a910991c63a1f462477020c51aa88991722555f1d2343b9169a862ad488f42674b36c67c4e3a25426cd69a44c81b69620958eabc9f36ca12e56d534b1142ad23522491414a6ba2bca18ea9a4748996218ab52255))) (k 6 11 0x4145792a829b65095a690955794256d648191d2355e4cd0f293274755a509e44b9261072b17a8f41d5e6d90312b274dae44147936d5a4f97299)))))))
  · exact (br 92
(br 90
(br 129 (k 7 12 0x2b95a4c4fe56ab0daaf10e4086dad87349d474ed431572667221d4bb6cad9e4f4794853791a3c4d4819e8aba5899284af908ab2bcb22acbb224ad264db0713b569420ee1b4774793248b3d07558559326b1b48f41d5f130a183a463d8bb0fe478ee35d2c9fa0e8720f13484da48c90a27074fcb29b) (br 134 (br 54 (k 6 13 0x7f224ee359238f88947a8ccf2ec1051eaf051a272743d1ead11155a341e8e644e4e6f8a39fa429b) (br 49 (k 5 11 0x13123e8987b48cef2755c95a3f5111291d2c67b7c8fa27094842ac934acef3f) (k 7 15 0x1531265dcad1f15f131468e89b2ac932f84d91e499775b4fc532acf60f69b2763da3cbb24e461be42a8cbb0c2ab1055f4489321ca1679dc43d174ad13988a144caf678959de7e4f0a609b2eca3476b69f8a6559ec3d97c1d63b2333cee59))) (k 6 11 0xcf41c499742fc747d2ec514faaf0f6a31466d23428c8735a0e5d95f41c9910b9fa46a32443584cc84df3fa6c559224daecef17)))
(br 132
(br 77
(br 109 (br 131 (k 4 7 0x12329b29046beaa247cd48fc94234e6575bf31) (k 7 15 0x44cff14129f3b0f6431443697d398f894a731f50c6b8b9294e6274d2524ec28dbea8c95398f9438b9fe466068929a89a968be1450d134ee5290a4b692729da86206af50e8e89a2e1ec35a3c7717c6fa783f9b2488f44c8fe851cd398fc8c28a6cd75995c5218fa2e47c8fb7d39899ff31)) (k 8 15 0x1dc98a7289a528e94b2c64a1be6ab891347ef6bd30e41a3e61c8347ef661d1fc7c84918cf29a67c7d4f1bc91a9e938dcdf3b9353fc29f434d4ef232733749f1ed1c345d491923a6c852a297232471f49c41e42a5c957a4ec9d99f1f2ea90a972386d4c50c4de4664b073b5888fd348fa9f2323ecf41e965757d23e228db4d2871d2f6424e5355143269aa2aaa750cf1ed073b97a66d1940df48fa1b3b89c5c56d1d45e9656e2658a422b74323d2e4dd212c6460eaa88bf4349489a3e0f03))
(br 131
(k 7 12 0x4742ae9ac6a4a8e8af2dcb114b3baae6a9554c5f66a2ee52a0a329192948e3a92c0c2bcad2dc9525cf62b6af2dcb6242a5cd52547556bd2964c6d6264ad1dcb15d899dac2fa66a8cd5571716ebe8da5e8a1ca51922ea5c751f08f9ac84a5a2731495562ac8f28294a4d32db)
(br 137
(br 103 (k 4 5 0x21aad1224cabc23e062773512e1aab) (br 145 (k 6 8 0x774e4fe2b677878a0c35178fa8c435212f5466d9328f17a9086353e1a0e74f585196d86b28e2eaf) (br 68 (k 5 9 0x2b44a92229aac13542b6cbd40d568f26449d1f86a2ea3) (br 152 (k 5 11 0x5ea1a4692a5196e55dcc45d21a6a1b9709557b2e519949aa2ead) (br 180 (k 3 4 0x8b86d6da1b4d) (br 187 (k 4 7 0x8f9aa8e4cdb74d11717b21a6a8c869b6b7) (k 7 15 0x36d0d21aa32ac4288e869064a91a1930d232bd5190e465612b495434a3479354344349edd899b6c368f9b5564850d36d6e48455c5c3697b0d0da589065bb6c6a5ec631dd1736c8616edb15717434a34d)))))))
(br 143 (br 109 (br 145 (k 3 5 0x2762873b0dceea3) (k 6 15 0x4ed46399dd1953c8329e4ca3239a3c519265b9563585596e2dcec933fc991cd1e0eea323cb7c995d4e533bba2411e5ba25564997c5d8ee478e6519ec24ca3b98a344890d348d2eb5d2f69f31)) (k 6 13 0x65234b38a32ae9658d34519414ac74588a691f3b48d465054f1b34d27723a5c3409520ceea9a9f3b4cc9dc369a2ad9e0e74d2f4812eb4f98c844ba9a9199e48ccfa58775d95717)) (br 155 (k 6 10 0x2970d59d212432342d0323a49d239a92748e1a48e062ae2e48e42679dc434bd92a3a908b128e2e85a0683) (k 7 15 0x4845792f174ccff0af12c6b1ecdf4b9b6adc0c262959aabaa58ab2467fa774b869238196110b2ad3b318ee4ecaba98cfbda074f29abec664211291d3c0d723a7a62af24ca7a62b713157912992adb62decb926a38dba7c8d33266a1c3c6da430b24703b38bd52ca5c350321e86a076701ad4791a634f5789da6691d3d4655b6eb68f))))))
(br 108
(br 139
(k 6 12 0x13d13d40a841fe7625c8395a6e2552389a0eaf15e8726e8393d36c6f56aec1b45f19caf33c979584491a48a22cf57caf1fe264863eab1331ae3e4dc873ba4e48e26a3)
(br 153
(k 7 14 0x6f8fa174d48c15f054f60ea6a62918db2108f4aa6e83d4d3f070abcab2b53d4acac4a895c1d1f4b90e1bd1e42882a4297244ad5b91f44d560d71f44c8f51af485a56a1a4608f19cc2ab28e3e22626db)
(br 146
(k 7 14 0x43a7b35098c34eec7905a9c9c9e9054f64f2b10d4ad3d93cfd454e4578ba5353f4c53b86a7a254751f4db2124223b274ad2341d0f486ba2629fc9d0f48493a1e651a4752b47a36af448e72284bb2acaf87b6c52cdb569834eccf21c9712e8f5088f558870be454853703)
(br 160 (k 6 13 0x4f52b2b12b5eaa72755d5152d4524f3f4e491a4ea5a8a9f91947e73351764fd56578de1356d534ad9ca8adb09723d5a4744b96e7d508cf25d3f558972dcbb2993703) (br 181 (k 5 9 0x2566da7e9ca6cb7262359b6af28c5b9764993f36d5e24f2b4fcdb4a840adccf21caf509467d) (br 188 (k 5 9 0x1134d52b36d232eab0a0e9c847abc9527e91a8ca13ec8444d0723d5e509570f1215095b03) (br 62 (br 195 (k 5 10 0x1b48190a1a9f9b6af2422de1a818af6da845e8da819b6ad1b6a3) (br 202 (k 5 8 0x2628cabc5eab45755e574972054242d1348d472121a28d7b3915b03) (br 209 (k 5 9 0x4895a51af44fc4f1669e36c34579469524251b6c48d0b5095b03) (k 8 15 0x49ab495272af2569ea84a30db578b72bd4b2ec97569425194c578db569466f27a8c895a7e6dabc40a844ba2691a8e4250d579392b485191dd459c84ba86074f2065750f52d274e53f36d5e102b733c871023ba5c838d641a4d4240c6d2f4db5692136d47db272a5a8a93a7e2f656465454a891a7eaf2844ba8e422bcad28db6226a123cad81f341dc6386a7e958da2bc49c6d57caca34a8af4fd0f49c91254ad28d7a484a36d84ba848f2b607bf0bd568869b640abc40a844ba8e425851193889a3e56946bd436722b5552549ca8607b1)))) (k 4 8 0x11f44c544754d96e51c8462cafb0a732715f0f))))))))
(br 144
(br 54
(br 77 (k 7 14 0x17c75544bb0a3c7cde29a56839fe81c941fca337814eba40a0ecf238b29887f287870ff533584b8ff434fd310f74d5fc672630728e3f1711a39832aaab4d745d8d68d4752a2347b4fd316d91d2350241e064a4ff86b7c2bd2a2b90e51919154fe5d8db489195890299) (k 8 15 0x244810fa3a97a40835896871d52a23d1a2068323d07488a58d71323d074cabc41d224680fe9893c8f0747d323baec47a56838de1ac874ca5c2ed03418ee3f8df1bc5da450e1fc871dd3247c29a0d074352eb10f21f4359e4631d47b07ac8ad28c9752a3f90e1196fa66790fe7d47865067358bb2b44c530a68f23f0748883c944c60e8fc5c8f8a647a0edf4694708fa6a0e9fb6d32ab12748e6e50d332fac8ad264cc42f69a6553d2389823aca86a9f4d05d3b8d6a7cc43bcfe3e0d74f47889d3632a3))
(br 60
(br 109 (k 5 8 0x4d4348d23b3f061559764988d24d3658c1c8ba6723) (br 64 (k 6 15 0x4b83a8fe8fa6cbb28cbb171846f37c26caf21d67284a325e2e9993423d2e9187a1974b1d04ba3f174ecff37d368d11a33dbf0d) (k 7 13 0x11323a8689b415479fa460d68d1f435934318de611fd2e24c611363d0fb758381d44d4d8f63f9264b91e6f0de9aa4693c5d9e951764d9be8b88e9f52537d0345d2e45c5d8fe49a560e4ed2945e4612e41c5d9e77)))
(br 42
(k 6 12 0x57a849328c3ea5c51a0428db640aba2bd7a99142194351f52546b3a1eccf48efa11a812e84b9f4df4961a0fadb4369a142149f5054357a91)
(br 36
(k 7 15 0x4b9463d08724c4517421296391ea542f47a991d4869064753d4352a4c8ea2510312ebd3e87d4a8ea378bd20c7540c954cdd48282a468a6a7e1aa468399e3d0d6b5a0a99e342f4db99dd545ac9032f412474bd4c96291)
(br 30
(k 7 13 0x24c3f88667aacb717a9917a3b956348fa409329709547d32bb11e47c8f4ba8c1fa52ac9628289b24c32ac66223c7f2ec934ac9b17c359183b9031f23c408ee32a6d2e10258a3a2e97b052341748725cc2498ea94a860e2b294962951dd4d234810414725d41e2e1a91e928c24caf59e91)
(br 24
(k 6 12 0x244654748d24a204c2055a462e92b3d0706e348288a5e851a052932883c152a12abd1145d0e52950992234818451952a6d97b590bd4d9468108d2e8b3292d282ac5235d1052e91b45)
(br 18
(k 6 14 0x1425d1028d2f50d0991328ca54a1268ea16aba24aa12049521ccf45c48a0aaf2ac4ba657a12e48a84812ea1a61)
(br 162
(k 4 6 0x5743b9028d1431d0a1254353e91b4d)
(br 198
(k 6 12 0x4da5646da4244ba9e97a8691acf0bd3092b3e91b4d0953e8829857a46c1c409225e93f41ca7922bca5cfa23e974fd07998611f533750fa1f57a5752a4c80447c5f26e7e2f45ea459e2645ea460e0d)
(br 210
(br 174 (br 12 (k 4 8 0xa129b7d5a5550fb053245ec750d) (br 6 (k 3 5 0xbd434c2a119269) (br 70 (k 2 3 0xdb204bd) (br 134 (k 1 1 0x7d) (k 6 15 0x1f4284fb3514347c351d4a1308ce8d2b882261084fb4d1429287441d233e8b569143550c241cfb0505e9b661508d282c74c9))))) (k 5 9 0x1350953e9220be7d318ef4d10281c741234f5a4a1264c282af4254c30d))
(br 174 (br 12 (k 5 8 0xa325c00a5464872a117a648ea9910733d2982aa23294291) (br 6 (k 4 7 0x57a849928c415514d48d5e9512354291) (k 7 15 0x1f43a8ba8d20ea699f050b2168521f7028e9946f845196b2a10a325cfa4097a2e8bd254929750d0860ba968f81ade66ab89f5421f45d24aa8a6a0888abdbe89aa8551aa84c942bd0753d04f164bdac9027d328996488ba3ec2a9a9725694c1ccf8298423ca325cfa12e7d5e88a3a8a1554654a8bd4f53201))) (k 6 11 0x4a9f46508f254912eca32064a902973e9844750d4a9b64090d48b7c254750b4bd30a64aaa7a8e98148e9a4e5275e93f48db733))))))))))))
(br 156
(br 60 (k 7 14 0x1365687a2691a9ea0433dbe93a2e3d92e146589be8933c9715f4492f273b8679dc97278b220cc70d0df1ae5689889a8b3519f0d3b847b3d231ecb237d03030ad0f44d2350dad90d5751750533a68839fa46db) (br 48 (k 6 11 0x43481256298be0f6a32ae1e1dc4717cab93af45ea1adb10e4d56943489899b70314655a2e4b93240820c691fcf6a325d7a2252317db61f455af53d45c99818226268f8bebd36e6685) (br 42 (k 5 8 0x45d451328bc3c4cc0c2657a449b7330a32061a29a9aab444c35b633c82ccd275e9132c60691) (br 36 (k 5 10 0x1031645d487a06853bc349aa1adb13247d131ad5b2ad2224a9b44e0644d1f17e1e44e66bd) (br 30 (k 6 9 0x67a464b90a8110b0d1574886f2654633e1e10a9748e66bd1222aa92a459e2fa7e91c0c9894d21646db) (k 8 15 0x810ea22932bd1bf0d1b6434db40e2228cdb5082d1d48294208974d2adaa89157b5d1174ad022c8ad3b898ab475535b74509128d7a28c9945e1e4091755c5b0b240a2f0f869176d82d9222c9f4998184c8523a8912648a2caf444a46db99a142052237e1a2642c96289a4606414b11d44508a0e974168ea22dd410902148fa3a8b22e962855e90d1425ed758d51437932856d834829116d84dc157a508db0b128cfa4caf6ea26687a071717a409bc9908a3289a2c9f50a10a8113c5936e8a1911a20445568a1868288ba2c88b252657a13651c5c5e91a99428943288b8de3e8feada04bd227030891fd7b330ad235be23e66dbae91347c81c5c6f494db4cf1a40c591dcdba291740c3b9f444ca323d7a6dccd0a31))))))
(br 162 (br 60 (k 6 9 0x91495172043a893429c2174e18bccc1f52583b6c4b85b9271d4889525c8d1f50f0558399e9fa16918b86d2564b03) (br 54 (k 6 11 0x48a552722f3f0b121c6f1d45754da0a3264a152b2b24e87a044d9062c4ad23caf28e1e23d1399b6c4748d5b6d2a08922c4fa4caa221c55976438ea9536c67a0f1302a1eac52303) (br 42 (k 5 8 0x43c44cb11145948c0c8b89ab491a48a0453c5d87a668194d41d0adb) (br 36 (k 6 11 0x3a96b2c62e4cc9945d0a9512a631078b9644a91a2671d2674d2350a2c8c73511d2b52a12a2c8f45d13d167427d2828bae3695b48d42c0c3aa1e99a062674d41d0adb) (k 8 15 0x9115651af6239c31709167891988b2898136cf48a5415a914aa5e572720ea899e2b5224ae2f0f0ea49a3e8b91743d0645d373f1179f94344d2b939dca8b022b48512a7d10f504a25d5f4a12352214246a4431604b20be942914accc5f4a148a2f270943131848c3d273bcd4476d2b685d9e9695b49a16cfa469324f56d236a2162359f49a850a54b13e88a2c9025d0b128852ad235222323ea3a87922df5ac87a4e48d3c4dc5d25188315444aa963596289a447b0313626e0e1772b47d134fc6f977071ec1f45f838f6858789ea6f0726e4dcfd258193f256a7cc666db))))) (k 7 14 0x12b4351707b28e3e83936db1678fa0e47d0b5e88fa169595a2e21688a3db73310d2f63ea1a2e1564ca147312a3baecdf9593536c8183c3c3b97aa9a7e0cf8ea629549656112df4961a8bc9c83a9661d815b5532964dd664a4750d43d114dd256fa2e4c8df45c99c893741f066d925556cf03)))))))
(br 77
(br 86
(br 132
(br 137 (k 6 10 0x22c9f40d1711e3ea628fa1a4662abd2064593eb524e9ca062662ac711e4353147cbd8b83faf4ee2f53e47d314358ecf) (br 81 (k 5 9 0x2548145c8b043589b240922bd2d48f848af62ecf2467fa3eada86c7) (k 7 15 0x67a7c8b246c741c324649573545cee325164093e6797611ac8ad2a0a4499204455e840916c933cbb2f4bb4b2065da3e24f750fe5dc351f4ba622b2c947d318387f2f4913d89712ebd1ee9636a5481a2e1548b0921ea5c464190f5153f919459b414ad292a457a0fb171dd3147c9f4359e0953f9030722c81a1a45a5d92b1)))
(br 138 (br 90 (k 4 6 0x8b27a9f2064f98ec909f3d926a1116564da99) (br 94 (k 5 8 0x2848d1c4690fe639b69907d205818c8b1349054c9b4494d250532d9) (k 6 15 0xa11a434a32811b640a643b9024f98e1ad1622cae22cfe4990336cc722d3a13e8b1bdb220532c91428fa1a98ac42bd3e408ee1a46d45c812658ecf132365162c4d986a06bb))) (br 129 (k 6 14 0x11307b44e8aa898e5da745e93a5dce41931d6da8a3ca7a4a9c293a264f49936c9544d8e5db641ed4b48d073c9230ee45c1cd614245c1e26b5) (br 111 (k 5 8 0xbb36c9fa744fd7664d142bc554349f6793b3913eb5) (k 7 15 0xc72d4bb24a4ca269eaf48b27c4cb6c8b8f2a49321bd1722c4cb1e8a132c72c43586f57525264d255af43b9163caec458f2559c9922f4c713e794f44ca7a8ca5437a8d136c891b1c8b45cb12ed3a13e63c8c6383a9e50524d3e7b132519b56b27)))))
(br 94 (k 7 13 0x1690f64c90e2e9630311749481ad64e8cce42d64f5112905d67a2eaa8683d24f5d929393e9294c4838f6995aa332116a45a2e117550d28e9353d494b59088b45c3f912b581a74248cf1ac7f45a82ae86b19c7331ca34c89ad24994e62e4e48ea64895a91d28c1cd69564d222e694f6725ac738c90644a2cb50d25ac953b15) (br 85 (k 4 9 0x19e7d93a268192140d1519e2e4cb1cb1) (br 88 (br 103 (k 4 7 0x45c591dc9f434409164f89aa6a1b21) (br 90 (br 79 (k 3 5 0x9e97d151747d) (k 5 15 0x994a642711f67a3d274fe958be44a2c3bc3503)) (k 4 7 0x6da0636d034850217c7f458fa9d))) (k 7 14 0x4ec8c35c543a9025f0871e58e1dc3ba1e061d4ba0ba5f31d2640c4992481b64f631d03135321ac48d152258e751c293264b20aaaea3a096269ec5a3e8be790ea870ea5d4f8ff22435a1c9f45ad44c87d4082f9e53ecf0d651923484d96d93ec9)))))
(br 74
(br 80 (k 7 14 0x19f595257a5796e691e41f56e519075588f578976396264a7413a349f425d3adf14d6e44cb76499e0973ea2e9d3c867abc9d2dd23450871cd7a5787d5b8b22dca3648b493294af4cf10d67abcb4a32948b2b730822d2545d4934af4af09d34adc8b9172919e59488838f6b72accf3cc8467843d9e99c4c67a0c8f41c9757992d9) (br 132 (k 7 14 0xbb2c4c927cbd31c41cc74b8b6519760ea9741c40adcbb3c883a5ca3249193084b94649b2479369a4475452e85d448e2368891be55902bb31cf229a8ed05690a88120eb717a55a2e2f69a4c46d86a8b411e8971b4ca910c22094634902488615b96236b842b69da1713919761ad4b10649aecb78388f4b8daaf) (k 8 15 0x1120721e8678e471a0a0b29252a48bb56529829a43593a5d8879bd9e79a2a442dcc931d274fd3aff04ed156e5eb842ac436d2828ca695055911d4ee0699a1e23ebb33e4e7911f4164e894884e891564c246a0a89514cf1b49970d444d63e85a2687a4e282228c23d05479194691bccf20693b4a4482ac8ad2388d2bd48889b3d072ec23d7a63ccc47977275790749d4b4fc1949ea34c2348e25056948af5c2d9)))
(br 71
(br 86
(br 87
(k 7 13 0x1d62651c247936418c7541502b52dc266620ea40ad66b52d2b8a90b52d2b919270f30f42d053db1c8498e3c86d41cc78996f0310b6c922229022167b48d314558e48d0f37d1564b6c1ad3236a121fd2270902bd)
(br 112 (k 5 9 0x829469f10989836a3ab4a0f135ac0d0d22651a7abd) (br 127 (k 5 8 0x2269ea0b0d0996c8da488912648984af48a9b62dc8134b2428d0586922b5) (br 132 (br 47 (k 5 8 0xc74ec812ac8b27c5e9164f98e64c4c6392e818c65e9226b) (br 52 (k 4 7 0x9706d898d924546bd2dd0310b9386b42e26c7) (k 6 15 0x9131c9f18e2e87a309b26493227cc7264c93c8bd31d231317b4b0811e4916397a64a8c5e9ac4092242c6b1ed8e81835a457a411222446b5b889b2214ad251a457a55))) (br 137 (br 52 (k 4 8 0x1027d33c994ccbd37cc9) (k 7 15 0xc73646d33c40cc744ad4458da6793e639e42d5128c8da812643690251af4a29b2c906120527435035b93148c8963946678cf264d95ea444887d9a840d6e9186899a06916d9464f8892d47926421932916390d27d9e648991f5155e8b420491638812649167881102915b99207d48932d95e9044899e0fe891e430a4e41e06915b8bea44a15e9544f89167881a2adb27d6e5e9925f)) (k 6 9 0xbe9d96e5acccdf089638d651c3c25e3e544b591a2a2649181c748284cb1ccf2dcbd18e5ea1b0528d2327))))))
(br 85 (k 2 3 0x45af4cf) (k 7 15 0x2448b2649d061244773d8708be7b1ddb2959161169c9747905d3b87b4f89f8890287045c0cba2693ee16789f102873fd2651ad424516929324e8449cc5f2441ac1b449323ca1d6a51b1cc9122256858d7135a8db998d29283dad4617f83d8f235ad5c2b707b2dc9921d6a2d5026489d21416465464c2244a6b76d895c8c35c558eaf)))
(br 68
(br 86 (br 112 (k 5 10 0x81a7e93a9689946d9041a0e8fd048fc656226a8cadccf899470916e9d) (br 127 (k 6 10 0x13b36c5b9265d9b65e93f3718e40a6a4f97a829336dc7c22cc7116bd5b8915185f2753f1304bc54914257b07) (k 8 15 0x125414519b30f37c50a1a92a0b392d427d6e27d8e146c70fe63af62a36881adcc94e8b7116ab28d6a2dccf28db206187a662728b4cdbe81adccf07f87a66a5a06ab28d2213a33922b7324cf31c8328cd3130ee5a84e4b5244eeb733ca327c37d5740d335b99e4593e5f1a48389cec58a0a518c71dcb128d052f63e0f64e92245adc63922a30918799e27aac9f1164f97c6989c9c2456240e96518b50c71b6b24f9e48cac4a38f8b72d4c72648b28c55a44519165b9ae262f513838b116e67c4ca34190710748ac44591a4fc4cbe14719234d309))) (br 112 (k 5 11 0x28c1ecf227481358819024f9f4df89946b733c0fb69094191250d63ac4bd) (br 127 (k 4 8 0x47cdf4949f31c8a93abd21a5eac489a0eb5) (br 137 (k 6 15 0x2ea4448a142eb649d454a309d1b64b19c7527cfa6f8d24349d36522b713234b3cc923e3f93e6793a0fa618aaf41f487454f21f50d42ac41cd031ec915b91610e45c3546b5) (k 4 7 0x1572b05d49d6e679275e8932dc874ed6a91)))))
(br 65
(br 86 (br 132 (k 6 13 0x43c8b42d0719e8f897a1a0eb113b8ba66ada161933b42e3e4c55b25e86a31226483b8da27a2abd325464c8af2c4bd3853e4588b5b8a327c9922d8f13) (br 138 (k 5 8 0x1e499276998b728e3e83bfc19d8e22d6e31d4634c4c41cf2102a12349d89a0a44d46af) (br 78 (k 4 5 0x1ed3f25c7f95ebb15e899fec9) (k 7 15 0xff2bc7933ca311731cdfa2c3c6397b33227031fe284a325d5e2568fa2631c43999332493331266639eccf25c9892e67b7c58a7e4b9b70348ce41ec9751a2622e85a3ea31312dc995e98e45c4cdb9c8af474e1a88c722c9f36e8a1e4db9f9072bcff44ce18793d44e06d9)))) (br 94 (k 6 11 0x2624ba0eff08736d2e4596e05e7f984cf518b2910534ac77525228cd44154737f90e4ac3490eb4984fa41c3d1663a70c549d) (k 6 15 0x13f2269f204928ee0be2192e3d9e53e4094635931475256dadc1b28127d5ec922c5ba32096af959b645b1c57a061464395ecf4cc974c672324991e62a3fe422493ab1)))
(br 62
(br 86
(br 131 (k 6 9 0x45509578973b9171715e15e6b64a7a24b0958895abe27030c2369412352208d22d03a59ad136caf44fcdf4563a7fa26db) (br 137 (br 47 (k 5 13 0x3c9031e4db48abca11dc7f274c707f1ed22235428a93aab11a9f14f3fc7f6393e8b) (br 53 (k 5 9 0x1b50d36cbd1223f91a4ea8c1b477489154e8fec713a4caac1fd8e8b156508f6b7) (k 7 15 0x13f1f0f6368b65595c518c62d9fc6390c4c9225e98ecf16a2bc9f9186ca2c8d204998a8571fcb5364da27c86244d93d89f2ad9e5309f1bcf6368ee218ae2ac91678b722d624e85c2ac9f2648f8ae778a89f2be4627cda27ca321855a7caf2459e230fe5587b1e467579464f9322ad3a2f11640909204b13253e27d320993f85f151467b1b44333cee3b))) (br 143 (br 47 (k 4 9 0xc727c5596e409424993eb116a3c92270c14db) (br 41 (k 5 10 0x972dca3156244a15196282af44152e3d8fe4cb1c8127cdb) (k 7 15 0x2ed672c4558b65aae6a3414db24e87a2a9c88a9dc5193d7a9aa56156912747f2dc28eba5ba869763855c251d3862e24db66b09f3cace5185133d62829b623058a0a519de1a2ad8e4157a4f9153fdb62f049d8f5b18f452ad223f8a33253a4c89d5d96e4993e3fdb647))) (k 6 11 0x9f33c8ba067fd2c70922b121a7f9c33d17a5898ea336c0d6a5ce499366629d8791ac1bcdf35d2cdb4163a1029127497284935784ece4b5365c32b))))
(br 131 (k 5 15 0x898fe1fd03475316d89d36502b72d4bd33c8722c36d6e5eaac5e992970359ed02af) (br 137 (br 103 (k 5 11 0x3cad4c713e40abc63a8c3091a01cb1c49298ef392650a48aacbd) (br 61 (k 5 12 0x1b6818674093eb721c8b28c5aabcab0d23a9328caf4c9) (k 7 15 0x912d4d91b33d12264a7a2f9ac5a9b32b16a6c9dc6c8d44f946430be275032348127d6e1e5622049f578615e9395fcd91e4df5a85e9468b2ac409166b0c855b1c9cad414cfe3a8c2bd0c73fa3e771a8c727caf21c5442d464591f4f95e35893adcaf27cbe31caf27c8723))) (k 7 12 0x49c638ab8ba071509f28c8c6d97c5597a4c9927b16a6490ccf1269192224c8616e5148cd613e49ad470ac4af2f59e4b85b9565e9b71d21e5a9b2e124421c97639026d9161a57a2f6326b2fcac5b99e5a97a246b1122bd2d5fe52cbd17a8ca8cdb8e94b13a5aac5c31f))))
(br 59
(br 86 (k 7 15 0x37c31c9322db63596251c3d0312ea59624ae0a51c9c4c9261274b4889724c810cf8fa456247c812454640cbd58e0e162912fc241b62591640d273da0eb71095e9bea333d224fc4c132c72d4932dc5f4d45196ebd27cdb8f86928c9f89848af60eff13a8388fa0f091233927562116b733c9f8990d82889af546e1) (k 7 15 0xc724ca3324ab2f455c547b12341c53234615b9564f84cb3ca327cab438ab28cb734c4c18e4fad50e3494621d7a648615bc741630328c9f5a92e2d4991fc28a2c9728d8e31c852649d5586f8a70327d0d4956e46883a2d250922cad57ae10c741d6a6490d27cc75b834a2c5f21c55274b55ebfc4593e1e5255b99e49467a2d8e22c6b13e49a0e871e56a91))
(br 131
(k 7 14 0x2d4bb45509244d6af0a59ad13578b52c5131152213d35abcbb2dd022f848a2a4c96a649acb1bc89b9ad132c53da1c0c899c23896240932176559acb1415222448ebd12217c8e7fa2c2dd22db0ff1fe9d4b9c248522679264842f923035a992122bd40cdb5b92545c9903ca166c9ad6a6f93223a055ea1)
(br 137
(br 86
(br 47 (k 6 15 0x3d8bd4246d98902338bd36c6d35abc45c6340d2240d6e7f1b65ea8481a742bc4b48942c719e36a2a2f4f65093aab1023d93a9f0ff6393e8b) (br 29 (k 4 10 0x4f8fe0f23fa649d28cd6af13eff22c5b93ee1) (br 23 (k 5 12 0x1acb533d224e8bd4c9ec2657a369fcc71c2ab28c9f) (br 112 (k 3 5 0x4593ab733c9f) (br 52 (k 5 10 0x288da912748d1224e8ea46a8c7f102509464e9927b2dcab) (k 6 15 0x3fb1ccf1bc22d8e5ea8c3dadc3d91a339424f94628d221427b3f8791029d049d9e98c5d03408da639b65ea44818da9597a6da64d6af15e3f8b53d96e1b47b4593eff))))))
(br 47 (k 7 12 0xb1324c72f4428f34d1571518e55b3c5b9be5793e918b545caf2acdf67cac67a4615645c552317a858f657956cf29d3c27cd9324bd2dc46abcab29cf4578f65897a2f62e17a7b12d2b5a9be2f485325166519e8e97b19) (br 35 (k 5 10 0xbd0ba5e94c6c90b3d1165584e21cd621c545796f23057a05464397a4f95648b3c5b9927b) (br 29 (k 5 9 0x2142bca73d4ac6f86bbfaeb1513b36d3e5190c2bc535a9565e9ec4f96f2315e258d2cf) (br 17 (k 5 11 0xd94ad3d16e57956358871548c16a4cb1ca32f50e4f8af27d0246922cf) (k 8 15 0x435455348d47448af42295eb19c33d1be4fcac45a564f8b55196e578c72dd5621c8d22cd61cc551ac692bc4e063439ad3b4ac9f21c5445cbd31d464f9172314614f4894d6e57840abc9121c4f9224391627d5e535a88727c8b28d927b0815785a9328718c14d6a4b28d8e10e2e8967b4f89927c8d558995e8d213251a2ec727cab70922cf13136443684b12989fbbad24e5452769a2acbd8a89f2ad9e07b2c44329c545e9624ed344fb3d23a78b72bc7313128a462f4f66794e7a2f52333e3217))))))
(k 7 14 0x21d9ec70ce2987e87a2c21c4b2445f5a99258a4c972dc214cf1e45f2458e33d026da464babc6d97a639024592613a8110231a443a97a9724d5e1be9893a8124cbd2ecb72348b2adc2ad17a4c96a17a6fb6c5a9ad222c5c231d3943c26446a457a3698f0903d92ec743523270639e48145cbd28b0515649a76db4897c4096e12e3fa458e6d9262f505126db2fbfc0fe55d2d7a4093e82b855b1f)))))))))))
  · exact (br 130
(br 86
(br 150
(br 92 (k 6 9 0x11127487a4e8f857b3cada265647c9b28e7e13b4332d1186aa416a9996c4d94e1942d528110b3da9a4cd135352ed1) (br 156 (k 4 6 0x4c8d29f1326fa4a5aacc9fa56a99fea9) (k 8 15 0x20443562689026d0da61166b52443689149566409a24f84461ac32ecc21beb330d3a429a41225aace92217492161b890da1b50f24aa223e9fa4e88acc939fe89a3e24c34938932bb481b51161c34c22d30d11688a6692acd222230d4284449d36acca8ad2248c24453b0dc4a24a49a221689d24b31672b4fd3a0df40a9b1f43d1123ea6282b4e74ab9134fd3b49d1fa190ba4d6c619a259aae694461a43d4b4eca6cad33286bfa9b1f42c8fd268a4c49aa934523f711a5fea9216c493344cff43e92266859feb3624a99f8b3535312a589226562a5a299)))
(br 156
(br 84 (k 6 12 0x81599452e6622febcacec6d14b953e6b1728a47aa643e0e21a7e679672b0b38b91e95a6a9fc9c7fa5713) (br 66 (k 3 5 0x31a9aa048b0d29f) (k 6 15 0x13f0e24c9164ec5c5aa7c1ac390a4bb408bb26d324ad27615351174455b408fa8c8d23d962bb0579ff33a4b0b3d4eacc4e8b54f916610999be89a0493cd54959849dbd4cd669fa0e811962e91)))
(br 90 (k 6 13 0x4c40914ae865dd162e89ccc15eb399a2e95a644cc3c8ba572710742d2ba294544e4e20f458791e47d2737d1343dfea911710b45e0f3344527a2ad2b9) (br 162 (br 135 (k 6 13 0x41c6d33d522e4b75650b2b4ec4ae0e3d94137d9e9fcd4a6a57334442ed3fa19be65a7699c5d27127176678db2b2933342d5331) (br 147 (k 6 11 0x34469125594649892e9f840acc971665ca573f3a87b2cd7667aa4ac89330ccf2ed526d0479a51956499598994b8a1accb7444b94ae7e9d22e95a223463245f32ac9173453224d5291) (br 153 (br 84 (k 5 12 0x20e4fc12aa6ced262257e864d53fa6c7c98a7e286838ea51a048d59c5d2b42c8fa171d) (k 6 15 0xbb08eb7c97599865da443d5e42cdbe4b8b35dc64c09229928625685aced64d52b8394341d22a692427d113fd0b474b5a2252e87174ad3a6d2e4b5a22a18d2bcab24ad172557285)) (k 5 10 0x24d524ed5328ea9599625bc7d3d0a6d0e3254cd531)))) (k 7 14 0x1354c52523e92a630f02cd3b174fcd1b4888a76b2bc9332715622e9adf493d4d3b3313a850b72763e85a0e7f9175f442c3455c8f98d44a8c74369463fdbeabcf4abcd451ea29ac449aa23810b2c35714fe629add64e274a6a7ab93fc8b927a9d46663fcb79ff3127e93a3f0d4444ed2416f0d5f51195a7699d3449e1aa991f516061ea9)))))
(br 90
(br 104
(k 6 9 0x37c8791f999ec4291e4b6226d17325146478a76fa4ab31be8ba3e2275d9aa4a8ec1c8ea7ab08923890a8891d4455315)
(br 107
(k 5 7 0x3fe7e9f4550722242e4a3fd468aa0eb31464f62292a0e4462b17)
(br 92 (br 131 (k 4 8 0x4ad1f5489d5992a2564b332bab68a94693b0f) (k 6 15 0x2543dc44939fe8f8256a998e85b3d2a59a63274b64a87a3c57423e72a1892590ba8ea05664aa6442d1345d66a3)) (br 77 (k 4 7 0xdf2ac9d11f3fd136f86cc1d3937e2a44e5ab3) (br 74 (k 5 7 0x169524d92a45849983879524a9265be15699b664ab3) (br 71 (k 5 9 0x11541c1a8faa915393a3e56cab89a1614793a3f1150c93a732595821cab2be5689c560eb3) (br 89 (br 131 (k 5 11 0x1751d1b4e22c89b451bf5319eab1851b4e2268fa55a74b5956ff) (k 7 15 0x1131dc4ccf6338fa45d139ec444f62343133251321cd2744cff3bb7c8b8ee45c7756c7d4ea16899fea31be27a779ca4a44cff519336109f245be33932518bc9293593a66638992edfe8594c4f622298ce2668629ca9274408ee996f9042991133893a3f11a1a4b2b)) (k 5 8 0x2ac9d0fa88a152513a55adc5b9be9f07183a4a5193b1716e3e8b2a9))))))))
(br 74
(k 7 14 0x4ad3f4cc26a9fa931f99a561631555d51898b935e1f4d16216eb94e887add4510b2754885276a24793249d356cd0c2747526566679864cc4ae2aa8a8a8eadda2225692a485274915894d214a6d14995c82154d5c9ff336c8a6a926ca2b2b173354c61f070b4c549d132a95999e2a47fa26b768986df17235cc310ab99394e999226896325)
(br 78
(br 92 (k 6 10 0x10723c3da76b732c4c94665ad283c5c41cada25532b111969466585b8be7732e1f0d03ead72d07b3e92f3329d6e41cb7588c0a5b5d4cacc25d176593251a229f899add1126566c7) (br 108 (k 6 14 0x26689a250703d9473323e225b895abcb74fd1f8385191e4c957112de4e1334ae2e93a273d9cacc88a72c730c9b16e83986d7) (br 84 (k 7 15 0x838daa1a1a770e64193d194f627c8322cab31cb78a8b74ba0e7d22a8392ea711f45cdcad6445027d65a246584ea298e57a3c47d434347d2259647a6c1325d1cc83204791b67a37eaa5361a11724da44c9b42dccb3b85e2ae0e95ccc9c936c73e94d26511095d167b390e8cb256b9d0c36b0adf26d070fb391491706324a22658ab2eccc6591e5b1b512b3) (k 6 10 0x4e58e9ac551741d0d132265394ad07268492dc992089cd250d38acc37ca359a1a9b1664c9868ba1ad7))))
(br 62 (br 108 (k 3 7 0x42ae4912649b35cb3) (br 92 (k 5 9 0x222a91765399e2a672850519765399ea9112589522f92ed1428c32d) (k 7 15 0x1394644547b4f9162b94ea91fe86a248f26cd704ad96ab1bc8116658976ff25a87c3428d668f29d528d0a9469ae911fe2cc732ac8f29d5222ecb2249b35d0a990b31d4c32c4ff54896a1ab124429aff4356e63aa50ad1))) (br 58 (k 6 11 0x10d136a919e44a0e4b672b9172d90da86b44292ff59a2e86883acd0d2246529d526c84760e65aa4b35c8a4c4485245a28d) (br 54 (k 6 10 0x244854542665a3c8b345e2a4652d2648935d0ab111145d664c91e2ccc32c499688a32ec519768333c8923c9b42aa4d9) (br 50 (k 6 13 0x2144350ab111541c976588d4491e1394468ad49168d23d0d538cf31d36a936432d524c89914ea923b170891ec9796b450ab9) (k 8 15 0x658b2a92da63ae45b5722e4a91eb440b5a2350b9535a3250772065a126a694ecb5484bcb50f112a968893ae5b24892532d630d1334b5724c92238c749c9228ba1a428bb0b2b320c7fa1a8923c47a1aa7548619624caa44cd252a5274b56691215a249d2b4353911e2630f83aa44ccb5720a93d91e86ae5b28d0b7235a2132915988689917d0768a15721a286a149c93267cb451a568ba1a4291291589342d2d11724d1a325968b9344d92461a8e8539123fc895995e61aa432c8f54a1a9294e59932b90a4a4ab37f9126b94e5cac448b451a55122428539a228d12b30ee4494ebb30c5599e2248f5b98e3fcc768a1552152a72cdb221ecb23c87c1d390d165a732d36499083a4b5d9c83bcb61a2658e23e8ea2e9fa5b6d1135543552132891ed0768a15725d)))))))))
(br 94
(br 101
(br 138
(br 81 (k 6 13 0x13351c2f10c4d15c84952611ac459714669e48e4a1fc6b41d2784bfcad8d63f8ae43d070d11a4b90eab11a509528f1195e5594e4c92151629a83b253968a2e9d) (k 8 15 0x21a83a2e95da57b312aca128cb1c37ccc7f12745c23d12bc9929cd2c8bd653a434ff59883d2d234cd4247cff559ac276a5a7c8d26ca97f826cfe3b9b49f234a9215560713e9063fa7ca113950a2d8e868ac8929c9528b3453ab111e3fd4d4e51741d2bb48b624695d6c6b15d8e41d2b3f88b8fe4fa745726a95a3aab99a1c9983ed3d4113b3318f099a97d28ec7274ff2128cd347fc1c54af28ca1361ae844a7464bfda25f56195a1b13))
(br 146 (k 6 12 0x624f6a24f4c224b522e54bcc9922c63248cb48fa4e8794b96859a8c96a1cc29ece483a169390749e9624683d4c3520e77655275881ae469cbfd2725cb341d4649d4d41e7b09) (br 154 (k 7 14 0x52493aa2544d18b95145cb187a74589132c61ea9091274a927ede44e9eafa3e938a387ce4435195890e4ad1f21ece23e68a674d1a2a7c8c99ace2629e99a4f1315b1da5cb45d8fe48cb35350758883ac72248d3341d0f45ece49e964cc5711e4fa0f5b12e7f518428ea588d76f20e572767f4ce270915b41c899fe8cd36123453b3d) (br 66 (k 6 12 0x12751c6f3fd2358821c8c3261e91a128c9b49751893c25334ac99c7e961934d3fc7fa7264cc435c8236a572389cb449d075190943a271d) (br 170 (k 6 12 0x4cd3f5d67a4a489476c35d43489a3a86d450f1162288fdd561535a22c4a354cb499a5b3913353d5d0d4453465a49e3a91) (br 58 (br 134 (k 5 10 0x4b49e8a1c24912754994a7e8788fabea9a869e9434f5ff0942e5b75) (k 7 15 0x49d8524e89a0e8ba668cc24849b49d15248a7e369234a53314991bfc84a670b47d0f15d53e4659c4eea113ba8e2d712e7f4676a094ae32356e929fdd74a2b4a92449dca885a335d53c54d495c6eb09c2cb428eea5d50e9ea271d)) (k 3 6 0x29a83c25514e4a9)))))))
(br 131
(br 142
(k 5 7 0x252b55a4a9364649526cc544f51e1674b48e6e10e59d2d03559035765309)
(br 138
(br 107 (k 5 9 0x9a84aa26b799a3e9d13553666a3a26ab13d2c54b99a26ff21e8f) (br 104 (k 5 10 0xa0a6a9ba5455aa6a313ab140c4e66a8fa4b4b23253672a0a6f1324a9aa2f2b) (br 77 (k 5 8 0x1bc95a3d1f2bca9bfc175251c4da5493a3fc9d2a56aa1) (k 7 15 0xff25cab0d28ca743585a96f3547d2b4e8a34acc32ce6e1169a9026d274a9558a32ccb72adfea1045bfc36aad42549f48315e2856e588ce3890a892568f94b21cab1ed2b50a3c8f9fe5591e4e881274b54954295))))
(br 146 (k 7 11 0x1332669ed753f52c958a352cb11ae859994b308b152d6a9ece48789ac8eba157aed4cb19b858ab3534d4a9d9e729e87f99155a7b354dcb7a735359e662ad534cd1f2a73748e970913943d7242d2b43d1ed9) (br 154 (br 132 (k 6 10 0x12954cabd0d3914f59d7d94ccd0f15694a6e5f67253e67130a32c6b61ecff17845a84d73f8ff2a739358ff5ae67230ff54e469bd2c9ba6717) (br 156 (k 6 13 0x95ab687095c3e265d2264f0ff89b766b113a78fe579fe55829a8647aa6ab87a8c2d46799ac4bd956addd4276675915ea7a2e95d2c4ae26a5ab303) (k 6 15 0x54dbd4703da7ae29745089aa36c561534854eccd4b4fc45a2e378c25b90b030c9574852a666aba969f864dd61eb5))) (k 6 15 0xb54e646959392a6522a4b58ba330325295a173f2aa32a726c82f9167fb652a2cc952856b3302a7755753645ab6d2b0a7525459ad65299a3309)))))
(br 91
(k 8 15 0x26ea79fe91a3c4553a50956d71b2b320d2b1094351d488aa4250a1666f22d3a275192cca18a84264a7f2756a952129f96a47d234ae2a93847c8c4353fa1a4b274ae7a6b12e59a62918762593331cb53592d9d96b454bdc249d1154266a456baa4a573315284a1a8ac3c50916c7109bf8ee2b4d13090ab2aaa4aa469a05e2293a972cd234c43fc652166b4d2f681a573d256599a3159c8655252b254b543442acaaa96b2d16a96a671dabc4c2747f3fca79fe87ae6261063da866e0d7134dda224f3f0fc4ea7d130c24893a45bfd66a3)
(br 86
(br 146
(k 7 14 0x85cb49ba170949d3307d48a12508da468368f66b15d0a1068526c36accc22726ccdcfe21a5c91ed908d8498447a14186126d3aa8c49e133d0918c89748c48ace121664ba469121672b10aca7b2711f0f6c83d9948d3261295)
(br 156
(k 6 13 0x44cb114658a268514658967a52ea58a27951312cd1951963650adb0b1348cb1b18c7c4d592c579178b12da7e204611d4d959cd489962091308ca5490b132c54b5666a216cb4d0899d4bb549b33d)
(br 171
(k 6 13 0x12e752448510d42d346ca6ab292d5943aaa264942b2c753d22e99cd686a313d9a97442922b113551d3311f4d84917535b295)
(br 176
(k 6 14 0x1624d5852cebaacb4342919328eb2d29ad91235362651aa4095648cb2956551baa8228e5aae8958e8959e8954f69b09)
(br 181 (k 6 11 0x519b2549d452e5acaa3a8527a952b69fa633522658a1a21f6f232ab4dcb94366a22658a7b09544a932aca2468ca3b093652b4d) (br 186 (br 166 (br 74 (k 2 3 0x64c24d9) (k 6 15 0x50a5a648fa0a913095741a9844265a915441a82a5daa4d923e9990b4350f51ab22533548cff32451505512a51d4362658a1426a86c26262e9629eacaa895265)) (k 6 14 0x1655745ecd92453343e273522648c742b698c4e6a5d5644355b2ae5a4b4aa45e3a3fd3f4cd1743e6aa31093aa6b3d0ca2a90a48a1a4267ab10c984917435b295)) (br 74 (k 5 9 0x91a4e43d332534d9aa3a9eb0b0910945e6aa6a1ad9) (br 154 (br 191 (k 5 9 0x14d28687904a697443e2767287592a27fa7e8ba1e93a8d3d14d43e1293abab1) (k 7 15 0x25a84aa247c4c12f2d2f7094cd0f0ba91899b34309150cd943d3389d9c899b2a1abaa8d647fa2e9fa668784dc7f89a472d10989a1a91d2d513653f4cd0fa6a8c0da8ca674d849b2a8cf415686ae90a50d22b1)) (k 5 10 0x54cb4d90a1c4c50e264f104988611fecaa39692d5896544e3a851b275)))))))))
(br 81
(br 146
(k 6 12 0x1064a89150cdc4896a48d0b1fd0f68a3c284a1ca4c791a769ba2e7fa6c0ef3b26c8b464b3c2dfe4261a4253f9490b22c9b2164db651eb313723c9b1d4b32c65a23c95215b2b9)
(br 166 (k 5 10 0xaacb4ff4fd3343c44d234650f9aa7ab29354fc9b3462a1a32d4550b39) (br 171 (k 5 11 0x8f53e5b233fd17276a5c9d0f4fd3313daa93d5a90a52e6b39) (br 176 (k 6 12 0x48c9710d93a2684a668b9feb34fc9b22a91a6e41955344b50ff898a68ccd47fc548493a6ccf566216b347889a2eb34dce445db254aa29fa4e44d2342e5a9ea3ab9) (br 156 (k 6 10 0x832bcd121229a32689135aacc509364384d9a313ada469f8d114c9b5cd1959cd491a7e599526ca120a6b35acf49b93756d364d53d13a9bb46263fd1345d6715) (br 66 (k 4 5 0x7d45d3313f48e5a48e1ad1) (br 56 (k 3 4 0x3650d43d2d) (br 196 (k 4 9 0x45d1dbaacca11748ea5b552d484a1a95) (k 5 15 0x4250f43425254cf54f2e4d14764e6ca7e999712acd196a1e4d49b166b51365c9d49375)))))))))
(k 6 10 0x11543d274acd942c858d72e4d74b127849235a9b33d12b47d0f2e5b249d0f48a5452d564f95e2447d588691564fb64c94a84aa7c4f91646ac443a5da222f4b1ae954d8a5a6c952c57285))))))
(br 90
(br 138
(br 111 (k 7 11 0x15910a88da40f44daea7a990814e8b29e93f3922627b61496b212a612071258511b48a317157495c4cf5134c8a34b5131fea3cf672b3226496b214892c4961446d22c5134f6724ad034d592a70e242a224f5136493d27a889e6d21629d4b53d44e72d1) (br 136 (br 81 (k 5 8 0x54cfc9ecd48e93791a1e93b449f20e2bc9f33d6622d4e4d9af17) (k 7 15 0xa914ec911ed91429920e9582e9c4c92a54e4785790eb34d853aa5a24e5434b2ba4e8b326c8f23aa129caea3a350a957662b2ac268a6a9c9f46549696791525793e4e8812dd4e2467facd1e1924ea7254acd366b85be24a2ce5a211e5baa4a89e5422ba4d104a14ccf49286a1b4fa2d61f8ce3dacc8f26cd716ea79e8814e4994e89b29cd7266bb59)) (br 131 (k 8 15 0x13947d3744c4c69658a269ecac9ecfc9e9452ad3798c0c116a5ccd0327b2b409033984954259cf48d2975d9b8c92653b170a38b86728c7723c4b21d662cd3613aaeb0747688649c4a32c446aba4ea7b4753d4c8b9174deba4967a265394ed0422e59a7f3740d414c6964fd37161a5c5e7a4c48bacc59d2ca13465653c9d13db0a6f2b346271d1a24d94254d6689bfcbe8a58d651a279dbc840e74b20bab696d3ea3a58aa73223a9ee7612d885d249921ae3acf47d4759914189de6c208f3fd0e59d2c58a96b6a767335) (k 7 13 0x4fcfc4ec5cd11a244d3ea983b1ad734de2e599ff331a24f4d14ec9b8b93eaf0d1ae8fa9691a21e91cacc72ba96b451e1537facd0f156d145d47250a33692a4267a1ac7921ca30739591f1acd94d92326d173fe7a955988987fa2f3d0b28dc28790ba3c9cc875488995f233fd174b5024eacc11b852272d599529b9ca646893d4b47d23c54a6ad72269eb4672b7))))
(br 142
(br 137 (br 153 (k 3 5 0x889466facd31) (k 7 15 0x2af756055d2964f5414c529b49494a5314aeaec08812e5314adb245d4952d4f50d314d6bb0715d83a644d6ba2bb35baad31120e218f6b72ba559ae819574de224c56f2d16610c6b29c9ac1d31172328e694b3e06df)) (br 158 (k 7 14 0xb3a5c1d3758d2b42c4fd724c85598e4aaa499c48a92968f2dcdf3465220e5ba23494a68a2929d204ab2e4a4d15b25d5890955cd5ca4d84a2929baad6abac2ad1beb731ed30327e518b34ad6916694a6f3f6f93f514a8e24c93664a5ba472722ead8b393a473322e52c28b6b68686254a9a3c0c9bab7494d60e5ba4b09) (br 165 (br 131 (k 5 13 0x2e56f4dc5cac226a98ae58932561bab024c5614aed303364a3a6b452925fccf9aa3e91a4b09) (br 111 (k 5 11 0x26e9497c51cbb93a6627f2795a3e81acc49d03599ec42d1e8f94e4acad59b3c4ee0685a6731) (br 146 (k 4 7 0x256aeab64de7f2742531) (k 6 15 0x4fd274cd1727e95a6e85a3e2ccd193935998f251c448191e518679ad234c686c9896d97122866bbf8ba49d1f4c523ba891d0ed633d6948ec251527425334a84ad0eaead)))) (k 6 10 0x4948f265090be19c0c8ba4e85a06df26291adc2828ba7f291933548e0650d2384c1c276b32873f33e4e24e84d0d3f4949fdd64653e164260ea3))))
(br 150
(br 88
(k 4 5 0x24a51a9c9b16e6fa4ad1)
(br 81
(k 7 13 0xa29aeff5fd6f33cdf08f919569ba66898b385a1f49166a59711fcd791a4e15a9cace1687cfc2ce26999fe44cb791a1f35092c2d135989aa16cf2cd1e445136ba7c4da161ae4dc4d0b3d888a4b0b4253344d660c24eacc9ea6ca753cd744e46d1)
(br 137
(br 91 (k 3 4 0x48cd129d31) (br 111 (k 5 15 0x4091a438c63daa51e4cb3d3119e9f26c818fea7344a59369da569b9394a53b5044dcd6b6b3) (k 6 11 0x156819feb335c4d4d1ba9034c859cd53148e924d4b334412284ace6a68aac4a53b67a6303a1aaead16698a462baa5d7d2b49d37818b312253b3e6a2cd8e0deb348da311)))
(br 67 (br 111 (k 3 4 0x85a9c9b21ed1) (k 7 15 0x12743c2cca75770a2aec2266b3958b31eda242d2b4ccb1a669fadf2318eff9e98926529364478d73dad2949b24cd9f2223c4cd4348d039eac268acc81a9c9bc19230c79eb2eb09a367ba891cf4654acd129c91ad69b3fe97111661b54b9589b639a325)) (br 158 (br 132 (k 2 2 0x494b7) (br 133 (k 5 13 0xff2e41ad669591e689ae53c449cab46bd5c1668f8893c1f58e68c946894edf) (br 147 (k 0 0 0x0) (k 6 15 0x27ed4a62b96253922214e6bc442a4d12cc7b88ab6ce1ecad9f96ea1a9f230a1c8d3788ca463bfd25)))) (k 5 10 0x135345331be2b4d192c7d0942c2cccf62d454c62251d1153e4684c0cc7))))))
(br 158
(k 7 14 0x53e2629eaec4e0e9f85cc1d3f31e2e3254991ccc94ab214283a6289ca54915aa4c5eea445176ca47030ada67136fc9c41cb794a2e93c2483a5648d2b42c91a6a45c1e666c8ff48d0b4ccd19c895acccf1663b9ae9fc5e4e42ccf41e1325)
(br 162
(k 7 12 0x4ad0f47c6f96e83ac259e7220e68d2e235d23e878518f25cc5d2947e0e23f07196229d22e948df8fa4e84859a671742527a5887a1295ac883a7e99c5cff4c50f4452751ab487a121a2a30ba9552cb13264ad9f59ae90922ea30e66fa4e84a5485a2e95d2c68ac45999f5946868a8d591742e891be91a84a555b25)
(br 170
(k 6 10 0x43d278b98f5d129aeae36d22e8d2ba1935dd0b7ad122ebea4a59e7298844d4b94975394c6ba034502b35196e684b152d8583ce483c453b35)
(br 174
(br 164 (k 0 0 0x0) (br 146 (k 6 13 0x45c12a459a3754ad6752e0f333648ba0f39296ac8d14ae168bc9c14e4db448b4ac5ca529cc5c4d962c7918d729d2b9f8a1cd48b56d3342c94a171731e6212a58cad9e302d14ae0f0f) (br 156 (k 6 10 0x674d92daaf8a159e0e41f425d10f445275192333d074ce26588b7ac9f488a2e24695c1c59cce265893448c4141d3389ab2ad) (br 136 (k 5 9 0x4c51781a6623e4f4b59ca3aa24c5b2548d92a64f1315b29) (k 6 15 0x8994647c3d031298991393a669f889b3c7b5de1edf07b87a26b7167919be949298b8214ad5cccdc91640812757333544ba429e4a7aa3794a6265e4ad2a4c94ad17a59615d5792c2593252981a7f07)))))
(br 154 (br 86 (br 74 (k 6 14 0x505714c4c21859d08451c086fc3d4b4cd27a8ae424ab9baa97790df50d735952449d331b6a24cd9d49d7d54702c91865b8f6a9041a199254b6441d024896709) (br 137 (k 6 11 0x43d4b1178393e2ad673349c22f7514349679a52860e694a159a473924e41d8d5f67299d449c885a1b645596e94a6e4de8709) (br 172 (k 3 4 0x1378ba1ea3) (k 6 15 0x43d172121172e4d73936492a8709d6892a2f395450919845e726ca13ad27881c8d314951749eea45d274450920927445092ed2c28e13912122129f9b3234451743d4767)))) (k 7 13 0x49459b7cd90a948e6693a1e43f324953164843d465b924c9a488bccc6fa0f0f22f03b681748591a2f0720f252de1223f07137231022dee6a3db6727d10323e0e5b881c1cb7b08491be4aaa35920e6fae4ba6c891ab68393e20566a323c2060e4f8b6a04ab5991f40e7edf2de7208b9ca1e81aa3071343e89ab34fc838da9f996229d)) (k 6 11 0x1174acb890f364df1a24f98f0936db498a4ea5933b689f26683b467214b83b3ac6b449f25468dc6128d10748da24fa7e95a2eb8826593513657d4252aad)))))))))
(br 86
(br 146
(br 74 (k 6 10 0x332c08b9a887f91f194a523450852bd7264832a7a8cae4b33264e99b642ada29a8ca26a85265922ccc93451b09) (br 88 (br 132 (br 134 (k 5 15 0x535a56355d514250fa311d465142c6ae2aeb4a150190b48b1f542852442923448a8b2d) (k 5 10 0xa37f9223fd4b36971249199aa520e53555acc35a5a8fa865991ad1)) (k 4 6 0xc49692459a1a96a6a9111742a6a50da339)) (k 7 14 0x27e9ba5693a170d45c42a7242d2748d335161248b44948345232726d56b321a2e4c996a7245ccf2cd2226ab32ac33e769a93753e46306b37fa1f0d11a3250d42b46120aca96b31de4e85a2f0d21a9aa0e8f2acb96ca8c5c9b29c8b3346133d)))
(br 142
(br 137 (k 6 11 0x32499a89229d5a41d495b4aa4959a2a48a7d0cb732ca7a46ada8c7f2466b2d0ea9aa5ad90d9215318ba562ad5b2ce6b33) (br 158 (k 6 11 0x1424add5a559454966196ea36b4a9ad4437d430de6d93a0e464a981a674506b4dd3341d0ba29455190d4a90d4dda51566b091574468a519434466ad9) (br 81 (br 193 (k 5 7 0x26f17434688cb8bd146ca5b6526683a12950cb33e2e4fa1a85) (k 7 15 0x45d072149522e83cd483d9422f43166cb9389bc5e66a6a164364615691a53093660f7522e8691741e8a45d079a8912752a42c9f45d0d42f2485a665d6468ba0fbb1b2424a9364eac2875a284a4cca94252a2e4c92850bad21699a468ba0f9f1a286a16424d98b9093660f91)) (br 74 (k 7 15 0x10352d272eb335a432485c0aa2b48c92169745206a2a4e999333291aa91278ca445154d3256950441d924b996eb09296938276ba8fdd66649ca5ccc5b1526d16e852468a102868ca29d92b4dd613bb181545694e8620d29d368c246522324655491984eb495a7e9990349d096f9035b854923034260f9f0feb49815a551a29194894311e55a530784e44489be2af4393a665d61383) (k 6 10 0x3644ae5a42d078488b204b3489b3450cf534cb41e8b8520645a14a2a6648d274ce12546925c9b33514596899489b365)))))
(br 150 (br 158 (k 6 15 0x1acb11414a61a81a168ca2213d52212b30c962571524c224ad284c3485a26b8aa46fa8703ba9d55121a88a66938a74de1642e5745) (br 137 (br 154 (k 7 15 0x5bce4b7a3f430df5b972658cb445924e4c937d11c2a5c2075ba1b0a65a2462cb750e062dd526893e659725884ea124b9f4819166d2248564d346fa221d48512eb930d525886d1fd2743c918193ecf14347d522e5a22b74386c8c8494d37d9f444da3fe666c8cf19e5d2c52219e6d19ea3244d91ff332a8a0a126d22333192a3244d90a84f99ea31fe55ccc913646a424df67cd94cceab3) (k 7 11 0x50cb74e49f04b9534332e464dd4994a170d40c12e6d2c61a4f9664460621b5b5c5035486d206a9364cb6505cd75711b4818184128d5247c4b96365688cb23511172449526799658d961a25d0d40eea85)) (br 81 (k 7 13 0x253274cd0b0cb59a7f232531943c7fae2b5853987434fd4f91a170d2324fe4e879115061aa4d144ecea1b2757fa228c8599d61687d94d1196549236885c99e58d948d86a1453cff13fa1a9f0d91a6e998b38ca2237d394464e50d4d33e1f35) (br 46 (k 5 10 0x86a5745344232b3a2a1a329a2b11fe4a599224b94e509212751956335) (k 7 15 0xba92299a146894186a574510d6450a3aa8a489b36526e95a66939ff3510b1256684a064261a47d034ac42d85a6b2ad14348d428d12863ac0c3463e9733c4251641922468eab3172a4cc50da28a1c25992e4599ff19049ccb022cd0d50e129c8b348dd4cc912a48318ca725d48584b67c9084acf33bb29b9f256599398f9fe426ff6721b4b9a88791f42b44b340c36ad29cc64912525cc36cab1))))) (br 132 (k 7 15 0x94a6e8fd358d4f42d3432c49594aa249c4b96667c5d3754cff9ea9b7529ba5058ca551508ca851415346542e1425d9645c976f8a5c8c55d4264ca6862263d15487a26a4b62a8a84a4e9491a0689b269b350a1cee3e81a1e9aa7b45) (k 7 14 0x325911234ee1e8ba526fa4e95614851792e4759a8ca274b94aaca2e50b5112a518ba90a9aa8c412d2a8a6a5d2866fb2a9aa564e12b956153526ac29744a90ac2da49aa8e1e44d4b4f595615355d4412d25d81aa498a167fa5626a88cfc58a5cb32149104b9d4cf519430f48d5a52aa99385ca14912563d946a98785ca9658cad3d44607452464aa2628b434464e44e1ed9)))))
(br 78
(br 134
(k 8 15 0x53d3f4dcff514ada7e599a32725aa2a6b0f2824590344d0f5394f50487a06a70d62f94ec3a1844a9c5764eb3b0add1515d51464966588c350c54d90a7918b18fa5295c3d6f4d1456897551485ae88a214c22873f1669f8b8fa0b358aa4c92e65aa6842aaa9ac8c6d1ee1e62471214832468fa6b4d29a9aa3e96dd42a6b152d1354ab3618ab2c4aaaa2490a28c911fea25556153485ae8b322e8f9fe85a573fa29512a545818898794b1a2b49ec5c9a26d226972249aace5a5d569224691353fe9abab1265b24d18ab7c2d2d12e65a6c9033645c94e6fcb4969b3953a92d364ca49d2d4292736459a7f2d9a881cfd434dd353fc6891661c9d1747e8b11)
(br 150
(k 7 13 0x12b37ccb2aa32cdf4466a42c4c2e4c929cbb659be8726aa28b93a90aa30cb4448794739166295a46fa228946488a2665b25a244c4ccc789add1121d5208b5498950561535394c93926632cb272a31391f5a24fa064d8994e566df0fa38add6315)
(br 138
(br 136
(k 6 11 0x206a71123c9469e86d66493d76b24fd034acc74d49a9a672a109930d5652c894e4991e55e1e5555981559c9cd548f1f4b32154655428e24c99eb443688f272799e89923d0ea9)
(br 111
(k 7 15 0x27c459324686d3e8e2b340c1f47159a6c951765e5395a545136a3598692262e43c7f818429e4694aa844f91e14eb74a93665b240f64fa8d665a459a7aa6a6a8b9e43ce65894e421d3d9c9242cc920c8f29ca329958895936b157992d1)
(br 131 (br 89 (k 5 9 0x25769162aca7a4ad146b8de8fa2654dfe57ccc6892aac96c7f89b5791ea3) (br 101 (br 139 (k 0 0 0x0) (k 5 15 0x226a91334e52b4d562899062ad0e4592e5195253992d1)) (k 6 8 0x214959069926ea315e479622a6d145d464cb0c26552518d145d2b40d5ec915295a0640ca95391640daeb7))) (br 156 (k 6 12 0x18eb330caf21e8f2eca70b3b5ac450859a843ba2ca79a8874f4156ceaaa3eb12cca7688b9a8e91ac53d2571354b2c286269e8b31c4a158adc59845b1d17509534ec47c8d0f1625398659c4da2a3) (br 176 (k 5 8 0x4f45992ab10e23e9320ab9a98f130fa32ac5525f5410abb49e579226a928e8ba469aa25a2cb) (br 101 (k 7 15 0xb7ccd8b20dd94745055546579689925057954a64711425a5192c5a264895c4d3d2d2b154d34b792359d3545d2b879fe3fc58a6a89c7d0fa6e7493a569aa3a48ca2aa72b47458ab2a5cd69b930495a459a25a2648a6ac553892468c9892149995a6a8e8a3c4d5348d1f0db354769b7f14f93a7e879fe8ba322cca991973575479aa3a48cff26b1f43e9b75) (k 5 8 0x1351172b40c9eaa4b131c9e87125562b318e598f64a9522cd4e31d86a1)))))))
(k 7 14 0x4f54b4ed2b42d1f0a2cf51f65a8645d1f6f96e4a91751cccd91669fa461ac5c94255a1c55a8d9627b5732ca35b854acdbe2574b88c9c4d4b33260e20f451b2a1cd67a2e4c32cdbe0935c98664b07074f52a31c7f1b33d5bc0cc28c99a93dba8df549076c95d554a1c5d2b1b2adcd66713))))
(br 156 (k 0 0 0x0) (br 134 (k 8 15 0x51471599427521443d521a327a2842aa529324b93465a1526d20c53a3f4d11720d53618ab2c84a5a2a493424c91523c92268d84713a92d328a95854da28a2ae4af2ed0a8ab7c43889519154252d215622c5a2146aca971512743e135d514a5cb59225a8756496ac4795cc941472d549b21a32da2865946a9244d93a8c93286ca5ab9428b93249192c44598a784a7e879152b63aa3e4990343d1553aa44269a54b2429cc30ee9ec269aa121253844c2567432e56e16e679874f14f9716e651dc94caccca1231cf229d0f6cb24b121ea68a5c9db2b99283d95695a8429d52b326c2cd0f54a2acf152c310953a2a4db2467a068784acd6268fe85a2ae5be95) (br 111 (k 6 15 0x15323537369337facc1887f8ba99464690c569368b38496e0ff3d1b47d3c90aa112e4d93e5194e2c5565791ed116ec9) (k 8 14 0x8ed14a2a2687a3c3e8c28495250966c70976896650bfc8caaa448ca28cf21887a224d724d5224ca950aac40d2b509036b88d1d4a728566142b3578b36789aa568ba849b35d8610247acca32a4af3fdb22048f3fd921cd372ac5bbfd622669fa6e8fa568eadcaf3241969ab168c1c2ac8f59986aa8f2328b330c5996e42cac545328c9b284b1d17508364bab330ca70b330ca73ccf459a359229cab0c34d11f3d1b5a21a419424312156325)))))))))
  · exact (br 131
(br 129
(br 165
(k 7 15 0xdf49622a3a6d23092c468a91abc27296a4335494c95955957a474f0a796b1748d2b485319aa224d5314ad254468a4465ab91712a65a57c53aac5794e55b3e6a13adf2656b5769a57490dae8e28aae96b35485398bc4c918b98bb5c5aaa29083e9224d9ae99cc854d84abc4891284af242abac93f516d216aaba429d6489d2d4991522acf26d8999095c908f26d88c9684ca44a9a8a423d24a6dd6d731d)
(br 88
(br 86 (k 4 5 0xc32149a8da169454b50291) (br 150 (k 5 8 0xa2a9e6bd1c2ae8e9cd344668a5c90a6bcd4899866bca523) (br 166 (k 6 15 0x4846b86fa2e168bb294dd314ad521e4650fa46cd4a9255220f23eaa6721e46d2a51990d15251452ad37619354e537899af15) (k 5 8 0x1454852308d9c894d7d69a2db45b495a2a429cc9451553b6b3b1528a9a8da549534462b7d))))
(br 109 (k 7 12 0x2a53532529169185115499250c74731298ea4433a8e4b91e23d52509174dd4726b4f539571308f4893a17c6f25d522745f2a54223c6f53853a745f43d76c31198895d27652484911f4a92766a2534544d3148d4f96894d15394c44cc852d928df53d1748d3f4963ab9) (br 137 (k 7 12 0x14d2ceb1aae2ad2ba3a8655cab8bca48b9beb5a625ee6f1117d2bb294868e8b8aba192198a9f1d0cfa1a6295945153434ae22648c94469a15743576532d23a98a9e96a72a69929bc5461cd3dbd77a1abe51543ad855dad9b26cafcac2368abaa2a9cd6e8e0a76791b450da9d0f64dae45ab1aacaae9e62cb788fd5a56ab3266f35) (br 144 (br 142 (k 5 12 0x2be2d4a737e53432872d4d53126a98d3c9489db0d1c2ae866266a98c5c9aa6323) (br 148 (k 3 5 0x57d14a2ae52d176d7) (br 100 (k 3 4 0x92ae495cdd53) (k 5 15 0x5c9ae04d9e4612d4d74c4bb5d1f49d4b5021e531272b946cd4a6a2a96a4699)))) (k 6 12 0x1291d565534989726bb248e937928812746d13261ad68ba4a79a28a2a348126495488a295f2b4c5258a9294d481266735922a25b29564c94552b67))))))
(br 138
(br 169
(k 6 10 0xc9152408967d1936d28a5aab55d20a2d32bacb061026723c5aa56df909474ddb6c309b549961dc4c9471b4e69b21cb532d662c54521c5b1fc9ba3e9adedb6ff)
(br 149 (k 6 15 0x139585634dc9aa8e4e4a9a693345099326ba8b846b72bca64a15a440932a932642296b4d157d586b22a54d4fe0a325b71d2725c55252d3258992afab24769aa393982c4c33d1f2be96a3a7e9ca8b31) (br 137 (k 6 9 0x2c4c928a4766f2114f4cd3790a2c8e89d23a649857f136cf9aaa45ac4e9569bd2d4710e579ff339aacc9aa725ed6f9bab6db) (br 173 (k 5 9 0x9f8caace352bebfe0b3599aa49ba96a0a3e9a9413263a9c854d1d86db) (br 109 (k 4 4 0x4dd1d1214c9455a682ff) (br 177 (k 4 8 0x14b08ed2cb157e6f212cc4de9717) (br 181 (k 5 8 0x4467e1ff3f99aa457a3a7facc474b14d66e2b282bfd314d6672124a9ba6717) (br 185 (k 6 10 0x135559764cd3fa5996a922caca8e14292bfd614de67210bebfe66b315e98a6e26f1d2deb0b5e9717) (k 7 15 0x4fd52131c5d3d7759e428b917d5966ab2eccb05de6e7790ace4583fd614dd6aa926f219f9312431d59854ab3451025895264b5d3726f1d8bd2c9ca6e32c5aa434b9fb1eb396626f4b8be0c9aa5a4b5356b9357f9113242acbb54966ff137909528bb0e677b)))))))))
(br 144
(br 142
(br 76 (k 7 13 0x20455972950ee3099ea927eb30652d491275720f2b1cad2db093f7f92b44e8b51027cb555414c94a55229cbb2ad0263c792a52a4912b53d2350d3f4def2c48b9949d439a964a55226c8748d662049348d7655a2c5a8922a8cf4a4f2a1) (br 56 (k 5 13 0x9d244a126ed0a9ab4b1294810e25292ea0a229615a502a9103590ba1c922468a279) (br 166 (k 5 15 0x9d0d4cb46555569625293aaa282aa44692a4e8ffa8b2454aa29112aa11428b) (k 7 13 0xc94142a5894a4949e4ea4689ae1d024eef451252152c393bbd5a451b09245652916ab916a30b249db08d43c9452d5725156d5556954992948791024eab2b94a440a52a92569bb26c226ad0ada98aa250929b4a0aa95642547f9bb27125d))))
(br 150
(k 7 13 0xb8a8b0b0ff4dcb923545b8d1c7f93a5cc8ca394791a3285d945c961514cf12ab94c8488924eae569468a92ecaf604b92756164d34124930d54d114b1548249265a91b7115f24c6a812c5722e4d744d3764cd42c4b320572b08b22ccdb7f8b1b48999b6ff2e553050cf4c8ea50d4f4feda2c4a1a7f6d33c992ab522547f35d221023a91a351524ed344ea657242e8b29)
(br 130
(br 127 (k 5 8 0x14fa5cfd2547ca3cc529098aa4be2974f554eaa8a4b33) (br 152 (k 4 7 0xbaae4a96349c8c25a8fb531b54d) (br 107 (k 4 6 0x2529512952ebab6a048b) (k 6 15 0x12906136c952049924529aeb1a12b8ba699d495650f4a69251a2cc7f36c954e93952c54a9b332e3534a69eb92529c845d6666959294e6c6c3))))
(br 146
(k 6 13 0x9993a48ae427498d356dacb12b8aca991d41335c6ba5a93a8d5c88d48cd45352a3fd4b42db60f33159b242e5453feda58452d724caa68cd14a5aae9ab11452be8f2b)
(br 166
(br 154 (k 6 13 0x791843c8f64885a8caa55528415d948c2b93caaa185425d1f42bcf20526d2b2390c4a112491275728d0c24e95235ea6564d7b0b2436892659195552232552b1) (br 140 (k 0 0 0x0) (k 6 15 0x4da847934a4e8653fcc32acbb1fe9d0b4b9c8942990a92e4dc9e4a14c9745107d1746d3c85228942b10ff599161ff29564f24e47fca4a1128624e4994a559284922cc8b4e929564da8d)))
(br 154
(br 78
(k 5 9 0x6249cac2464a124a044e47d12502451445c8ff30d025d23c24996c9)
(br 174 (br 100 (k 0 0 0x0) (br 70 (k 5 12 0xc8882b92523e9e4a10f45cad46114342e8aa9ce5b16245c5292d57361) (br 54 (k 4 10 0x814a42f39d4c450ae51940a52acb125d) (br 46 (br 148 (k 3 4 0x2e4b510555) (br 172 (k 3 4 0x131509e495) (k 6 15 0x6756a6a59d50aaab0a722c9755847d5e4a18c8622e49b44cff5b5313c85a9aeb94c4c2810e4511528c94389))) (k 3 5 0xaace47911451))))) (k 6 10 0xb0aa4b9325554e452cc8b0b395868a5a8a98c339624c9c6a34144b156555b6864db712d88812c4c9ba8fa6d)))
(k 6 10 0x8d2569caba9d0b2abe6dce575b6851e72d8b3a8d1b4596725573a5daeca47f8dab8857e724c9fe36ca5a15c6dab1)))))))
(br 150
(br 109 (br 84 (k 6 14 0x8ea63570d2c0a626d13282a450f13a9b8c0ca4ab4de26a290b4ad238e8ad4e66244d0b7f91d534bab24c3691feb6a62a28d4505fe8e94e619914ad396fc44bea6a1263a88a9a2060a1364ab7ceab9) (k 8 15 0x4e41a91a2551eb90ea4685b1fd0f40a144e9c43f94e4795a1fd0ac9136168fa469fe2725930d5d2053a992c423c9512a855c8e22647b2b456a1592588f4409724aa6a3fc9b1f51d26ab94292429d3a4d9665689b1bc7d2ec9329c828b29d5c89c892b9275325895420572389924ca1e2e49943d3a6116246a828294533218a236d22642adab1948b238889ac6321769d4dd294c45d90e59bfd92222469029b2ecc309b6f98642ac4ab08142976a72222ec7f1dca76491a9d5c9b42cc9fa9c774465208142a9cb12757247e3214f58ede9bc4d319c9291fe4517230a0a88a047f9653291)) (k 8 15 0x5a93a42ae49110a24ac45cca4c0a9629e268eb2430c97b388b222bf84f6797c4b91467ab6261866f9d51d23ac94a85cc4cff42e0a444091fe619dccf58843ab685d9c8ea17051fe458af22e16a1afeb1048cc6228ed2e7e0ff9ad9d4b4146797313aeaa42ac64a734b57c4e957331bf3748e2652c91a86afa329bc4d6d5c899a1d052c5fe1934b8e843a8767414b12b5634cc8ed2e7eb312a58a0a9b83495662d2a1578b54ae45a8b92652a45df4ab935a6a1737898a6aa4694e4cc96282afa5052a54ae6622e450626a92fa99235655348fa4a35a974714d2c5615ccd68a12ab92a4abb24df1226b17238932648954091651553130b52757254c163b2b))
(br 135
(br 109 (br 152 (k 3 5 0x54a0b2b48d39) (k 6 15 0x4e4a684790ec3949369f88151c959025488f8fadea3b0ea617259d4ee74512b51d254468b6b1254fd2ba2a0b5b26b232569fa3291d8c4ae8aa8a72a392b9a9358ca4713)) (k 7 14 0x186b126d05171c7a9ab5a6a82c4c2bad2ca68a828b553491275291224ee644eb244ec666a4d67e95045a1d3148ccb9aaa604ea1e522e86d40933459593182b064154d325230c25cafe67cd62629b354fd62a91439a843ac6a9a8657d9e8a514a958a0a55d05325232bea3a8691cd626b3))
(br 153
(br 146 (k 4 6 0x64a7464ad454dfe579399aacc619172b) (br 130 (k 5 13 0x368d54d548a95aa72a891347d59459194acd47fcfc9ccac16b6f89a62a99394fd7317) (br 166 (k 5 8 0xc922751226a5aa4b115259ce42c5138b8872ac992c5662449d4a888ad3132c55345) (br 170 (k 4 8 0x1135665258c5d3f06fc4cb32a6727faa335) (br 174 (k 6 11 0x14b44c2d2b5d04ba9cd64acdf5712352914530d6d35ece153952df175c4beca48d89894a8a81245392264aa36b259d134ad17a599335) (br 182 (k 5 8 0x1138b95259ce48fa2245eea2de6bc5d1f4ae962a3172a52b5a62745) (br 186 (k 5 13 0x1354e4ac953be9391ae899febe9192d77a2d75a819ab1a2cc89a967fcd62264a7489a5264962ad) (k 7 15 0xb522c954c56926b3922e2a532ca91a44e524fe2228b17654ab4a58163440b1aa92d445ca96450ea5887285bd89ce66a9d088933454ead27d1fe45d8d2b2b8aa335898ff58ab444c89c449cd644aaeeacca62e2bd1f9591114753e27395466b7d))))))))
(br 162 (k 7 15 0x1354a56546db44d51b8d5747d1674d252898872c69a2c5133e95aa908d285199a8b69b68d5a519408b1549240caa9a68fa5695426aa92ce2630c8d2657257a745895259ad41f54d2b5622a52b2bd43b38b1ac929445374948d54c21d474d94e59ae44e89d5c9531d4c5b73f) (k 6 9 0x29695c747fa3a4d4a5c75535d1fe9894b4ae3b5129e1528b9674b42d2b8ead42e4af2b6b7a971323f4f9aa6253caf4c64b39))))))))
(br 101
(br 144
(br 142 (k 7 15 0x5a95259b1cb9142ff22a59d16d6991ae55513b99234da579d0c727effb5a1a94e244acff9f8c73fd0d9190d2e4719889dcad6757093dcc4cb134f9fa6695a2698a47430c2389322cd72284aa174ab324948c2995485148d344f9be2cc85caed245d474ae9a7f8548a95a9765c98f4f26b7f49d473fe462467fa2e99a662b61) (br 166 (br 88 (k 5 9 0x55a1a8ba4694a6c3998e55a5286c4c24499548ab4fa1ad70dab9) (br 130 (k 4 5 0x35d3118e86966b9172a9) (k 6 15 0x28a39a1a98945898df7faa4a12ecb32e429cb3489533ea621dd531fe89ace8a2ce4a3fd138a848acd729915250973351424cca41b536899fe3fd135995615c4b9224c93ab3435728d))) (br 134 (k 6 11 0x1668aae25ad432d525585933b1454fe4a6fbfc35c91538715ac8c4e55d2cd6a35d4e2cdbf2910f42d2b9896705) (br 150 (k 6 11 0x98b25232e28d6846491a451524ed4b4ad1f44d2358d9450e7e584b95d54391967290b9989670513f48c92ba86b35) (br 174 (k 6 9 0x3fc7f923852329ac4c2e49b35cff82da45ad32c4aeab084ed648d3264b150c9929329ccc44a45c923615d4354e66b23) (k 7 15 0x4ad66409167916298a4ac4a6a911315883d966b54c4511e4c99a935a2931828998a8812629285594eb382ad482e344ba6345135599163d16645902491664593f151319aa4a9146db428b6d2e56227e91b0abab128ccd502175896496d829b42cd72508146c2c2cd5694951564829cee516324b967354082cc97acd152345532204c925cb3516524560a9d))))))
(br 130
(k 8 13 0x4c4aea2f1d21c868b922e59a6459932a9aec9c2a6d299b7c2a49993d4454966a88436d29b2e6630f0c74ccdf4b8b93d84eae487599312ccb954ce44c97212e9b3fcb95484b932a930824cab2c5367faa45936cb44991e4d91a31d351530d45cf649d3318f3145ca20f224d5331368ad29c558f64094e8f2a48b0815c9fe9914e8759ad42491a5a8f29ca325256754c276272b45d3249c639371329a88bfc7fc755315)
(br 137
(br 138 (br 156 (k 2 3 0x86ac499) (br 111 (k 3 4 0x23b2b2cd0d) (k 6 15 0x169654464a963a9286d352721a95b24568ba21ac9a6a4f351931d0c94f9668d1669591a93a6427c9b22d695891a6488d4ce246396651c7f31e562b61b7f19286a6b75))) (k 7 13 0x47c2a66aa0ccd2d10d22cc7969395751d1174d99a4e970b93248d44656a4a1a24f0d4bda49694d99a4eb49ec99a1e9c84ba44ff56886a7d35132c745d362beabcb52743d39146573113a5a93554848ab463a6d2b53e5a2566bcb6724d50d93c8c8ea6a8b886c3c874b4b59573324e5724eafc2d47958c70f6913fd5ab3))
(br 88
(br 138 (k 6 9 0x31c8b4fc9f37c2a55639895a4687cec92c9e1a9b132439274b53547e96266465ac86c9676ff09b29e1a24d523fd0d1fd3ed7) (br 89 (k 6 12 0x49e72aaa9a92ad24665a10ea5cacad22e9493243c9e8a21a39c9e76910fa43956638e648932264f226552ff0a29dc8321c29cb5220e6439657111532b9) (br 40 (k 4 6 0x93922c71311b52393c34133312e58e2e61b2d) (br 54 (k 5 8 0x2b48c9728553492a9a792325ccb41570f6ba4e45cdf49d367faa445d366b8a97fa46b5) (br 145 (k 5 8 0x9387d535525acd493c342a5fe939ae4352b988ff139732d) (k 7 15 0x24a91214b522cc71229f1fe3eaa40ad49a173193c3449d0b47da1b095aa7a324450b2b50d98cb49891a569278694b4cd0b96e144296a6393e54849e7ea931e5a49d0f86ddc4f86bcb47d54845c9d0f86d6c1f45d5498e92da4435ae4d9734d))))))
(br 67
(br 179 (k 5 9 0x99a5b0b35c99c5c50c542770b4344f956531954f96a2aff) (br 186 (k 6 14 0x1692ad3a4351132555193252cc995a84ba74b35b464c368b2711186a973912593a9a5c9af33094c9cff88cb4285923fd3315) (br 193 (k 5 9 0x14f13f48d319990d31c9f284b38ac5c88a2a6fbfd0b) (br 200 (k 6 11 0x21b273fc2152523a9993a442e58e86a744351d2ce4e85a2eb51024ea1a88a46a5ce42632786a2e27dfedf2229c932999ff2d22e508f315) (br 207 (k 6 14 0x2629fc5d2315d2046daca1a474a12e46d574aec950d48886ae4a1102ab4e86d1ed23132b35ac9cdf13e4296a598b331d3250c545593e539669d8b329e56999ff2d) (br 214 (k 6 11 0xff4ac1b53e27c99599565146d18e36a1ab92ad3a22c811b423d254cacd235ac9c16655c9e8a45d2349d3a35d6b3316a4e8b550859b24f249cff4cc5453cdf4fd2593a7624b2795a66435ff2d) (br 221 (k 6 11 0x2164956193d74c5ab6b9a56a784facc2fa9e974fd3193d145c94e5ab7c2347d264814450dacce45a9175396650859b24f249cff4cc5437e4e999ff2d) (k 7 15 0x14f08f4fd8e27ec7509165597623d66132bb4fc9c639673323a98a7253d3f37e4f2b22a9ca666fc5c918b51be1a6fa2a4fbfc46a1a3694e2e455c9d3a436d245c9aaba55c9d6a12ea6c5d2b16650d2b5767e1225f4fd2f27a289b09d264ee40ae4a722eb56f88d1f499205110b325e4f0d9c8c4a9a92b2493a76989367fa662b59))))))))
(br 60 (k 7 15 0x1be8ba872986a4a45e6b274e48ba4692ccc649327fc54859fe156812c245c8b9aa4a8d0da45966c928a99938234c95990263ae53135e661ae59b24998ad6486a66324993fe2a87e0c94959435024550f35cff2e592455337512347d0b4c52535e668aa1f67) (k 4 9 0x29e132912e5be47c9c939aea7ccc59c8cff)))))))
(br 111
(br 61
(br 137 (k 8 14 0x12303485172324da428ba043795e6790e4584094d2e53caf15f1947896a42db2b70345ccf4daa4489191948694c33d49a78cf8ca3c4b6de0d92d49eb64dd294359e9b54a7c4084f21d3e0a74f12140e1a4869a4a6ba9b1369d1231954a8441a9e238fe43854a5ca640d17434a915253578a940cdb1b62f1b719478408da4aa4f172aeb5ac6afa9e9ba42db2b7034dae41ff734f84553e531acafa788a94c654784fa075b45536b51273feb649d3b5bd1767a6e0ecadaa29d9bc3f1026d97c678f9273589babecf56c9bc7f2e45d2126eada4ecf12240a7cadb6e3227c9936c5490236899486e2aba6f0ab3) (br 133 (k 4 9 0xd19fec5ab693aa4c5ab6b52bc5a82faed731f) (br 129 (k 5 9 0xdb9b9379d85cb6c954eeb69b05ca6c9f2be6e8329eb3911485159ba3c2657298a764fe3ab3) (br 139 (k 5 11 0x4dc93a769ca424fe6f4b1668ad9c832b2a5a0a1733b90c7c9fb6c9884cae6e62e63e4766f33) (k 8 15 0x4154733c4ed2d634342cd1151c59c16975b1668ca3c9f93e27d8f22d1f4f20c599524fd15829392525ccfc4b60b0da59050c3a2899325275ca533b90c7c254599ae960cf8ea7694c9e43371314fd4f28a2fa6217e9f5b23c4daee988e6b35c92d4851561a3adb12159a6e12a82cd53f48417c535d926db2ce3f3313356d274ed1e4188ad6c27d3fadc9d3b4d92520a4dc5790cecb98db1ad213b8779bccd66ff)))))
(br 138
(br 88
(br 127 (k 5 7 0x2424fd376da6c2333b398f24bacc6da429aab699a9f13) (k 7 15 0x3ea9a169111934d3691a5687a325494e4995a8af42913534ad248872bcae5f56126a90a324cd3539444cb4503ea9a24a5a4696a524da730aa36a05364ac40a6d875329aa089691a5a8da730f2814d833cee898be8b1029b6195f37))
(br 80 (k 5 9 0x293352eb5926b39226ad09f22e264a90ec926443a3511) (br 100 (k 7 13 0x4dcff2429b10e7fa2621d2144d36b525c899362429b5da7c43c4363e95b0d31475b622c9920c4f89745a6e26b384d92edb27dfead0db4867687873899138e8a2a1b1343a9c11b1326e068b9134fa42af) (br 60 (k 6 12 0x8adb23b2b45d0322c232b37fa6f2107311d66a794e5aa54b6afab88ad48456c1539988ad4346dac89aab5614e51a2a9321b4ad1050d15486cc6824dcff5863a81) (br 56 (k 4 6 0xee5911a4e8aa694e44396a99) (br 52 (k 6 12 0x262cada421ed31d4d46dc44586930520a0fe6146945a890524d651910e2ace41368ca663bbfd1d25713599865395a99) (br 48 (k 5 9 0x415112b242a22592b22aa633932a2aa83191867f90e4f93653931474555995a99) (br 44 (k 5 7 0x5395e9d2d42351d44561aca1444c42a6d666194e26d6a99) (k 6 15 0x11d2c30544426c8744d4e07d22ce6409769b4ad665688992a9b166ff30c4da1c43a5a56a04655a8c321d3a10e2a93624a050a991325691a4e95f3926a2b49d215414ca0b19)))))))))
(br 89
(br 88
(br 84 (k 4 8 0x1b47d175029b2441b5225705f4d92eff) (br 150 (k 5 7 0x92389cc1cd363ea2c264975c8fa264971adfe8517321) (br 156 (k 6 10 0x82a05534a415502948924ed2b39c9d3128a9ac4c46a9a2447d1266a92ae426ab949d13468ba516da5169b21) (k 7 15 0x5c9fe26d754d234ad0513e894ab33520549164994695a910f42451a2ea9a49031606ba4889aa695a550955c846a1525534ad489b4265220f32512471368791f4ba2e44ca4a911273fe4a829e51a233454a69b21))))
(br 79
(k 7 12 0x4d91348ca412321948e42752282a431907d0b631a35224ece446833a449d32e8540964126928ca726108ee5cad42a724e8db1198e9020a8a28293a95489a4244a6246563b95a7103b92a9b5a91336d0a177050b71336d2299)
(br 76
(k 6 12 0x14b255132524089ba39ff210a58df2b2b49b8982ca4485136a96d91926cb52a52a11aaaa928ca44b590d148e93a568852269d3987db292144d6a2d6732d090c9d0f45d3698a3a4b51d485197fa2705)
(br 70 (br 92 (k 7 15 0x12710d4a51d5a53a4d5295a8a6d6672b39e414c8f40d71aeb1a2b27fd35253687a249614e5255a9395352512523210f2428774e92253b6c5a9251254d3ca54244954191e3992e358974ec1636c951646b4d84dd44494ec3c90a6f137a70848313) (k 7 12 0x2444896444d224e8c2414b3391363995e4fcadc15132b2c1a7e319ad2548ca4248db428c23689c95b050d71336d224a9a424656568ee712267f8ff34a3a20417ccf25d36579fe89924949027fab44ea3a949c52279)) (br 103 (br 55 (k 5 11 0xb91cc54a423c8ea1e46b408fa9b214830814da5635a548b) (br 49 (k 2 2 0x2568f) (br 52 (k 2 3 0x96a0a81) (br 46 (k 3 4 0x4d8fa811365392ab9) (k 6 15 0x12a908f28124a868e486d6448952539164b1154d0f3294744095227c442bd1340c144b50d409725111e358ee578e64191657))))) (k 6 11 0x1210a2ae9334e682bea3345252acd544ea1b1127286a3e14eb99490f88cb4485fe4e627052567f891998a996a431d))))))
(br 103
(br 144 (br 142 (k 4 7 0x12b50d3b0af95a870342ca1c5c9ba8713) (k 7 15 0x2e53126b450aed64c94a4bac4892389b494a6eb089cac24cb1a9133a6da2aaa5149cb124ca46ba8d2c22c529324992442e5228da2d340555cd756d58a9a64c942a64e57a630521e8fa164a53789a632d0af648175394091ab92d41ea06a994a0b0d)) (br 150 (k 6 11 0x8b42c5a94e59d5e8e9032052542e96952cea5a1c5689f2556a12e4a9370d40d7221c6f10e8f25c952569b549331312a44c854f8c3818408af4554d294dd525aac447d0f44d0b5496305) (br 156 (k 7 14 0xa4881a347d9aa4ab1046efd031321d0510282ab4123351f511536260fab6a82814a54d5884d92e47c4e1a43489ca489a3e0aa9029e1a47c1552610b13e89f4684f9524cc4d5a92a0a1fc40a1c8d4161ab5040953139485ad03135668215a812270322ca9226acc366a287274651345e0a79) (k 8 15 0x2b42e63e8b8829629b20a8f1231393889cd50587a06a926a4091d4aa1a2048b27c8193f1321c40a55223250f2e5291fc1a51a3ea3a56a446240c9522d0d1e856a9ab117440c4c95434921223125481434aa2bc9b12ab909b5889f8990e4aa44da256a1a76949179392b81c4c89d2c64932952da94a6eae84299537a6ac5534512a434f25896745d4f89854d2a54a3d172bc1f4911cd1e9f24d1f9384ae269da9cc324e1e10b52e56a747e7eb5))))
(br 75
(br 144 (k 7 14 0xda8d24448a3e9310345c95469754e50243ae46d916990814db0c5c932a11725092b26c71408c34aabc9f0775a55312a96902b93fcda0dab946840a341d0f46d48ac45fc35704619de8aa994d4b45d2d31d9491e24d1f4161a5c841c4c7726dfea9) (br 150 (k 6 11 0x9b2064aabcc327c6dab4990d64a90eb9226859fe8fac48292a5897244488aa6db21c952c68a21b133feae44d1f53d0d27cda27e66a9) (br 156 (k 6 12 0x2c4468af29ca1868fa81162829dc2455adb22c9f10e9897207532d148f2e69a3e95a8290586aa426d525688d579729d) (k 7 15 0x11747c7fda45355b4fc36d531d0ff54a2e57963054949faeccc99a1456a3a86a4420b1f44cff99d4447d13959131dd2b29db623f4d5de2e20d3e26d3b0db95c2d1704d8e6b958a3b1f9fd144a9723e93615a50986db15ab127c95488b926c7d162469023aa44da2445c986a2264f21fc899b64ad149aa4a3fd453a30c86a6b131e4952c55303))))
(br 54
(br 159
(k 7 14 0x5152120aaf8949031f9d90d9593b8ba6c8713e2a4852b46f2c4812349f4d89b2d4b14ad0f271434ed2b93a164de2eaf08d324b1538de13b53c2d4345d0e578db2148122e95a1d36b9276a5911466b62970d485199b84dad6adc346dc6686ff)
(br 173
(k 6 12 0x24f0555487ad44f91695d2d034cc9113594a7692d7443a76524b182cb44d6be2a6ad576534505ccad5343488aa646c0e8a27ca99985d95ec92c45895e54ae65b4d)
(br 180
(k 7 13 0x10f2be9490d88d1521554214ad648875f445549722b4d2214ad58a232d242a0a1a88c94868a9aa5b690c1436cb12e44aa468a4455282a924161a143a2ca53b496061ff254164229ec90e694ac46da4254ae65b4d)
(br 187
(k 6 10 0x43d335548695a94d150526a48aaaa2d7458a2243a762a4b182cb4ba8e32126aa59293fd0b43e8a86894d16063fd19252aca33454150d9087f95ec92c4c089230a4254ae65b4d)
(br 194
(br 166 (k 5 9 0xc0972589192e522444b154d141728d2320da29fe86a0b2115229ea9348c298962185212a5732d) (k 5 15 0x52a096a2eb6256b1abe94186d155541488962288b1524c943a7682cb4a2a535d0e321))
(br 201 (k 7 10 0x4ad4b40c4aeda2c55a86d14a292254d7422aca57d3b21d9288a0b2d26a64a0b2120a2c552818b92c48ba1a91162a91925496303a2a964352909b5393e8d1175cac505908751867f95ec911f9ba52b10b16d8c29aa4254ae65b4d) (br 208 (k 7 13 0x24a82ad49119288a534520b2113b6488a34a8288a9282cb481a96162a927494a445492303a28595294692a57ae4a90afa291a5cb25050a72bd72b190889a3ec94d51111505242512346928aa9ac65b4d) (br 215 (k 7 14 0x12b575034cc9112b589118992b4520a86c849da222a4b182cb482952818b144c5892b035668a1fc8bd166609adc5595ca52c4a928d26ac9252b1416421d45794e44d5a8fb24a2aa694ac495a4254ae65b4d) (br 222 (k 6 10 0x9a9354461a82ad49122294ae34524a82a1b2127688a0b2d15281a96162a932291232648b154c0e8a123459985c9fe86b24a2a1a8d0af5ca52b1416421fea9a3ec91a4b112a54ae65b4d) (br 229 (k 7 11 0x4ecff52c95a4a44e525cc4fcae67451254a68b030b932529a2864d16768c9ff210ff649624ad212a5732d058d75254cd055a92215ac96652910e4a962a922258ad41956240a468a2e4455954d09b535531125656b25059694d414c94ae4331) (br 47 (k 6 11 0x5753355525414912534524aa299282a1b212762a4b182cb454a06276db4351740e8aa59179985310458994619fe7716282a6d19908b911f44e9ea940e5b4d) (k 7 15 0x8894b49e6aaaa4a82ad4911625d5112b5526e5995e4b94a50a48d1410d3b21d9226e2282cb49a9175c505ba8e292c8464a0a0af64a32491a464ec421b62b92c494a325ca468a22281d150d4150f5485c5594a57230922252b93ca928d093a2a6ac92a694ac5059087515e46486c92a62be52b11354844e54ae65b4d))))))))))))
(br 47
(br 166 (k 5 10 0xd2a91e4a115296b248508554a423e9429324496a42b105dae63e4ee062e4af8589b2edff3f) (br 173 (k 6 13 0x15248b6c24cc32ecb58292794c34a9cd49dc0c28a96b6c82c34549b6ff40d362a4b94189b43858a6c874589b4151f4ecdb4dd33136ff5d95f3f) (br 180 (k 6 13 0x2175322e4e9ca1f0d25a308f2db25a8690d4b50f47cff82a3b2125303137a5a764a686136a5977274ec88c745dae63e9991d8189b20c571ad332edfe53d1f20e173f) (br 187 (br 152 (k 5 9 0xba86a9cd7458ab488a530d163052431d10e9da0b2d) (br 83 (k 4 4 0x4348ed3c8e8735cc7c4a9b703) (k 6 15 0x1273fd0349b7ea7a6c8321c53d369dabc36d034d9ad3324e99aed0b01b0cd3b1399db6d36475271f))) (br 194 (k 6 10 0x1032073759c439228e93699ae69ba9c486968589ca6e768ec7c8295120b394861aae9114ed0596a3b31) (k 7 15 0x5da168322d1f090ca686486a629690c9c94ac7451b71d8f94b54e6e10c6b23b1f8b8a1aa6934ddbf1acbb7f82a49da296a90c7cff2ee7681a6c10a931ad365da7681a6685abc81a6e36d212c57223b1f59e764395e99847589a7ae4af59e16a714e27694d750d4b48fc7503a7892d75454151d436e626e8ba1e81a270d24288c7442cb53630c2d60a930f2ac9b6c92c55b31))))))
(k 6 10 0x414812e49926a82935505114161a11fa5a0b3f40e3ab5058a455a2e891a6a1a494ad4356b4529a8ea1b211494754144505206992e56a264b14350b2d))))))))
(br 136
(br 138
(k 7 12 0x1234acff186a2a2e939fe2e6ada572745cff43d2c45e5659881525390a195ace5994e9943d642b4a72a586495354dd4b4fd0f26e3391e17d258fccdfe1a54924681a56a93263adb2561332723ea94d93f4b52752c536831f0a92663f337f95e1ec8f619af0511a579fe6b9252347d4b54d42896aa5494c95ab1)
(br 150 (br 130 (k 6 12 0x2873154c1528f2b45a9529995aa619f2b4353fa1c9d33034ce4a94a4995695731cdb4d856932c98cf4b57d4d55e571313f132ad1b7975868650d4b89bfcd7) (k 8 15 0x4dd726bc2d233fc43c47c2e632b0a1c9e7eb39972b66e28327474c34965699931476062b4a765d67859fe2ccad65c93cac9f4b21a95aae15240d32ad20686e5c4598e9b464a6aa32bb590d1165998e819329b272649575346730d7242d4d4ccac539864cc66f209156b0b0d24ec2cd45f54bbfb4ebdb26b5abe93cae82233351669892f2b99c4c1672b194a09dd521b5235a9134c4d72c295d04819527d0eeb0a56b52cea1a3295a1f3322d25428b32d45a91692a14ce4e499ca519324551fe855689719e999664baa45999e594cac424713103454c49891498aa5324ac5992f1348c55e264d9728ee8d4e4ad0f514ff25713a091d15a8cc4d2b04b95343598ad89bfd0f48e6659d034dc2655a8f3fd0f618a18bb9bbfcc34c64adb)) (br 135 (k 6 9 0x22f454aca1a56a8a733517da284c8e345a695a92ac445c999871fa2842d153192b6c989fe9396a35ea229b3135e7305) (br 129 (k 7 12 0x8bd144968b6926b3923a9cd4433e72a89474e5519a8c34d69aaa856a1a4ead4c5af6678b3d3597a5c5c4c55a2b6729a8b3aaf31b9a336ba292b2d54550d318ec4c45d6b4968a4fd234e95257d3f9cb6c86a4a2152526522b48aa21471494c336836d150d54945494852656ab1) (br 156 (k 7 13 0x2b46adea5d855a457acca9a93311ae2b73554e8b4d22661a6226313b7abf0548ca98c32d433d6a4ba2e61c4c5aac61a56553b2aaa09f4aeb667967139a895a44a94d415a811d4b15a9870d1f486a344ba7e59a760b27) (br 159 (k 6 14 0x5149d1fe5aaa257ab54d4d50508fd15b65ac74172aca9264ad56915192aaa9aa46965485ae970d55535ba9690af56a1b51829622c68b27) (br 162 (k 8 15 0x4d446a3a5926258477a68ff30caf568db8eaa4639524594323d2e15aa9988c4598f6548a9ada623d0b3526e62c6c28c924226a956a3a2a69a551723b967b9a3256877464ad549b44b9663d91f45d132c53e23c8e910ff2e4c36d90e166adab51989a7498ad48b85ce96bfacd370b530e1a8baa7434384cd4125d3e67cd58f2ccc705cdad595a9870d262c294b6156f67c5d19898ad4348b98e4a66a86a144ca1aa92fa4cad56327) (k 7 12 0x24f355552526aacac2a98872c6930d2469d10d4ce52588b164895c1429b1349ca9bfe0b3320b0d54da49aa4a82905475524756a918428d24e8b30d13786aaa56e4a56ccf9ad2d8326b7513a5699e30cb586aab131228c90d5496a4cc164f51))))))))
(br 146
(br 86
(k 7 15 0x6916622a6ac902bc8b8a93b0d4cd3511586d2d927907946a44274ff116ba9910d488c94365a9c8792143109b3cc34a69b62ab11451b4998aa5a47d0f1924ccb446a1a36933157f9154e6621b4649329d61a3adb1274cc6d3332d4893305)
(br 76
(br 144 (k 7 11 0x559734d1fe206d73fcb9a6a5c5a9725395da78792452e1731f1acaecdca7b995d5347b1b66390d37311fe5749d11926dff4d3c8666e679989313fd8eb3172489892352d5ab3c05da28fb5d276b230c99bfe9b15) (br 74 (k 7 13 0x4b48ea5287a9a96e0467a7e0b32e866ba269819691ab529a8e88d4756a49082d751d5a8854165b51096acd3f2069f91a87a5acf5a9842cc4d5a9e427c6f33c7b2acc74d91e17658b6d3f31dfe4acdb45d8715) (br 184 (k 4 6 0x4cc4ea5adb2c4185b658964456b29696245) (br 34 (k 6 12 0x105059a3295ccd2743eba9d159aea63390b148cb418f591ff4daec544152d4884ccc7aca9b5d1262bad) (k 7 15 0x21d1510f5925a308c38ab6c545664ad2f052b26d9594a5059caa2308c99688730cb935c9b15959c14b11666b5a8b93fc791168b8c66b48959167054e95909d59c1423522b12c8aca3a58c8d3f5343dcc4cf04a2b5d)))))
(br 61
(k 7 14 0x790b94a90e3c93f999b71d1444b50e3c9b67513a9ca5a692065989b475b62d66ac912a910495a87726c144ba3ea74552528c9b5723251d16a751b48d30840cb35ca75153484dacc819b6638c71b53625521b0a32b93c8e2275152bcb5156770ee4f9b69b23b19509192330550529474599a5228f)
(br 56 (k 5 8 0x254790f26d92ac91394a61ab11b43c8d25089f214a12bcb336d928f) (br 51 (k 6 11 0x2cca14c42e51a82c852d1665082ce4eb94a59eb54541364aacd6a5095ec913e34a443a8d26486948864acc7731ca13c85c8d31d22e9ab252a21a9a8da4694c4a8da9a9f4b522d622e5b685) (br 46 (k 7 15 0x11ab94e54d5042356a2e4d79cca49d15d5caa209d42ae519938c211793a7e51606b94a56b1d04dacd315ac145643d084b5414755cc8413a30c744eca5395ca0a6945426a8536d4d469392d4ea2b345206b54ccdb8e9392d60a1666392f054d475286428a9e45c9424a93a19f215a847acc9f284b92744fad437969124faa6a2a4ea550ac91418a8fa5a86d1dd196b89543486ce572b1) (br 41 (br 66 (br 100 (k 4 7 0x48d0f4544aa530322adb45d35) (k 6 15 0x36c86886a82858eaa6ae519969958a96a43672b10b94e5624e66a8d0b181a1ea2a7329172819224a9b71d)) (k 6 10 0x1d52d1728c8a32116b0507511a3ace43ac8572790f2509a515043acca72bd153ca5a1663b916791d56ac92422cd0e26d8691)) (br 71 (k 7 15 0x9ca424844b9669d2169a8d5041d56a4ea73290854690e6d93b1d095484fa1f53a8a87d308ea4d50ac90b34c56a4ec145995e2cd454e52d5ca0a6908d24c874153a48cb3414755a8691d6722d2a6a34759089536c8b29caf12e485154d89525ec23bacd92790b94e529468b58e9922acc32bc8b2d53625d1595a32a10793a8599ff054393e2753940e5221b058e88733cc32bcd291) (k 7 13 0x26ab122b5936c5c9b63c92225ab91e49aa5a86ce5195895d1647f93a9513b356492d0d75396a45ac44dd2cdb3a92736e3b6b09b4ae96ba8a1326b2208c9284f20de5ab252a6d95b4dc835ccb30b3a2a762ce4f2b25ab8a6b19588bab247923475256b136c7f5708736d1a4a8db8e8a2234f2508871a4a11e43f36cea1e43791d5aa54db4d5922766dd3c5a9045adcc9da4f2b4656343)))))))))
(br 156
(br 71
(k 7 12 0x8d18681166af11657c1426aa0c4cc35a9f494a6282a4e57aa46187967893b3cc382a4454a4236ca9968539e49d1aea912244e9236d532da682a626358b96dcb5555368219ea6c86b22a5194852714354d219388ca1e26b321e93a43312329098e939ee0a48444d52909874d41461d062a99)
(br 66
(k 6 12 0x48c4c4f9aaca811e426d0248a3451502349d4408eadb06f2cc9329c7d48ac44e8fa468db2365ab28a09529491b2d5895d206b21670f2266d8d754cb42a65a99e169a4c62a99)
(br 61 (k 7 14 0xab9ac4d6521a8ad6433e6acaaca7936c2a43d154b52462630cf26dca4434db618fa949746d9d412329184579367936d0250a3450e4e9990d4a4ab89a17051594685a3a85923f29be87db2a829884ec85332a69a22654b6c87969274b53342d13828ad24263d35414162a99) (br 56 (k 5 10 0x8d1669d1422a8655493a59d3431d2e989672d22659c14468d23ec545490d489051ac7957986ad) (br 51 (k 7 11 0x1564686b1e55e61a044098e24d9e36d3522d664ba444091aa10b34898667837a448b4ba2a2aac44fa3e968b90f27d5b4ad2272d598b92ce9a535055166211b21524a92272d6792b27661a6c82a6ea0c4e2a99) (br 46 (k 7 14 0x26a30a04b513540c544ec1426e0a89aa4548f27d0194c4551a4639f4f2b10f24e952aa8a2a6cb944d6623eb3c285caceb69fa621132cd6b5493b45a686196b2120410f13a6a52a967a465f489c14b12274122644cc3b5d362a99) (br 41 (k 7 15 0x33c2e566ad96a67a353119e598fa33cb336d534d12e98966678c22cd6b2d11a49d312e5670529a46c54ac9133e83cc54a9a28aa133052c6620f2810c5494d50d4152d0794daa64e03e9bcc73c879308aa9b2ecd21624697c63a4e35936b311a4ca5d2219e98a2a81435292ad8607d59a2650a355ead) (br 161 (k 6 10 0x4a5655648d1664ba3f45226ac9b661cd44c4cf24e89acd022752954c148691387a664350593a5a3e9862aac4548cf56eb2236522d5414a65a56d3f4c60a99) (br 171 (k 6 13 0x11b272623cd2c46c4cdb0c329d9e4bc1443535565059390589a5a1fcd231c651e4fa618aab109f1bd8559ab6a694b4859e988c75252b2d56752d13216db9686b35e0a99) (k 7 15 0x123899b6810799a9428d1223c92754c1429c691c8fa0f9868a8aa50ac46788144d3130e2a96887a26b382a6422a9194281899356549a9d4f26daca2263ccd6b2a6852d673c92389a04a1469152d47d6944999e59a4467926a910d2a59e8aefcbb8289889131c9f678e4b3285230fb15155622b2a695990b3d31043b3cb3a6a832d0a4c4cc34869aa0c548992759c15336b))))))))))
(br 171
(k 6 15 0x44cb14144e92254ad2a8c0c2a63a82aa33311d4c54523499245b62a499829632d0c353e268c8db2c6469591952d5b4c5134352d2971d4164e9f8ae9531d4b53599913879294d44c6266dc760743)
(br 176
(k 6 13 0x127535150aec9e3a3fe8aa688fd35239994d96899a9b1d434ba8ad2c8792d29b338e84bcb53f43dfe48d0343d868ab6c96a4e8ac144d52d5352242a2ab1)
(br 181
(k 7 14 0x9da6b134151d4653f48d2b23296a8245e0a5652356d058ec9c8ea0a9aa3295a4e8ba7f3326a58a0b0f1139a992938db8e88ec4d5f031355262695a168ba4611a4cc4cb14161e28aa8cd50d4c51d152c313a63abe060c33fe26a5b2464b6c1e4c33fcaf64a3449c14638db4155299186b18a8a4a067f89d6d913b3b2499244648d24c98e6b52c24c75549494cc1463ac65b4d)
(br 186
(k 7 15 0x990ffa7966a0b26262a699262c96d9695e454a660a58cb53f1b65150d2752d6493258c0c489524b966264c9414f61d4c94151f333524ceda26ec32bc86bfd921fea94c963150a5d15139499258abaa08b5828a7abb1313f7fa1a95a4698a26db21a8cac489a5693a1a9fc165a32ab4c4d2b1871f25a82a52ff49e662ad052c61e26a4ca8e94c4d2707b89abe0743)
(br 191
(br 161 (k 5 8 0x1194ad0d1b71d162a5a8228b4b8ea0b2722682c3c43535898a0af2a7aa60a29c9930d632d) (br 150 (k 4 6 0xa7abaa0c4c30d524cc1489986b1) (br 129 (k 5 9 0x4c53714e9bb6d67232a2945a7ad24caba8bc4c43522b1) (k 6 15 0x3fd1360c89d9cb1414565673c861a82c989848d2b43d868e84e936c3899fec96d86da26c946a0a22682aa53221ac326d631521f3f))))
(br 196
(br 161 (k 6 11 0x16914931e265a553235b62d246c4d194356244d1d4ad0d82cb44cd2b47e5aa8cfc86a6a829630f226b3917a596244d5f03) (k 6 15 0x1fe86b245d4a43d8ba75549422a532235231307d648e2a4a32948ea469424c922db22b59115635815448a9a47554a324cc141b58642922b1))
(br 201 (br 161 (k 6 11 0x58a27451595456a54922c0c74b4c1447d3b4ad236d94153d5d898992458d4fe0a215632d0a931caecd62682c3c53d8745d5d22f8d89ace26d6303) (br 129 (k 4 7 0x14f5cca7169a7899aea2f1359c86a5a42a2ab1) (k 7 15 0xc389b243fd92db1928d41431d52992468b986b11b61b65542c8228adb2cc9112891a16dbc18adb6f221fe61b6ece5e6963587f8eaa92660a58cb44d922579ff3f0994d9fe6189929cc389913c18959b66195713b3969829630f))) (br 161 (br 88 (k 5 11 0x96a4e8792943606c0a4496a0b6909948d74575225524e87a1a791221f5fe85) (br 130 (k 5 12 0x49d3f2675143c2d2d5a4eff24e8ea7553435524765256c7f489332d) (k 7 15 0x17748e3a94a83274d53f2528bc0c9a94f575515a6064d54523569999455455d5064f1311d93a7e87e0c868948d24899246cd54924ec729f0389cb44353b5753789a1e9aa7e4d6661353259eb491b1396d9c989861e5297f90d26656e8a2ccc748c764e89d64a295246aa2b48b2a9a25c8564da5532365a45c9fc7606db))) (br 71 (k 7 15 0x27cb35250d64899b24cf5492233d3246c4c5498e868991d48d818992361e79048cb51540e27670c94d475234993e8c9284994d89d2644c9e4a1618a4cb522db0579fec94762a4c923591524c867926a92665a23a57aa62b05) (k 7 11 0x226a5a0aa90dba2953032b2a5a0a8ea264dd867f90557c54a59622ae0b2d12945d13a2949b4aa221a6db2450a3505152998a86dcce7e21691b6c6da6b130ff31d524cc165a26e8b937d3c4ca7a6e89b6e067b))))))))))))))))
  · exact (br 90
(br 101
(br 89 (k 7 14 0x13f47d331ad092ec14d726b8612ee42358bb1ad0e89cb4908b23cc944391f151ae848e64388e9042f47912a70ea4851a429321845f47aa4ad102869fe0ee258d6851e4671613a90a40a3c92a25724fc49cea44a7653a6689a3c2bbfd0ea3) (br 84 (k 6 15 0x459264dad2b11e42ec8447c4c588f35b1fe2361aaaa7a9a8998ec8c49a463511e5d9266d0ba3ca267b23aa99ff0707b4d9ae88a0f15) (br 134 (br 138 (k 4 8 0x1367f9053a26ca71b4e36b2b4237422b71725) (br 61 (k 3 7 0x5b9dc8b204ad24c9b) (k 7 15 0x7f27439fe6b8d65ca74ad29c22d2b45d0e90a6c5188b1f536568b21151d389214688f28cad40cc426c8d9890c09295cfeea49e2228ce2569b4ae889984bb968b8a82ff47d35a592d4767e15a51bfc8f1af3f09c3515a6d939612b45d8b221a6e125864323))) (k 7 13 0x9b21d1311d29eff9f892a3aff989359184da647fc962a2127f5c4479265393a94ac31d2e2585278ecf48ed14918f683cd50321131909318793193883a74b99a9274d6aa4ed2717294cd67a4c63a4249d35e2a4c410ed635e4a88c568a22c2722a98d15532e4da2e4ad2631d5150317))))
(br 89
(br 131 (k 7 14 0x4cc54edb095448d212ad484485729b93540e124d49bc0e2629685ae5ae177217fcb49692d988d7b19ff5d07f9d4491ff675465b552624a6129087fa6eb0a53214ad494265b3d1211f52d2b66254d2140e1248dff251099b89ba99fe6bc5433a4ac84d74550917303be8813fea240ca34f64b1d) (br 136 (k 7 12 0x4b5351fe94a6a86cc44d95b4547492a6a8ea1ab91ae7fd9c2e60699a2a26cb9145aeae698a1c5c9744d95e5ca8e4e31d0d2564f0d43e97299c7e3b4b262b192d45e8a4b5fe35d254d66635d238aa3b3d14b86a6a9592d4753581b0e8f935476662b53151e4f13) (br 86 (k 7 14 0x13e158be478f62da564d444c364a11e7b16e26214d6af0f22e8d61746b929f4435462ea269ea6a4b51d40cc2268a35653d1764a041185153a95238a8cae4a85731cd69b0fa61d531d4571ad3623b6d61c9aa1b25212331046b44d5f57) (br 146 (k 7 15 0xaea6a870d6268de4759e44a5443a3446abc399fe30a7c4f8af27c7b1452921a754c4f233ca72e87b2429b29d0e29c4d4aa3c86a6a11eaf21c4aae67a22c9f23c43a14ee0f637abc86a42148e242dd51d47c16461454ea3895c950ae6b4d8ff21d592e498c5512a311228c5d2c846df43526289908874acb919c6b33c894a9092692b21295df49da5681a172131d15968be91ab94267a4263a99) (k 5 9 0x10f47d494fd2111e1ed0e084952242aa62359c536125730d0c24d8d667c742a6c21dc9b2250b35)))))
(br 107 (k 7 14 0x40d314fca7a5a8ec8cb08e242a244750f9fa4281a2e4fd312166a4d51f4316e994548e90943d0326335484f62f87b17e7e21f0d16f0345e46276a5c349da972115f1740c8523e2b251528b858c9d454fe1a112b144e0623cff8ac4421c9b525534fd2a26d254562e2dd4b2bc4ea6e0611e9b42d5307) (br 92 (k 8 15 0xf63aa6c8d09b4a8c6932bc50d4e639864a84f4f6c71751307f3d91a954d84da56954f44d94e24e953bd0d26ad23a9592d425278685910e3cc3499a1f3519f2b4844ce469899e9592a3c8b84a90ec745c959370319e98c864a9922e25a8493f93ab43a8da3c8b24a9261a21293c352145e4aa31319a912256a9a3c7f21d0f6790b28e7e1749fa65610af67a63452c33d4d467c96424c46d224cf8b92919e87a7e4dab449d2dc49249fa8a87a5a90c961a0da438fe98912a7274992549593ac326244a6e06df0899472d09b51a27278689fa3e35a674b4f513638a726c9899f1381c4443d4b4cd099a8ba943b09331d90921425338b898d2d211371359e0610f4cd094a903350998ec867a13c94a751f26289cad3f11f3fae25d52b2109b4aa962664289c0e5a24284a3b3545d2b109b38b290c0e4b07) (br 77 (k 7 14 0x45421d299889f4362adf2245487194aa64ec1c45952a31039196924612b238794503a1889a7d0331ca9218358fe4997c49946624355727e8ea629aaa489a7c3c92a52cd6c728689c0cf649c5d4b5134f4a38889317dbe27c8698e2647b3fd2a51a7b2527a35947118a87faa5032528f93a7fa560ead) (br 86 (br 87 (k 5 8 0x41d151be8894337d030d14e8389d234a789c0c1ec751ad1e23e264cb1c2993a9f) (k 7 15 0x24e819e53d0a70f69fa192d88867a3c8527c9d2dc896fa0f1324e8183c9464ac9d1743d034488f2231f11713989254b4a952d3349d039192b23e47a1b254462a2a50345e0ec307d9287da1a0f0911e519868f98e89a0eff)) (k 7 15 0x41d112dc40e6291839b3c89455bea18892348f83a2251c4c4ad3b2529d90d679128ac4c94a770f6fa4a2753d4a4714546fc760e20e88a4b2b4ec6b478a916c8b51a1c27a5117d155b90e1c48f83947091114961a4462e126988e2df0fc5350d2541e06af)))))))
(br 134
(br 74
(br 111 (k 7 13 0x9333c1ec9761a8cbb212b709d1318a9e46792ea94d83fc5489081145178a9129d2a5861fc3fc54618d26d25e12ad0add154d605755a43aa6b2d4ea423c8bb1ec5195a6d22e9784ae42a5212de264553743d1f84895c85372753f47d098ea16a7) (br 146 (k 7 13 0x40d2703fcab59ccc549391748e2b6913f93a060d229986ad1ec8f8a92428a439743e972a29d53b2d1fe47a17210ff908ad077569769b1ccd78a9e45396624e52e3e53a5d151ecb3568a72cd1e4ecbb5b8ad2ecb71e8b929cb33fd0f49cb08ee20adc9492d3f94e49ab4ab09) (br 91 (k 7 12 0x574569732d1e4c4c8509206ae93b4acbb9095924681b5d133fe2a23e3f94e8ececbb84d344b55d3e9165398644cff8a8bb84dd448c7b2253a54a124849b9ae899ff1520687a2709a6dac4b4a96b9fe618a2a7b4d84d843ea8249ca96194e0fe53ced6b1ae1229d7743) (k 8 15 0xc310f61a9c6791253acc4ba4eb914561a628e8c352e2627634ac78112b4d58745186aed649aa82acc4e2a247157f86b1bcb124ca7166b58f647d4687a6c3f9463d8a754b0c3fbfe1207a4bc253f5c8a922e61c9d031865494f2d1520492a4ea9b33691d2ca2ced2e1d4932a4f645ca29d4a6a8bb54753b22e87cd4da47c6b2c56709a18ff30c61c9d2d29a1a5754ba8a59c26c249d2d14e3587b48c972cd370915293bfc2066b2c47f24e124eae6aead))))
(br 86
(br 138
(br 101
(k 5 9 0x11f49c2349d5888d2c4d22aa96ff44c91a568987525d161d8539e47f4f9135d5529b)
(br 111 (k 5 11 0x9a95f1d4cf505371320611f36c9f4dcd6274d1354c6268fa4f09256af24e89bfd17) (br 91 (k 3 4 0x44d3d27a92b0caf) (br 181 (k 5 8 0x9eacf234fc4d626a29ff3745d2b0b1565fe98a4e4ed2352d0349e120ab694258725) (br 186 (k 4 9 0x9ba26879378b9fe9ea7e44e574d) (br 191 (k 6 11 0x4950345c4d5378f8db958554264ac34c527091a3e8b28d871326e48d3b92bfc44e6a53e561b6b353d2b29e4aaf) (br 196 (k 5 10 0x13156498d053f1869e93b59caa34ab236c6b5793d7f941898b14f6134d) (br 201 (k 6 11 0x52c7f2f72334b454dd3f2f2a7a133515f174ac514b89a46dde5599da62938b123e87b6dfe23edb2c58628d4b5661325) (k 7 15 0x3fdb689d349a9161b6c33fc9b2bd1e92eec89963b109b9da629395b57a125a509618b8ced4f60461d649a9869ba2f452831322e32f4b8f987092468fbfc849099ab2eafa689ad14ff49d132bc9ae04a6a4f094c762a3276bd9676968a9fa6eaf9134266a9587959c7fb6cb192e9c2c6a35150f706769fabe3fd13426465162e44d099aa579d)))))))))
(br 84 (k 6 12 0xa6c4c791fe34a8c55c8ba634d4451d898ff30d469ed145798625b133e89387513e5b1307b4da8cab6513d8494d4468a43d03b299424e84d16261d67a26cc35197528c899065b35) (k 8 15 0xff2523cc9c93a1f251254ad3f8183d8f35b5a49ecfe4e0db4d4fe1f452962c54b3fd1340e6e37cb0d0e521fe87ca494ad6c4a2f279e859d2cab8cb53e97232969da468ec0c2b74b5198f1309e6fc3c6fc9e6a56d5350d374f49bced0f40cff286ada7681c7431636a3ad2ced5fa6a866fc7e8a25d271949892e59a4693d2c1ff3b4a543308f250d31938b349e966f92ea31666792eb192c249494353e465068a2871328cb19a93b2c54b9284ba7e556246d9469f9633527693c94092589d4691752eb4a7f454e92342d2932c2228f5cd94505bea1a23450cf4ec6b37c4f32d11898b91a4c3519232cdb658cd4db2d)))
(br 62 (k 6 11 0x28a479be2c465889459aaa421725909e425d6e6fc2490a9a32c8f37d113a88a329610f68191e6fd34b4a7ea6c468a49c5bc0c6d9632d27f219294d4fc88cb66a9d) (br 58 (br 78 (k 6 15 0x2bc4928c7b2dc50a3c43b2cd7196290d4494cb37d358a9942c52544542149252c9a45ba2232d115095422cb7184df659040ee31b7c6130cf632d11369252dccb4452740e4643d4ba6a42b9) (k 6 11 0x2cd5224d34424a72e4934337c54a9acb16e479be65d846596e23cb784909455453c8c3250a337cb7849c41a552308f311)) (br 54 (k 6 14 0x2746514e8b821cbb8ac5c8b29d3acb02bcff46d3575174715091e4489d24ca129ca9658455cb7cb49034d53a4d53d5165b11) (k 8 15 0x12748612b48c20b93cc26ba0c3099691d4b5214ec944ea121fe87c252d29a288f69d92d1436cb14d41e4db2c64a88a7f454e89f99f25908b784914599865b8b74e884884accc24e96e8d518613125aca745e9a92a3596284cb6fc5451834ae4d73d96e09b610d5021ed110d4454d5120895988261c9445489508795cb7c35cff37d52539764d972cb0f2278d689946b728a548f31146954212a10d4b9224aa4447b1be6587ba29553a18493a1e11f4ad03a6ced0b90a7416e9714450996b09367b4e8e34505504b894453a38cb4a2a5b0992859a9e5893aa313ab714e62c834e8b32c4a14ae4abab2c53b7e2a5d28a16e65954a98a92740d0f24b212a5350cb35cf745117658b716ecb929bf154e88ab7e1265))))))
(br 86
(br 138
(br 127
(k 7 15 0x1bd3ba98be1475d254814d95e0db4d44507a4acc1474d2569283a222553a9faa49991d16733a689bd343493f338f835cdd332b699c4dbe4ed5b124a343c0c56647a3f3370487a66248c3ad6658514687a6695928c3494a32660edb167899338f8db5745750959e3e59a564a4ce22c7)
(br 87
(k 6 10 0x4cd6913ea31fc9d1b69592b36d0f54a3c1fcb79b93a812068b8a336c6b2cc8fa6a222cd4f27e4b452560d64dc4c87a2ea336e9a44d115ba4ac7)
(br 97
(br 146 (k 4 6 0x22e81937275b6638c4a2a3e31d1e84a6295) (br 131 (k 4 6 0x26695a635323c2f92b4cd1f37) (br 136 (k 4 8 0x45d2ba59626dc7d0f1b69eab695a6a8f) (br 181 (k 5 8 0x9590f639b68f11f9d26e93de4879526fa06a120731) (br 186 (k 4 8 0x18b54d372a6df089b1cdb4ad0fa6a3d31) (k 7 15 0x28aa9cac51d3754e3e87a56db1363589b95c5d0322e89a4645c95a2e9ad14a596f5316f275336da973707717d1652cf6448fe4196ec78f8a99355968b1f123594898fb1f3a23a20b6ca2d6495a6eafd2ef228c9d13641b1d4247ca9cac89a7a2e946124994247f4ab1c4755326b458fa6e4d54989a5687b6d1f4d))))))
(br 137 (k 5 14 0x4de6b4d31c4794236e3e1b663cd54926aa4a846b704b347e9a9b18eb732c4d93b07) (br 142 (k 5 9 0x26f1740c8f9423d91e408df444519fe6e40d4d32d11a2a6c1334d4d96ec7) (br 147 (k 4 7 0x3125537252dccb18333d175196311) (br 132 (k 5 10 0x26c534df8ba468386d516066523e26c9a97e0e8120e8fa3c4f536c7) (br 99 (k 0 0 0x0) (k 6 15 0x7b1b6cfab2a5d145c57b53d3b534dc8111f6da4695a3ca12cc59dac2763e5991f2532c24b453291e54d375150331)))))))))
(br 146
(br 132 (k 6 15 0x8f21e93a0e3d92e9522c2b24caea58a7b5d7f91e9493d2292a4a4146614299e2292a8f9aacc3089b4ba4ec70b1254ca11535255722c58f03) (br 150 (k 6 12 0x2147fa4e5c8a2bfd271a5312e50a312e29384542b324ec85ae88551a7a4ada4a2a4e98d4422907172854abaacc9245c8db4f48a61) (k 8 15 0x1729d9236195e95a167fa0f331b64a90737d86136db27d5e7fc3c57a768ec0c95a069fb272715f9a8b95b6a28e9865451d26d2a576b27fa4f7513343d27aeae24cd0f49c9b4ada4a0ae225c4ba57320745192a28962348db578cb6657231428971ec36d3d2c48a1a4710e8a3cca1493a0771195535724753a61a56d21b7710ca5c91d4e98695a88970ff4ba5485a4e8189b2e52a852488b1f4b10f69d02442a54f345)))
(br 154
(br 150 (br 88 (k 5 11 0xa6e048941d95514254dab90ea7d116408fa9b1be298fa850814d8d23e9722b98f09) (br 74 (k 6 11 0xda2a93aa8a826f1465b92eb2b7c409235cc241534fa6aca53543424a991894a4640a751d424a983912c311d44d0935943239138f9669b) (br 109 (k 6 12 0xdb4d41d8657d3d1d2e5230a2a6e639f4af898afd3d455c822cea94c8d868edd53b1365c8d218861936751a47d0543e9548d249134ec6d2b6a08754e8aab9474c25353b4a55241) (br 81 (k 4 7 0xa90541a8534b1d4a1a12549664fdd45797209) (br 137 (k 6 15 0x2a47547b174d5850732c8198f43212a0a66b30a94783eaa4c7b3a865982433cc729a8fba8895985d1f14362e065d511639666b0554f9431f6065990732d4319e948d4555498e41) (k 0 0 0x0)))))) (k 5 11 0x13f41d3b2a283c5c938ab997174ee7ead96667d146d93f2cccfa2aa2c2a62a919f09))
(br 150
(br 74
(k 7 14 0x28cda838aa6d9bc4b96e6d946df26452d274e8fe13d5752d27638df52db60d69d41e06c31b647d8e59bfc379166f87b25cdfbc8468fa6c475130d51f4e98e9891e1bc349d5fea908e9bc959b6df5c89f22d368513e8183a9623fd343a96235d0d8f09)
(br 66
(k 6 14 0xc72cc4d9723e90f4ad0341d0b48d1d2e6eadb18e4ad3e5986d2060608a59a3f85075710c4816d953130db22cc72a6eaa328a574a93e97284cf4349723ea12b1)
(br 178
(k 6 11 0x31d03102639fea90c4a1a226f82ccea49b6c95a071328d5242d11b8d14619fe5c86396799a283ab6c4f1743a9263691aa3549543e851b6cda61)
(br 42 (k 6 13 0x24914239b4b31850922651aa4223815056918e59e64ccad3d53684faf6659b6e247529a492b524274753e913a1a628f966db14989d2c61a8d5240e1345) (br 162 (br 132 (k 2 2 0x31d03) (br 84 (k 4 6 0x8191d0d6931313a2b92647cb33ab6ca3) (br 36 (k 3 6 0x1b659a06a69b435) (br 26 (k 3 5 0x349726d2043d) (br 30 (k 3 5 0x2ea9e6f9966d) (k 6 15 0x40cc388996a69b40d25c9878146531368619b6e24086d4769219185534da40911b8a9369544619365c8c41d4b930cda1b6d2a886225)))))) (k 5 8 0xdb690b331cdb8117136902490b91f5b6819666118f0907d89913278d26d946a9))))))
(k 7 15 0x16549d032167f8db5663e1166b24c432a4511ecb39991336e06222cf93d144093649d334a885255535110254845d722a9873349d034a903c292b12f172168fcfc9e97c6d9ec9f947271b689b0a4a69a9fc0e8a9d05ca146395465166958b89dd160709)))))
(br 138 (br 70 (k 6 11 0x1093fc2ce6e40aa67fc1c424d77f8e6478b335cff1ccf3250c321caa849027f94e3c91edf20e9296e899be23d5e37c7fc45255088b29d361275da1cff26d962c4b740d07495ae9d) (br 66 (k 6 11 0xaf1ccff32c9b20e92b5c4d5036b8be849424c8ff26cd7838536b2a2a624f4b123e12b3274d7929be95) (br 78 (k 7 15 0x47d1311d45d0254c1c28ca183a4a6f96ea71dc5194283186b395e1ed428912522d8e548a927c8b53a3c7f94e044a9e9ac35b946142aca3ac30c31cd4f133fe0e0d22a8b753b52c318e9fbfe4a951625395e30caf15ea75191e3da6c49d13438b129c47aa5364844caa5fecb1239aa7e90a0608ba6aa4b16590345cff8392118653a0e91c5d032be4ad7) (k 6 10 0x30ca728a47b5c4249b30e6e26d09536a62a699976b37f9af072123fcc7424ba10784accd796a7a09b3d3cc94a6858a12899cc8f3fcda9e89b2066dc248754c8123d4edf)))) (br 144 (k 6 10 0xcb23c99196a329a4cc1c6ba063511441d231ec975b86197307479469514d9f9474516e57d178390748ec335) (br 150 (k 5 9 0x14528a351be5b946954d431d5f4ee6a0fb072069a8e6df2dd2ab91352a5865796e51b5ccb) (k 7 15 0x10747c52e2e959b6b914654b2c5b8952a69a4d4db0db4da8825d2a92cacc745ed23feb62dccb9f85355f4ec998fae53542d1332cf631c4dca792b6ccb1965bcd6473315d6393d52c9531ca31be889b67e1e48708f1cd725ba552e4d6472703b9b6ba92ab91b6af2dcfe132b929cb72d8da2dd8e54911264a6b7c4bade8b03)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, false), (98, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, false), (98, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 116 238 (0x100080600000800000000000000000000, 0x5c760021000000000000000000000000) ∧
    ClosedState 116 238 (0x1000100080600020000000000000000000000, 0x5c760025000800000000000000000000) ∧
    ClosedState 116 238 (0x100080600020000000000000000000000, 0x100005c760025000800000000000000000000) ∧
    ClosedState 116 238 (0x100081200000000000000000000000000, 0x5c770401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080300000000000000000000000000, 0x5c771401000000000000000000000000) ∧
    ClosedState 116 238 (0x100080200400000000000000000000000, 0x5c771501000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 132
(br 134
(br 135 (k 5 10 0x26257f2ec5afe584ada1a9f3b1ac67966ab246bb) (br 139 (k 6 11 0x14b4ed614e4278de9c92e3f8b35799ea3276a9867ced477f2d2598abc9969a5af74308b2555a4da9f57) (br 143 (br 156 (k 2 2 0x33d4d) (br 160 (k 3 4 0x2875d52d51) (br 148 (k 2 2 0x1432873b) (br 155 (k 3 4 0x29aa1ced1d) (k 5 15 0x51aaaa5b2523564b72abc138551a6a873b2771d0aec8c972cccf4556f4867725))))) (k 6 14 0xa5a76a68dfa0cc4cf2cc9896667a73351759ac5467967210299467f13c5f1b68f27d8f176af33ece2de57cec6b26cbb9b8af0e1a5a762e4b76d9778719e6917657a569f23))))
(br 86 (k 5 9 0x2044548940a8c5192240ac49cabaa6c4c5da2c5b96209737c929b64a549f) (br 142 (k 6 11 0x9510748d2b3527c55c59a828fc1d43a5aea4ac5c4de4699859cdd4358d2948e0e2465a99f4f85c8441c47937235c9232ed0725d2225592db) (br 46 (k 7 13 0xfa5c9565d99258c5c3256a4883ea057258c8420f7d5c962db0895d96e951726492a6d20e919b2448911a489385215b915484cf588bb2c5922864ecc9a29571722f354948f9258393591b6d735d08aad4ab324bb146b98b883a46b9325b76d) (br 70 (k 7 15 0x5192e3690ab32ac41d6636abc9b2424d90e28c91936db579164f90758566c910a3b93ecf2dc5da440d6c6a04b3908b38990e4d5212624492583e7c44a0fb90df4890a9b205b6b929228d158b883acc8b9a93e4958190ad409d3244889598b36496e95) (br 30 (k 7 12 0x9ba469da4b210b159d24589233516248b6c83a6a8ac5c59976589172aadb2cc6dc95721b4654a9254d51564d741165999e6d589b2708b13850a10e349373eacccf12abb4c8b7488504652e3553251936b6c244bb6dc844b9622a8ea42acd734d) (br 166 (k 8 15 0xa2db4851933cb32142ce6a4d55d6da42b91662ce4299162249b215532c916e579624b8d95984b9255d64a540718c8a29912a8914742d231bcdb8cac42959835887a5a54651c4db073589f4af2659213b8fa3294a4a99a46db0a264cd4264916dc848c8a68391255acd726d0955b95e0379b71936892b1384d9598d921c695d88ca8228accbb4c87d4d49564867d5126d856d9b48c993351236dc843e90e448ea0db4142acd721d24610a9557446572649b5b62ce921772308c9b5725db6c1b6b12bc992e4dac98b9193266a2d) (k 8 15 0x58946438b932485ac66ab308a9b48fa46b5265674931e6494b9185194b67966b12e43e85ac99a923264c98ac5c215724d9024c9b2488991beb93684ba2a6d4d43136592db1b69099e59883b6c815c891154854c9232bc972c4b34a855185922c4145626c9024cacc4d68228955494cab916694a1e8fa4683a2ac93696141c544dadb1674924664a2b174d45b5d1174d4db8382462f3548d13aba4a5252316a449225ca4664c5c91b6c98a8ab2a7721119555666d962488734e4bb485235a89764cd42c56641e4241d236dc94565134d4b15a933153e85c976655a45cd0458b26bb7d))))))))
(br 138
(br 112
(k 7 13 0x47d230b1b8889266ba2d489264b12c8992c4ee2cc9cad49940cac509622c4519632347d673f09ea8a51a75665d95e166d95a963351622c63e2ccb589a7c28c9d265665d8516d64160e22c7751b64284a36cda56a4d563171666795e589770d)
(br 87
(k 7 14 0x12b28d072764dc4c47c8c28f59475634ce0e51c6346fb58c72b16d4b4ee2628c8f91accb196626e9623b4b48d3b26cb351862a9f4b4ce0e474a71709b89a2e59c344c9922ee4636459447b5aeac989962db)
(br 77
(br 137 (k 5 11 0xcf0b54f89f1fd166d94c5a8fc204cf23499629126496adf41ca3) (k 6 15 0x16b14ca352c6d890a0b3b1b49f52c2747edbbf8b551864b6d63435bf1f22f1d2fe6fa2eb5cac4ae2e4c516475b7071399dad62d54723))
(br 67 (k 6 15 0x2ac530fca31663256aa79b7070b5364b1325160b24cb14c92d4ab4f83595645a5687c1c3f23ca3598afa1e9ba9e95daca35d4df5854d5061a2569ba0ec52cdb713) (br 137 (br 52 (k 5 10 0x2146d524959cc45a04408e735102469b24c96267993210b139c34a3a92db) (br 47 (k 5 8 0x2b39a042c642959928b0df4591a47acc5ba7cdb) (br 42 (k 6 11 0x112810d645a84991165bac4ad31462b3c4ad2347d3b52c8f5988f458b73245b52c8b4f8c93161a73) (br 37 (k 6 14 0x6ca14a11be5b9929d224509125b9be98c3433d494348b234b52049220672314cf2c9622ac8d2b4b12d51233db27d) (k 7 15 0xd655acc87966b791e6fa2c459569f15698c342d66b16d4b4ecab598d9284b1314b3458a12c4891fcab8693e314b72c5b67d036ae27d59899ae92b2ad3e9a8c9868b16d8b4224b52356619f2b4354b4ed024f829a0f0f0fc9f1fd16519b6370fa0e6448deb395a762d93e184ad234c52c5b641))))) (k 5 9 0x1495a964c52b4691115a95ad919e5596634a841ad665595a5d92699))))))
(br 144
(br 137
(br 103 (k 5 9 0x2c45c93655b645c95658a4446a9a9ea3a86abc4d966a313e47835ae47117c874695647522b5) (br 145 (k 5 12 0x36d0b4ac6b308e69ca96af27c61f0261db3aea974f25651d4f9d8914e5170f) (br 131 (k 6 15 0xaba3c6f2f67f2ae37d3d0f2bc22d6a43ef60df2457edc36499aee94629925996a349725793c17c7fafa1ea79cc53d0fae94f39e4c1febe378775ec8ba7d2c598e63f91623ab94896adf) (k 7 11 0xc52c4af2d4c918a37d395a9925f1028b93e6d90cae9be86a3ac491d5150daba86324712449913186a32575b6b9a69b43993d478a5a733d2969ccad19578b521d3e09645cecab29b2b878b92648c9b450ad5be13a5ad863eb3))))
(br 142
(br 133 (br 149 (k 5 10 0x57433c8f37b1a29a0e9737c6fd84a799e33dbe59) (br 89 (k 3 5 0x5799eafa7f07) (br 185 (k 4 9 0x975344c475a5a8eafaaea2a5307) (k 7 15 0x2d49121c0974b37d5d51e9e6b06d2769e8327eafa969189dd74df2c34b18a86aee9fbb0bba78d7af094af2b0a9291274b583a4653cda67e8c9497b45c8368e9f970bb37d023252a2e5b78b27e9d85cc1c6d33e96c093151ebb7f)))) (k 7 12 0xb7324a58bbb5863359368104b37e965d956b316a8b1365c8b7488b90db6c33d3583aae9f95d52c952ee9e2bd3f13cbb9bc8c4593f57c8f37ce61bc8f33cdf2e8b89f4ab22c2f5a8a6a7667d754b31ebb91cac2ee9e59ccc53e7aa289edad893666a948cf9b94b27f6b2fabb26aaba193f13c5f1767f2bdb653d372cd3f33e7615f434de6717))
(br 92 (br 134 (k 6 13 0x24659ced294e4298d255885eec833b9673f4f4a7d0c9b176378cf2c9621a552e9ec7a7f8716fb391cad37252a6a4667858cecda2c5670f276534cfa79371f) (br 109 (k 6 11 0x10515d3ecd4aea4491b658d262b4a0e919314ad0748ebac69b42ee0e919662c49b264aab3aa2a44da6cd3483a462baa6d957b174d4d3d233687f2bdb28d20f3d) (br 89 (k 7 12 0x102439f4a11544d5553e9847510e3a88150ad4324b5a2a6aaa8b549535556ba256839f71a6d087264fa589423a9b34d2621f443a0440a52a15a9b33d06f1acaa2d90f4cd0b47d232868fa6292c1c62a9a92cacda8d) (br 54 (k 6 10 0x15342c9fced2321e9fcc463d23a693b48ebb4f0a7a0e4dcd569556ba074c5194839379d5551a26695a16baa5d694ff1a81) (br 166 (k 2 3 0x6c9f48d) (k 7 15 0x19e4ccbb26d2b4ba0e91a0405ac16568597648c1d029fa4610548d174edb22a922814b9f433d6941ebb8d16a0ba971fc14d451feba91674488d68289e3f8f44895483ad502102975a457b3d07c6a341ea76988ba2969c976815a93b4c5b33d)))))) (k 8 15 0x2ee3e975a447f1a1be51c7e9a86cfccf4dcbf8da6fa86679b72b29e4f94d434a39f99f2318a368aa559620fac94356a11a3497c9733c234b24c8d35d11a248d25d132629626d1323487a36d344ae161646991c35233107daeb1a1f67a21c99142c52c4cf2452a10b4ad7f4ba1e83a46814e8b1364994c4bb16a2d51a4ea04da1b2691b49aa467d09d20532509925a9b3451234ad0f9dd8c83a1e9dd644c9b25a85336cc56648c6d244a12c491a744ea46b34ac6496259c2db6256a7cecb3a6e26cdba7977231712569e4ae7659c2e1aaf))))
(br 135
(br 137 (k 7 10 0x16a5898b5d37d390912768a6ca5467a724e8ab22d235aa7c274d94e556bd8b0dbcc3ded5f9d9354a54528ab536437eceabce656b312b47ca350d9e2ad669893b22c7f166ab4e56a4c53547d2314f95c15b30d) (k 8 15 0xcf564ab2d42adb2a295a6796e9514595a2e9aa1a5aac495a2e4a61b0528c5894619ed9514a2a149d4a825505a2a472b5ec4c50595c2c829473b5986caa32b244854e4bb86abc588b18b9174089d2b4b72c53e28ab72c52a86b8498a9a50c81829452d5579e891589464c48910e05395a1d9e3594691ad4d90872c46b48ca33ba441de622d59e919661a2048928c51c34b136959414bb42c438d682aac43947631434394682cecae87abe8c7a145a8f67aa68852ec5b2bd1a1628728cdb4510b1769895685ecca343842a1ca357851a0a859d93b30ce4438d621d3b82b6566b9))
(br 111 (k 7 13 0xe11c30747c2648959c4c4fd22254db2ce0e107225b686a463e264892e51942d44998b336e3e12a589b71f958db858238ba4facd318991326c4c885cfd7285368591119fa624ba0e89b6c8b27d234525628d135993eb513a7096626a6daccc5095add129133e2636d3511298a270d33e1644d1f11229956b327d6b39) (br 153 (br 90 (k 7 15 0x3248b988da1928f9ac8b838914488b9195717276258be4396b16c45a3d5f17d1f8989d16cbb20a51cfd5f47dc20b647a16a344c08295a0e3d1b4614090a299926b07111c96358a68757acc59a3e89a469f) (br 108 (br 79 (k 2 2 0x38523) (br 109 (k 5 9 0x12e4fcaf98a768ec5d2b0a35cc7c214af59a6313) (k 6 15 0x13f047a04ab5c91f8993f2eca37084ea0427502a3324c52e4a125c239928323d5e2ecab41d0eb31c2488e111d4f2772344d5e5697664a548390e48a262f91e8b))) (br 156 (k 6 15 0x22e9591242cc54d11a9e9b6971b72322c9f0b9aeadaa695f9e8fa2347d57acc1434de8b174ad662ccb770a9a8fa4643922448204a157a3eb3316269d) (k 7 15 0x629a44fa64892dc225236dae445d76b7886a5a0e4b91708e276b921d132e93eb353447e569ea9f3117270a5c2e92a459c2a7c1d0a23295922471075c9624a9225d20f4f27cdb4512e59a46314c98990e2ed22204912ecc916695a7e4753d235784fc5f27ebab32b4af2865baedc2192af2245b91291099225665bb86a29d)))) (k 6 11 0xdb2566d93f190cf36d3b2be6dd3c51cc5722e45096a4c93ab370891a04276814ea1ab357c5c10286a9eb96d93670c7c2324ca56af47d665bd1f988af47e4615e4da042ad424cacd9f13)))))))
  · exact (br 77
(br 103
(k 7 15 0x2367a9289a458e214a329915ea10b2b103aa34e65da4a588e2154949bd1d23a47c8d3222c99409b44351d2042047a93c5d725894229a4d1b4953029da8b3d4755d205325151d45d0725516790ea24aaaa34791b55d47532408b95e90d58c241e4290ea414c89922d2a5c942d9)
(br 93
(br 78 (k 3 5 0x8fc5c8b1f4b5) (br 90 (k 4 7 0x1e437a3e6f85e48dfe8d067648e27d) (br 108 (k 4 7 0xfa1e8da993244c90e45a54b9) (br 132 (k 4 8 0x11fa6a355d4351d06764932589f4bd) (br 138 (k 4 8 0xf27d0da991345d0f28d2f4c9) (k 7 15 0x1344c8b67d10283a3a5c9741f44d1c5315892a468675c86f204ff48d326d0da190ba23441254bd2e4da2506d5891a102df5c97a22d9231081234952f43790e99368f42551a9ea1a2e8fa37c992c4811f50d2f4da49))))))
(br 143
(br 78
(k 3 4 0x2727d45cb5)
(br 108 (k 5 9 0x1092d44ecfb5d634aa96abd16b0d2765ca134d1325aa8a5cc1535) (br 88 (k 5 8 0x254518da7d06f27cfa2e83793e7d2e585aea1a79) (br 43 (k 4 7 0x133091b41f4a1a5ac695a76b5) (br 38 (k 4 6 0x5c9e45ec246d0fa508da8697ab5) (br 33 (k 4 6 0x2344c9543e9e46d0bd174c93fceab5) (br 28 (k 5 10 0x7d3aa6469324810e62d8ce63947090fa2e9e44c9b40f28f27d1a368fa8697ab5) (br 23 (k 5 8 0x1d4b506f36cff1f4ea991724c90d5ab243c96aa1) (k 6 15 0x1543e9e44c9b43ead41468d1f50d2f56a3c8da1b4b5a88992f46d2d62a750e6639464347d3c86b3fc7d434bd5a81c848a15a8441c4c9378f64798e4f92e25cc73586c424e64b8f23696a25)))))))))
(br 53
(k 6 13 0x22c264c92849d3d8c93e92e4a87d40abcbf8be83b56cf99f0f9bca1a6e9386961c7389a069592b4dd27a3b7c51e2693a46ff)
(br 43
(k 7 15 0x44d372740da994262695a065fd434ad13257bf93a2e6bd399b8814eabc49d132751e588bf5f24eb1a769ba4648c3fa3a0f3f097275379da0e27626ff13a4248ea772740d175790949d17d79622bd1741c8faf93b41c4ec4dff97)
(br 23
(br 163 (k 6 15 0x5fdaf40d5e4fabe6fa87272066dcac49e869fc8c2bd322be1228a81abd6a27275378b5af93f133fc27cfa3b8ce4b92ab10a13fd6a9d) (k 3 5 0x113564db27689bfc9d))
(br 33 (br 78 (k 3 4 0x45c5f2d48f) (br 108 (k 4 8 0x15f2ac8720440abc5f036a64bd93a7d3f) (br 203 (k 5 6 0x81a3c6d9029f0ba40896df226ff13e3390e4b8beb1) (br 213 (k 5 8 0x5ea04db3241fabe6f8814f8ef47276ff0b6338be43946b1) (br 88 (k 4 7 0x16c5f07d3c8be6721ca31be8ba1297) (k 6 15 0x8ea0a8120edb32493a6e83a26ff039946270cd1e1f8734f98e4b8962d88f2bc971f4ce3bd1c7fa0613e3ea13478993d4a53f3fe0e1de57d3)))))) (k 7 14 0x40c164fa4a8daaf27d3f57c3fcde28c8b1b51e2853e6392e0ce8f31c970239cd5ea99bc16efe9f25681b7cff20f3f039d42351d23adf5e48b3ca4a5351d2f61213b7fcf45d1f4bd5a8da24a5aabd9f2469f57d3f6c9344594240a749d8976fa7e1f4bd4f93ab1))))))))
(br 158
(br 92 (k 7 15 0x1f44e64ed48ae86984508208ba8d544f35d139999be4e4df1293375514509924089521c4d4c8812652e2657632455a345dc64f23d31a3caeaa292451418ee25ea5240a85061e47d2052e4784b9423d2f532469544090b494ea21d56055134821849e8f1ec6b21c39976438d68d4753221c7b2646b51893a069ca052926542b516a4a8f2108509464bc5d332d502d9) (br 127 (k 7 13 0x1325e90319645691328d2843028eaec754c902325192052a509956a5815156279139465424084e70e555c5314742ac65322657a4655d4a9843ca4a9c9715151d3127d4c925516329d0e6518bb4390b4ec8b2ed92508993cad22ee72b5) (br 87 (br 100 (k 5 9 0x1f428a8f3ead43ea260fa75094311268a98a34a1) (k 7 15 0x39515195252905746a32057468a2554c51d464c29912428a8d1f4514651d4ca741cc8ea62919ec8f21d323ead412537c9a4e8fa8ed1c37a72dca336b23b234c9e42f56a5085a91a50a7449a4ad25151d5a4f21675962ea3d16721f5458ca04989311f6e21e4a12f4a616a811bcdb20f4722f1da28bd8c89da267d28f454c52ad9)) (k 7 13 0x365691e4c9192990de4fc5c91cccdf22e134a15a9be27c4fd7caec3cdf3e88f27ccf37e3a12a5099ed99885ea3a6110b1bd32b51027913a51b648793e51b248228f0f37d0b33c9611e388d62ca649f2c4a113e879be7d2a899d7c9f43ccf37cbf131138baa6a6a6a949174d50b44c8fc0ac6604afa1e8aa9a7d9d93b42d534a68a4d467c4e6216a999326793c836863a87))))
(br 140
(br 78 (k 5 11 0x9392724f458ba4a2d72728d32af1624eca2a9a82aaac0dad874c9421773b42e4aff) (br 94 (k 4 6 0x1331625ca4a6d24e92a2645b642ee769aa4b09) (k 7 15 0x972ec6b4cae441364c9172b111e4397621d2e55843aea8a984551d4d9508a16482a8da6b212754c8929e515132459b4c908b28e12899934d589f422d623a8c247db21726d0fa7909922c7136984d90bb5c90e2ecdf7fa263da6a545c992256b90a532588e20da309b355565491395c992495424c9634d3ee344a9625d)))
(br 131
(br 78 (k 6 13 0x51d9742cbba2abc2849557c741a4ee5b95e5da664cd0b9fa6ad99334d70e4fd795253758d13a28491e52aff) (br 142 (k 6 12 0x1231ccb5be9051e4b53a8b5a8a648b21648d325ea5c4caac2d55eaf88b679fea11168b9be324da2ee1295) (br 94 (k 5 8 0x611b4bb2d43669a9ac245a8db1311e4cabc284d94d48d4ba0ab9) (br 166 (k 7 14 0x97079554fa9913247b244c4af3fcc2679b23fceaa11766783d2848b1c499309454c5096ca544aac43fc3c8a3094c9920d92ecf2c8ad264a54ab25c25cbb1e8aec8852995c90944d626d28a1c4619896543d2322c6d89838a655e5581f4bb21c7a45a652a2ec755c9428d) (br 174 (k 6 14 0x28a0a4a95e3ea6457b64c912a558bb2ad2e4cae455ad448d3557a842aa412bc7d4c92a648af25cbb5c8918f4b52af5244c59204b92d4ab2b91650a343990ebbac62848f25626989fe5d) (br 190 (k 7 15 0xf291a64b521cacaa67fa4650a34508fa8b1b24ca3c1c4b9468ea972ac6ca549a8c92c4b57f9173fd45415724dd234cd254d6123d172b1935456262d5fe494b14d49784934898b57f974588992c4b95a505324e618a465a84aa64b2a6ab92051a6d) (k 3 4 0xff44c5dae4a1)))))))
(br 149
(br 92 (k 7 12 0x2ac750993992ea12ba86a4a5d8f4479023a932c91254cc994684bb7d254cc1cd6548efa991e933649b44c8da550d65d96244d27475be28b0b2ed4792a667909782a662ac9792942d91564753226542b5) (br 87 (br 111 (k 2 3 0x992d4a1) (k 7 15 0x1270dd335d0c91f84b90e3f4cdfc4c99c6dd0c42f7e8f1324397a4692a4794c2774742ebb8705d9b6859cccf1ac871b685a3d336b132a18ce298b3a6495276d66f10e468fa508bfa86731bd3a42d1eb524f331458589982a7725)) (k 6 14 0xa12642d5022ececc916a24f47478de176bc9f43ea1ab54f8b59f8a8a7d3f9999e6fc743649d15c554cd1e2d5334f9be8799e42ccf4ccbe23d331bcdf43ccf348cf43d0f13)))
(br 59
(br 194 (k 6 12 0xb1264a111f509630d1723a8269726d4c9434d2262d4991e4bb25c555c9fe50a34368ea26e6d1e532265431d16e284b520420b6b5752534a65fe9d) (br 185 (k 6 11 0x27cbb086ad48d5086f4fcdf4b9462d532b913e6f8df81a171d09da16972d43996a9928e3e276a1a661f090db13a7b37e76276992769d25e16ff) (br 212 (k 6 13 0x43a2e6fa84830d933d428b17a8f234899fe43a7c7f9be45a5c9d0ab5a97a20c8d25d725893b6123f25) (br 221 (k 6 12 0xa6b46b4ae48f849e3e6fa8c975ce5d1d13b8493b98a4f7f3fc2b95f49d635ed4b2ae3e8599f132129d94348d3b989ff67) (br 230 (k 7 11 0x12352cafa1a8bceca38d6679764ecdc49e92436f215d472eccf9be5c52d275550db08576ad471accf2ee6f7f25ca69be264694554db08df29b615c894d357521aa6d861242cc993b3b49d637fc7c48ccf535691b7978990e65e1343) (k 7 15 0xdf1166f94b23e8793f3b22d0b3e8b8d376a86c4c1cc3a9f5324b94709093c7d0f37d465d92eb913e3793767a1c1b65751e6e8fbfc27c8f22c8d2ad6a5e8871cc44db27d4c8832349716a3ea65720fa26a9a869e5621b21f51d4c8d3134953b61))))))
(br 41
(br 194 (k 6 13 0x1fe5ca351d23a17687a2ea3cec51e4f4b42efe1773b40d632167fccd3f2f9333fd039bdcc5357229b619d90e9893f4dd237fa13670db4cdff1f) (br 203 (br 185 (k 6 15 0x3265b8c63394629aff4b90f3b0ac7fdac2bc6f4c91a4387fccd1f4f92a7b13b7fa1e81aec7fa3e87b6c5b8de469424395f4bc2c8b) (k 5 8 0x4ecaf3fcafa464ee1f435fc9c91d4a64e819fe91cdc8499ea6a2b1f)) (br 212 (k 6 15 0x15f11cb5ac66da9699a2a819fe91cdcaf88f8b2977f2768aa8a5361242dff670d65da8e37d5f9994b22cbb81a1e43c6f859331ec4baec6b36d632665096b0b7fdcc589431f) (br 221 (k 5 9 0x15f4fc5ca8a849ff6727f7f1fe8797681a164fcffb393b4feff7304cdce7694a164cdff1f) (br 185 (k 7 15 0x8eccd0910c6b135579be9fabeb18bb9d8a1dfe8e37c9dd7e67272964597703276b1a070f28e4ccf627c5f1bc975d8bb51db635ac6ff13351c977f8de4ed4759e1f0b17a4696a286732d5325184b9463d96f3b1acdb42dff1f) (k 7 13 0x25c87a668f11c9da129c94b9393b4fd777fa064fcdb91cdc40d233fe6fa31332f90347e2c49d239da06a5dfc4ce122e676a2864c5d3348d0f5790b7fd9cbe96a5ea1a678992f69a0db57f273b42dff1f))))))
(br 78 (k 4 6 0x535051326cc4c5a932a6d146c9234cc9d1d) (br 90 (k 4 8 0x146439333b12c4c9acab132bb) (k 6 15 0x1273fd85212255143d2548114d5741c457a6aba6146884a34871ea3a4746b15cfa991353caba468bab907a388ea148fa46af43c9031513e1347d4c9025e97255145414c93e899c269a869095e972d9))))))))))
  · exact (br 132
(br 109
(br 70 (k 6 11 0x1724a9234cd15cba2487a2e8aa3e25cef7313b92a66a2a2a1884c9e4971dc7a4cd0b612469ca4a28d1235a6c43e6292a6b07) (br 142 (k 5 9 0xb0a32a32ac4ecea40a6c18502268d6205075d8e264a545192e308d24a93b4cd02bd) (br 94 (k 7 14 0x17b4cc82c9a1b1f17c4a95651c3cb0936af23c308d21fe972ed12589022910f2bc8f43423e469ca635da08893666a92925b49442ed325c8ea588852c4429631543535a08f48fa729988adbca32bd0f4cd399a8af3fd0743e4b19) (br 134 (k 5 10 0x23ea323e7fa6cab0d949529b083792e731a487448ff47d36950a38faae7fa1eb1162b092ac9) (br 38 (k 7 12 0x9b25c114593ea643ea0485132891623e9b2409138d3243ea6ab92544f92e4d81b536438ab8511371013494c858a6ca3265723649923e89af699a4694d040ad552a0ea42a5442a63850ee4aa0e6d4d5934d) (br 30 (k 6 13 0x30a5485324810c248d333aa644d92eb109194c9ac1d194a9564b9362a6bb1d53226d627d03b9f5324097258e341647d4c9637d) (k 8 14 0xaa4a1b6323ca64c9146189925d8f2b10b9aa932648a3a17355152a92931454a0a928ac8c48d36b0a0f25137353e83ea4a28a64c92e4144c93690ab10ed7426699132b9266b13e96126c894ae344d95e558af2ac573651e232288ea6d364794c8996488513e8f9fe4dafa3fe4a3a8be6d0da42875636d0ab21ca35c9120243aa55320c495146855883c90a956481d52a3eae413d72791c489112308ea9912e496322149525ca22648325cf2b11624ab24da504891444a95e55936b92ba233935147536a64c910a28c9726cdab10ed34558794c99227d624643c93e894a85c9926d114b0a55355249193b41e4aa186198917b5a6b5d3e8364daa48b299224b117644a5455c682247536a644f946c913e51ac6da2d)))))))
(br 88
(br 134
(k 6 12 0x1754544b916504a0df5790a992324a26d0526495a251374a415144c9368c433d1f4d8f44b8ea25ca61a55a55d1f5eca34d9e44b82914479448a685)
(br 94
(k 7 12 0x47c91ad75340c5a646b5c5c44d2743e820aa42d074a1e89f2b469146850f46d8c8891024484b190f6fb3510a1e9235ae9ad282055a3dbead35d1462490a214525a5274cd3941c858c87b1509392f1936a2aae85325)
(br 86
(k 7 13 0x890fac88a4154d44bb329ac64c922a7fa6a24a9737d0349cccc56320a9926d06d1f516419023d0154d9357087520591148d2648811e9242648b3e8a4aba81a2e6d0c5354d891a5c83264d20ea9b1a50279)
(br 174
(k 6 11 0x13e55a245243144821eaa890a8a2649b421d123e85a7913222c9913e4b85420944c93687d2e4853c87d0b48b25caa7714652431054b4944da10e4f8ce7d1d4292e4f29b06d1e5363d)
(br 62 (br 66 (k 3 5 0xab264951324ad4d03) (br 60 (k 4 7 0x456e35313f0345c519364fcd4a68e6a2a2b49) (k 7 15 0x28c9f26446569928be4589a8de91c65555069a649b44c91964541324da4a8348385b20c8b26c9f2ae8206ad24d45193e55e663264df427e6a28cc927d0226c5120cc9264ab27cda4a8644fb3240848e32aaa834d368a327cabbe8c4558731b5363d))) (br 30 (k 4 6 0x12a4b9570746467a3e9b) (br 190 (k 6 10 0x1e55532491a6a4ce32b493551559524f2516821e55524719a689f22d926d1354c541534c9368ea1d) (br 198 (k 5 10 0x1e4311c4991273c8e24086a204995c9254ccc9d35126d0da2d1be95) (br 22 (k 4 8 0xda449769f22ca32ac37cda95) (k 8 15 0x4d9154919234912aacd4951928c9174a5334668a8187fe4d6717c8b9a9454c62a5c5034d64a48d691234a9654d64ab6c65552d691d044fb269a6d10a2a91911335495151358caaa48e8264d34da1d26a51464a471740cc9ace2f9173549481ae2465559ad34dbbd145266a6c656964491a4ac8a6a51324da324291450a0df2ad2e17cd626c69a39026d214f3ad0792ca8bc6541554c932641d19b38ff4cd1626cbe92db4da22e81a6a6d0e92308936cd48140d0a1b4252152b9d))))))))))
(br 137
(br 134 (k 7 14 0xcf45ca0a76679b31f16a5c8a327d121ad2ba916f56d1f15ccf36536559179716a2769b5c9938516a19e2ba769b2ad72649dc23f172f4d65053b678ea11a6922c6b1d5924d5b222dc2135ada067d1a512ad0aec8e828a8c9949299c9394564f61) (br 154 (k 6 15 0xc2a24469064792a358d26c912458611a479324fa70ab43664e2e4952b68e9ba6c384892ac8b27c9b5690a5347d4a8ab2549b0b5721accf5ec64709722b91226d9f07) (k 8 15 0x1f5326c9925c91a4a8505033956c5c94c0c2b56db5acaac8d99dd24b7a722657d48cc98b9191a4895e8731325e9c33937e9226f1908f2bd2ac297b2981d34254d92e63e98a52224919137d12a5bd05690954c9e45f57ab9246e1a6d746c9615a9925c84a9931740c70d269a2329920eb5b689918441d326c9026d0a4368f4b9ae899a8e94a07075851b55127a091a988aed1d655c5590bdaed04b5cec4c97b4da494948d4d1335d63a0715)))
(br 81
(br 165
(k 7 12 0x59d771dd4728e67947adc9c37e4eb3d0d3b19e9aab7374cc1ad334e66eb39976f93e59d3767c5c56e4eb390e6795f0b1923d9534364e0f68142c4b0d2568f63bc8d47326760ce991e42d4ae4ca3ac90de2b91e4bb643791ecf225360ea2b9b29b225731f)
(br 179
(k 6 13 0x1531ac9da634308ad6d47579fe4f93b67c8c5793f3308b678d64ec8b99c5c1a4ff2e6763593b2e6b71f43c4ec87ae8874292f0b)
(br 172
(k 6 15 0x15b4dc33caf37eb6ddafeb9a862bcdf15e5e932a4b3e77274cc4ec8691a66224ae35bfcadc3ca49355266f0b2661062bc346cd2467d4e7635a164349dd26b64ed371f)
(br 200 (k 6 12 0x831b64aaad4c474adaeb1c4559247cde5b8b9385ff0d26e4de47170cf2f50d4d6467fa1e4363e8b90f3fd1747ea645c5ec7e1775) (br 207 (k 6 14 0x29298c9d0b1555250d7f95e6fa2f3713baeb0ea288696b3bb195d91a66e5b5658d5b48d33bd92785c7c3fe76abb56cdad6ada67730af516164c5454dd3342d0fad90b8fae775) (br 214 (k 6 12 0x60d6391cdd3316ba1a77271357f8876795f0b26f1724e85dfd0f0c1d4e4eb18a3c9e7699a2e87dcc48d472dcff2e4919fe9b9d9474ee171f) (br 221 (k 6 15 0x13319e6fa6685b1e54e1f5b62c87dfc3599eada67732b62c75b54ca2896b1d0d274d84092a6496e6727cb925c7706c5b9927b0ce67a6e764ee171f) (br 186 (br 133 (k 4 6 0x43c439fe6791957cdcc1aa6ada4f1f) (k 5 15 0x2bd635dd8755c2bdbf27ccfadaa6b995ba1ad7274cca1a4699bfd0f45c46646a9a6648eb71f)) (br 143 (k 6 15 0x4355d91949a396e648977f83611234d24c9435173d90d5ccec6b07737ccf9dbb6e5b569b21a123aea6d27638b1af723a493ba9d6c7fa4f0b) (k 6 13 0x47458e6ec5afeaec8d33276e5916b5c9c4f99ecdc5d0b43c2bd5333cdf93a6e31d5387a175b13b54e4e9993b8b893a1e99cedff73))))))))))
(br 74
(br 179
(k 7 12 0x4a4386e6532528fc1c21eeac690a890d630861b09128d1072074737c8ca1e92a5283dee9a6d030af65d9bf1924a98a2e8fc1c92d869a7d1438392349529b084f90e6d44d741067925cbb3491613e994d481579c2ad0612143da694dc2935c6aea466ca505915a44d531a0b22d9ae9a55764abd)
(br 165
(k 5 8 0x11f23c5791e4fa3f47149505b24968a526676109719d478f91eab20e8ba3edf)
(br 193 (k 6 12 0x15d0f4851b481d157964c4098440992bb292a0a8ad90824a7268915340e9a54cb91f68a40e3a287295448fd35494c61b75) (br 200 (k 5 11 0x44cd5312f663c75455a48ea8b415543a9b2c923b191325d93555512648434f325515b359) (br 207 (k 6 12 0x16950456ac24d91f8ca0e6b1538ca0e6124e9ba3e839bebb08d4d90e8914d57491a2f0d4766ea3a8a9391717a8bc8d479aa6223f4d1f4bd4766775) (br 214 (k 6 10 0x992146d13540cd686b24464f2e1184a695a5ea1a5a6ba42a24aa992b4b6494a1a8ea66d294d2f50d476d25351d436aa21a753659226b4d4763375) (br 221 (k 6 10 0x47d3310d575c240984b095a47d3683b6493a66bb09f2d95d2097f41f268917687a4ea9ab621f5b65cbb91a16505454c63e655615ee6775) (br 228 (k 6 13 0x70822791c46926481214465c24098464b6499a8a435072f4ad6caeca6a1a5eb1a506ba42a2486a3a476822834d674ad2f50dd288796e150f6aa1d4d96489ba828fa474d555274763375) (br 186 (k 7 15 0x11f4646113524a1e45aec56a82b4a32891be4b87a248c24651f6c93747d075d91f27d0f448cc91a6621eab22cbb26644ded6ba090dd290d43cdfb4907226aa6488fa474d5551d8c9ac569124dd0f4cd274763249d33b988b2ee0e2ecab42e3e4f2164672ab095687) (k 6 10 0x1192648106d7092921d92525326b0da208b24c9922f1321ad023914940d3264aec2f6c23255a48ca4c7d3683b64348bd234e6235364650e89))))))))))
(br 67 (k 6 11 0x4799f2724e6f4cd0b41c4fc5c448258ded9204895a844af51a2ba5ea3a81145a9a3a63a92ff4c835ad593590479bc813fd3240d0b17d2e43d3f67) (br 179 (k 6 14 0x1cc4090aaf13e23c7d20c9f22c8d296815690a27d1228b591b55d0fa26914814c87d2bc9f2656a25d7279) (br 165 (br 39 (k 5 9 0x35cdc679bf274cd4342d230d71f15e4799e6fa3f07) (br 32 (k 6 10 0x2148d2248113640912ad075205364b956b911e4fb249903792e9b67d278f87349cad12c9b679be5fd3741c8525d5e6b) (br 25 (k 6 13 0xde679be9b62c368c24292eaf1364b916348fa409c223c816490a2a66d6155d524814c9121029b224ab25d7279) (k 8 15 0x26c41ce62586f48d3693b3c19c5733c971bd3651e4f1f12e56932df1022650a4babc23c772bd364099e5593e23c4da048b1f44591e894a55a0de3a9029b25cab5c89b4dd1f22c8f27d9222e6d54c36dc55d524568e6814c9e42363e2b53e57886478ae6f89b4ed5122d9e364373091226d77136bba4ecf24edf24aa890a4babd1f3585c469565688522dbe22c61214de578b92bc9f32440aba9911e324814d8c92aab4f225)))) (k 6 13 0x479064f93645ab47d21405a30ab4fa4da241234d9064793ecf568b281384184bb9d93626e5225c7b1cc831f4b52149f31b244ec83e4c8ba4a062b435ae8821767d54c610fa5a8d43eb0a412290299)))))))))
(br 138
(br 142
(k 8 15 0xa4a743d154852f4610b541eb2a109d156921e89d1855a1f5792573345d49509a43fc63568af1cf3245c8ba4ab242856abc735a90e45c83ad4a30b333509e42f35d4d4813c899946795097a2cb84504ea45a76be96a15ab52770528702414870daa3a88691cc871ac3990e56ad4a13083e95a36d7448e568beac5a9ccf29908ba0b724ee0a576fa26d2b4f4918ee4da5689dac574fab593245a2f7f15e9fa3f07292518a3aed35420b23ad041ea04995e9132077313f2b25691a6c4cc1c3e86a9e947115a81e4fa9744c8f22c5ea641f48b3c8e24ca6c6956b6426aa2264811a4ff5690a0bad9116855091721c6b41d115a88744db340c691ccff30976c9)
(br 127
(br 145 (k 6 12 0x2935b46459ed643d335b93347afe9b8574ccbb27cf49990f4ce7a6b2fe3856eb11975bcae35a668fa8c434c79ea729aa922de8b5aec647e6f13) (br 137 (k 6 10 0x9acec9aa833914950672a3c6458d678ca6a35a8f370db31d35569359e89cac2469a55b61d125253583cccae99f31d87a08b723ca39996b1f) (br 153 (k 7 13 0x8709f25dbe1f947af0b14e92e275c21bf3d50b5e5f24e8f2f661cbb49e9216f53524afb6eb79714617ee2ceb0e1ad9f21c8fade2c5193f515499e8af21c8f17db73711e6d96211edb4ed471f34a4fd3511f6b459494d4f6414b1bd97707) (br 157 (k 6 15 0x10d5fcb5cc53759d191625157b5a5b69e9475185f23f162df53436fe1bedb4366e1be5bac6cf2509b9290b4d0add653d36cb16fabb3524a10b6765e329ace4ae8a9a8c28d1edb9296b1f) (k 6 12 0x135a2af73f11f1f27f0f2329a96e5188b16abda329ad1e0e51ca3d6c6b2ee6e8798b05fadb16df64c8f2dca34de4e3369b1468391edb2ee3f53)))))
(br 112
(br 78
(br 76 (k 4 8 0x48c6d20a14a325a8f239aba81) (br 140 (k 4 7 0x146a2d04a2a4e9ead251b7c41c7f33) (br 156 (k 4 6 0x9eeb43ce1440e6439cd4bd) (k 6 15 0x23c7bacad4ae91a6d514a32bb3311a99ee436a2e99947a92da50533268e23ee642ad45959458bda451ab6558c781a2437cb5507221b5992f51ac487e490fa546d244b1269))))
(br 88 (k 6 11 0x164b4b135d0c4490794e67a3d53428cf29c98eb48627d2f50d0924c8621e8c6a6651a8b593ca0a1e5998c87122469466d26d) (br 76 (k 6 10 0x2055d114751025c4b2ae8f27d0b40f2811667a4d123204fa45d1348eda6d0da9186daed3430a8e918da8d) (br 90 (br 156 (k 4 6 0x665351033d0c2bd061cc82cabda1c297a8d) (k 6 15 0x5744d1f4a2a3410c6b3c8325148d494521cb02a889ea34a330977590bb186d6c9a4a8892440e24468daae93d5748a40da40459e9342d174f223c8b266a33e8a327d074085d134409f542d9)) (k 6 10 0x1190591c68228e327d113186828ca249c9128d0ea26a9a4683e9e4af22e6645d135198e29a8691acf2495d5350d21b170f2519f410ecf17cba3ea2db2a1)))))
(br 137
(br 67
(k 6 12 0xdf332b2c490264ad48b2d655a066d90f57e66ad93d585074cd39a594993d049ad348c90f57e565154193c14b799ec1a06a5afeb39354dd2bafa6687a733b)
(br 87
(k 6 11 0x79184999056fa74850c24ea341e4fa999bea12f4165071e502b50815a94623d5a41942d916ac914798a6e31cdb99a4e1d4db95a9a5256736d2b91887cad3149e0a26c81d2e7699)
(br 57
(k 6 13 0x1b6a4d1c2ad4da399e6fcd53914759ed69ca9b3b28f192c22ac6333e6a63a1aa4c9c0b7b59b68f27e8f2b0fa379325a844cedbf1f16e292b3a56992c49d2847a34a3323)
(br 52
(k 5 11 0x6da649ab7c5a50523479284d9ae846a243117495ce6664ed056f9327d)
(br 47
(k 5 10 0x27c4fac459d374ad3d9c8f28ca84d926e9396a379162d6be9b)
(br 42
(k 6 10 0x27c3b93e33b7cae9be4e9bc4787ea0abe6fa2c4693540c98d250da0916224469174931c4fcacdb999494d5056f8ada24cca463ca66ba7d)
(br 37
(k 6 12 0x75276df2d48b0a18c8c227485186722c8f22666fa0e8ca92794e4519163c965621bf191d4ab47d1219e8fa85b27d)
(br 32
(k 5 12 0x13eb507541d6a6f162df13a1c8da17ab5235128c8b5308e23c9b21b69d2148d1e532215627d)
(br 27 (k 6 15 0x1313b8cedf23e6fa0e6f22c4ccf21e8922249e2d8993386da74c26c891a649d3689d26cab27d6a6391f33c9f519167d) (br 22 (k 6 12 0x1d51e4fad4df1bc15d1eaf9be8b09d2d48d448b5234922c8c2234ab0aeb12d4f23889b214a36c800924d91e519235327d) (br 17 (k 5 9 0x13a5196d3b52c46676a5a0e3b1322253adb2ac8b) (br 62 (br 145 (k 5 8 0x364a096a45ad75b141adaf25aa73b32fe2651e5bad78728319) (br 154 (k 5 10 0x13a3696a891034e512bca3261164559427911a5a9424ea04564f244b128ca72b1) (br 157 (k 4 7 0xb394795a3299dac86ce46d96f4d) (k 6 15 0x2fb5d265332669bafe93a629ca0f4116e6d89f4ce8e839bf7119e27cab33e8f6b2629ca57652835f13346527a0d644ce8f4d29299a9a4ce7aa0a329ca628f8bacae4f05)))) (k 4 5 0x146df2d46f8de45d145a8de37d1731)))))))))))))
(br 87 (br 152 (k 4 6 0x82c9c87cad3b27659cdf95c5ca5ac699a0b07) (k 8 15 0x4dd2b35ea3c8d0f40cb3a0b952669aa7623e56161a5cdd350dbb09399eb17332ce6fa972b8b88ba9aa3cad3514b4d56b338385a932c1a1d3d81d142cf3b8b93751e4681a0f8127652c9da96afcac2fdce2e4f6065fd2b918a3cad034cd3583db49b9378ba0687895c5c99a7aa3c1d03a2d8ca38d64cd034fd2b4ee1e59d2b9193383d6499a6e6ed471ae56ba93b2797f4dcb0a8e79a58b094c6b2ec2b1ec8f4389de5cb9a77af23c5ae477f297375183668b2b4660b27)) (br 152 (k 6 12 0x4ac9ad6d375fc58c448bc942660aa5afe52d052c5358fa6e6d8d99d8829636b574df1bf1f9589ed4d3736c589b72b8b9490db6920ab53660e9b) (br 162 (k 7 14 0xb1929499c935a6c7c36d058fcad03117526764f50552e564956ba993d2350e1b2aca336b584a4a9699c44822978b685494cc9627b6b584a9a828bc94aa2c4874153d2f89b10e8297591348558d643a972b54c95c7ce606f21d629a9e449204695251914256a92d91494d87340a64fb27) (br 147 (br 62 (k 6 10 0x33c4caea794f45d0994ee3e6f91e67a8ca0c14283693693a1bc6751ac43c89f23ca4a8c976c94145d3549511508369428799c53116a35893287) (k 7 15 0x2c45d162c9445234d44ca1ccb91ebfa565090d24b3b16bad911b9d4d23276b5cad37592fe8f891a6d975fd1face0433cdf4db0226f164aefe8fa6e4b21a266da192b531cd94d84156a6fa2e9da6f024132ebfa569b91e23c9950486aa6a0c951714695b7d36551b23588d204bd285754389b588d98297c48d4626517a5962495172650e829a449676b193f33e961e4b14154b1ac87959052c63e73)) (k 6 11 0x282ae84ca8e4a31a92a9a6d0ee47a8dbe1754b4156b1f1058fcac274df33d46b496b170f243a6e1b53f58a9703)))))))))
(br 108
(br 135
(br 92 (k 6 14 0x4949ea1ab5061574829f54da088948e668b9274ae4a0f5193686d435251f4f224e875da544088722e811d4859bd2aaf2f299a2e4c64a21d6aa1) (br 137 (br 67 (k 3 4 0x11949c45cd505) (k 7 15 0xb51bc8b26495cc449d339e93d98a728c92b47d274e60a869f44f6baacabe9d895a64ad2564659d2b4e60a86a6a412664e9161bd3322d2a5592c569329995423c9d3e9314e5352b4de5a9169997c8ca6a6911e4ea664ccde5a92b31d32af)) (k 5 9 0x6dcad3348d194e50510e359474acc44f50d4d4f21bc8f51d2a8295b50d83464adcf50f27)))
(br 129
(br 137 (k 6 9 0x18356c2187d2d45e264ae8f16a4ca2f7f26a9ba4f6f30649d35b79bc21d42559414ed3545d2a4ed1747532cf) (br 147 (k 6 15 0x7927a410dc4b1545f1a4cf9ccb90be37a6c5c93c679ac2f91ed7b2ec588f566869ba1c929328ba54ad8ad97daf11e7a4792acbb161ac95bfa6f83) (k 7 14 0x928acc961a88a468ca2eb914b4dd678ba168693d435354fc5095acf9193d2cf178cb84a08ad3e9722647d1ccb926c4ed1e9f93e2e59f4b12345e7a9de0c959179edd4f20be9dcf4b92784c96a679565c9e6b21579ed0d0727eaba0f4b42c9ec5d3b43855b3cd71d)))
(br 147
(br 137
(k 6 12 0x16e7d4cc6f1429ea649ca0a98a7abd1194e4b7828af33e8b2b13dae8c2999337127aa1a7291a16a2d248f88f28ca15a8af99cd4c3943ad956446ba23c6fb5c342f99717d5e26655a568597ebf17)
(br 130 (br 76 (k 4 7 0x92a732b2568fb1c92a873f13643d4d17) (k 7 15 0x21cfa9726c4952b26d515046dae9174955f4ce7a5752586a545590d4a936851c24d90d1f572892660da7d2264a1bd2b8baf44ad533e953998af929432be2e9d0872bd3e21d561dd46448e12bc894e93b2770d2764f9572b54d36b5)) (br 158 (k 6 11 0x2d6abcad432d77124b3f524a5a7633e86bf8af95c5d2330ed1b2a9c8a4abf3bae8354e62f0d1578ba9319) (br 172 (k 6 12 0xaf33c5764a9a892a64ab33e3a1f4c2ab6b4c961a7915e132af21ae12e4f24f1725d1724dad69d91f85a8c929254d4b985a4686a54368772869b8e91d4d46f4961a1395ac354127f5d4ccc754e2287) (br 74 (k 4 5 0xaf26d0d23e9192586a2f4b) (br 67 (k 5 9 0x9b42c5d95e37a7e67834aa725265339b89ac94994ceb624b0d5254145e874b) (br 81 (k 7 15 0x11e8f972579373b72c47a6f6b23aa2b0eb593292d6c8fc2c4793e42e7e67886a6cb98fd2cbfae65053542cb98feec3b94b4fd6fad90d45efe5766e2e5338feb456d377088f5c86f33c994de7c47d1d0c6ba2670a40945556e2266a6136b51432586a2f91) (k 6 14 0x11f2bccf1429d83da7c6f33d36285727096125747579e45c86f26536250378fa4ca6c69384b93c937578cc2d71d44535434f24111eb591148e864f11e33c8f709725d))))))))
(br 159
(k 6 14 0x12b42d2320e9b8bb2f9461baeeb1b844a9b7314ec17d378ba0e871432ad2e4388528cbb25cdeb90975bcbb4de2e958bb83a46af13b8ba5628cdb22f3b919313863f39)
(br 162
(br 156 (k 6 13 0x52cdb9ba6b1722f3141498c4445d3aa68ba3e90a5c95b1949445ccf89a0a8ca4b2b14d2b55e26e3bc5ede534ad67abf0b07d26cad89a625c9c31f) (br 79 (k 2 2 0x2bd1f) (k 6 15 0x173131134950b4ac4ca4a50c1eba41d17c086f1ec83a1e965d92eaf1765f2de8390e41d4b25d5e8f22f5f107535725aa6270a271f)))
(br 165 (k 6 11 0x1134ad5f2831f1c247e2655c5c98a4a91a3a42d23293074ad5e59d37c79074ad8f47847c4d17af9174fa3f33) (br 168 (k 5 12 0x91a0e4b976af27d5f0bb5cc7c5ca1461d0b36d3b2ae2e88a3295840abc67ac78f91a3f39) (br 171 (k 5 9 0x44c4de461856aaf2265f22695a0e57a3c8bd7c5791d8ba7c59e2e959b69eab28593d4362739) (br 156 (k 6 9 0x1194ac36d5e989052573d70c5c102af27d4633d9556531359b7230f628d72989c31f26a15e67cd555b38ab4666e267af5fd6f8b94915a4dcd45a8de8bc363f13) (br 137 (k 5 8 0xae9728f1bc5ab4eaf47c8388b47abe5ecb557a3f6f11e438beaf9316163e85) (br 143 (k 4 8 0x50d4dbbc748ed8d31089465733b176e1) (k 6 15 0x57cdd5f59c13b5256fb592e85976e1578a6cecab4f93d4d5414c51d37c5c45dc32b0afb3a6e2bd3f2312b2ed5e9891f07))))))))))))
(br 90
(br 129
(br 137
(br 142 (k 5 10 0x15b256948552f6775d05f63277572bb8d2ba4c993812b6178d667d14508eac085e678d769) (br 139 (k 4 7 0xa5ad64314b2ad6bb7b066b24ecf) (br 147 (k 4 6 0x14305e8f1414450d4d6d67b) (k 6 15 0xb094245d75575168f3d4450d1495a4b9445599e8aad1d2b566ba868992e4c9a2ca486a533b14755e5339253372ba159ae9f59b1250f58e56a2a7335))))
(br 179 (k 5 10 0x94a848f264af45c265732548d3b11145e524f50795835cf646e1) (br 165 (k 5 10 0x12548c5064a9aa5295d142e529264ea11e4f308d64ec748ea729b88f4de522831d9586b91b853b) (br 67 (k 7 15 0x1392ba792044d54247936b92249921e88935576564ee4a10270c453bb495d264bb1ac81a292b4fe3b5913b9e88fd1b2ec5a2e43d571568f9585f566e683eecc5b2eb993f43e569b89cad34332e530fc889ed379e91e83eb4a49124c8ab91f2b56d37acb9ecd892c09595b68b9f2529c9324350f257114a52524ea1a7f1dac8b944e448ea1687a768ba6e83e0c42d1193a8a41d43709378b9594a4c92663b75) (br 53 (k 6 8 0x132af13657932b911748d279eb851d28e49c87aaf23ada0e37e6f83156649024c84dc9d454767b75) (br 39 (k 3 5 0x41d1d7088f2857279) (br 60 (br 186 (k 3 4 0x159474e111250902b9) (k 7 15 0x19e44e85872745cce44eeba476e6569022d2149432b56c815ceb3bb23a92888a6f3d4d5174951dae89ea4a8ed77022e49b9ca8b911472050770907579723327aa4a4a8e89f1bcfa525354ed25cd8922e4af3851dc08cf0d49d5b68b9f157939299fa8e474e12e44f9f6b69ba0f83)) (k 4 6 0x164494e4810851cc6150936b9))))))))
(br 135
(k 7 14 0x225292648f0ee9f2ac85a8c3ba0a438ea1d51e44840a1d054c8438871ec6b409333d10e409323ed644ed0f0d5090b1ad46b906b9184b414399ae56bd84391e82cae1626aad28b3d4ac8741676af14392a7654d0528d439395b55d4328e46ff12bc38a0a729d9170d31d672772bad895a3c4790e89265562c6aba772b4d68b13)
(br 111
(br 159 (k 5 9 0xb909b29ab655ace3feb2790f22748527d023fd3244c1451ccf93a668b8b926e3ea3) (br 153 (k 6 15 0xb94ee2e92a3a95a3e839fe2647b7114c3aa56146812e485234994acd65dd142f972579ff5b1c2ab) (k 7 14 0x2d3591ac4d62e8ecf4a9a1b052b61ec4ca9a0a9ea5656c3d89dd4959134ac899471fad8b9274a125681265051e8a655ce444e72adae3571539391147eb69d8490f23598d7566d6795d4456d4928499c097756cf214c272ad5bb484c8cc708fa7526aa1ba846a7a8eae44b172a48e2449329b386a245e734b0a354d72a4a525453223e7fa8d254448bcf42767fab52b409324d573134167345)))
(br 156
(k 7 15 0x3fe2692a468fd6c2b5023fcad508874c9723d2165304ac7b175791e45d25b7abe8f9ff451325caac8991e95a3e13b86d6583216a1cf486a87052992b58d231364fd1f95e1c51a0b3b1e870a8c1430d446b2870409735986aaaaee444ecff86e0c27eff85a52a3a6691cf4ae97a86c14526de99a3f13ad95b2168fa829dcaca1a57172575322e89a7b4922735a287910e8926ab92655727)
(br 159
(k 7 12 0x27615679a590e4ee0b7f0f682e9c43a8a82e4c9589bc2d239e937a58892e4995660b6b256a891f56e9645d239e9692b35182d0c52d3b2b86f27eb656e8e2bd5b858b0cdd9e8fa8c27ca322c87279121e48ba5685956872b6a33093d5650528c4d2250a17cb921d7733)
(br 162 (k 8 15 0x2649d0189d45cda457aeb022648d22cd64f13e45d2b5788757c2b35a3f4b06b5786b438be7f8fa4f49a8510e2f8fa7f972bb14ba9a568b824c46921364cabc6f13251c7cd6297534ad1707d649c250d2421d424c9ac5e32529524204ce2f8de2655e6b1c86d164994a5494d49a23a9da16baab29ed2485a3f2b4d5172b87d1c349265292e59e0f28128412502594a4a4a52994e87d2b54b1725d21d3d17294c157727) (br 165 (k 8 15 0x959174ad2356513c78a641f0eadabc89a469f0b95a55e4793f6f2268bd7d1f2be67a3e4cd573c91d2fe47e1d6b45f6230f0d45c9d54d1f309712ac5c912989315dd23aca5264984649325dd234d6b2a4a5279ae8af99e8f924a122c45ec4249426114245a76928a14ed2530d771a5253554d335ad1708f286fe57a3e67abf5dc0843a648932451942b9082a8f812751e4fa6cb0a8eafa892b57c3ba8f7117f67eba99d6c3851e4faaed327) (br 168 (k 6 12 0x6b274891464c51d9e9845c89a3591285172bb23e91a228e8891acab8688b26b5b42d3b64485a7759519574752350c13957171723cad2aca628ea921ac367a136892660b27) (br 171 (k 5 10 0x26449524b917244f0224c9c4353d6444f693839393389acf5b2168b83dacacf7117787) (br 174 (k 7 12 0x4ad1f1179ba8695a3e83dc45c8874ca92648f48fd6c70aac8ea4a184895a4ab24a139e4a3ac89a9e4ad916b5a16284c2a3ba93b4a43264a226eb0b256a1957179e96b29288a8e94a6b5b1724caac3d898591058913651ae486a2292a24994a60b27) (br 147 (br 192 (k 5 10 0x564a4a629aacaaaa3b7516b42d3b86a6a8bcf49aa92adc4d05) (k 8 15 0x324a4a2f3d5549aa7a8b98f0d1299e9295651750d552ab0d8995345d46614149ea925258e5252950d1d4166679292a38b5b76c9ab32b4dca4c4c4e28689a7b0d27a99a4b2b23b49ad84a561a1a7b0d524a617270a3ccf27d57690a4dd6169d9234ed0b45d259e94945c64a53352930d89895a1aa9da60bb1117baab217b354362626292cad0d82e942e66a524b99eaaa8293d27b493c8ad4140255549d891d2b6c2cf4c224b2b54c2e51d45e7b0d526d38d)) (k 5 9 0x532ac475a5ba9844d4c23d23a2bc5f47cd62691d3a9128510ebb))))))))))))
(br 156
(br 78
(br 112 (k 6 14 0x3ed74aea64a1a5689c5d41132948f22b52b3489e93d5866f174a52b47e8a55837dbc50abd1f8cccc2669d8f2a5a05358ba22959fe32eada8d5712badcce268fb7c4d6ae2c45ba298f03) (k 8 15 0x6fd150316c45a570f11740d02204334dd03ae89db7c93dbd1fa4891c5d4d21eab9a9f423d4637c8f55c47b1c15d4937a3e6391ea393a0622e93a0a81abe814949291e791beafa868a26aa3b7d5f36c8f9da6c89a322bb5b4dca1cfd494d51f93913495be54c3c932ad6146923f872b68999bfc95a6aaaa0a9e88bd143ecf45f53d3ec1632204852341aca32568cc150222aba7d23d320e6811bc464c6478de4da8c4f04165419565026b36cb210a59134ad4648c9b62aa04c2464ad091c5d3b2f6261559bc5cbd519556d84d2ba7d82a04d206f11499a2ab222ead1046334a04f2092149f47507b26cfa958e64b9a4515351553d8b86b0c63aa8cfa8123542af))
(br 48
(br 60 (br 76 (k 0 0 0x0) (k 6 15 0x2ac519568725c5ca4e24e8722cff299119e8ff1f4ee4f632a1086a84fa435854f4ba26a14e1204444ff3e87d4349728d72892340c4fa3489757902ad)) (k 5 10 0x27b4d1fe505175cc3469172892048d0a32ad7244af42c97a2049a99))
(br 42
(k 7 13 0x2254258cd40b23d1370a40f333d14220a9910e51a84fa2e4a12ed744c9629e89b4d06b415329a9028d14d4153d5c851ac4fabd22e4597b0d1364b86b1d5421345d2ed021346f22c7d1acbb428439744d10e4f9f44dae5121be9b25d1a4d45252526cf4519367d06a26cfa0fb35ccb0a9e93d4d43540975622467f9f58502426a0532514af226938d27f95f356155d4355a79)
(br 36
(k 6 14 0x28aac9be9b27c8b1a43e8baa10828923434869569c2b111a5d61a1f4b2b90ad4088a9927a0faa12248d2c66a1422e96246cf50227ab9224449f4695e94145e1a85)
(br 30
(br 60 (k 6 9 0x2e4509f4571725d2668d0af26d02ad2643ea7a1f6321bd36434ba0d23ea6d5ab10aeb84b108ab99e8ba46a1a75) (k 6 15 0x22e458393e89a8ca84410a6458fa59144750ea692664cd721bd0d22cea81075434cf5caf45190e4f4378ce4113469534453aa641bc7d5c87234932b1))
(br 24
(k 6 13 0xa15142ac9726eba12881a2a34af9765d1d412f5d2050d2e899d742675da2ae6a3a9a82d250d3eac4208d21ff5d5150d3e95ead08697aaf57cdb8b8a15348d112bd18e7d99a8226c8d2f51685)
(br 18
(k 6 13 0x3aa1a5d9125d5344d1028d13124eb98b89a8691a458de8516d4950d2e90a26a9ab12620c8825ca9a1e51a9917286af412740a6e8a20a1aad)
(br 66
(k 7 11 0x15d5350d112869467d22eae8de04245a6a1a09aa125ca3164fab905dccc5b5c9168d22e45abaa688b868a127c5b28d0d3eac426d022c845176593e86315e439651a990891f666818b92c45ca261e2e546bd)
(br 186
(k 6 10 0x5d27a4d0d67f89b588aeac5c27d10444cfa20a2428cfa86ae43e9029915e208d2aea1a1a55d43429104fa3fcba09ba28d28115e7fcd49aad)
(br 162
(k 6 10 0x292992e427c9b588975754950867d746f4c9f4aed34ae8b13e86792e7d1d5425d12e409328d1365793226c690354cabd02ad)
(br 174 (br 86 (k 3 5 0x9b3fcaf4d481) (br 70 (k 2 3 0x4dacab9) (br 58 (k 2 3 0x5c97499) (br 134 (k 2 2 0xb9146a1) (br 76 (k 1 1 0xff) (br 92 (k 5 15 0x2c8222883202a4a068822846b3541481142455353d) (k 5 7 0x4d9f47090e4d91326d493ea848111326cff3e88289))))))) (k 4 5 0x23486ab49aa1a2c9f4e1))))))))))))
(br 162
(br 60
(k 7 13 0x23440a64b105f1f5418bae41775d3e90b46440ad664c5e7a12b5d45e3a46c9c23e7d4a48d22eba536822ceaf8bc3c1f4ffbd8ba4fccc2c4fa205494ca4a50d2b8b88b84520532af27c5d17c8387137932e11427d998a09bd251f499818af266579327d3fe1e9d)
(br 54
(br 78 (k 6 12 0x12a519a449f3225451b483eda4d2ac88b1f69222c7720e5249c81a6cb222c9520c92b11338281944ca318d829464924e87a6769546322b44d1f4d281069384920caa299) (br 88 (k 4 7 0x12b0994664e27e6681db487a665ca634d) (k 6 15 0x9b08e975653a88e18a8c972a2c0a3233c0228a641d4cf28d72690995ca344c976268d69511d5a5510c57226a047112a358eac9)))
(br 42
(k 7 15 0x595351d1f44d33cbb26a8d1a4710ea5d892810d63ab241f48a2c90224a644f4ba269353ea9ab10772bd1a5b881a6c851998c9f5620e6d890f236d25913d0c892b4c648c9a5022c48120a69708b136c1f4711360a148a2a0864a4902238d270925329d)
(br 36
(k 7 15 0x16499099b24990e44d33cb14a83599e7d0f48a2647d134752c85d135033d0ea8d19e4d49a46d343e845e32815788cc9d034d84091c9fa4a5208e813487fccd030a15791c9f3885264e81a6d623fc9f11c694c96b223171bc2926441429a4911ccab28c9194ca044154b0d45d40914416928fb32ac933714d5c29d)
(br 30 (k 7 15 0x444cf4c4c923a9e8eb19099325194c5339e89a1cd7b3eb1a062b91c4c92663a46e645964e20e8cdec5d99e042544d5563a468735ee7b510568fa389422c4a370e6432a886d9c351348a10d2712c70209b20d621f50399604b20fa399c381545329d) (br 24 (k 7 13 0x389ac291648d1a42848d879171bc7d234d6b906f46b2443ca34cd722c934751727f8fa29ab926ac425549136578fa43ed299a0440b84409c439a863212a1495ae11c4256d256969d8a04d237c8b0fa4dac4b29d) (br 18 (k 6 12 0x17499a524ca750f142288d24099258a3a2e54d2c49a46834abc34a3292bfc2332740a6c4dac4149555b4d294b853b6909a3a8811a4e12653b51) (br 12 (br 78 (k 6 15 0xa11b8a9a2f2740a6b1924f4903793f2740942594a451a641331c4ac40917194a49970a263eccd03132348fb0f) (k 5 9 0x102b9144c92c44d1724cad22e67a2c9f42e562678b933cb12ed742e8e63a99e16d771d)) (br 168 (k 5 9 0x6493228c756d5344f572b49348d039a04d228dc227c73385329d) (br 204 (k 6 12 0x2e4c733cb10b94c529ae8b99e85a2691a8eda4385328c80fb2740964712c53326729386d29d2530f) (k 7 15 0x8d1c4b90ba7533c3eac4509c24c8a12ca740035d5c400a545923ab6a7a815c91a288e22ba1c92b29266518fab9464cf508999ac756484a93e519f44d2056209b58965292f62e8e66912ab8a92711195264e99a1e1747334a0411a45cccd294b853b69)))))))))))
(br 180 (k 7 15 0x1174ac475be4762ea0834a264a102792849ed248ea22e12aa36a9288a4a89142578a18ea92899a529aec9c5788ba473d535494a46920511708697f8a14a4598e844a9234a22e14ed252b68cc74ffa8ccc57834bfebb0f) (br 186 (k 6 10 0xf2a4a5259c8b4c8e11a5133325226702264c24a499524f3270e126f1347413096ae2658f03129899ff0f051e34a4a32c72b35793888a7ae11c31d3fe662af2781a1f51) (k 8 15 0x34a068ed24e14a420b5940af2008af508ff26ce1448af474e19487d27c471cc89384ad4ce648f9460fa6f93292d6549223299389b9f4694a51d13250abc48d114d54dacaf294b86664949296c16cfb5724a4cb1e061f4ff879e448eb24ca5214279164890d2991c329999290fa4495f70cce963fd1d2b294c9e7e49d1d1b47d31c63abe0649d951f4ff879848f95915e22536a309b51e7ca0a2e9291957936c727b579392704b449593c8d24cb844faf6919c31d12544bfe6622ee12af1d49cc718eaf81892a32ff15f2787d44ae8df4951711d496b249532a4a535d938e13fc50abc92a533761456c74578be47d054451d70d466631caf09fab8796348d554da63d760781)))))))))
  · exact (br 131
(br 130
(br 153 (k 7 13 0x296274b7234a591eb5ab62da56bdacae425ab52756668885cfc8cb445355e9fa3f174ad7345149478be2d6959bcb7a8e95d2d5e28eb987a9f131322bd1e2f5175c94e2e54568b0c5e895314bd2d4af689212ed72ff) (br 135 (k 5 11 0x6b9772d53d594e51f11f5c9af5324ab1a5a6bd6c24292a9a9cd657257caca196162e5713) (br 138 (k 5 9 0x282c5345fe5051fa2d2c9cc4c8989b254af30cd1a2cad53) (br 144 (k 7 12 0x8bd2c2eca37f85a9ed72a9cfcb09932d4bba2aa657cacdf54754e73431722e5454767f0b176b5a8e35caf53d3f28aa6c7d47a58c33fdb685cb453d539ca7f2509cad4a7494b75c939525456189d2e63b2b) (br 150 (k 7 15 0x1b6346ba9fd0c7fd24ae9a2a4a7e35cffa58c33ff065c4a2d7ef64fc7fd2ec71f0a6ae63a2e68a6191f6bd6c6b9a2275455263b0b1a2459666dc45251725b8b935d7a598d753e921734f6881bd66549ff4928a5cb4697130b6d858b8994d8e85ce4da525cbb52e8b2b) (k 5 8 0xb3274859ae4d966bd1866b8db89b1450626afab245d0ba2aa72b17a2f4dba795b4aebb25))))))
(br 142
(br 78 (k 7 13 0xaeaea3288b30ceaa2b6c5aa8b491b72b0ff2e65a099a5ad67a958ba9fe6e765755368b211fe2ddb6439462a54b90cfd252142f4b3099bead4b9214a79598bd167a4f4db52d414fe4a5bc5f2e47f919452f65703) (br 94 (k 7 15 0x1b664a8e5bcb53d49444d5b36e2aaba969fa1290884ab4d124cdc5ba7a92a124266e65042d1e57acc4cb466e8126e9ea4a81a7e2b424975a68db569d4c59697590ae4554c5266ba5aa925354951d374f6424867e4289b95a751b6852d61227e6dab4d73462aff) (br 98 (k 6 12 0xaedc569a5cdd314ac5c475535b65750f2d12d6da568bc4d592269884cdc66e0d13b86a46a64715368a25b4d5cc84a29134857303) (br 138 (k 6 13 0x2cd1f34488a3e9fa834512b2a4af23c9b2ccd1a58b334626adcdc4ad1f4fd41a28a344cdb9bab49095a689b6ff) (br 90 (k 7 15 0xa0a8692c0cd1206b89a3090a493c352de7aa0a4a9693d9f8a4ac6ada873d496121ae5997484936711664da6643450469033d11e8744e0651a123425d90ae41168757da29588d1759d5d49926e4245c8b2ccd148d5b84cdc10254a848f26cb9909a2ff) (k 4 5 0x45c5c9fe0eadba2cb44793d44d7303))))))
(br 138
(br 136 (k 4 7 0x52c7fb6c26e62619336b9feb515e345fead) (br 127 (k 6 12 0x64976ad234b531425a98d2d5b2a73344d5a44daebd1595358a6bc84132ad4257a6197651b6c5e902b2a82d1) (br 139 (k 4 7 0x13733c52e6e99c25311374ad0239abc32502d7) (br 166 (k 3 5 0xa28d1849ae8f11a73) (br 169 (k 4 6 0x30cbd08f1ce6341514a08813457b09) (k 6 15 0x4cd4b28eada3edb34503226b2a9e8484e51f40a96d744d4f26709a0941acd84652b246992730af4790226d2b648c94271230cc94c6ca26709a0cdc56899a3262d74ada091b45))))))
(br 98 (k 7 14 0x9d1fe89a62995c440d954d14d9ca3446531899316dc453f23295c0c5987fa3519a68ea40c8468a22958ae8e24caf4b33452b4a8bd2ccd143937246c32825e8ceb92228cbfdb6505231438897aa7a8285a46db2835d4ae26585890a92bc8d7f93aa29734d1317f93ab6a6ec990cb44e9ae15eacae423c714e9325d95ec31214e972d74c57a1765ab0cd72bd921ae6d3462325) (br 94 (br 146 (k 6 10 0xd12cc5b95a4894b10adb42d462cd3150536b92561866bd4c4d95f4b4cd2ba3a168f10e9088726cafac887a4281a2ea0d658621c9123eb926c2292d43d03beb5e9e9d) (br 166 (br 158 (k 4 5 0x9d2138522e90dd5651af55) (br 170 (k 2 2 0x4c537) (k 6 15 0x15a1844f25d4b4a8a592e951a8aab90b7a96955c924575845190e8fa422b52a6b8952e519c2bfc25d4b4aa75371215c94fb0885ae4ad7fa6f65))) (k 7 14 0xad049174ad5ca6e479fe4ea549ca669fa124c61e8c931958b917e2e85226989214cd4143d2313b176bad428690a5687d968e2ba999d616051156cab8ae4aea92ff2764609b899469fae481276820975968699a56a5d1c6b9fe56972999a30b1fe5c4ad5c93b230351244fd465d2b57247976345952453b414a93727426d3f7f93ad7212d15acb44c62627547968b2c85594c426c9125dfeb093b2d6b9a355))) (k 6 8 0xa313b411714ccd1a2c444aacac91a2275373fd921aea9226d14ae22b52125c823e6284b256a514d113657ab62325))))))
(br 136
(br 98
(br 130
(k 7 13 0x4fc55a5cb345449caf44d6649cc335e2a8f27e35e2a49d66531fe6ba265c9741572744d6626d2b2bcc335e2a6705cccd3f8f96624a9c9870d31d354ce4e8b9ae4e527899ec9fa9a8a87d1749d44d6699)
(br 137
(k 7 14 0x10d30cb923ea70d1969b62dad14b67286a4e81a575b2e2b29b68ea1a63a0695da44ba6681ad2aa868a2e9740e1a6d1b68ea1a81a2e95a6b3113626d1947895a3efe21cde26c87578ad26e3eb325a93a3f23)
(br 163
(k 0 0 0x0)
(br 109 (k 6 10 0x23446a44991cc7d21ca2a62b926691a568a8bbcce3e81c744563e47a1ec30beacf154fe6ea18a1cce3eff) (br 172 (k 5 10 0x599328bc9d454fd334e5150bea630d55468c75259390d48e7231e2a87) (br 165 (br 46 (k 4 9 0xc33fc2653f1bd312e5664794e87) (br 39 (k 4 6 0x2bcb930cff09948d664794e87) (br 143 (k 0 0 0x0) (br 32 (k 5 10 0x19240a3c59a2e7b26414c6f2bc7b2656647937265234d94e87) (k 7 15 0x93a068f29cad26411e98a1caf2e5664fd7340cff4d88f45c991ae6e53e452b0af45d66b394e959671ff37b59033fd1e56c8f59cf7ad262a29ff7511e5cd6115ed12b56653a562516115eb3b44ad5994e49cff4d9439ba5633))))) (k 4 8 0x1334fd3750d5b48c6bc2cff)))))))
(br 86
(br 137
(k 6 10 0x2cccf282599a23468a5a95b2cccf9acb44d5455aa2e68853dacd10eb5d968b54d6724c4cf81c34a2abe7fa6e515352d5319993151e071d)
(br 109
(k 6 9 0x45c48cb34dcc49112598ab2b92e6a1a568a956123338f93f42d2381c748aa3a869726891f63976ff)
(br 81
(k 5 10 0x9f275664794eaf2441d64e6791a9b2e45c98eff)
(br 158 (k 5 8 0x11a9b81a671d0d11b4a23cae44da6eff0a6a34ab5c9fe5d) (br 179 (k 3 6 0x515734b58caf296ff) (br 46 (k 5 8 0x4343455649ae486859cd42ac9924e4f25a5a448f906ff) (br 39 (k 5 7 0x103296b908f2dcf252d732714b9394b95a2eaf08f47e96ff) (br 165 (br 32 (k 5 9 0x99d7445d3986d152d22e2e5458188a2e5274b61a68c9493a168b9ff350af478ae639ff15) (br 25 (k 3 5 0x2449b126b92bcff) (k 7 15 0x244b916a91a1b1d156649173121a9892740e3a8aeb49b91d13327515234d90d579739118eb2a9aa2a2e86a7e9ca2b593fc92a6a43486afb4526e98cd44d6b615664a6caf246d298c964e2cb254d67e09d324c74dc75452445599eb98189b2bcff8a9e426c8f156b3135ab8a647cad1f2f895a469b24495abcb9928b95dd6d58c92d66a24585c6788a4c8ea4dc8f29d5e264ab235222ac8d5c9fe25))) (k 5 7 0x8516a4290da2c9d0f09b559274ccaf4f86d34533251ff15)))))))))
(br 78 (k 7 14 0x114990fa6d9468ca7b1d11e37a3f1311e47532af12b998513e98611ea931c9fb6c5bace0a1f4c39691d9292b25b254f495b0c9cc5e1a5aae41164a618369eca35a9669b2aa32a06919038ea5a23b034b64a26caf2e56a30d2d1671382a1ea70c72ce3e9593593a0626a91ccc9a947278e945968451d430e0693c764a4f51321c5d13659a8c59a3d6ad1) (br 90 (br 92 (k 7 15 0x1ed568d2bc3aa7a113439d5053d9861dd2b40d1a9b12346a9c931560775da1cab33d4e499744695e4d92667256619264d88954a061b47d079558fa5d1bc7b12d55a3a579d410d565794e8121a8ee857759896a06ab29ca9678b32a454976628f1a247d3f86a4698a2e23d66a3) (br 104 (k 6 10 0x3ea8a51ab282b5c2827d1662fd160a60545a5925acc9c26c6dad8ab59a471327e8abfc9e96e5192d3d881a1c47aad660e27921c5d1ed3d28e2a4de471d) (br 83 (k 6 10 0x51d234dd334ad1f10d96a6681a5640cfb131664c4b32251645d562acb741576d70a1c0d0f4391f89a0a51a6caf) (br 77 (k 5 12 0xf3032a4ac92724e91a1c9f226c940e1a5167a22745969a114689c7e3a11e2ba1c89b24fab3) (br 107 (k 6 15 0x15246cc499099988645f1ac469322d1544295e359462cc51205324111d4b4eeb09c4519942cd465791a4ca0654a242a4b35195e42d3e7d2064de1a8f) (k 6 13 0x4d1525191298ab30d0826d4b45152b968971317c207734f50f1d14628e3a28e267d21a4091e4c93eaf)))))) (k 7 15 0x48d2d5385561a2eb932449d2d5c986d112759832b6a49eda5d21f3d166549334adb67d14e8fc357244cff1664f96f2743da20da3ec9d321b68bae45353f25d72a92b6b4a9a9f93f1264d9ec975cb451b0509a8bab68fb275c932265af2524f1d14e469af15)))))
(br 146
(br 130
(br 142 (k 5 8 0xc2c7d2b12b436d20eab3c28d16152bad8b567c9c10a4cd2d439389995a2f3f) (br 147 (k 7 15 0x1dd0d13d6b90e4da6a9f31c5c9a20de3ea74ab2bd1e2e49b35d465b92b4c89d2dc99c2a5c4e8ab2bd7ac2a428b8bd2d5a228c994a936891ae4d9224b98e4e89d4f93347d5605d3e96a37af46896aab26a37a1d1e13657b62bd21cc75184890e5d11e8f8e46f4c90d1724e932244995e90d3e9af5b13a4c9ae3ae156eb307e29946a18e24d44b1bc51d1c9350cf64c92b50d6f3f04aaccab2bd725a946cf) (br 107 (k 5 10 0xb747c4ed5350e9ac2c853f2b659ce42ce73171669f8b323ea70f) (k 7 15 0xc529ccf10aa59464e52d29f0f2b7334798b2bd4fa194e53c7319e8f19c87ade5656d4b4cc5b99f4f8f8a6a9e19f4f21cb39ca969fa162e29f0f52d3f4852db6ae414354e1e8528c67cad729b21e09d31553a6adb1f99a568bb0c2bd66ad8a6ae4a69865bb0b214fe3e95a2f3b))))
(br 94
(br 81
(k 7 13 0x49d331220cf4f27e98c9cc3186939dc4b8693da0d7213ab9132c32445368c7c33d1548c77569a337127348a24895e688975ca3c5790b49e1a2bd3f5c93a50d3d4854b15e43a4eb3c2d1e2e63eb32129f93a9ca2a4748f15c6510a9ca42b923a2bb1c9d2663e4549f8ff2309c8733e6e54d1d504a3a83431669fcee4e9b)
(br 91
(k 5 10 0x48d154246b1ae9fa625989d5cc840ee47a747d20c7f2ad722e55edb)
(br 86 (br 109 (k 5 9 0x2729dc7d034ad0f26e47abc81c742153657956b9) (k 7 15 0xaf244b960509172849034fd098ea4e24493ae49ac252a2e442592919ac4a26caf247092069fc753b1988f26a64a466b20d2ca7a763e91f23cab4ed7257d9ca0a6a95a728aa2e918bec9d3342591455415a4c94ad644a93723d72578fa4f12a17e129d8a5a464e3e85d52e55a55725d21226c8f5c8fa278bb3d)) (br 76 (k 7 15 0x2bc4f99e8795e10e6daccaf2289f2d4afcb8b314cd11ee2a0e24a912b3314d1be8951753d21ede1666898a5adf597456c273194489862775393a8295a068785d324db85a3a8f106479126291d245669d23ac7) (br 61 (k 7 10 0x2ac5ca541ae062564e87a6c5c95663cf45592343d274d9920baab3256687081ae536459764e92edb27650e6a379b64f53540d2193a664d4db287474ce1e21d2151cc936c98a3a93ace16166951ac4e4734753a59b6e3e8f) (br 56 (k 5 12 0x21c43a6c9d0b36b95993a553d36c939ae175471bcc94cd2b36d1f9d85d324db85a3a8f) (br 51 (k 6 15 0x1a45935cb913e892d45c89f4496a751a25c8b295172015a096a329842132469224594a8d1136b99e859c2463956b9475b685087a4e9cd0429146b291) (br 46 (k 6 11 0x12e55b5c9115709282149564884521cc74ea3232ae4559224a9ae4b98a215721ae359b68591697172894e96a0d1beae49156531455668f) (k 8 15 0x9b2eca1a5cab0ee558de2129f18cab1bc7e35d092e49bab84e98e9f2ae8695063a7cab18d2aaba873d2869e93c2adae2ad6626b27454aca7b0f0c79aa4664c0d368709da6cb32ad728e84dae612db26267837a5d1533cb34a8959e84a89c4a8e4c94f49e19f3516a6f324d61a25acd46f3250e1364e9571f40d2b42db68f09ba1e9b2ad0e27a7a13655ae5093452a6d89bcd4271bcdb28f0f1219a9926dc2c35c7d1e53)))))))))
(br 142
(br 98 (k 6 9 0x24f4b4cc4ee0695a3e2ce4e8f256818d1a2a7e3453f93a644353523c9993a468ba1c2b4b94d94e47a66db) (br 90 (k 6 14 0xb4ab531a5c34594d57521ca34f44d52b45cd19389d0875393a56ae443986ab5160640cd184974439412cda15a4cf47917519d440d3d21cda99) (br 134 (k 5 10 0xb4993270ab24cc9568691750b4b21c24f06ac992a3286db0bb2e4933269649d4709) (br 66 (k 5 10 0x12b08c9170b0315922c9c324b72e4db21d1922d745b98e2ce4e64cd436cd2288ea36d3d228daad) (br 62 (k 5 10 0xb927431c8b568ad425b63c90e451465c874274874c9b459) (k 7 15 0xb327a6dadc85a4ea313a28c454893519e65114d2ad1034255ac91660e657acda21273cb444da133d568790ea64598d20f2678aa228de49a446956849cf29eab4874c9b42cd1e09f59a468fa1267a6caf2e45d568595190e2e503425b675))))))
(br 154 (br 52 (k 4 12 0x4cd3f48d4d5b57293a125b90964ab43a95ac5) (br 46 (k 4 10 0xa35c9ae61a12b525461b145aa1293ab541) (k 6 15 0x7904391e3cc369651a42ae93ab51469508c9b50da68db42b142e479a59754a909b38a6a7eb6ae4af6dab456d041d61a9e96e4e90a629271034dc255ac9))) (br 160 (k 5 13 0x27445314ad0d127b272bc692455a1ac5391e953e90a4e9ae2558a2556a99) (br 172 (br 52 (k 5 13 0x4aab49d215551a2aa92ac510d23c651149521b09568fa4293a62a42c9) (k 7 15 0x25465224a116a7d3149d16a4496650adc8527693893a1f0d578a9a6e123eab4ae8a15367a4dcab4f56a3e93a689211675d2758a12a68abc68a2f27424369f449cf29156a64508954858a3686d0b56a256359b668a6c49cf291568e4274ad0fa628db154c9144c8aeb247d244b956a1a3253a15a4ea656a512160da90ad5153450d6b8992746d1f4d10d14cb1495942b561a12568d1489725d)) (k 7 13 0x2bcc30facab5c3eb2b270ad9da16a3db456828e76ad86c24619ae87a869ba664864e40d3324281c9e7636d2135d098590d3147d274ad8bdf48691e5d93a4298a4347d12386a1e8198e9ec242753695569454242cd2a228ab31e4268b149d15e9e8fa4893d84ab5334d12d6295a11eb511ec5434988fab6ab59365)))))))
(br 91
(br 166
(k 8 15 0x856d93e51a848b2a4d70af6d952b92069ca42d1090a2a8d8f8345714d43d92e8d5c9871f99825d7253a36560f6b92361e1a31f50cd77fc14648db28d218e881a431d3267a4acc99aa5a36c7710f5cacc879fea1b5ca782a741565793ab96d88f47d2b11455456420778fa6eb951851c245193ab91462ea45664d4549564e933211adaebd0af8a8a2a5a8aa071d08d5953196a8a86a3ab92bdb63fd094d4af2e67aad)
(br 156
(k 7 14 0x4fd2315956c546ba465985325c1f48cb389830ae4af6d8832cd46226ad2ccd78aaf4a083fd555ea2a5ac4eca161ad9668a96b139a8bd275416dcb45bd372fab7c8d5315a5cbfd7b3d1a29d96a8582983e508a14b9798a967131864b9668ab6e6b0d127ad8519575b8990d9584fc9d494d519485ae42d433fc35c4c834b8d79fa2a264530a6b935c4f61ebfc4d662cc8ac3d4f05)
(br 176
(k 7 15 0x4d4c94f46493223ca72b66ab50b2ae4d72b4ea2a96536f0a1672128c91a7e90a07439a96a2426da8735aa84b9671348d699eaf459aae2b4a72cd9213568d0c8f2ccd75ec34ad8d14852e9f91950d0f4843fe873f6b94e274bd59c1515)
(br 181
(k 7 12 0x36e76af8b34c5331d23a9aad4539665693d9a889ced5f8ec348991e24713568a344d66167136baf4ad8b9959ae53a7f05087a424295b355a842cf44867b552d499a0695a1f355e82d57b2354cff27f358687b3fd134c42f8f689c8c2653a56ace3a2e487d6c41cfc87a6ad729cb382d0d15)
(br 186 (br 138 (k 0 0 0x0) (br 161 (k 7 15 0x3eabe539564c913156db56c743a90264c3447d0f1151d998973ea122b71336c99568ad9f5092651e4855b4fd696885f58c7323e87c4d6644daebd13f48d319aa3a649325ead44b9665a4a72deb39995935e7e4fcc3958d77f8b387a4305) (k 6 10 0x2cc89ab4ea2b48528d32afc748e932b526a8ec3410ab9899134851e44da242487c4d661ad136baf44ad4543e266b94f05))) (br 191 (k 7 14 0x9dae2af93244cdb56c74539a22b6899ee3a9aad45a95a2433b56490dc55f8e86dced7157e6b0d2265a53147842c4d5a4d56611d20c4c4c9adaebd089959ae9f94f0513221442cd4c98691d2272d36d5a1725699484aaa7527a6d946aaa1a851892b613355e989214991c49aa3a4ca84891ac1e5ae8f3448ea9cad5a95b1a34535ca724eb34fc59949ada7f0f4860b43) (br 196 (k 7 14 0x12110a9ac34b4a7e21486d553559913485aebd10d42a6aad11391a7eb52b62b6b995a7e6b94f0502aaf6aa3a886af50a27e599a284af66a1f4992f53a4b456e26b3ab29ecd55a17695c8d5b4fd6a345210b999a4f5b11d0649d5ccfc9f93e90b5ca70a75c8e655a1a2897a4c8ea2653ab382d0d15) (br 201 (k 6 12 0x13a263215ac744b9670505d5a8b929c4494eb582882912b53e93a26a869757b9d1355e9138e92782a145e8b3828a15aa6425b3547626c1903b388fcb50f6dab515) (br 206 (k 7 13 0x9e9b65ac748e95f1d66b0d0db8e91daa8ea9aa1a5aaf493a569f9126b94f05089a42b59a8ab2647526291932b58e91d554751aeb520684a425acd57a1d4426be558eb35324bd868d10978f91287a4f5b4fc90b5ca710aa0952539323e8ea2653ab382d0d15) (k 8 15 0x89a6282ad45aa751523a9ea0a59a2abd32429c7d49cb58e837a129aae45193ed127a35b5c899af1d5e93547444e3a98a6bb18693325cb34fc9f8d13d8b94fd2e59ec44352ba1a7e9a9670f82a2a1b71d1b6bd26a8ec344492e59a7e87c1515d3a144b8a72ce0a19485414b35e845a06891dca15aa2a991438ea1a25a8190abd266a2a071d13340eb659a6291cd6262f70613596a1a81c4ece8a8969038ea2657cd49a9d485515156d8852d51526eff4245a8b5a1abc42a6aa2ae67aad))))))))))
(br 86
(br 156
(br 76 (k 4 9 0x282c52d51522aa5d955909b62ab34d5153d) (br 70 (k 6 9 0x1173fd7d6952d4f44ceb28bc54315b62ea7a51d341145b42c2d93e262e868cb5152f4c56d8bd2d54735) (k 7 15 0x59c5cb6c5599f130fa3fd653a98a1fe939749198a5983948ccf2ccbb130bb4b05f522c72ae2644d0f47d235c9ff750ced856f54e83599a83fcbabaa97355669a0cad2a14c5045d3cd1968caaccd61a26e55a1b1311e86a76af0d2acbfd318a8854567abd)))
(br 171
(br 161 (br 154 (k 5 11 0x23a9d9fe84c8d2b45d3f4cc45e969e9b7032b2b3a7b0f) (k 7 15 0x1272d47fabe2f4c99dc4d0f46421481b15651769645d4640db6524b54cd1740e271d0955e90aba96a8ecf46884aee32357d3b45d494f592beaca5255152d3f426b21b7034253f8ec3444e3aa9a764c53f7f9274feb345)) (k 6 10 0x11945c246624d4a78794b2cca7848b34254b5153f8bc344f6069fa671d2624ad3b36e3a45e6687b143fca38ea323fe1f2d))
(br 176
(k 7 13 0x43e8244d19b296b2d3144b4c55d5924b53db8aca49d094f6b30d193450b928d3b59cdb3fe5a9fa8a44c87bfe6681cd4c0ada2bd4b348faaca8a4882bcc5469331508cb6c5ea8cfa2a8c526522a2cb50f7f92343d4512d48e964b6cf155644aa8a8ac353d848a2a6b2d4f5734d)
(br 181
(br 166 (k 7 13 0x2de419670910d31cb984c8d3f4b453a6e91ab73322e96cac4ae3a9a91d96a12a7c2c84a1a8aa76456b22e4af6dc3c4f46952e3a84c0c28c839b90d23286cdc87d3d1e48d3750d4b5153f4c52d43d36ff) (k 7 15 0x9b21e2be2651a966da7a8d174690954265a4267aa2a2e6289b9ab244ce6a62d649891336d4b255334265a25481d967a263094ccd19aaf42f4b589a1244d2b48d0f9aa7b411659696a62a8a990ffad8c73fc9e965a5c9d2b1b7034b67e40d2d988a5a7b27426471d))
(br 186
(br 161 (k 7 15 0xcf122ab27c4250a2faab24d2327e6a69206246db44e5a40c972cd3f48d1733e6a2d4d145d0fb2899a3281c744263b2d3169a4cd4d43c33e6b2d316827525612384a1e68a67415f66a629094fd038693342499d063a23b3303adc531ae98abca82a79f448d478fa7a87a265dc24d196af443e264cd0f579234cd0f40d1784891c253f4cd0f7fb2487a968f9b63fe268e96a5e98a99) (br 142 (k 6 10 0x51515bf9034790d4c4f74b07b5166656d2b8aa06db0b9282bd45c59aa50d3a9334294f5b55b8aa8c2cca18aacb3d) (k 7 15 0x13709314ff25a68ae486a565ca7a24657a2b4f21659cb391a1e5e69709343319688fa6a96bfcb94c4a2bd2466da7a62a2b4115ea284dd4b4c61a63a5b234cd0343c8f8493f4cd7359c8ccddfec912a136ff2be2aa294562a7a99)))
(br 191
(br 166 (k 6 15 0xa5a33355153d4748e82edfe27d368eced358f89ea6eff15e7fc364695a2f1522f3f17a3a9510babd9aaca628ff8ac3c514db4f63a4f6130315e7f87fc56961fe952ea9e4ec5c93b2342d472d) (k 6 10 0x59464913b2cb489ad45ac3452e4e52e5a84c7405d8ed2d1393a1e96b1444cdb8e884b24db9daa67f85763a9da2f27acd149e91748e129f89dc4e1e1a220c4e5b35))
(br 196
(br 161 (k 7 12 0x1274ac4a8ea42c342f4c95952a32cb45653d9389929c5596c7459a9a474ff84a469f8db4f53f81a1e4fe1a29b3329d0996cd4175138ea822bcff6491d32535434ea4cad44b5036d8ba9daceac95e56d235a626c5) (br 81 (k 5 9 0x4353f4752d59418f1f43612919094d95e26caf31dff15) (br 158 (k 3 4 0x23a95a068f) (br 74 (k 4 6 0x16784cb423e1223dfe57c5484a070d) (k 5 15 0x3fc7b1698fa3291aa2a5a7e81a5a4cc8540c55c563a4889aa5b1f4ddfe4555e4d51d59572db)))))
(br 201 (k 8 15 0xd6a0b14b52268ca9765232919fe59d373fd234ac7fc7e5a9f8ff277131925ed661e44e073508bdc662b2aba32692a8ab243d7b36d4b4fc22691c24d1b8cb5039ac349da2e40e6aac933451fe4d4d12ce26505b656c2e90ab294fa2d2c68a2ea3939358489aa631381c742bcff968c986a2a4d5514fd45474c524715ac91d23e91a57154fc7fcb69615b52e3e9da5685a1e91cb455a3a5788fced1d4b50f4fdff1523b036d9454747fa472d1ff3f136578af31e462bcc77fc55474d) (br 161 (br 98 (k 6 15 0x23a86c9c2b691c75414c48bd164e9aa5a81d2d6717499a8a968969391ab4c4c8991f7f91f4352b48d139691d45e06db) (br 94 (k 6 14 0x1724486a45d4b4fd03b2cf487a674d1d44c8993450952d2a594eb2d15d3449996c74167134766643e2e2e2a0a922eadb1328c4a8bb4b21f591933d27a29849094fd2d43da335) (br 76 (k 5 7 0x55c744f5138ed148ea827515e7fa8a64aca951234d9feb5) (br 142 (k 7 15 0x15fc0abaadccd094b4c088d36d3d44c8b4529a252122cccfa295436a5a848d131cc927b3f33e8a65135a5859ccd036da2675266166adcce8a4ce7e84a4e4d72a851fe499922e8b926d4628cffc892740d099e8468bb27426b289ad4a5a261767a17424ee2753264e36d1352e5b65) (br 160 (k 3 6 0x13596b24694f54d) (k 6 15 0x1fe48a962094b3c94b5194b288cf1725aa36266d9099e85aa5ab9424912ecd40eb2d4c66a6905ac3d339ad647fa668b917a2a7a4294b44d3d13b93a13595a881a26a72d6ca4b4b525a84a6e6ac9)))))) (k 8 15 0x48c4da9627c9b6dc7c8313a55acc4ae2a4dd1f42d2b40e964ad0b4d452e3f2d26a86c3c8e9fe57c55036d848a128f9fea5cb50d15f154a91d4ad039ea3c23e2a6282df1f4ccaf4ae2a87a068f6d88f22b594a88ea6e95a068f9e99c9192b43d1e47c7f90d8fa0695a3e961e6ce2f515087a2a8fb39933522b594a843d36419764fc7cb305cc7cff8ea32868b6c74ff8a92b87a068f6d891a571511f91a6f0943c1fe48973334b50f8f93340e6e4550f5990f95b6ccfa721a8eaca47535a2a7e14b84972a2a6b1f4651d9688fc252329e53cc754e469b2bc4dd7a4d95e63bfe2aa3))))))))))
(br 81
(br 166
(k 6 14 0x1732d4d63e9fa6e999337fa2e246954f5172151d68af4468c95ea429fc346791f2758657859c7e662e5ff0511f4f5372cc9b3457a8a91742e0b39)
(br 171
(k 6 13 0x9f89f4fd3344cff45d6b1d1175a93a7fa3a46a6b0d136479192321793e47c9d3345d135991368af4b4ab69f99f052aa13659af66aa2a7a565358684ba7e6bae4a733e0b39)
(br 176 (k 7 14 0x484baaa6b29fe596832d5145a93a99a7ea291348cff246b596cd44ed6f4fd175991f45d4e9ac349fa767f8971a28b932b333e4e23eb34fccf90c144e89a9691a9e93216a4893ab30b5ae93a96a7ab922ea7829058a85a9224eace811d424e7fad50248c14691055a9a3598692325d15068cd52d415372750d4f62621a8748d3d93acc48d3f2babaa5a4890a972ce6a2ce0a9eae57b39) (br 181 (k 7 14 0x42cd42a48527cc791ab627c8f59a6246c7491a268b9fe2cd318ea6b0d096a7a8cc9d3311f1345d662cd3f13f2368af423ccf93a6619f274ed1d4d533899ff0512d9a91a9e9324fcc715e47a7eb333e0a2362a2d49f94e5999f052361a26f234c48f454cf1674dd0d8993d4364e4367698acd7b39) (br 186 (k 7 14 0xb509b5ac850911f48cff5acb49525a45e3a90c349ba664dd3f5bd3d54c9d27eb9919fe8b859c7d1368af42f49d8f91f51d3f999fe8ba43050b34e89a2760a4165a9e867ad50586a2a2428fa6291ae498acd7b39) (br 156 (k 7 15 0x2ccaeada5d1352d1a24da34994f42d53d4b49d599366b91a16667c5d4f0520a9a91b15059a2b13144a9d2d6a54e0a416fa41422a819aad6b22d4a9284d146c3427537436264653d93a6204291f3315d2e9fa465bd7d59cd50d4f459c15721135657d9aae493a3cab54d374353d455a2bd) (br 76 (k 4 7 0x5ac7445d13599867fc14bd) (br 66 (k 5 9 0xff45c9ea3298a8a6493f31d178e8d186c9ca0a3a6491d4d57b09) (br 56 (k 6 10 0x3fe469896667ad45a986a2a745a99e2d5664ec142d61a22eb52863ac9065256462268fad5174cd66bd) (k 7 15 0x4d48d12e9f9129099e5993a4696b0532446c349aa7a8c9a2bd1173456a86a331d212868b51f48d2765aa0891a7e8b99e59ad4aa9669d8e859ae4d12d48d186ad9669d82893d6d694fc938ba89a2eb333d7b89))))))))))
(k 7 12 0x282b2afa59a628a861c569a4ecd75952744e5ac52d436c6b44d8a3296a2ccff3462a2467f931bea9ad71ae98ace7abd2268a82997656d0e4ad5f270a9c9e1e8aa8a9b1479e90f13599214fcff2430f13d59a9b1744c4fcb5ae44d4f05)))))))
  · exact (br 74
(br 131
(br 138
(k 7 14 0x4cd6b52d5b06147b3a629334b5374d52b3eb0c4e9a955b5ca7ade9b887aac81274fb130da5697a4851f0b5185522f693333e8aaff266b5ac6ad8bd41535618ab4de262adae19254e9333495357fe044ca6a2648158535496ba2a7195a69a23e58b0d13296af5693b45146484b5184a35485a946a9c493713a7fa6f7f28e924dcff64c743fd539aa8a8fa4a325559b9375865a4d4ff5153740e3b09)
(br 130 (k 8 14 0x1fe15361a267fa4485a88b92c4a7214a6a468a2e4ff08fd74ad5cc956b3307d2368a2e5815aaa292c3c40a8a399612b56a368ab23c81b4b324c8ab1948f5491230cd72bc2be87134cd0b94892a4c891024989a4496285184204c244a4485a3a30912a95ccb42a4b55c8b9515221634b58c4cd4d0b6b92b4cd861733354dfe30d45216d72531d3fce207a99aac2e487559ff531ae5cc2c618e28ecaf862a25d5143cd84619634d49461a3ab0a8aa99fe949c75235caf30cff5ac2b294aa74f30c9fad6ff55ccd6342c4752e5a5532bc78ff35c99b0d1721) (br 142 (k 8 15 0xb551485a7e13a38af59d17247d86ad6d94f0abc9afa2d56f4328f0b1723497a64caeea1566dd0cd73162611a5e93ab91a4409729bb24ce95b49a59332d0a92bd8a519925c96e17261244995e9612f45c974715ac845c956564a3c8490ee490e8c5a256a3a47610b8a3cb52915eafcad23bb8bd324a19aeb9a5854a748f16b4515f2937c0c57891485561ac7f51a4a28a96a52919175666b4347d5a22f4b28d2125a9095692a6aa2a526b1fc55a9d6b09) (br 98 (k 6 10 0xa9274bd2c4b51324e97a588ab2753554b0c61a444b4815889d4b6524a57aaf1292648da297f654612366b1303dcd642a5a8a9f9beff) (br 94 (br 146 (k 5 11 0x2bc871fd1e8fc248fae44eb0c4a612d71214e9224288f4de13590a9ccd378496a9f89742e42ff) (br 166 (k 6 11 0x47ace64a3246c253f1092e4c24e923212120fa8f984b15c8b948a6e224612c5561226b478b92453b2d) (br 170 (k 2 2 0x2c72d) (k 7 15 0x2267fad4478bed8919235373255aa4c24586ba4ba972113a5a847b0c4eb5c51c4c4d529bac2492244551fc3fa52b52249aafa28e52339845191e9d1a8b52c49d07f89a12a330cba1854b3889a9434dd4bb0c24238d63ec4cd74285c881d0d4784ca494a3284cd50bd89132126b1fcb1569332d)))) (k 8 15 0x4723c23eb6dac7c4e952c310a5493a61d1457652a69439aa964a64709081175865ca444cabc579225cc4c5252d4266a35d093fd9210940d032d6357d94884cb49d588546c28495b354682c6ea426c32d2b6ca17254cd448ca4c9ae89113596c24ffaa835e9284cd5291299693ab12368ab5162a099213ac32444cabc57ae448e1248a7eb3bfc84b02aca8a48986515fe579328f03bd3c99dcd727f98648c7d5b25))))))
(br 111
(br 138 (k 7 12 0x7fb24af414b12643fd1364a6a829544d95e7fa26690b14c95a92afa3fcafa6847b267a1625196a56b25494ed14465895a5490e4695898a5a9f40f2a4bfd6e5a8b528cad2dd931d2e2b288bac69a9aa3b09) (br 68 (k 3 4 0x12d12234c149d) (br 75 (k 5 10 0x648ea5591a5885ca131f44e5a4fab423d525391a2a562c516247d6f05) (br 61 (k 4 7 0xd644c81adad45ac144da26439524793ec5) (k 7 15 0x4948d2c4c54142d4b91bd36439165195605b1852637a6c835794e18a35a6c9120aaf12ba2a6f1d04b5371f2bcab568612bd6ab926eff2f86d24e1571f9da568ba6c358b54d8ee5196eb914eaf12151d36ff1382d4b72c48b24cbf1f3fc7729c6b3f20aa2a428485c9629d315054b47f972b54867e51)))))
(br 146 (br 138 (k 5 9 0x3143cb5c58e0410a9d1864dab5934527a276bd11475b88639fe81b269ab28ff514ad2dd6309) (br 145 (k 7 13 0x15a544912bb1d6358199a7e9d5a48e981476669faa2b515d3fd3a2458d6056b0f06b42946124854783aa3c6b1dc9b47c9d9164da5c7b1b55a2071d2b56b0905c912bd2c4993269e0e647912bd324b131e132d) (k 8 15 0x10b334b50b09e2b4bd2750b0f11f84a674b16f031928c89140ea22468a1b4c92e49d2f6429688540c1d4f2488daad84d348292113b8fccd0343d173da4f6925a3caa28e9229093a5a98a4cd1740cd72073b474ff3d92d484a2093939fea2a14475273fcd62e527474918fab4bf3f087535035152249d034e88f2de4247d194165a12256c7c4fccd0349d6984a5c9092d4248493796a157a2f4b72356a4e8b54249d5193289))) (br 91 (br 161 (k 6 9 0xb51053a97a5a88f3f885359ec0ff2d4f57a1ae3a23c6b4860a97212429229e8429232d54521828d72456a89) (k 8 15 0x42d0321e9f952819ec5e92d569138ec8c5553d5e890ae4813fe0a8906b9596789a5c30a1289986579221f5454246ba12a2b25411fe618792155e44a6463ac62a4b50940c971ac264c9424f229d5230c563a2126140d3d0d74dcab23e132d0ff8487f47c540d24c91230ae52923e5a9ea2a850612265a915e85763aa9122958918ed145492247d132d13b8fa5685c845587d474af6391e47d3b35d3f7fc560b4d)) (br 86 (br 171 (k 5 9 0x11d44c9183fd9e272d4fd3340c81a1e4152d4b897b4a7e22687a125acb5a54d64743) (k 8 15 0x1fe85a674f20c96a6630caf8acac7fc4c12389a8e9fa16959ae5a9ea0a8ad9c2134f4de4699a56859157fa3cbaa0a9a97a0c74ce9eb917345474c317a9196a7e5d4a3a472d25abd8486931d133fc4654f61a267fd142ba95b25496198e5e8d27fc7444d925e963098ac7c47e5ad2891b2a7a8291f2131345d930335463e9dcb50343c84a5a81ddcf6102469ec87a4f052d4bdb4823f4d43cdb2d12d3da74b5288a88eb1d4149125a4da06879fe7b9f83d9fe34b24ab1d48d2c5050911fcb196af44b54b515355a69f0927d2e2268f91349f4a8496b2d0912d4c796a131d1134750f4ee5a84cd64743)) (k 6 10 0x2469f91335266849525467e91a9b1d25c5591e8783fa2451102975c95e1367b2256b0516f4fd0f19c9f1fcf626c830ab8f8de479ac30a124d1fd2ebd))))))
(br 94
(br 156
(br 138
(k 7 15 0xa9ccd0f484a30a2969845a85aa05b962459308b2afa2c31335e82490a423e86ced4f44d4665a7a59226a7a767fa64ab950924c8d73fcfba90aa1133fefa554c8248c27d1c8a22aa3edf71216a54d4796a327d9aa9b810b1214ad27ef6998b126c9f5a8552b4612154709)
(br 146
(br 132
(k 5 9 0x2b228a14b909f42ac4ad0853287abea5a5aa244287a309128d10eac94691)
(br 72
(k 5 10 0x13b6054f3fc4293aae96b595d499b022e986a7a7696d2cb4a7e4fd332129e61a762764ea3)
(br 92
(br 144 (k 0 0 0x0) (br 48 (k 4 9 0x155aca6a94b4a28cca851452d) (br 150 (k 2 3 0x49e8285) (br 36 (k 3 5 0x2fb4f3fd3b27b27) (br 30 (k 3 4 0x20e4cd0adb0a2a3) (br 24 (k 4 10 0x2750a5896445146652b48d22451a3251) (br 40 (k 3 6 0x4f4a36551962535) (k 6 15 0x652345d0ea5a4a5a7a6d9628d5044b9953a00885174b1068a32c53dae8322747550465129641950a275411957d2e8ea89))))))))
(k 6 13 0x6d9470f40d274b52112744ad43d91262889428519945110e5894656a14320a23295a19128448643918857986db17461a8c7a28c7fa4e449ae8530a4215ebea24b348d6b59))))
(br 158
(k 6 11 0x2fa9d1191fca343d69b29855a555ac96d5d484cb44c97284a34a7d56528517584a424e9d444d9651a12b5)
(br 134
(k 6 13 0x4b8f68712ea6c851316aa6a12b11225aa42b72169ba3e50484afb35554b559ad2a695949e7e4ba8c36c8d5646b1fd4d4890969484dd50a0c258c24ca3aab4c5)
(br 98 (k 5 7 0x181129899b69118447adac0a7448ab289afa2c55b35) (br 166 (k 6 9 0xa9a6e53e52855542a651428c221484ca65a235554642b55594cb5594887d2e4aca4642146b9196aca453b35) (br 154 (br 86 (k 5 11 0xe481212968521e91a610b142e14510949566d8ba359690a46840cb541464b912485358fe91) (k 7 15 0xb52444f93621d3a9089b5a82ad2e6b48522cb174438d6908aca125caacc32bc97839ec4596613c6b2c5968529641e422adb68f24e89a12103611fc9d23cab69c9fa464791f59ca553b1858d8449d6348ca76249c48dbd61a4846c2459b0a91a4459a748493a652d6faa30af27e262e8d62bdb62e4af24546b7)) (br 170 (k 4 6 0x12342c9da9e938db2dc655cca595) (br 90 (k 4 6 0x89d94bedd5952ea84923292dacaaea1670b41) (br 66 (k 7 15 0x2e4ad5b448d4750428f32b169d72204972b6c2a9d95371729b90228963c52cad6858d96c24ea6fa5089d95724eaa69be545856f54e83750a5c4d4f49d09c28553288927ea3a9f85b68a7e156de296d24e84adb85d290949eeb29) (k 3 4 0x25cb122449)))))))))))
(br 131
(br 138 (k 6 14 0xff0899f4893087d204592246d4b96a25e124263aab11d425565699557a3c4dd02a995647a8c4cdfe4090a9917d53535c0a3a9d) (br 132 (k 7 14 0x5bc90aa73352c28d1f37156488970d6af28c6112eb11585add525176fa12eaeaacbe0fea31669bc4cb156975a4cd4486669b83d6345198451a14919ab2a4d491c283d144c921491baacb4d1479494bb2a9ac285196365918488d43e8a32c4ca490ca58975b10c2a5962ad0922eb62552524091ea5ade9ba166a14655d856a1632392cb411640cb5291d6ca14648dd4ad9a9379296b1d) (br 90 (k 5 10 0xd72da2c904551467d20a90a4563192215039492982c4c64a5290a071d192ff) (br 144 (k 7 12 0xb3154a31729d122468911c48d51891578ab18a928e2d764d3a610990c4512253a274c24f1434cd2b82a9a3a87f9bc95d863a1b6559969d2466a2ac7b32cdb4ae4a972aa3a98a3fcb9828895e4c92e66a2bd4f92d2c62a6e3aa4b03) (k 7 15 0x14b116a344d0326b0f2266ba3a5c84b9ad4b225551150331525488b918a35a44aa23aab4a4b907d1a929568ad1f60aaa98a92a44c253432ada24461b08422ea9b351922ca3238932c54953a56d1940ca5abc12e7f15cb1224ad5c862d3c57d0e522e53a53e6f1312e439165996e47b5d0b2d)))))
(br 101
(br 138
(br 146 (k 3 3 0x693fc4edff09) (br 166 (k 3 5 0x12344c90a6aff4749d) (br 186 (k 4 7 0x691047d13a86c4c9abfd1d1ff09) (k 7 15 0x691f513242ff4251d06d215fe4793a991fe55ab41fe55275322c8d244af2b4a13610551a64e3e927585357f87d89a122ae3b9d14b93a267fa3a84e4c154691f64e2976b7f8ff436263fcc98e8ff58613892c2a9a26302b08fa84a3b3d4ed357f913302ff4753a4261b7f))))
(br 132 (k 7 14 0x1235350d27a8e9d493a5242ca1ca54d6542de52a6dd65a4a5514ed3d4b61a8504f91647a14911ad664494356d2e2142c55a8ea9343919214652d11ea9a1a7fa169b3513658946b50439229f22ca323d661ad1227694a6696c7cffa692e0d6a32c64725) (br 144 (k 6 11 0x13b351ff252d5051595c9fe8e91f4ae9693cfc3693a4d5224da3a89a5c24f3b42cff92844a6cff2e60a3fd275ada467519aa9295aa6b2310b3fe4a2466b4d) (br 150 (br 142 (k 3 5 0x555134d494ad505) (br 137 (k 4 7 0x2755710a4e8b955a32b326b4d0854d6e323) (k 6 15 0x43c4161e91a9643d192ae9eb90a352d729121691a1a1475b55d0f1b57211e852d4fa3990f47d054d858a0a36ae44e28c732c5051e9561ac6121c8948a3327))) (k 6 11 0x10f1d4ed1323a89a44ac8ea8991213eb3226974e91d43647270ae923334353b6912221b6928c51a464f3f32a5c96251a2648a0b0f226325494a42acfa48a248ec8e4e44e66b5)))))
(br 146
(br 138
(k 5 10 0x9da8e6d9477110a9918135d27192a6bfd0adeb2a1fe852b4c26909727d0a5a9625b95a2154709)
(br 144
(k 7 15 0x212b3234b504edf566991325641cc4f8fa567fa068fa6a240c99fe9b1f40d0f479ec224b9369224e8914c8f69711f4cd0ba6a8c8fa06b71225a8449726d0d2176b2911ae8ca74b5478972d5476909d4c9473f)
(br 132
(br 81 (k 5 13 0xb34b572868ca2bc9b358ae851fc2bd0ab12d44d9868d0d646afa96a3291) (br 88 (k 4 9 0x133599121fd334b95a5789746a14b5) (br 86 (k 4 9 0x9699299a0693a1659a7a6b) (br 91 (k 0 0 0x0) (k 7 15 0x11e2cc972acd74b085186964112e4f2479111fa59ec25e962793f83169a5dd425d5e4fd9c5a9565d06b5992ea68f62d4ab2ecf42250a3f8855992e21e9b1ff430a1a6644a145747acc99a063da5d5e40d56db)))))
(br 90 (k 5 7 0x28c7b2cd1d24659d645a6b240d22baa3b2911e4896e89) (br 150 (k 6 12 0x35a0a58ae4a5a7a82962d730c85a473b0c92ded22c61e12e6b51c9c215721728544992612965885f57341465476054da790b9da4e9d20a665050e572448d216f05684a3b4a3291) (br 66 (k 5 8 0x2b293a674b27e7fa670528c2d94642d1f9995d166a1bfcd749e1e43c7f5d6069d) (br 78 (k 6 15 0x12f336d90e8f124999742d8fe4891f999ec715d499cfc1ed754fd0e575b658c3c4ba7e58c9c93a1f6923e87a4ea3) (k 4 5 0x9927e99c1482a324ca1c93a1ea3))))))))
(br 91 (br 166 (k 6 15 0x194711147523444c5425a8cc54fab28ba224d21e88a224ea5691b0914628e1299a7e81894c4c57a8e5a8526a0726117489115559684bcd4459094691) (k 7 13 0x414a313511505309054493b1472705f4b96691c4c35b5d0b2d1462a88a32a0a388ea46859c14a1a473526a8e9d5232127a91a3a1472d565514653d428a1acd239ac2491a269f87f4f8894fd5651ad515)) (br 86 (br 171 (k 5 11 0x27cb389a5687a7e91913a6cb48ca168e9754d6875d13d4b51dba9233fd1750e6b09) (k 7 15 0x10a6f52ed0ad228a7e49d1d59885314b191cb40feb9465294ce2617242a323faca1288a44d8b2d40d234d20a2e4b116248aea856145522658b1494932a4c165a6d23a29aa7cb58525ac2a470d428b30b389a6f5b21f230653087a28e85a2e2ba8cb14cc7f428ea1055928c5d48d366b090db44dfe28d1e425561921ec261b15)) (k 7 12 0x14d43421e6d96a1a4353a27687cb4ab5510f253130d7239693a4b533a692daa8b4aeb2d22ea6a470986a142b6a69671348e5a8793348d0f848b34fc9748e4335043a5d3f2ce5a2653f2ce430521e4a46b2756643d21426464767eb5)))))))
(br 98
(br 131
(br 142 (k 6 11 0x122438c25496a0fe5ab26962a60b2d192549b62ad2989945acc0c276522484693b593c992625054a4453249b985521e49d29cc32ac1e4eea94cc84348a93c92164835296774453315) (br 127 (k 6 10 0x1252a244d5347e8a514b19288fa2294aa60b3315599a522c48d2766a132ab54d0b92a8b2109fd344c9637d1625f998b18f93351537908439625ad4d3392858aa5894666b15) (br 107 (k 6 11 0x14b42c4c90246a2a4eaac3ca4282abc8aa723ea5a54932514812a50a5146d0f442cb52e46ac42349d55922b5) (k 8 15 0x2834b4a521156b0a530525a3eac4169ad89695ca50e3c86d0f48c9532d1f56290d1458a4282d642c5214d455c14fa1f469ca8234a96dcb525485054893545d6325a95c17022c5052b6415b65cd574fbb890cb5052e28194755ad648eb74fb6887952db09954a2ab12529ac868a0995595e58c8490ce458c0eb2c329aa08a8a42c91445d4448d9a9412662a2d2aca04968fa56ac48d11a9926a99c468a5750f484be93a5698657d144868b4d166618d22cd2242d5f2d25b059484395ea70ec4730cb39b94f4dc31acf330fa538be438d27f10e4e9330f2bd5713))))
(br 111
(br 138 (k 6 12 0x64a6a538369033b58aea9095382a6c58a4282abc1a66a588b1a6932275a94368282c4c486762649d9990647ace325114d4b14866e2c69e4cc972749989bfc266266da431d) (br 89 (k 7 14 0xe63e9224ea72790854d92144d0548ca42453a5928a969a41231312321a29291fe94a33218292196a6416539899322e8993ca0a811325bc3dccd5b0cca78989d2d521278ba2d5214b60a9f0818fa6e95a2e19c9f23e731544d97c6926a82a447d8992d4863a26636d149d2a5217fb6c46a4e3e8f2429522a5feb1) (br 61 (k 5 11 0x871b64c90e9b24c26e2643abc1529090a8311e263b93647a7c44d3747eb6b5) (br 75 (k 5 10 0x44c9d11a9b1cc8727c4888d4da9c1371343ac45886b26e268babc44c8399a42ff) (k 7 15 0x296dfa768ba063590d4653b40eb69b1212c44eced368ec7caf01ce769b8fa9c578b1236267f89da567f91f40d3b2f88e1fea2a4c8d3ba6c8321c8b136af29e7e0b193a6e95a0617dfe234ee9b21c8322caf536b66d)))))
(br 136
(br 138 (k 6 9 0xff16d939fea2d2ca6a5a4c95ab108fccdfe5564e6bc14a2ada4cd2543d3f29b377fb6c2650e266a2aa4ad205b71d) (br 90 (k 5 11 0x8fccd03043d144ea5a7d899fe8e81f47339aca0ab3296aca0a58cfd23) (br 156 (k 5 8 0x10d15224a9a3d8ab4511335d0b2d0992ce262bd1f25d8693a469d) (br 150 (k 6 15 0x8295a10eaf2acf61ecafd0d7f5dd6f55d2e57c4e8c29f5994d1f6462ce6f130d621c9b589238982a566695e5292660b270af25e2695a4e91a1ec315225c852656282b5c6d91336d531d) (br 78 (k 4 10 0x14d56e268ba3e479254fe0621d3f93a1f45) (k 6 15 0x30293a7e87c142c4d2438fa6b95e12f1321cb1548a91e91d248aa5348d2a44736854ca53f4951d818b32bcad434a91245515a469b53f93a1f45))))))
(br 86 (br 156 (k 6 11 0x132db2c445499a288d264fa2ac4d591238988558c9c89a4e9120649646588990aab18ab0cac8f2af) (br 146 (k 5 12 0x28a96a82a8b2589193694a45a8b55a46d938bb59186ac864a83157fa3adb4148a86d61a5ab1) (br 171 (k 5 8 0xdb5dc87d6d692067b4fc2c65a9fa1f2311336d052c65a476074d) (br 176 (k 4 9 0x49d2d4545d136619fe87a2adb29b05564b1) (br 181 (k 6 11 0x25a81acc599b5a128a86da481a5b3f43d23216919354fd53227334ad2345e2a2931342e5a2be074d) (br 186 (k 6 9 0x588998992227d05579feb315e7f92297159939ff3f132455864b5154fd3648886c4d594a4754155e047ea47b99c55ff4d) (k 8 15 0x54489a829baa245a57152172d1b7030c246aa2b4889ace6db24994162a4a6064165a7b10a45932414f647d175052b3393b4dd2b48e5a85a7e15f132c606ace4c11d99a57058a9151ae8a4165a81a3ca68ee46919b482c505b491b134ac89963239692d474b141482d4482962754ee4e29f1336cb18190587d0c8e969999130fadb152a4a3305264b18aa1f8913548e268296244d4b21b6956d3f48e4e8796736cb181923045b2626226c93c932b3861936c9265b6829631515f3f0c989a0a58cb69b7f))))))) (k 7 12 0xada347d22659d344693a599527b113be91ab2913a689758cb45358689c541b64296879235231b56a8a8a72bcb34e84ea1c9f488c92347911a64d646b89f25d5e455feb11fedb428912ccd7474c324282abcab3d91524e4893a23494a75fe2463ab31458ab0cb12728e93a8aaad3325)))))
(br 90
(br 131
(br 130 (k 7 14 0xab23d292daae95abca6a90a5a94d144a65a8b92d47d17a29458792951642b904391ab99685c912a4cb66a234ad4b6528b857aad290fa9695a46ae6666f895aac95d162b130a0aa31f1671399a4a4cd53908a928a90da4898abfc89844aacaf2c65a2acb72c64223e2ad70934a4591024891ab92a65a2e529908a98aa4b1d) (br 142 (k 7 15 0x1572d4251511f35efe8894626a92a1c5d28e122c8df425993c9094b4a35c887234a35486fa1281a1d1764d2c2e4c92a65aa8a8a8492d40c43947091e443946a910943a2ec9a5dd4948b916451b24a94a65a524a93262b130ea4e9464696d554649f432b6a324fb892c27fe74ba4a4c92dc8d1a8512dc3ea34e321) (br 138 (k 6 12 0x9695b092bcd7212a9a8c2745d2b556af96f1313b210a324d8d3e8ba4d65a10f394eac4273454087d6352d58d047fa12c90b17f9af11) (br 146 (k 5 10 0x23c5796255b5c51a42b924453d6288e0488a5258d14156b8cd5294695a96c24588c99095aff) (br 162 (k 6 14 0x899624695b295045cc442b4a9558664b48d4382b653132bc59424d611799c4d093c89d25a87ba9174a48d5184e91b174ad2d25b11a58214a27d29d624e64335) (br 170 (k 4 7 0xd76044866b6d245632522432991a6b09242ff) (k 8 15 0x25309212226b8a2f3343d09484fac2df48ba1e2e28bc251343e4695a4221489a962e70b392732146db410ec5cce2628dae9f8d787aa217458ce6429d0849f5432ce262bd46ad2b6a5a4291a0614e598d6872b681a8659ca49a852e7281a068294a2256aae2632455c44b16b889a4335163232468fa669b8d72ae86a3ae29094781ca6132d048572ab57d719a921948a31e58352d216b9115048795e4e72aafa533589889ccd67253214fdff5d)))))))
(br 138
(k 8 14 0xc49d43fe0a209445d16182a8b410935487d44a92b11feb0c24548b284c748ea123fd45474e24251d2e90a56b242b63ab68fa506d22c69223a711fe89ab4a2a14579fe89a3b8964912df12340ca58ad82c9c4164eaf3e8bcb527d655fe137b4937cc9e456b24ae95aa94f68a5551f4f4c908fd2e92795e423d0ea90a93254b91a3ea38ec44afada968ba52c84a8c438ea2ad5e2743e95ead998bb1348428d2d3e8ba868cb4eac66a2c42b666af865a756558d1595a0896b5cff88ce452d3d4257d6a6d290aa2a2864ad29693ab1117bea8d3db8aca13a3890a56b2539a08568adb4d162325)
(br 145
(br 146 (k 6 14 0x266c94e49cca5ae20db443d034b69eb92442e4d7aea9681aa29cd644a4c92c60699cec43d3f4e67a58bfc21d3b6488d9490d2b4794d4ea4b50d58c24aeae252e12aca7e81a7b1d) (br 156 (k 5 9 0x22258abd4910e3a9629091f4866621cb15794ba4cd53d) (k 7 15 0x2272d08f57c34acc7494a42242a38e9219a93b4a428e125c9679da3b7135e5b4311d42452e129fcd49dae32da1ab450d3f94aa2a08575253310a2e95b090a7219a886a93615ad6952d514fd214ce7a146acc9c51953094863a2b73b2b687161adb26a1ca484a3b7196b2c8ea6689a7a8791335c93a3b71173299692d4ced311)))
(br 89
(br 79 (k 7 15 0x1bf354352524ac912d3eab31124a6fa4249592a4a522cc742b51194a921044dab4889114e63e5f3c91d4e47d2ca127510a21248c951e4cd2b45d136f83a9e5134155a518bc4752743e221e47f95e8e9851356879485136f88f518e43fcd79995e8e92d476220c3134155a44caf6f8d75190c4d5296fa0a648755687d186225193437d0228d1a226ff2bd2988a74a7) (br 100 (k 6 11 0x5d4b48d15e44a3ca710d474c22b94e35893a34852264aa307b1d4854d9024691e3fe4aad21a44e5a14f453fe4a25a6129e3b1108922687425465395acb) (br 67 (k 7 14 0x29c912bc44cf63891217c6f3fc3feb70f4d87126c571ac8922c675595e2bd134754f111057f89b3790526ca72e893a3a751fe8929e2214f052ba82aef11206869ca3c6ba228288b4088f4689a15f0b45cae44a8c234be44ade7f89e0572759cff4794e49d1744d46cb) (br 64 (k 6 11 0x1969e8916fa224491d424d7469ac274ad9a90d2be229e84e91adf8e9e48ea225691f5bd0f3fc3bab557130a70d653912df55a225787d2bd5b051aea3) (br 70 (k 7 15 0x26d094752913653c144a4893891d2c2abca46a2a31d4b5054a4ba4a44da527fc151d92b7c478b95392254a14485136fa6a1bf3599a9242ce43d8f22e8c24495237c6f8ee792253a1e529224e22a4611bd0a06f42ae54e1e453c151f110d61acee2b8de1d51e1273b9ac7944d3a1dd2253b2c1e5294da0a3e88f1bc3ca529b44cc24883b2ac5724529424d6ad06f2b888c7d0f6b8faa3) (k 6 13 0x13d275be56cd50d22741050e42898f25d494ad48879484a7479171d28a86a3a514d74767a1e696224d626c893fe271109b2e47d47952538df2b52224512458ad32c8b05))))))
(br 159
(br 68 (k 6 14 0x12711aa4ce440dae28c71939ff11049a8e9b47c779388d4b5729d9fedf11f40dae7fadc4d92128c6d5ca7a7fb2cb696d29d5e5b67632d377f9214148528d732510d3a99691) (br 54 (br 146 (k 5 6 0x514a29458eca48ee24888878e83cc45294851ab9) (k 7 15 0x50c5324e99a3e87882c9c8b59d2d43e22a31475711f35e22ab9ec1af2d416228512664aaead0a9c9d6f24f4356d374ec969629dc0d174da560be37a769b2e63e4753b42d1f53b7c19287276df4cd218e864ae65acb)) (br 40 (k 6 11 0x11f1f89b2aca7111051f8a6ad1364389b47d26578b92bd3353b7c99a562a6930bc6b47e4e879214951d7fb2c57adc37d2d43c43c0d362b303358ff65842c734edbe99c74b98f90f4854b40dae7b) (br 33 (k 5 9 0x15714d3923ead23e4995e8b9fedf23a7fb2cb71034d90343cd626c734ee3e40dae1ad967b) (br 26 (k 6 13 0x81b5c43b2c1969bb0727438e60f243a431d1beabc152214e49d2c475564399649d6521415725794b4ed33415fe24e81addae5f) (br 19 (k 6 15 0x162a4a6c936f9965bc9cb595a5baae9293d88c7437c532b51a40996638fe32d5649ae4476b63fa66ff15a5babc1cc6b5bb5c4d888c75212e63e445ae1ad967b) (k 8 15 0x81c4429c7d35d1f8894cada9e9ba665387d29dac95d5c4b53d4d6233906b1f51f1f91f29ab48fa6e56d491dc912153626d334388ba069b29699c7d2626d5e40d3b4cc8fcacaf53b7c47d2b43d724348b24c2f1ac499171f5264e49d334ad1f8e93b7fb2c0f327489ae579fe81adc87a2e4ed5953e0642c9b43cff6588bc0d0b9b84ecae99ae5490aba5a7699a5b1d8f90f4854b40dae7b08f8fc5388a720fc5356849c7c771629b29dbe21c4994e81126c91fe99ac59629c915b88f9af1d1af051ae810a3486529d90343b24f619)))))))
(br 173
(br 54
(br 68 (k 5 6 0x1c4850b996c44cb0faacc1456622a08af58a0b25) (k 6 15 0x13343c44d4796a3a85a6e7fa3e47e6687c4455ab49ba3edf266cb0873a8ab1549b28d1a8289b4152725))
(br 47
(k 6 12 0x4450e3ca0a1e6728f2147f9364995e89b7c558d6b712788a1e7fb2c40c2499899a72889bf4b4ec6fc163e8785ba5aa0ce48fc444d90edf8992d43d4f52d13476067b)
(br 40
(br 68 (k 6 11 0x2bf395d4204b1234aa22711234fa4448d5ccb43c90a3096d43672ae8612165b351722a9369d9337f95f250b95188b4dc142c5464299709) (br 129 (k 4 5 0x223254b45bc4c92a231d) (br 132 (k 3 4 0x494854e4cb) (br 142 (k 2 2 0x2232d) (br 153 (k 3 7 0x3593a5cc4c873fcaf) (k 5 15 0x11f2724e54592c3c59c8b4e4b737d0f55d4f89a8e9da6e4dccb8589b35e3f2d))))))
(br 33 (k 7 12 0x4242de5b1314f47e26df4ec21c6b2bcb789ccd3711f44e6684bfc44cd7968cb84c2c4ed055051196a1a4ccaf92c3c2be4a96a3a89c0c84913226b13248d4465a4b4b12364a44d091be88a6a95a4aaf1366b9fe8495e1a5245737cff1fe89cce0a89) (br 26 (k 6 10 0x3251109121e52a09134dccb35e232d11aa090364c9484a071d2266b887359270525a46a221472d64909589099e8b12bc919287d154ff2e4d72460a89) (br 19 (k 5 11 0x113122ff14681b5c81a6c51abc1be4e8190528d7289a127f8a32ddae44cd75792289) (br 12 (k 7 12 0x611753a2e5590e55a5492547cf22272d4d51f3eb2496a131d0898b98fccd099a8cb4263a0d71396a0496a96a29266f86b32e67050ff5664a4290d589952e559888b12296d5f55d42451a130d4f45c9932d408b11160a89) (br 68 (k 7 15 0x47c9c90b132ba9cc450908fa8cab9aa524e8429f5095891a1c5922e51388cb42e5114265b3d11a648552456e234c96f82be72a1a969ac9d034b6230d055939fe849722c55e48c945a64e6faa249cb935c91969274b47dba92d52d0f546bea48b92466705) (k 7 12 0x4ed4f4dc6fa4b1f07d1ae2644d3b8f997332662bd492a65a92c3c6594692c2492a3b0311e166262463e4cd2587864ab325818912a65a1e49e90e26c9142c94a332e13a110932e163252d446067f8df2b4b735d118982dcd7134dccb9991335cff4263f852069da8a889fe89a128fa6610f294ed4723f41227119691351d0b4ec7fcce0b69)))))))))
(k 7 12 0x24d59204b728cc90ff44e7311207410b123652b88715859228c2aac68232ad4b031388cb490a12424c95061b3d12d588ff4a5092e51a2bcb93fc6b6483fd1a3ac9d2d88c94a199692a2232c48c951193aa2444d7a59271f4916f9133fc92ae491999273fcb935e4305)))))))
(br 130
(br 86
(br 138 (k 7 14 0x14d584df41c29b5b41d4f99834cce3eff03e8c23f9974d5adff3b11f7fc9c1e46da48521cb128c9320eaff0eac7548c72044cbfcd31313e558ae3fd6263a223fcc765a6c7f89f5991163abc47cd22a34d4c88f3c9191a595474c21f4c754945266ff31d6e1e6c211e79292992a622c3) (br 150 (k 7 12 0xbc9f51d1328995e61d24690c334da457a3a34ad261ca441d72948b32e52e2ce4e912525b9965c984488d2bc883a1693a4c8d2dc5190d4ed2eb12d283a05728521a479721725b9871f4450d49d0b49847c1c9753966a9) (br 84 (k 6 13 0x31dfe25d5e1b5865c8a29ff1f23d260c423a4c5d32cae538c2a8ccc2cd071b4eaa894f0f1114b96727) (br 147 (k 4 6 0x32d112452f4513e5b899495223fd62b3) (br 135 (k 3 6 0x1792e529429bf45) (k 6 15 0x18ea9ccc5996214d50e3e95a5288a2e9da26b920eaf22294bfc52e86ceaeab597b6a59153e9a6fa466745))))))
(br 62
(br 66 (k 7 15 0x499a4225465d13e8c8a35c822546b996ac49388fae55331e5a9e859d144b5554f54d0c8d2b931f022dcb353425c895c9962e566a998f2d248f29925a912d2265fe3fc9b28ea66391f1516e1e8a64f832a1a63c4c99a3eff2bd62a9) (k 6 11 0x264b90b34c9865ca452d1be65893d151d4853249e221feb319d07588ba57549535a56652d0bb2144aa42dd3f4b45d4455261))
(br 58 (k 7 14 0x41d4d252df0911727fa354d4f6668685c9628d4f50d87836a650d244b993a14c4932a484ba656e29a46a1a63a450b51032d7261a344897465c766610f11111598da44a164e222b310a48aa2894fc46afa2ec1e1ea91610856e3d91e173074c8b32c5be244e292c841746d1a5322aa9e9b55315) (br 54 (k 6 12 0x1af2db6a2a152873fcaf1a4d7a2b02b10b37f9366b8d2aca641ac4d22566910a34ca221323d90a519be912256630d520b37faa5960ab21125b6cb488932a6d1485105628d) (br 50 (k 7 13 0xc328ab9a68ff1a453ae54588932a90975b90761a4486a4e15b8fae450d4b838b9a6c4d3b12e9fc9c5e4695c4a9c457247a1ad796933132589225485b2d57429d72548a958a350da28466b24c952b8adcc7a8a2a85) (br 46 (k 7 15 0x1264d94eb90f66194e44512a924e3988924d53691842ccc390a44264c3488c224469265535129693889548c32d14e6388908724c8d2664a88a0eb917253b2c29d7235c914cadcc796812987a5ab92456e498a64fa24445724da9d528515315) (br 70 (k 7 14 0x2aa1ab10acda4acc1d3f92959a68d2b909928d2529d66494995c90743d2761a44a286fa923d9461cd3235c8153accc348d445b9722dd32a6a4b2d11e489324d93e539466585914e4dae4995984bae52926562266a2851845891230849edaff1a44b4794494eb90835894f45889072c420eb953acc7b42932a9) (br 134 (k 5 8 0x93a5a34a252924e495112065ab9179938b92265ab1112a9) (k 7 15 0x5155111315252168478b552488895a572132448815ce643117381544a91126b8815c8b1548b43a0d288a8210902b94a4a9172548b46a0b49f85a40ad2b99e834ae424e9321cb15c98e2d92cb4226872be5a12e518499376940cb54d29a4da1e455c8b1448d0a7a1a8b926d1249534794c892cb522a8a2a4d)))))))))
(br 86
(br 138
(br 97
(br 134 (k 4 8 0xa9514692759258d3525) (br 188 (k 5 12 0x13b25628ac92669a5bad6b08ff476229cb6c6ddd4a6a234b) (br 143 (k 6 10 0xa326d5b4ec58a828edd4a291d51509a6a9e92a734b29a9c883d949ace68a54d337f8a6b25078eb6c0f68b27499a696f13) (k 6 15 0x44cb74452b2570704cc4d4f26d1729f2b35895a9e6b14ca71a88e8896e3fd09928932660f8b29e495399b9454cd0f6d90f49d46a592b29ca341f3a8f))))
(br 87 (k 6 14 0x27c6da041e4290f519a2b1a87a6413689d14d62b9027fa6e36ca34788f2056607f9aa474d4961ac90d6266266dadc5362629a88b2546c7) (br 77 (k 7 14 0x814442da5b1d26a88a3a9f0ea2a9522ba64a32122758b1b4fa102791b41b5fe9728c7f9549d5988ca74ab2049ca22ff4263e86ac428d1e44e3e5150945d413fe1a212a2c349d23c3fbfe9a4348f53c9d3fcb8a9b450ff479676d1470992a22c90d613e559334d89946c708fbfc9d58a7a5189918f1f89af22833d44ca313a36ac61acb) (br 127 (br 52 (k 5 9 0xcb24cc7276559114c9264352eb10b13a8baa0a6a8e992db1074b9565493313) (br 42 (k 4 8 0x5896e3ea5c3e8f66da7431a769f23c99) (k 7 15 0xb2ac4c91b63ac44888ea54cd4648eb4d1023c875175328889d24c3926475589f42a4c91e696325b71d163090a6b251d1f4991d44f9624c8968a2cd4f44cdb52c9ca123eac4c99987d23e1e27ca92658e2d166274751b4a9a286da65110993c8dab13e91352cdb3263a126b1848dc2067a2ea260eab315c6b2a49724db624d62264a91e4fa41041d131d5625b9668b559522c47f4f91f1f52e52d264b))) (k 7 13 0x1411a4a946443437a469aa74f228c831b47234ac44ea044652da6a46535074e57fa09419ea645493d4c89d3cc746fa3a88c9c168ea3e90722edf4e66a26e5598e86ac69a0978690247cec7b32ca6a0e92d2d13648a34f63b09)))))
(br 146
(br 72 (k 5 7 0x25a9917232a346921449d329a89917255469e41ec972cd1aa3) (br 132 (k 7 12 0xa6a76c9192539162d0e4ab0b329d0a2a93661a3430cf28ea521c4acaa2b49e59246d2c48d073c8da5d0551a4652522a9724da159226cc346a8c11a8f50d6911cf640d2e1928e8aa792344f2bca359cf42153952cbe48cda0d25cc7c8321a9b4b91f83897234948ae5592e6926d66b1) (br 150 (k 4 8 0x53c8d184852173b0db271924cabc36a4ec3) (k 8 15 0x4a794a4184ca3c84ac914d64a1488862c0a3a7524e4d986b1302578c0a4f59474f2991623a87b12497648c34c8e22e52710f7f95e5b972db4f4a313e459264692e839075cac50a2c499214da1d4c91863a882991326499487a4e4d9723fd1a4cd0f2e562853cd1449d9247425d724dab2a2a3a61a4ec921e93972994ed442c529234997f851acc2cd0d58a7a5f4fe4e194751628d4a4995c9076195e30814ca48d50493ac50b39))))
(br 142 (br 58 (k 5 11 0xee5ca7aa9bab0a1b69eaa45c8b3549e68b3327a6db0a36d530313fa2c9c3c87946a7b09) (k 7 15 0x15149c4893254cb412e3d9ad07a586397228a5d2741d4624479275b60d68fa1a971ed07898911e5092a4a713f649329d2a851cfc510af2e532648a29720684c1c35acc4a245030aa36b7c3cc9c154921b469c0aa2265232d1469ec246a1029d244a929c548aa4893adb4f509092a89b632452d3d24a64815453a849ac8b451924ce8a9395212235a88b9292912a65a3247922e55a76a34f61335)) (br 154 (br 150 (br 88 (k 5 7 0x2e47d32a743f8ca4b8d25523420e6984886e157285) (k 7 15 0x4450b41c548559728d4448129ac91448313212444489528d2325ca06279109cac2a1ca62608313af913444c9a6a760d291559132e4a3670afa9a94b262655842a7313289072cd3f40dd42750748cb3899744688d25cca234c9428c31a8b325c7e234c9a68c99d89b2e4a22449d55a8c3e91a3248d428b8a8a42b245d4e922db)) (k 6 13 0x192bbab69f95f4fe7225c57acea3271ec5bd1f59c3c2bf4d53e26536869bab6599fe87864acc9cdbc9393c2450c42d361323)) (br 158 (k 5 9 0x4a454a12baa156519288d1464a5244e2254a1220445145412c51117284a350b2d) (k 8 15 0x2a28d0dbca8a08a294dd59258a224a4c94451b2d04ca32b14a4a9094a76c94448d5c8fa0c69da52b958a14469292344542a465b65222325752c45891b094ee5a1523090a13251995232db2d34548d284893c24a94e551ba93f4e72a4a551b29d40b19dc254143e3e9c93f95a224e49f8da4e9531113ac99391f435114cd2b49d072522cca7648b399329a68315a4265074e954852a6221f50d2ce77130a74292225d5217299324814e90749b6c2891a5348d42881444caa3226114972364e3484b9364c8fa6d5c986124c3328229b44ba0e558484ba0e36ae50942ac65b45))))))
(br 138
(br 142 (k 5 7 0x1e4870e2db16664c1c5595e59a0ea31565995264b2c57992df) (br 62 (k 7 13 0x17528c855840d546429be659521195998eff20e63abcc34c832aaa8ca64eb4d146247394c92726c51658eb4115220f19272592a563351664ca0e6f939525628108f619666582c56661a0f3347dfe25ab128e4f11) (k 8 15 0x5a45949461853962c32bcff32cb34cd345245958cd43fcaf29dbe44d96c91fe93c444c90ac4ac29286ba146515e61a669a32d3937d07186993a9021aeaf29cb12267fc1c4d95e53b7c93a265194ecb64858c1c58b7c0c992cb9a851c9c95b0e236d24a6f8b141cdf31e8210ecb37c2c672a4a326fa066a0a0e564aa31529909b5894653b2c4d95e53b7d920b28ccd4892642bca76fb270247c54bfd278895492939464a9272bca3299a68429e5192a489a4e4399549d5e61a64659be2bd274c9148c9325110737ccb589d68219d436726fd05020a3214799c952a4ac5711446fa066a2ccc709ca64a959962af1968726c47b0c32c7511535a5b2327888af29cb123f1114d2053623d5e53b7c4d94653b2d9345)))
(br 142
(br 78 (br 146 (k 7 13 0x2966f894d2c88d6494b6eba1469ea64492bad49e519c091f4ad0bbaccc3329f9931f99a2e95a0f4504da2b1a2875962519c0aea2e8a72ad0e37d459e883ae4af2adb62be83a7f4b5d4dbaec0c519561c4cb4b8ac9e44c9be65aa33d13246a8d6727) (br 154 (k 5 8 0x908972ceeab0b2c17566174499fb7c62443b26421245d654ab96c1c998a996a4f11) (k 7 15 0x4cd2740cdb172579864591a124aa2fa766dcb4194c983a9aa1c84586966fa0e4ceea90d4453642a89146f8cb4458599843952cb4464e25355909d489a0696a4e29b4b2cd3d44ca696721658ff47d4d1b73f14d89a7a6dacdbe24f3f11b4d2cd46234991d496a428fb0c484eaa8acc90b2e0f45))) (k 5 10 0x1032e5290a6acd46559722e4c96f96f092a41c4eb21))
(br 66 (k 7 15 0xb32722ce225a6527518e511968889caba96ae4ff1f4d7598a2a6a464b52eb1129599628113aa2a5a14e4fc252d9481e612b927503a6a72514188f29cae622275464453928d521394a4795ca749f28ca72a54d658a6a46a725c912a56e25a40a72b914593a1e7904a87a4636aa44b9530928d628d) (br 62 (k 6 13 0xab19475057cb4b96f996c92041b54d48d96b128c075548f34555535a6b122e8e229651cd5452c67228a51aa6228d) (br 58 (k 6 15 0x14d4d4c9145574f2488aab706a7b624a2ce436c947109a9e5729ca3ccb2069cc44908a911ab9325be25264c9c58c3d96207453fc58c9e229d) (br 54 (k 5 8 0x1455346514d28d11a28aa8d084ae529469454b4894a509588b4d145ccb62325) (br 50 (k 4 7 0x1063d912a918461a446395e649629d) (k 8 15 0x2227904215339424a6a13454b46a88cd453596479be197755854d12e51ce47b23c5c95e64b7ca2c466a9d13a2729d2a5514266b55064a6b092c4b8a23454e4f296844a9a94a353526a4b6229491406a448f6b946a6a4848ac914638ac53a14dac935348a394a35232519228cb3324cb408df32d350b76492228e53251124ba4aaf8c328cb7224afacd3f9ace444d72548f3114695448a5a3084964284b2444aa5112a88a04564a9aa0ae4b14444b5515c8d45357255962919049107b2357261952599553a15284cb46f8df21e7256481a8a766a5d))))))))))))))
  · exact (br 98
(br 131
(br 138
(k 7 14 0x14b40cdb0d22a8af44d92388c344d524ca3a9d09aa828f476de810816b8aca055e242812a63a47d84506265055f45d354e6622663b370d211a4aed269408aca0531216728c86d1256235c30c4d1d54aac3f952908da2a4972653723c9d61d4c54d13a78a14c9314b58692834a84b1324992a666ff)
(br 150
(br 78 (k 6 10 0x30cd744cff1866b929899ffa9186928774c993810876b9fe61935908ff1ddb61937f2648d89db44d966479962cd3223c9721c9961ae4264a94651630cbf1d) (br 84 (k 6 14 0x3fc476525c91db09fe9b81b26a352ab6d19c8447943466424f23a4de434b26ebf937678cb23d73131564e572265ff051867f8ab3086a5cb6c3b99eb1) (br 54 (k 5 9 0x2c4710e4589a440e52911642b48540c641a62627925909b612e558fa8558ae42bd2e4695ac9) (br 144 (k 4 7 0x1024cae4c9172a68e2928d740c454ca3291) (k 8 15 0x1330991bcfec6a6687e046d96245da48995e6ba633908194a6e226ad2bd1e265fe36c3547d050b3395ca442455a558ff245620ae8530d72648c45c8a29c8d238962459814e532132ff0855695e8f1864cae5223d13536d2b4b94f496728188b2649aa57334950a4912e4d9162e4cf4c88f27e81ca495a7e6da06b923b3727eff489547f89c9228fa0a9b30c4a9134bacc26d0aaf5c89b2b48d2659212eb91c55661)))))
(br 142 (k 5 10 0x1335d064ad228d84921a8a122e9a2527fa6eb0aa5593889d26e8b2853321) (br 146 (k 6 15 0x12a82ccd4b4fca79970f04ad2e279625a696819b482984aca75720ba30a7531649a5574cba7533212142448ca82855c921b69052c521184856b921619bd574855f66339) (br 166 (k 6 13 0x4cd594fd4b40c2e57d89ab33911954992588a2508622487b32d2230830ae49132d3a27531184b12876321) (k 7 15 0x48a335d2b298a9e4a52b4c61f3909d2c34f5c92b4cd8652d3f6b8baae6627fc8444d52878a95f4ba0cf89aea6daa50a27522b095aa587fcccad9fa0630c7d29eb91b7956056d13a274a933e525cafb13566722843ea62a92e49d184ac8ac8fa6d184916349dc49249b84ec15722e542ac85ca8505949937507d549222e53a28d842449d94959b0aa7390a9586da9c8c94e4fa98ec64335))))))
(br 101
(br 144 (k 8 15 0x32471166991663e9564d90d50ae45ca922346bcb5321347194a32911924652231132648b35c8511c5223d24a968b9162919f9354b50d918ff44d19599242652e308409863a86a0a551254cc999f8a218499285352052e123250f68bb485852b4ed3245c75174d50d918b93fd669d2324cd474b427c750d9fad262d533fd0d4ae624b50d4748bd3486cc485da52e2677135d352c25c9ff1d43646a91393095221d3258887388414c51a2a4993ec548c89b44c91275526484d893171f4a3ab2234a14666b254b492a5b995c8324912e69a389f45cc95fe6d) (br 130 (k 6 13 0xc28ba5ab94b8e2174ff4c8da45c8122d669d4c426c99988da4e4275728eccd2ea911d3fd529c8ff58899276c315) (br 88 (k 6 11 0x48d3126aa6a1ab30be28891599392e6632d08b96a1a3d0be1aad2289664910e4d913459545c9168c9b42ac8b434be27c9b36aa455a1a44d8e15299495ff15) (k 7 15 0x2172d5453945d1524e99a728aa2e7f9274352b3fd3327f174e436c550f4b03ec5696549742baa6a7e9aa1a874e88ba4699a1e7209d508da8707f4cd0ec98ad641f66a4c666938c94d41ed52949925c9323252f4d0d6b888713cfe6bc8c95cc4b39689189d9aa5c5f25a999ec5f66b4d2cd31436724643e91699aa44ea1a7fb2446a4e95a6486ce62b13))))
(br 86 (br 84 (br 130 (k 4 8 0x10f10dadcb41ee629f99e4bce463aa71527357) (br 46 (k 3 4 0x575394550d) (k 6 15 0x4c4ff30d1d454097a190633d1f7b186a0e34c79686d33e1e9988f31cff4362a93c4c43db75718e86a6e9491330db61289f39))) (k 7 15 0x4150d53525133899b6459623890212e63a9ab1104a1aaedb29a8c9194b9194a60693c4c4ca9f0548881264c930882a44db464c992cb436c64a33132c65a8516218e94a6e50559868c74a50d9ac4c89a4a87a6623d0d4a48112824a522ccd28c933272172d35c1440a1a6192e63ac48990d98986db48ce42aa626195e11e63a6426cc389a84b1a6ac22c64b15)) (br 76 (br 142 (k 1 1 0x105) (br 161 (k 5 9 0x103206a7c4d1927e486628791359c142c46b488c70d6a5a0a911865a2cd3a2448f4dcc72764325) (k 8 15 0x1ca47132274b232859ad470f644d664bb6c5ad7f918c74b966b10d74ba7e486621478793e9159c1423c9d4dd86988a091ec72753789c547f8de4c4b3829235d46388a8ccb5623585c922cf1222971f4da6e4dcb923cc7a7937576e7312ce421ff2d4e4c7429811fe9398f514e426d0f3998e2cdfe612b2348fa4930e2a25c439b72324e9d9feb308361c553b251232cd6553d295062685a3208d5051921449589b7392332d2629f966b8c8491a7e59a764a4c435d5b4ba7e98ce60b572328f9314ee46166b1a38b94c5b613b1311e4eb0e2a18e2c52230cb496a7431d225c8922cd3b2113a61c564b4d))) (k 8 15 0x174950f62fa9a599a41a4b9a88b94665a49d0f9c8d643a44167192e523210ee9ca52712324391922d4d25d3a90a843491a37916c902f35d4b4e8ea3e9220b34e8ea3e8720f5194b522b99084c4cf5cc8542389b41a48b648e2368fb150c252cdb5b531968ff49cd72bd318a84a91a4b9564d94da58ab6dcb416d0f31cc29d5c8e22e5191bc5ca332d119968de8710f394887d24f192323ece48b0929cc556285)))))
(br 101
(br 144 (br 138 (k 5 11 0x44c2646fb5a9ebaa0e2d6995a8b3d653192bfc98a4f5316b0d) (k 7 15 0xb9474ae93f8e8b0c76aa2ab3d2250753509ba994554cb0d1314cac2208fa2649d213614a67a2463ead259d85298ea1ab501a2a49d1ab124a4a92749216a5488449b0cd41371f4ad0b21e76b68aea96b9a7883a75ae23f3b45ca3cfcb39393f2cd0742dfe988991948f434a32756a184691947d2d61325)) (br 137 (k 5 11 0x86a3e99ad486c9c2766a4d50a5acb49ea5a4cd0b9ac2413b3515c7359ede95a1a53cb57fa0f15) (br 81 (k 7 14 0x45450d1d7fa1a40c249d0863f8ce478771bc5723c9d21a278aa62838854548f4ba6cada661fe6d41d3a2b8fe8703792e438fe6114d0a1bc55185020aa4d8d6854c8aed953d1940c22cd750a2b46252c93254750d45c3f8d7358486d1853ab9) (br 67 (k 6 15 0x107435174d475249762d88f998ff091664793e6d20e5a64e22e5a9d11e8392e4349d23ed241cfe23a9d99c5498a666b844a764e848ff5991543509478891131541d091ed36b5) (k 6 13 0xda548452a4652d7024110aa88415ad645490b311525a9f4a9a2e86c2423e1e166479364ea14759689784ae44589722d5a4090a479325a93a9f8ff424839fe56d2e5a3fcd71ce2a6b)))))
(br 131
(br 138
(k 6 10 0x113146872cc50a3caf09b23e6e57ab4206122f89b17d1ea790f5314644d366d88fd4d332ed6626cbb50bfc9d15e5b8b5ccc7b52c9b4794b44dfed7)
(br 90
(k 6 10 0x42c7b2427f93a9b13a8713654a3c57521478fa4dabc4dc8f54e126b9fe21249214d74c66a1f4af35cff92a3ab3)
(br 84
(k 4 7 0x7503584a628ecd485b5c36e6aad)
(br 78 (k 6 12 0x6bc9535089d3cdf2d40d2112d40cdf41106229af330a32dc975c8d74191228d214d985170499285cc951d156429904535cff92a3aa0a2ea1) (br 144 (k 6 8 0xa59b6972ec6b8a1554ea26ca39a85cd3cd7216ff929844263a4a8a14266a5512e5d95e28546176654b5326d) (br 66 (br 174 (k 6 13 0x23ceaa310f519b6ad2542e4be15a8f8d62cc24ea2da7e81a1e9b067ae6128e8894786d4fd337facc4392ad7) (br 180 (k 4 7 0x2066dc953d1094aa7a2b5b64953f519af2d) (br 186 (k 5 9 0x43c2490230a534125733494226b91f5364b8a9a6ab951892a8d3d44d5a2ed2b09) (br 192 (k 4 8 0xbf35212a795a9fa569acb51d) (k 7 15 0x9b9fe94924585729b9fe4d6522ea7a61252a9a6e7f91e1e8fa4a85992adb4946dd35174f51d0af2fcd5726b9354b53d27b132555b0926a52e4a8e85995adb96ac6474d79fa66172569fd5781e64248ad4f4c38d))))) (k 7 15 0xa32b47d55499099dd46dcb4ea8e8b723caf2fa9b092a317dc511e94ec41a91b9d1763695e4b9474d12e3f84dd754b25d46ad9a8999245b9fc3aa8cbb4a828eea57d2ca59b6972ed0327a7f8a39bd7481cb4234c2968c42b4b73f976578f64b09)))))))
(br 146
(br 90 (k 6 10 0x872bcd8b2e4ac8c919445f4fc84c544a90e90cc425489399fe479212b298a137d213154c83a92a9b21d46b3) (br 78 (k 7 14 0x23c4ba554b21c852d28aa43590d216db481c740fd211ed2e57899a5a90a5c29535232a224a4299478d70b69686e9525a6b207215b88323d46b912e44a2a4590f4854d48d1522d1e21e96ae48f3d9469b1ae185234554610f3349d214551ea1) (br 66 (k 7 12 0x14b8fa068cae49fa1e85a3eff2473b1469ea972727aa592ad7146baa97311fe9b8e6479b15194b4f42cd364cb6c8fb62cba8d724a887255ae4cc3fcd21689657972a34f49556c244395e14699acd1f53dfe2b8ff15a81c25319b8e6639af15) (k 8 15 0xb92bcd714d5c9fe4da7e6b8a6df5669928c8198e49d1e5b927519035684c9144c9ae651a426c871a546751426ba347d0692e5469eab6ba2cc67a846796699166a30be9b99e25566ad0994d9ae598d25b87fa8cea3e82ccea32a8d5a61ba8a12ccaf176991ae59984ad2dc7b091723a91a3e861174451a4751664f89925d72309f41d45c985469e87aad15a3fa56132d0ff4c84dd655a509ae21a3da06a1166990a35096e6135c4d8d20d2a34f4c2ad15a5b8c4439b63d84a6315))))
(br 91 (br 161 (k 6 14 0x9096a411219da1a5d16a4ea54a322651e2c898a34851f44e764b03fa551328cf76b12a5196c4e96a2dd6c48d874fd214cd13b58af4fcff2d6b66b09d1846b5ca425495e5acacbb) (br 176 (k 5 9 0x44d4d0c32142456d3b53646534f62d512d721254ab44f50a25612b3) (br 181 (k 6 14 0xb9075224235cc834ab5d2b2cc35c8f2cd2a4f14f55e469f8ff99a56859ac99927434a940d09ab96b132565c96721166a3) (k 8 15 0x89a1244dae59a149192e50896a145559a3a990bb849323e881a2c4e90a54ced5b6b88ec55210959dc25662272d25721425734d09584a7a8a952ad2ba8aa4222c571ad0b2ee125ae74b3a2a4e96a55e26265092d6422e4af51e4c4e95b44d316b8a3275095c95a44d09485664f41fe8596a2a84c4ca326a8a96721a6e244e96a8a8b35367a424b5ac8d621357898b92cd092d6422ccaf51dfc255ae41a5659ab2424d62cd374acbb9092b4f51d4362640c56a2c4ea269e9535b12d4857257cacbba68ada16b92cd4775)))) (br 86 (k 8 15 0x28c551734d2664492e30916750b3d3d430962644c9e1bc8b518a1dd5b69e8b922c9b4aa149ba4e097a1a8d1396a7a0a1dd5472d4f51342835a6219e434d77521e99d6441a6c4c4650fa6cf491a1e989772c74f51d332671743e9aa329652e8643d27aca7b579a8811664912e7f134754ac241472d29a84cf4ea29a0c34d1d612a8c4ca39a8a336d0aa91164ca82136c723c8b93552e468fa829ec3612425132128f9d8c744c8f8e8999aca7aba3f93284a6ca7aba8497c91c35fe31c8f4355f15) (k 7 12 0xa63b90f255367fad44b4d64aa144c92b212eaa6a6a4c91d4d50a5a92a35c2499a9e0eb3d4750d21e9198f3584835a14654c835a14754a935256421ed3f45d232653ab90a6a42a0a7a7547535256124e932a1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, true), (144, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, true), (101, false), (83, false), (98, false), (89, true), (144, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 1 := hmem (84, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, true), (106, false), (112, false), (108, false), (104, false), (94, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
