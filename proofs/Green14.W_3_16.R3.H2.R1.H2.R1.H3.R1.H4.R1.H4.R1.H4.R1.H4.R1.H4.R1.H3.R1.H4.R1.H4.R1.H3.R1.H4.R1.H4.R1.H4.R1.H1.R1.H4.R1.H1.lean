import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1` into 2 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 1), (150, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 1), (150, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 1), (85, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 1), (85, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have hb11 : c 132 = 0 := hmem (132, 0) (by decide)
  rcases two (c 130) with hw130_0 | hw130_0
  ·
    exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 110) with hw110_1 | hw110_1
    ·
      exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 90) with hw90_2 | hw90_2
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 95) with hw95_3 | hw95_3
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 140) with hw140_4 | hw140_4
          ·
            exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 145) with hw145_5 | hw145_5
            ·
              rcases two (c 80) with hw80_6 | hw80_6
              ·
                exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4, hw145_5, hw80_6]⟩ hp hq hsym hr hb
              ·
                rcases two (c 85) with hw85_7 | hw85_7
                ·
                  exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 1), (85, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4, hw145_5, hw80_6, hw85_7]⟩ hp hq hsym hr hb
                ·
                  exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 0), (80, 1), (85, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4, hw145_5, hw80_6, hw85_7]⟩ hp hq hsym hr hb
            ·
              rcases two (c 150) with hw150_6 | hw150_6
              ·
                exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 1), (150, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4, hw145_5, hw150_6]⟩ hp hq hsym hr hb
              ·
                exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 0), (130, 1), (110, 1), (90, 1), (95, 1), (140, 1), (145, 1), (150, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw130_0, hw110_1, hw90_2, hw95_3, hw140_4, hw145_5, hw150_6]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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
    ClosedState 116 238 (0x840080000020000000000000000000000, 0x433c762000000000000000000000000000) ∧
    ClosedState 116 238 (0x80840080000000000000000000000000000, 0x433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x1000840080000000080000000000000000000, 0x8433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x20000840080000000000000000000000000000, 0x108433c762000420000000000000000000000) ∧
    ClosedState 116 238 (0x840080000000000000000000000000000, 0x2108433c762000420000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 149
(br 108
(br 152 (k 7 14 0x17b234550b50426d622a695524a752a82454b72950b708e128a70a94a7b09cc85a3d1d11597a1e2a2af2944aa6e464ce164f48314b0fa092f20cbf8eb544ccdfc785f94e97a4f424ccd35b97521f3d0a76fac4bf91ca46a9c29792f2c49524e524bc952c458a96df30e46858c337e3ab9) (br 142 (k 6 11 0x296b951457d6b69a7e4dcb9514df496974927eb1ca5410bb52cd34969257541496530527e39aaea59be5a576bf) (br 112 (k 6 12 0x39afc39e7d1f0bf355174b2524093a6acfc22b631ad334fe7a4548f1ccd55f89cac317455252960a97abc4e5298f90b26e7e4789ca2b3d59d5e48ca714f1f97b4c2949f30cd59ea965ad7edf) (br 107 (k 6 11 0x1415452a38b16810e24ab169d09ed260ab2aa2a6a8292d142ed054be4a5255a494a12b67a13e8134e4fa4d2b290c382a9a5e94ab9) (br 157 (k 6 13 0x24729052ae3512ddaa54561a68a9c3d63a090f2de5230ca564cf46f8bb3254a4893d495864e5254a572b11766298245d72585395287358d6e506d7051761acb9172a72ee1e4567f2f) (k 7 15 0x13d494b7314a4d8ca0e2c5263f77081b894260aa22cec52b4a14953ddc93d414862fd6741492cf6ee41482cf6c2af162829054bd5e9121637d4a9b09ea0ca750aaa2525ed1450afd2fa494154491ca52a254a762897a528a929a2cf555252a0a72c5b693392b0c6f85ae0a4094a5ec5c14b052f4b18bce52d5448b9265bca49c93d94c8c9cc2c5ec968ab9))))))
(br 112
(br 111 (k 6 12 0x1212432911d295355f93b535359ea431507f9ad16264ab26c3892a65a2e3e99b062552254ac4558ad1ae8a2931f475154aa969d135484b1ac5a6548b15c9965ea96a7) (br 105 (k 7 12 0x1318a8cfcbd6397123495179e844b55178a8d545e52a704fc5b3e2bb6b29481438d99cd39574de575814553927f2157abe2bd1f0b22ac7a724567ea5ccca5a728a949254b95a99f5dd87538a599c61e968a83e398ce6f1dca78ba671f) (br 87 (k 6 15 0x1639e8273b350e2e90cf6ae4e6a2a71ac9fa5254a4c6197a6aa742a52648525538d52f53b330c9548bfd767e24ac12e4c935ce635e722bb3d4e6af0b26215294b04bd2fcd74a8d7325424ce4b15) (k 7 14 0x15f4bcbf30e4dc7c7f86f3fd2616927b04b52f4cb3fd4e4a53b8f85755f98a929eb04bd2fe173f23e14f1547e7f6327e5f91f570c99f8372833f55d824885b926bf27e6f2a71f152ff45807d4e3be7d8723f3f0e69cbfc9f4e8bf13e649fe47e7eab97e735a88f9fe8b23e4f9fe9d278c1244b51729d1fe8fa965fa2cb64555d0cb2d4c1828cb2d69a9ac7c4d46f6096abf1825fa7ccf33))))
(br 100
(k 7 14 0x25e549830f18a53abc18aa0c3c94c951547e5e15e3c98329545419e9633b05791eaf94e4248541a597e285252b5820c134e7f292532197c742669734caf948af4ccbf85a2a25cb9172af49b5c9ca9a5ce92304d718a92a16504b9316a62bca99e9625de1d371829cc7e660f6418c143899e7cc14f94e2c70ebb099aee428eabec64cd0b2c4c114e85abe7eff)
(br 96
(br 105 (k 5 8 0x4d4b75ac4a5054d66248e42b92528a88f416165da3f1d1178fa665da16d7) (br 106 (k 6 15 0x2e53d4ecd74742aeaaabd1d3fd4e5a89520cb9ae8bb55ed64a6673115e5c897ae4c594d44979754f52f94d2487a2e12b0f645496b9fe8ed044fdfe42cff4bd239889fc2cb5455295063b21) (k 6 12 0x2965dc745153b94a3a82a42b9176ff16a9ea2a85a66216b55749fc951713f4a9535fcce52173294151d909332533d42e82d727eb191f3fc8f9989722ad78795ec30a98e9055c9fec5)))
(br 106 (br 144 (k 6 14 0x47426e626b85ac2e3aa923a794a46289350a64999be5ed934cd7627e85a677916ec516f3d13240b42a6d4662bb8525769fbfec62e2bb16b0b4a63a16a99aedaeb90fa3c94a948df3fd7758d72b1) (br 92 (br 164 (k 3 5 0x1bf1f4cd0b16f29) (br 168 (k 4 7 0x6f95e2a96a4bcff48d0b1e94b37c6fa563b31) (k 6 15 0x13b474829c4a12c45aaba6fa465745753253aec8525ca5ad4a9162df4fe3e176a72d491d7458b7e522a7054a6664fe1731))) (k 5 7 0xaf292b6b5c6f9265bc7437d4198a6e1bea9529feb1))) (k 7 14 0x32cbb34cdf0af37e528fa1653ae409561cc498ae5213fdbe5d93169ac448854a04bd4149111d5a97731545395ca4204cbfd1d90a7aa291d2f52ab96f8913fc27abcaa32398a2e7fa82283233065cdf4ff9484b92254bfe42df5884da5255cc44f5024e56248ac2a8a5a42c99ac4bd266b5c15299890552d218eae5a6c5))))))
(br 133
(br 159
(br 100 (k 6 11 0xff4753b2bcbf14690894a434f5c8b9146af9d89eca52d173217f9c3712420829aaf34f1a657947295c9214551f4a5c214657c852d4a5fe315559de1c3fce1a495a16a8ab867ac1) (k 8 15 0x9c922525312863a4751f56b842b5c2b111d225c2b905cd25318e95a17228efe9f06f4f4b194a3ead145a495a23f292e4ab98c75c2c12fc5193a112b6c7582146e15494a10e51b84a95684f92256b85623fd6a385722dca319c972e57acb11d2e4bd4b91d294af1228eae5a6c523e96a2e8e9315152d0a6a29831d9b8569c24f9635924c8e936b7126522aa950e24ab14a1408c14e53a4749f4e49cca48e8b19c86f27d471711da790620b4f9cb4c8babc57dac54ccd72d91c26c9696744d0d9c290526cc450b3a55994366627d2524c95212e62951564aa24908f26cab25f913790c1989b36d1b355242949b2c50d924cb529c629b23d20d2e314a93993b57ae63ad5))
(br 105
(br 154
(k 6 12 0xb9504b104baedfe56844b1ebf9bcff47dae5c8b94863ac11828eaaad52421477109e6791e535c9828e92152daec9)
(br 139
(br 143 (k 4 6 0x61d4528a35e729ed2c9ca8acfa7b4f27b53) (k 7 15 0x11d5dd534cc9ca5225666d72664cede4e726272b7b851d2b29ed16ae5166eaf6fc92a7a9be7c5ad4557a3ab3a6e6be3ca9dfca0858ab36f6ad539ca8a9ea6ecf85163b395053d486974f09bd3d722e555a285cc952915f334ddc264c64d2d378eb3d5f))
(br 144
(br 143 (br 169 (k 2 2 0x4c529) (k 5 15 0xff53d77094b24e12e4c59caa29ea5b7b59d7367d931ab4b)) (k 7 15 0x2738755c5c97348c489ae2de73870bb4e50e1ab614b963575ddfe38420d497f97260b2464d545c8a564b5cde3251e123a7dc49535d5e4e4bb2e4c967ccd5f0c93851d23a876799f479ae23b311d4c94f42e662a4a73615069f4b))
(br 164 (br 143 (k 5 12 0x2bb294f52d4e56f59db767d9306f929165396ad1931325394f69eaed2ca2a9f53) (br 165 (k 6 15 0x53ca291d2eeafb5d455c69ebcce44eaa655d053d08fa799f371821bccf8ecc53323b2d14a6b99315) (k 5 11 0x2b264ae6aaa0a159b3b5cc92ed0594ccc6b98264c541af2999cb51d))) (br 169 (br 143 (k 3 4 0xaab27450d798a7b4b) (k 7 15 0x1592b2a2a7ac8aaa82ce551282555519ea8a58579554a2cf673232ee6bd2c92a66aa94b2ae73372b29eace2b4671fe4799fb720d5518792ce6664e66ec99b35dcada59af31056672e13047094a60b2666a5c5448d372ae7264931b89af29)) (k 4 9 0x2668fabe9b942a359ca0d2d05))))))
(br 153
(br 107 (br 139 (k 5 9 0x4f56b5dd9f2aa2855e5ddbc3789e92b67399765253d45b3c61d1667d5ebf19ecf8e69f) (br 144 (k 6 12 0xa12629eb0433daa52ae44c5825caf47f97a6097e2aab7aaeff27caaa974f4b8972fcce152acb3c9f3fce64f5252e55ee112e494b957952c9) (k 6 15 0x4a46c992aa9571926a90f5919e43d9cb399ebf94a829ca7a2ce5fca65a304c9252d98ad2417f294f5825ca7264cd425c7357582649b2aaa962b2b396f5fe1e5353))) (br 100 (k 7 15 0xb92a66a972af1464896a5497aff1465299cbb149acaea90a7a17590a7aaf2ecb128d7214635a7aaf9d8509732115ea0aa35322b497f8a11f4ad2e5c3710bb5c9aa28ca92bcbb7f8ff4eca4ae4a9a9236a2e90a2ae1b88f453d7622a28642a3575492edfe1e55119c737094a532429e89097b251f4ad2fdc2384a148851abe76292a996a5ec94a117e58ab5fec1) (br 170 (k 5 10 0x15357a92d915f2112345d494859e1cd9645daa5fb84ff) (k 7 15 0x6294217a9198b64cb3545085a99e509b2811cd3e559aae11b25799e304a32bd3eb91726abfc4a52345c45d82bf2f5c26284bb84a5659b2ad0a48cf53d732115e5fca5aa33ca56594959c5797f176caec276a2a635345c57aa3496c96a24a56972cf2fcbd7082fd5e98b64b9484b16289d5459739))))
(br 165
(br 81 (k 7 13 0x15a6f17456d652308f27d7a5b84f9231754d7213f4913f175db6460afc4e88ea46e1568e15496a2748158a6a9097acf09bc95414e51548d21709222b587528c1284ad8e8851b4a54b4795d5875c572c9) (br 93 (k 6 11 0xb933c25b215c9624c5825fb54c524aa7a8221c2c5729733c9f2fe2e4dcd55e937516bad9053155875d572c9) (br 57 (k 6 11 0x2759ee135c96aa68bb64b731457daec119270abe32464b5d4f4f91d38539324495825c9c2649b2d727cde182d7314d529e3e97) (br 51 (k 5 9 0xfaa9156b570b3c708e147642d531492a3a4591f13cbf6b86b9163ecc4e16a98ac11aac9) (br 39 (k 6 10 0x354c53244d63a9c992b91c2911aa871216a9722f53a21f3e2e4655149d575538f8b92753ed71354863a33d4faaa723853551553355ae8b) (k 8 15 0x167152379637f47c5b94e2ad373549d5f87eafa9e3659e4e4ad47e7cb09174d68a5597f57ea635cd96ae1c2f59e629aa6086aaa66f11daf571924953554dae15ac12dcd93146bb54c9a788eb54c52b4c9df8b915ac131445e3ad532412d825c99214c771fb5c4386bd3d175752154eda35cca539bc43896306765d4d954dae2f8f84e9565cb045c93ad9314c94f86a992e11543663a64ae43269e911aa64a6d1e97))))))
(br 91 (k 0 0 0x0) (br 171 (br 93 (k 5 10 0x18ac12e53922ed90d7314d56097217294c5db2954f45c9feb127253e862be2f21) (br 69 (k 4 7 0x1c235cd5316b2908e14867aaf) (k 8 15 0x27cff22eaf09092c3b11c5388e35e4d5e2b07b11d5e22e45ca74dc8711c6b15abf26371215793554e76a7a929bdec53d4190abaa4a6a969355263a27c8f26c908d6af8b95357caf64e764f5459b90c9ba4a2bd3b53d494def648537125accef264f24258870cf4579af212c486247534d549486f66709b21d4348d8f8e9294e52548dc26ba76324c54f92147495479fe324e12948733cb9524c535c6798a8eaaa6ba5464a72aa9af3d18a5fd825054f6bc855e73))) (br 183 (k 7 15 0x5ac33e42a795d4863f43121a7c8d1709cc84b5a87498fa2f5f2928b97f3726aa297ba99294d52d48c2556aa086e4c8fa35c7d0dc565dc86864d5454e49c839b57414e643538b8305598ea5a94d244aa8b174d66eaf1438fa468b8d745ebe325232c5fe48496a461cd410dc7d264bb90d0c4e545a7c5d5e972be47d926797e7f8a1a2ed92a65ca46a1a6ec922e4ca425a97a64b3d5ea3) (k 5 10 0x2434f64d735ac3fe9f670d5364c94e69296a6b3b2929acdd23))))))))
(br 145
(br 144
(br 148 (k 5 12 0x2669bbfc64b0c5d862d9e9b4cccb2eece5c6a25bae46f992c29aaa11a66f9773d) (br 158 (k 6 9 0x284b5324c10af6490628576b930c555aa15db1aed3364bfc2edaa60cc4113695e6aa2d5559c992e1) (k 8 15 0x109294ff09b29632993048bae576d52d425ea1c642dae576c9172e112f538972bcdf4989b9bebda5ea5d457626e97bfcc32c731cb98717654d8d4bc691d59c2bd2f5ed76aea966fd44b7c18b723b51bc857b254b0af64aeccb0b1a8a72dfb7b14356628c9722bd8a23a57b1462b245cb86a2354c93871a4c45d996b9193191be65b1706176b92255531519bc84d9be65976b926e9cc66cacf13a628b94dcb694e9b8df4193e649aed65e5195ec9119c67a0c41d8d394593111aff2e4629826489babcff295aa5f4a15ce6c5cafa53dffbb1593fea2aaa9b7b5d864d3d391826acc464c24e1a585d946cf1bc53d7651a7c61b7d9733)))
(br 139
(br 165 (k 6 10 0x2b29294ed92b2929252fa92d153b9c992b93046495a29cb99c85ece4c95564a4f66ae10a321cb15c92ab6aaa5b55b09) (k 8 15 0x57ccc9734c5f8d6df1525898264820537569933d495c24cc9aa6e8b16c7b849736b0df1be3799237bb95727d0e37c9759d57618d32a69ecb16f15c8719c6f10a9cabda6398cba3ed34591f4b8af58d46109b786e57b4c97c5a6c92ad627ad92f4d517eaca7aaf26c9eab2b9a284fadeb919bb7abc57d8e9e29caf27cdf0ad6792e4f9436fac4589ad591634fa1c679bea333e579bebf84aecb5983c38b93867ad59511be4e5771fb199f555672ceb9a3e4f55547f3e6f98c471724f84e1787e238ae67d0e538cb314de47e5e662eaacd4431cceaf3b))
(br 154
(br 112 (k 7 14 0x1555c5392e4a585cb4caf4d9962e5614c6a2cb89d3571a26f254c4b9bcb3c2e3095e559aaa72648ff568ff928c95cccc60a8a61cbf3059214cbf5167329272555252b539324b9999a71f13337d4b5a4a94a55a2aa5cccd0634d3352d933d) (k 7 15 0x53a3e19ecb94ae4ad285552528f97331504274bb29cbf929866f99e16251ace5fca6630911d17687aaab12a309988424af67cc6822ed3d94b54699295453d988cb5ca3aa095e2e492a632984853c3d33618c6ca4bd6ab04058b3cbd84d4d614dc5c4533061261a77295064a143094e6aa47d294dd5a1625da6709564b88b192ca429851d670f615ca7ac9))
(br 169
(br 101 (k 6 13 0x11f33c67a9e7fa3ea30cebaeac519ff871fecddbc1931f6193e6ae9ec5a5d57212378c57fa3ed309122c9ea0c588f27728c9770852ac4ff2e58adf037b189f33d0f4b) (br 165 (k 6 14 0x1cdb26acc539304c9064a67594f5415458d5564a9886fc9672e126247efe50845ecc9b62d7792931495414cd514ac2425f3315d1f24c961a6cf24d36b9) (br 77 (br 73 (k 2 2 0x43d8b) (k 7 15 0x29ed328c379877b1b29eaa2abdac1bc776992f2d8e6245165bd875ed46425458790fdd8b1abd872130fc58beaa36f58d8755c8bb5b3cab8c3ad6d31a6a3b795c678b5b4ede5ed2e25eaf970a2a7b7b6994587ad71f)) (k 7 15 0x27aff6f214159496deaed5571999cc3fcaf99b0ebda5c5bd5daa987bf8971dd5a29f254dd92d32df57048abb550ff69ab666465654f43650938552aea44adb18cf6f8495b269ccccf878b0906aa9554e64ab6b8e9bccc979fe6fe5c619b26f98a5709ccf5c284b3c94a5e9e9ff1fbd8cf2bc8ca4a915fc6c899bfd4f699be8fab41fe976dd5d999a66fd56d68b))))
(br 148 (k 5 13 0x504b1ade99aae9da72a08e16ad9c356822569b75514628f238516ba9b359136bf) (br 143 (k 5 9 0x14352c9894260a33451828f0cb6994b6f8d932d46b93fcd5) (br 153 (k 5 12 0x16728d4b5ccc4a1304c928ae15042e4ff4deb2b3a8a5fa5f3917319) (k 6 15 0x81354b9b599e0991bd5e1b8b687946cf4d9976f29c4be6e1b32f52e8a6a9febb1964dc8160cd52e5b2c52323655a509725058b65))))))))
(br 153
(br 154
(br 112 (br 170 (k 6 15 0x37ca999ea94a95b592a69d9ff49544c94e42c6b2a89533fe922ae7220593254248fcbc13a539630966465d652a13955bfe4b212fab09ab17) (k 6 13 0xb129d094851f4545857228359425b52e67a47d29a4a4ad72525c64a5c541b0a44ac88992a2e49652ad2a628d7294b24a594b5cd7959e4a569672fd2f47e9227767566c339)) (k 8 15 0xff554645815853a4494e274a790ae458572aaa42b15044e4bb35c6b97e61e6d7192a865c469a85414b517a4c241bcbb27d0f84a76a29715c8bd4b517212ac9725ec844a8bb518c3ae696a36b25fa43292e25ed05ae4a5095148a95625c875dbfcb969b0412d5f576419fe6bae47fcf55590a9214f87a42b95265250d49254a4a1f5584b542d65d94c5d89c90cbd7232d6b618544c194aa6545715cc9543284ad2a73d556122e34942427f7192a93290afa4a12c19d8678d6812e4d54a493455aec9))
(br 144
(br 93 (br 107 (k 5 10 0x1414a49e9311f50930692659174a572d52d4529febd) (k 7 15 0x18b29a33e0a492535149434e81295aa6497aa0ab2a689d292d597a53091496d5aa29ab9648c9426534f1729e8a149492a932f24a50b05923258a29f2f18ba7b2e8faaeb5a5c97abda634dbeff1517fa9b31)) (br 100 (k 6 10 0x15e60bfce14242e4a4bfe5e224a1584c55c6524bcd3b59ec6b869ae4d5978d7a9a9aa0d2c35ce130e2e30652cb) (br 107 (k 6 12 0x4943552f53559258cbadf2f33ea649a834b22a1c29d56515534d54599f7b0d325d7a5496a5c88b2e4972d5aaab27e678b790f1f1bc9f33c938b86aa5ab928652cb) (k 8 15 0x92b854f1c2a94c4b6a63494646096e6998667c241535961a627f96a848c55c9821092a52b5505791655b04d37fc95c29105589d4df3ee1424275c2679be5eb0d4f182af3feaa832520d52fcd6629beff45ed65dd4f506963fcdf5586f9478b53d969f0836a97e6197a6294624515699151cc8519e609aaa91c26ad746999e6a982834594f33c9f99f4129e67ca49f65d8c4c5c25ca964a54145d964c4af2dd8b39))))
(br 139
(br 107 (k 7 14 0xaf08b4f4d34569238515b6881c8dacacb36b594a5e96a2045d295aabb0d52b6922b46aa8a4d6467a2ed421499eb84ac97b093552b4b05eb64e13068a33ea62f5192ecc14e8e1325ab3b11639857179261f90e224d322c6b24cde28c70a559e9f93ecb1a65195e2be7619c931dc6ac7ccf2bd76b917aab) (br 112 (k 7 13 0x15362ca9dbc9d355370a952509aa93e13ecb4ee72b1992a10aecf549aaa52b1a24a4a12213554f955cd8d52771a5559b11533eab3b419414552255509544aad056d526c694a541464ab3c894082a612a0a7b5566d634e53a58caf9ba52ad17730caf4ee724eec694992b9) (k 8 15 0x5dc8f1cee22eec69cb64d51b250af4294b141519b899b94b1a564871ce72648566ce50aa2bbb1ae45d8b1b52aa96129736e5b76bb1b2509525c57260dae8aaf1b2679aa60862a7e67d4cb0a5e8f27a5b5412d65ed56484f977192a32d4f482962416b3390b59cab2aea9a96a7a25eb5a4b25721ab192f415e9511d761da724193937c23aed7253b64a98bb2bdaa5cb254b3b18a5a972608acafa566733b6c8cb64b0c56672c7ade37a7e2bda609f58a525eb2d826197e2e59e23256dc44bcbf5db02b7d8db226e94ab4a12a69b91f1914a4f56ab96489f92e57a7c96a8aa494b254a52c572bb0b152d0237afb5512f2fccb8cb25ab09)))
(br 164
(br 148
(br 93 (k 4 7 0xc93fccdaf69dddcac95928e76565ae7f97f61) (br 85 (k 3 5 0x8cab4d743d61) (br 101 (k 5 11 0x37627f06b3b04d532443d826a9926b38469a1c5e97270a8d05) (k 7 15 0x15d192b89ae97171649cc495926a99f1920adf25e82c3c5496a609aa21cc36496e7fc5429ccf4a8d933e5e8282c2c2d9354c1386b25b851a24d933d927f86c68c59585b2365826a9c237ce1be8d52d525455927f8ec6984eeeeb0c3cad6c96a49515649aa709ec16a8ab24bbb64e137cd59d9ac30d452b467cedb26a9c28b))))
(br 138 (k 6 13 0x16b6ed3152c6c96a61d9229eaf30ccb608a0cf4a0a1d4b6a93a558a5b64a12a4c135539a2ced4d09fa3ec3a7b3b5ac9eaed92ff0d92be8a9d9867f9aa5aa6305) (br 140 (k 7 13 0x156cd95160576aab54c9182649ab590b8aa2bb6aaa74f0bb33cdf5e8bb2cebd6c89516bb8cbd3d17654942a52dc2ed82b0ae3596a84bd674f5b267d4c5d94652ae4579ae5cb55933b0b897b095846bddc356125797b63566d6618bbdd867b55539dd049d8d96195a14248ad6d934d712accb2ed7258cbb555ab05) (br 146 (k 7 13 0x42531262b288160448a9531586b2d902a7559dd65b2c12ce5c6b2514b951a7a0d9aaae253d14ab2e65e49b84a98b0afa812ec8f19eb99db24609be29c934e4df35dc24ec2f6b29daed92ff09dce5557090f2edb305) (br 150 (k 4 8 0x17a609aa43d932f5342e4c343d516cc1541) (br 152 (k 4 5 0x5ad532a6545aa7fced05) (br 160 (k 0 0 0x0) (k 7 15 0x2b563709933b54d0f1655e8acb5cad2ec6b9767353c6adf461e1c304c35e9b2555615f5c22eccf2e5ab3b8fc241c264cee3f4d0beae592708bd38447d72c99793ba6aa7391c25e9721ab55285826492f4ee72ff14530c2b563a2b84ff28a5d9c2b92d45c976d52f63f05))))))))
(br 159
(br 101
(br 158 (k 0 0 0x0) (br 160 (k 5 10 0x18719304d72aa64b842f6326acc43992e51c2458971baacf294b4ac946aeacf0f) (br 166 (k 0 0 0x0) (br 169 (k 5 8 0x2c6b8c64e14c5250a5495458ca6315064ae4c335e3329) (k 7 15 0xbaa54c1ac41737d5894a5b929426ce648b143cec58e3ca8dac172b194a13650de384c9294479da8c30cd78c96758e1e2cfa7386f684909c797164d6d29f8359c2a4df8ca3ea29198a8b0adaaac665aa89c24a6137b1926291c4bade7759)))))
(br 85 (k 5 8 0x2b4df34cc535470a4a8ca135514a5eda661c3c495c26a972d7) (br 157 (br 146 (k 5 8 0x15d94b24df2c2d928a5894535cb1b0ae2e11af311b309) (k 7 15 0x4f8c5648579465caa464a5db2365ae314c32e5bf19054b26d95c96a64da55e97b2a582618a5628d96b96164975565054bebb0f0c935cdf8c9c2546121aeb90c652ad65bb5482b8ed3d4e62a6c7c6c98a56a522db595563238f5559e82384c50896b9be62bfd533566315)) (k 7 14 0x2b24aa1270aa2a2ca54d232a8cbcff14a848912b5c2579ae354d77f82ddb2699aa6bd4c9612a41a4ad922abdb7e7fb5d862fcc5354d7498d523238a4abdd4cff0d78aa3253a4a93dd8a9b7e3f16ebf43c94decd73ff56464e14c484986699c26bca4aacbc709aaffcda2caca6254e822b430ec6b89934135c355ae5ccbe3250612968a8aba8ccbd0592a3f6b))))
(br 169
(br 148
(br 101 (k 3 3 0x4dc67c6505) (br 85 (k 4 7 0x8c98a9bd64932738f25eb797eb7) (br 157 (k 5 9 0x43cdf3848ca0a6fa1f590cf4bd759292f27ccf53e325861ea0b244793ea0a1eb7) (k 5 15 0x1a70f35ce14e64a41adad1a6f5921f8f212619bc6ba4cc5a6eb7))))
(br 160 (k 5 9 0x3469519e4f9becb4dc65a6e4e71e32edf192df0952cc59779da970f) (br 127 (k 5 9 0x159544c913b09262b0992a8a7284cec9ca124e982619ae6aa2c2635560916425514c6771f) (br 130 (k 6 15 0x155262c10cb566629dd8c18256c54a9316b3712e4495c25e973392c69ca4ad95452f16370ae22aab1ae2e130d825c971a8870d55b31f0d332ec64f95a30c42abeaa51461b2cab4ee73192730f) (br 155 (k 0 0 0x0) (br 166 (k 2 3 0x9dc7d15) (br 157 (br 135 (k 5 12 0xb6acb1927b2f57555584bbb0f5127ab0aab095153927315) (k 7 15 0x1395549cc642c6aaae857d5632708c6ae325848b1466722e3199ed3cc39672734f2389cd3d87bdb3c6ba12b88b6d64b8d95252da92d55514e6332f23211d9f31172709b2aab7c2b477326ce364a33248b278192a98ca639753d773388ca6284e5c9ea634f17d46706c699231d9d2e6fc7c528c92944aa4aaf8c9555b53d709672bda755d8753cdf988a7c946fb2e7315)) (k 6 12 0x355ae61c6492a8b5124a9ec24e1092b5d632e632aa9258f88cd662b6b4e4849c29caac5bd87ac85bd516bc96128aa734b))))))))
(k 6 12 0x7faf3310d9a0d84565711b3314e67697a0b25262b094f715b72cf454e5054de4b29094cc572509930f14260ac24ee631f3065fa6e28e8230cb98296b2ae5f19)))))))
(br 105
(br 169
(br 103 (k 6 12 0x8ccdd4343c495298b843dbcaf97a3e87e6c21d4f0ae43a6e5e9ba876b22a47d2943d377b0611ccdf4886a9cd064de7287a2c6492a43aee28b17117b7cbd1f4d89b1d88fa453945d2c26cad7098aab) (br 143 (k 7 13 0x2c639aeee124aa2a7e9ab5c35e5f0926aff3145c555a78e613d7b7f96f275936b8849bf3d51531b1839a5c4f58c6f9fb2c6ca12364c5569353fd22424e13fd9232494b649d6b9358797b0d737a2f6f58cdf43f961b262ab49a9fe911fec924a4a9fed72529ac3f76515254c535d5a6c56a1e43cb723eee6baac9f864a6c989314493ad717f33adf639797d5660b4b) (k 8 15 0x26eaf3fd5f43d4b0ab1878aa436b1b28a95694e4e5e4be96486864bcdf2be2f970ce0de19abc8abfcd64dd17d593f50d3745dab2b89b5dcd7558af6ac8f2acdf58d0fc58c536515a586bcfc5729e8b8ce6fcdd97832b26bafe467365fc949258ae6e5e13192a932f4246bac635d5558e5f19b588f37d562832522b314a492c659604c6d6a8936d9454c592cbd09a5837c94af37c315154d8d9454c5a59572f192ac957298b96ba18b92ae1f6f)))
(br 177
(k 7 15 0x12d2fcdc7c484854fd175763e7b6ac484f648517cdb3d8b5bc526de67daca70cdcbd378b83d9af1f4f642564c9a484b0d897c5d214f6d6bb0b0a6f1523aa6a5ea74b53d9face1aa5f5732f62d61022d4f2f2791e67cdc8acfd3d9083559537e7eaec755f5352f8f86ca132d1b2b2d154150c0963d14cd75c8e64e91fa2ce467a72a1a829fc8430ea2adf1f0ced3d3d725095aaacbc25e4adbd9e6fcde2f4b)
(br 181
(k 7 14 0x11d57db267b0f4914e8ecfd351a537e7ed5c5c9ea7f210d75c93aaea8a9fa6e12f6bb64355459aa5e9bb846f8cf97a6f098b8d71356ba6ee13262a384c925e2636f26d7227eaecc4b96a850e936f4568a36f2f9bb64a492fa8897b64c9b2a2abb0b93267e8bb14df8e88edf53723a649c3154f6434b)
(br 185
(br 165 (k 7 15 0x32f2f5c56714997e7d154851f26297cfc9c9226491d52ada475813257233c6f47eb247e131727fc711547e5e2deb92aad54de2e1aa9bc5cf61eccb2ef074f22f8b11f6cb16b084ec7ccb2ed72a2956d726a98a4377) (k 5 7 0x3649a9ff1f29ec5b3c47dfe6baac4bc95484f60db06bb))
(br 189
(br 165 (br 154 (k 3 4 0x485254f515) (br 130 (k 4 7 0x4fc9ea5a5664a8ad253917321) (br 166 (k 0 0 0x0) (br 142 (k 5 15 0x2bad929cbb33d4f978cf366722565aa1a6e8ad2456551a7951929bf3f22b21) (k 4 10 0x1655657d324d58fd25152fa9bc853f))))) (k 7 13 0xb516d524d66792f8fe6c030cc1bc5723c870db6e339ae19e0c5aa128790e39b1661d0937c8fbb91f7f9aeab20a9096f4d521a7b0e5453d314d9ae89d33cc55aa127b292ae93d90882c85353d8a799e9ec84acd2706bb))
(br 165
(br 154 (k 5 14 0x2e531137495c29883cb863a909625c9aa4dd92cf0c1a8aec6ba6292cf498a9315) (br 139 (br 100 (k 5 9 0x31412cd78f99e33c6614cc6b93545bc5719e5e5bd9f37) (br 82 (k 5 10 0x1ae569bc871b2a0922365429084d90f3935cad708ad4f6124b0c5339be35cad3792f439ecab) (k 6 15 0x272e135c4750953cd726e3e5441fd24ad554c5978e12e59e385be812fa3a82e50921c9bbedbc43e5d9355d778e95a5bd4f4bdae6f162545096086bc94ad6c858b64e15c86cae45ca6d8b59))) (br 159 (k 6 12 0x1214dd2f4b497c944bcb9355376c892aba53b6537b28d52ad378ac74171b7b06c9acab92acbfb06d58e8d558579aca9b1f) (br 179 (k 0 0 0x0) (br 144 (k 5 9 0x2aa98af28a8aad44d7456fb2f0b2e0e5f372fab0c7d3d) (k 7 15 0x11f535055042de4e956a2c965e496ca1c2649ab2f416a29ba7a6cd9b53d9361c6aac38324a9ed94a79af5f16f3557d97a5aa18d598b075927a5ca63058f9055062b4923e47ccf4b4b29256cc753d4569211d6c95a5a97a6aa625ca2b4982a9b851311aa64a3a96cbc4be3f5941692a0a2b71))))))
(k 7 13 0x8716c670d93892aa49ac4fc8f3ff06cbaae572ba42b266fa1ecf09ce1f061af839fb1ebba1f1f11fbb8e67f9aeab09601b0621e6b0bc87a9c87b3d5621ecf364f78b06f8ef7757e52b2a3e5770e37eae21c77879374d4abd2517484f630eabc5d212fac7ab264d2706bb)))))))
(br 101
(br 169
(k 6 10 0x2bb1f2831961d5718a1c2cf8aa2e146ad2463edf05aa126fdec632de3f3f19e9f93b4163e15c8bb3cb7a7f151931f518326768b9271f315154b91f485bf4b)
(br 177
(br 157 (br 159 (k 5 8 0x94ab2a5b06a714ec55944f90937d6bbd8a3324c622d6f1f) (k 6 15 0xbb33cc545565095414a38fa6e8aa6294a3a38516212709926ac7d314dd15a591f5453d4a519454b56f8cf87d2462a3a8a85a9866fc7d154a69367)) (k 4 9 0xa4a6f1d59c9bc854d43c3562a8fcfd41))
(br 181
(k 7 14 0x64d2535bda2ebb23a96a2a19eafaee2e09796a4a5f5a717664d867682d2425d3d849c3171593862f218fa6e19e5bd3c67e7d7f57c98b471f45d2ca79ae2c245c7e773f11f505314548fa3ae131676df)
(br 185
(k 6 9 0x10f1658ea9b3f45c8bddcd71764946f947176789728aa33fcdf43c7f9aa53cfe2a3fd0f6dc87e4c28cb1c1cfe533b)
(br 189 (br 157 (br 159 (br 193 (k 5 8 0x31492a32baca4ab18aa8ae41bca75190e39bfcd5) (k 6 15 0x2c5255c9aa1726ad2d75c9c7d15314baab2b3ca459d590d5a5e4e3fd32b2b3a965881c29eea426b2a58bcacace519624314b8f98a6b12ec3)) (k 6 15 0x47e4a5c99f0938447e1242672c1aa29e91f4ba6e584ab2e54592a2a304a92e4b5354a8b25764a61e24a94b84b56fd2437d5d8fa129691f8ea2a1772947e4a4a55121e6fc7d15c98cf37d8735)) (k 4 9 0x25a8aaba9ba429fc754d22b35)) (br 193 (k 7 15 0x4de2e11e92df12e564c92745894eff2e44751cfc25494972a39fc3c2d424ec25cb048ba763e53aa28a8b92458a2c48ba7e4f99f3717a52a744eae5460b9274d54fc5c53e2ebfade67cdd763173f878b92c52123ee1315bf4b) (br 165 (br 201 (k 6 11 0x26e6faec37e2e9ba1ecf262c52a379146cfafe4fa7e87957152be4c60acd870982649ab495c53f1726ac5e76475271f) (k 7 15 0x319263dae45d91687b544a9829d2ac498f655b5c43cc6559cc8ea2e92a7a8a8b9274d58fcec9291f4f6129ba628aa1e47d158ea0aa088735d3b27a8aa3e67aec7313d1cca2ac33b8f91f5455f62e3a9722cdf8b83567b171933743d314b51d4566a19eaf8d74f9bf171394f62eb2c7e43b310f4dd762df1743d9e62884a8a6bc5d3743e7a26fb38a8afacf173671d5363fc3)) (k 6 12 0x11d9aa2ebb1175de4c4553d4a5c28f96a5c97662b7c5451598aaa9e8c13269255ebb0f18751929596be5b85192f6753d9b22d9361e3f3f))))))))
(br 97
(br 169 (k 7 13 0x23e49cfc487576f64d7b1cd571ad0f2bc13c2f9f8628b6712e4ab879296f83b578af232d59af0f35894a2edf0c59795994a6b0f6785ba2c73105565b26b9930f08b16c9b87b6f6312256a1edf8f88cabd5f4bd1747f2f3b) (br 177 (k 6 11 0x10f14945dbe2da6c364c933e9247c7316e8b60e7e8b89ea9ccf5788f1ec8b26c7733d3d253ab2c294e0dbf3b) (br 181 (k 5 7 0x649ae45cfcaf23a8fb7c47dab1cd7b6f9214ed5f43) (k 7 15 0x364c533c6c99f0f1be23adf47dc28798262aac04c2b5edbe24d492e457338d913f43f371f4ba6ca7abe2e49b16cab07655ae6318e71f09b16cabc1ae6570b664956a700fade3e8b9f99e14e67cd51706a46cfd5e23e648b94f4c95393d67d242b3292fa9d23eb96c8a760d1f2e5933f19267cd61e4148f87256ac48a98345d62812aa9c87322e3e87d648fa9470a8a9494254a125ccd5bf3b))))
(br 154
(k 4 6 0x9496284b5494a12c12529b9aa21d72c9)
(br 139
(br 171 (k 4 7 0x325155449ec651d4e43659e57) (br 111 (k 4 9 0x11d43529222e63a4f55ed91b26ac2440ab319) (br 195 (k 4 7 0x16327c1de8a6a92ed3c7caf) (k 7 15 0x4dd77082ecda314b6a993971cc32546a5edc82a73778fa5f63050a04b9354c94fa9e68d636786ced61f2322e4a76c9826299267d8da78fe7c8aa3e67e4c514d5324d71cec6678cfc7c9d4de9e3709da798b97a3e971b26b9928a99eaf))))
(br 88
(k 0 0 0x0)
(br 164
(br 111 (k 4 8 0xb09aa94b644aa5251ae4ad2d4bd) (br 135 (k 3 4 0x5cb64c115194972c9) (br 165 (k 6 13 0x15133c6c9054f5aa6b8acb65829c9931f06099282b563ea2cbd3711f60daa9bcc46b99e9e93a3053da2c94a293b15) (br 195 (k 5 14 0x1f2e5b26099e415aa648d77fc7c9c8cf324ff8fcbd3128b292c67f92a82c5525) (br 201 (k 4 9 0x28c9ca12425394de3292a532f5646c9ab05) (br 207 (k 5 12 0x4dcbd3d454306a23ea12a2aba585456c9a367992274d5514ffb1c7ca299325) (br 219 (k 4 8 0xb1c651d4952f47c515634dcb96c98247dab09) (k 7 15 0x5ce8a5ca52d935c546324bd5984a52d51aec1182c90738f9454a541afaff6309ecbabebfac64a5636795c64a5f371fe97a3e459155d69e5a8d547612364c992f3c4bd05a8a7a92a5247519b1abc4a4b96c9296a8b93fd9297))))))))
(k 4 7 0x1094c4d53fc649fe4c6b26aca46ac5565))))))))))))
  · exact (br 84
(br 97
(br 98 (br 140 (k 5 9 0x2ecdf2b252a7a64ced5332c4a49d255be579725dc8c5597e2f8ab6592a5397333) (br 144 (k 5 7 0xab13655d0d53156cb0cb99a529ec6cb1a7aa797723) (k 6 15 0xaf33e36b7aa64bd02a2d057113d2fd928ed84b10be58997392ac8ea0ab927a4bd3d2c52619a81be8812c6b227b1b26d2b2eccb64939163454f448942cd53c40963595ce4729))) (br 92 (k 5 7 0x2ed1b32ca712653b3c498df8f99e28d4ee11024e5c28e85dd64938294ad9) (br 86 (k 6 11 0xa346ccb14e57b3c46caf4e89524e5228caf6789d33e3e53b84b505b579462bca32fe36c919e2bd4ecd) (k 7 15 0x1094a4a71ae5f94e247451ae9daab8470ac4b512652b64539b2cd1924e52b2ed4e4d92b20cbb4a8cd4ac9590625ca7649f5961578767c670671ccbf1dcab26d9f1b5bc499b33f2edaf3d0d74e902918d74993b4ad4e24c9b2ed9232ca724d23325825a8c96697917e64d85b2a10bb35cbf6c8a52ad296689d137534a4852959319))))
(br 101
(br 81 (k 6 10 0x23a7d1264fb5ca521653b34b112a5095ab519ab929e6b853912bf2c4a13986bab4a140972e11ae42a12384d75695529632c9) (br 153 (br 107 (k 5 10 0x4ab3d3f08b678ad378be9fa4c830d559ce62fa3eab0ad45a7c49906bb) (br 157 (br 111 (k 0 0 0x0) (k 5 15 0x4e98a4485e0d8f6972ecab29c8fa364e54d459769f15a9c97c6f1164f94e55b3c4659a569933f)) (k 6 15 0x24cab04e95a50a2c5b19c9746dc225cdf5c99f37d9a27256a2c5b25e125f0971268b37cad0df66d54bf8b09120d2b17f3928450b25c2244833245faed3919377849395c9394ad9a73))) (k 7 14 0x9fcec891366ba771b4acbb37c2731f4544b9bf83a5a56374ad285553145da6e369312b2529ba567320cd74ee3646d5b4ee7e2167324cc54b9bf7313b4ad2e2cf1f57c9dcfd6fa586bca52b4ee3627aa0a729baef4b4ac9ccedbf5311fa584f33ede52d2e1265f4edbe17e9b62d774ee3723)))
(br 133
(br 81 (k 5 6 0x136cf2ec6497666a9c294cdb1936bf0df2fdb26099ab9) (br 85 (k 5 9 0x5659a2a6acc6dae50c8324e3b290c52d4b9355ae35d9a20c938ec842e58b39) (br 73 (k 4 7 0xc93648e95e64aecdf1214f55ea59362bd76d7) (br 77 (br 65 (k 3 6 0x14256962c92fcb9) (k 7 15 0x37d0527f1b25c9fa9631eaf2249f4fccf8d8e12e45cdf45cd648d9bc57a925095ac9b1833ec6af52c672ec95b7c97d198c53efac78b9acad64755d25d920b957d8c5b52c6715e218cf1b192bb25cc652e0c338de4fc47b7c97a194c5c9ba236b93759e5d9922bcbb6b9cc9fa366b8bf46c8d916cf35c97298af23645b3cbf35cc635ce753)) (k 7 12 0xbf25c6b8acdcc6f2045fd6c57caec6630af6ba762fcd729b7619abf25caf29e573314e6b95e959cc6f94a132bf2bdae6c9aa830ee6b88d8ce7f1dc7b2994e4746b95f7d1af8f13bd1b161ae494ee87594d4c93185cb742924ab6572a10872552bb1b5ca73985c9826a94b631ba6f9aa4e54b833250636490a72b92bc4a5393f93d578875fb5cc91b29ccee66bb)))))
(br 85 (k 6 13 0x34e316b29d95d205ae84ccc6ba129d86ed656d37cd53153b82d0ca31ba1ba60df53524d590c16798a58b351d948be9aa52a6ad719b5947642252dd354cd84c6c334814d49394962a09832b) (br 81 (k 6 12 0x116a71ec9b284df2fcb91825a962508732d49b5f84ab3cad183152d5ae27abf19e49ab4a1708bf2c5b229c6b936ad649731b0bf4ec5297f1b6ba4614a50b657235c952b49b679625a9be2fd92bb) (br 93 (k 8 13 0x3644a5b31d1296e9aa67c2442529b19294d53da18c5acd14a584db3cbfa1b5c2fdb2648814d56b29419e5e57a4dae2523da056b294931a794d0c2bd26b5b5e8b2b27aadafe3fa5e20ca4c548adfc9f37ccf081564c931c7c2849b29e3e73b188ccf484a731fa1cec304c54d492204661aa8356c5333c829aa9aae462a96765044a572815ac934d46c99e629294e573591b25c8d94a9aa6098a5fa968a102dd2848c9ba50b246e92a67972d5848990c12ea34d55ac97a4247d0e8111a6a9725a9bb351164853936506a52526c85c942d94a85ca064243a4daf330a12b506a183f19d364856352c52a5262a6b595c8bf17e58a7aaf27aa5ae4be94ac99164dd668a324d94d49e963194e6760a55fb74cf2c4c9172a192a58b561323) (k 6 10 0x47592a72e4cd19abf039b253ad7112354e12c52a4a4a1b5dba24c7f568af5cb3c35d1d949724a53d90b1494906499c315)))))))
(br 74
(br 140
(br 105 (k 6 13 0x2aeaca12bb2b54518a609aa9fa82306529bc74a4d541a95d90656ae4cdac8d584866d568b331294d8bba8ad60a63b94ebb22e67630b9284a2b14cb5dac6336aa56c8caaac753) (br 101 (k 4 9 0x2eca3067dbd76459466fc8c9dd4c56aab33) (br 145 (br 81 (k 3 5 0x334a52b4b9282c1) (k 6 15 0x58d552b43559a2397e5c86ac24cd2e4c62bd4fd18cd3148f98ab9294762048fca49d2e58655563398bf2b4a1555062777b61d4f28aadd5e86bb0c55da4c2fccf2b4b1244b930cdd315769b)) (k 7 13 0x1371f14558ce66faaf430cc3647353d02631b26e9aa8328c2ed3f25dba23ebb6c99a4f5be2044f5ba5c98a66d64b1a9676c354c29522aa95a3544c963591723755984986811aab8b3641986a55d861a12bb498cd518cd3555733))))
(br 108
(br 105
(k 7 14 0x23649a949d28caf30c425512049ea4ab10faaf28576176a530c9d28c51abdae30c81354b14891f35c97a3ee130e56b914a6185d9864ba56a55c93a2ed2b58c5f35d5ec51452668db0d095dafe284c5b1857d1492986e195a9c384d78d8a52bc91384ca4e892b84912c572ad)
(br 133 (k 7 13 0xd73144acc6418a6bf33c970d74acc63354f2986e8b67d1724747ca135ce6256a0a9f6329e8fcecaf35c2fdae9dccd064ac66ca541a1aec5784faecaf5ca9e15e96d8c4f97f3352dae35cb970a4c2ec915c8e14955aa3) (br 97 (br 107 (k 5 8 0xa1a3cbf8da8c4e92652a2c519cc132cf4ad5f2b90ebb) (k 7 15 0xdd2e4408ba50f1e25a8db74a1494c5528dd496464a7364ed23c6afe9112d455296ea4a629d433c9394a5e374a094f3d494c52e64629ca14a4c52e59b998a72845710e53a04c52e6761065398aaf57e36bb13322caf2ed265054a37e472b)) (br 93 (br 145 (k 5 8 0xc513d4968aaf0a72b67a92cec9ea4ab924acd1ba5697309) (br 149 (k 4 6 0x2bd3b35ccd0d799906a513e578af4cdae93) (br 157 (k 5 10 0x204aa314b946eb26bb373311f299ae47d07631ae56a6e5ca8cada12a0a7b43) (k 7 15 0xada8c8a8af2fccf11e53632b75f141b1d5c4b53d6e95a6284699e62d8d5e5b5494153d5c896d8d91285414de124a5094f537668a5504264ba40926238e7296b94535d0910329cdccd4f05c9ab7135e6657ec74b17d61c7f33d5f27e52a0a0a9e8d53366ba6f29504a0b373d4166743)))) (k 5 10 0x9992b04ad334a1099ac89f37926bf29cb90ad9ea4b23)))))
(br 112 (br 97 (k 7 15 0x2566b906569a495a3a1422ce548d47526126a12b525be9335fd634ae4635c69a672b9aca49ea3e5856f5395d1847737d2633c95cd4b0a4e5349126918a9a4a8de24a1a8b52908a7a4a6423a9348d3594a3e555634a4ad4754e5553d58c242c44ee357f56ac616499aa84cab50613aad374bf6bd645191d2b53a67962b9) (br 105 (k 7 13 0x274910b6858995a52995b0448a3a33656af122b1053ad457a3e4db34c140894a12cd2d4c13293aad16a3a962a10b1aa8df95a3a13b4f5dc3723e9b56b2c578a328596d71be4b8a1ab51d1264dcacd7c78931464bc2c585268f9344998482a4a8933cb11e8ad11f959ae56a4ca325d4ab9) (br 101 (k 6 15 0x102cf4fc932346f27c458834b89d46d2935d46ad3543c91284a9422d824b83999a4ed5546a7284284e6458735dd466fafc6f84fa752e51ae42849320c9f4e89d46d82b1) (br 145 (k 4 9 0x3355a5a9552b5825097e5ca8d2b) (k 7 15 0x354b55793ad7284ad334418a6bf25ca72945f94e509ba5c93a2fdae932366694e5296237d7e5a88db3cbf5ca569b0cf455824e892a964bb055a35d6a4d81cd336b873a191ecf45456a4d7e5099a5c8ad304a111ebf2e616a3))))) (br 132 (k 7 15 0x11f4a4a12e42ecbf99ae2ac94a8f8d346e3a949554a51f1f562cb2664e9355648d2667a8f8a1cf652d70bb46ae2ac8b9525022ed3252a3a4763e2e4a9cf652cd094d8576449620d3659aeb7aec5d99669ccc91c7eaa135a8ade99aec99a751fa4b543a8fe30481285760a5a0a9aacaeca744899b55895654d4e82257655b563e2fe815ac8d295599e899aeccb0a15d9972346e52dd) (br 144 (k 8 15 0x48ab29aa0a6ab5c4f652a49aacd24ab094156692a511b6b88d94ad75d8bb538d753d96c30b545692aac748e91a8294a5f48d695592969292a7a267055351d1032962835da5be98aa4a6a814748ea359a23aa4d45291846b9fc6bb153d6aae44f885d25ae5fa4a9e98a354cd30d6d08ead652aca0ac513f3d495729914b46e8652ee62ec9f2a6d75fd55a7955524dd354cdb18cd315150cdbeca63aa1058cbb6ea4b590acaedbb29264c561972b1) (k 8 15 0x5d92e5654f57b74b53549e9253751d27a6eaab355749298aaa9ba99ac9593c8266b2ca9aad72451d448dd4f51db4858d4fc094f3e8dd4f535a289d27ca334c99acb5c91082494e250ac24ae7ac31599e95a629355664acd06f92a3ea188dd054347ec31d9482a8b529cfa4895e8126465a866995323daea50cb679a64d52585a2b1d354286a9d1563123596ba9e4d57d23446944752658627ecb34d434ad1f8e8a7cd46f66ca692c109ead44fcb5023c8795092d489625245d926619a65191fc1a5e4d67a8109ab5d76619962d5a64ba34858de8fa65822ec7f22448d766791325644c52d2c094260cf491ab234244ad37d2d395409236d668cb4d45dc8daab9))))))
(br 79
(br 101
(k 8 13 0x48c6709320c70a766ba133348d828b11646d1f918589026aa2e66cd09310d7256884ccd232421191d828f2a7a4d8210d2366956971194255a5c956213239d85c9564eccc41c2d0e4db7c8499a232d546c33334b99d8258f6b9438a2a12872728ca6f3b2ae9ba6cabb269bd3e4653d26bb084a52ad25290c9519608559128cb356212685a949d26a829625fb35724742e696b9a46a9d3c94a365cb5d3b6489313524d5a529629d041b3c9342d5a811266bae5c2a3)
(br 85
(k 7 13 0xdf0e61cd9a33cbf8490e9d8c557ccc5ca8c08f6797653ae4ad669ae4d57d6a92962c6c12940afa1ca6a5fae45f53535d728e943216682bd73595f58a073acb351d2bd3b60c2c1ba816cd355ca824a53b60ad72b)
(br 81
(k 7 12 0x50e7647ac71b2366c99a60abc94a8a589b266b7c25a94a4ad908e29b35beb90c1335125a8d78ee96d256d568c196a7f1accf92972d724a5c86494b8315a5cccca9afecf6bac619ab985afc4ed4f6795e37d725fc8c5293a08e23668cd1d8cd50c9a9f4a619582275be14a9291c3b14c97335b217363236cf9cd7ebb)
(br 93 (br 73 (k 6 9 0x1825888d6c84eac592b91056c9825a8b9425baa126c2bc9b37e0ac523a1ed72848b94750939936bf) (br 153 (br 87 (k 4 6 0x66a4282ae494972a127641572c5) (k 8 15 0x53b64b13049089e29535273052528ca73453989ca566ad150e1ba4959d5120a5897e678b16fd16c6b9236a28c6b466e962284a71dce607e7d1fb183ea3eb9374b1a86ee11b4dca6dd919c58b91d8d79f33fbf0775cb3c9647c7d314465828dae43e98a5cafd0ecd19a35ac633eb9508336c79f6bd4e2e57e17e3fb3c673986b2fd0f0919a14d7228a8fb16b9508cd628628faaab179f53866b7489284c537cd73b)) (br 145 (k 6 14 0x48612a299a6b0d61db147727a62a369b1296ea8421c76a181fd1f66a42589cc6319c62a1d3625648ac52121ceeb92429e890ac7574f69e0ff6353d4b8fa9cacac617252d5e8a8488db350958c9ebf) (br 57 (br 95 (k 3 4 0xb594b2b13d8d83f43) (k 6 15 0x4eca626acd484b1414a7a18df19c589f4ee8fae519082d0d1f5ca6d250cdb196a2053514a928eed95c982649bea105329c9b9d8539370ba193b28294d1656dd)) (k 7 13 0x9b29e4d94caf4dc14ebed795e67c6c4d95f2b066a0a531dd724d91b5086b6294f3b1579d95f8d84c62ca69ba762e49b28494b14bf9588c50982a0a129091d53d094ec84a771b27657a9f936492b46d4f2873b18aaf1c8c94ec629731b2589d4dd3b2863593653c6eb246e6a4a54119aa7a129d8c5a1b245c8c2bf99e392768dd670663))))) (k 7 14 0x60b5caf1ae6f9625385d12d355f94c15f7358c6bac8bf37a6a630b92b55e6e94e22d7e2bdae9319e609ae3054e29cd737d26730e62fd267b15e6b94e4597e830d70e6cd1fc678d8b91cc66d8c5a9aa5898a5c99b1b578834586eae45895a58d72cd172c56f99f17262b7d1b95a6c29d9b23)))))
(br 64
(br 98
(br 108 (k 6 15 0x29c6b14d5737e77431be57ccc5393d5793337caf4ed764be56c30bb61a2c5da4c9e97649c8c668af57d771b07d4654e508975285f619ae29d371af3d54d5e23695a9ca528572d30cd579770b) (br 140 (k 6 14 0x1575153958c276b1485be47cdf5d95ea9b0c4b9ba53972565455dccc6f977232ac30cb9475be5db2ca294f56497a7e82aae9cc75455ca6e32c55ae537a98b5ae53754ec630cd7998c351646d3) (br 96 (k 5 8 0x58d551d4d7474578ea569ae8e99b291ae5794b41) (br 100 (k 7 13 0x5763d7d4744d9964f5864be9e2bdae8ed04a992f2c5254f5955c9ab710b935e96ba9629ed8457976475961e4bb2c61624ab935e969d93b0bb2eafac3474d723b5da0d6452ccbaca9e2bdae2ec9b9da3a24a8ab0cd7476835125e2eccb246beb0eb226d2330ccb2ed5b14d2fa792f8e9af292466552f2da6ea4acad64ac9965d3557246d86176531fd2f8e9af21) (br 92 (k 8 15 0x3225959182a7a3353d59652a10a1a672f33496cf652829ab8112d41672b128aa1a7e4ae5e58a7a4bd4b4949fcf4d0a64a7a4b0514296a0ab1097185a65da96737120a4163a415622c53d94d843c9855752d4952221c5d4f4cd0c38e94a790d34395e47469a94f3a517665c1469ac661a469dcb4968ceb19cd642b2d32ed4a669614963a23696a4b5926635d5f4de5692cbc2d57db6b22cd949629ed44416b2565766194b42caf2ee9e30c5a942bbb1865d64c31765784e2ba5f4f4885dca505354a56b8a8d0ca5a7e96c2e3b21) (k 5 10 0x91ce491ca432e9eac8cd488ea3c91229f235645a9426eb3448ac695abe52b123a99))))))
(br 101
(br 102
(k 5 9 0x9b5c9c22e55a60a24750b99c92995982aaa1290ac4918a335cd319e3ebb)
(br 112 (k 6 12 0x34c9d24a37a8ca508b6fa364898224c8329c9b698279893394ecf57d3f14e509bc43936df51ab427456a4acf518a350899a8d4ec302f4999eb9) (br 106 (k 3 5 0x2e448e3eaf99ebb) (br 110 (k 4 7 0x14f90a32c335ca527a94ab26494b09) (br 61 (k 0 0 0x0) (br 92 (k 5 8 0x14285194ad1f52512e1bd466bad46ba564acd74991f5d99ec1) (br 90 (k 5 12 0xd72951d23e8598628daec91af391ae8eca48ec849123a1a6ad64922475130914a92ac4a1) (br 88 (k 4 7 0x389128cc2446d4f618752b4855b4bac6612c9) (k 7 15 0xbb4640fa46a8c9360b5c3ea441ae64cf51960c249b064a3a929227d60936a723227aa33eb0c67aac6f976a10593e8f238a1235d1d8ca9447c6f33d464251d6f9a611b4ec9e1ea8c19c5767aec4cd3d84aa2a0d2c7941582ad)))))))))
(br 110
(br 93 (br 63 (k 4 6 0xa1942b9182cd26e99a864f57f33e370914ad7) (br 111 (k 4 9 0x26c2c4a1365866b52d0548509) (k 7 15 0x2aea5a873b2b69e99b230b16ca328493d5252b50e521af3357d6353d4330e431f26cb18338bc3b9264f0fcd715c1fa9c5aa5e66424b9334d7a59364251952676066afaa0d8d6761e8b2952d4995cbc949722449b2e4d78c9211ac5d3361226c9d649b2cf))) (k 7 12 0xb929c1ec3391e67a2d2b9989fcec64ccd2b4b8a52d44d97294a32b1212cd485be45466a433f5bc8f1aecf8db0c6799a2e483274a52b4a74d9266bc2c25d1b42c83b89210cfa099b0942eaa112b96b86bca656ab))
(br 107
(br 85 (k 3 6 0x872bc47b3c6b1d509) (br 97 (k 6 13 0x8f91e67a8d6f0c156a3222d425cccc734ac295b24e85aa524ca8d0936479484b967c6c4ac9e2b4be49b4c1f438a7499295825095a4bd5f47ccf5c96abb) (br 93 (k 6 15 0x1329494abf883448ca3892956852cce3292b0456a0a4694a2848d4959ab90a128d728da12b514649522368ea4299a20c51ae525528a524d421f4a11c4894cb648484e91a52cce32d5) (br 77 (k 5 9 0x192ad3853b0af64cac2bd92a5c2cd5031ab4d58db3ca5) (k 7 15 0x998a48e241b24d933448ae5a6af0d35783eabcad5c94267a4c304b52e46ba58f65784954956b2499284d32943e9124c94284ad413512418e268d85555915fc71568cf2649d92b044259e8ab341f582389a66699244942d90af6cae636a3)))))
(br 86
(br 112 (k 7 15 0x1254d4856493b1ed0b5a9722970b6090b66a8c8b15e42d1f669729b4ac668a367c6c19e3f94e5ca6c8b2674b46d0b518b93060a0659a8ea42b24498fe519164dd2953ad4d619e1ae16a322c9eaa28f93794a6d9ad32529e857b344d91ea31a66b67a3e2733d236a3498a334d4ec3) (br 102 (k 6 15 0x1e43d05dad46508b459496282a7a928bb22692b9284a4858a6c89264a12bda62c54961b24c126a9c95b4a67a9b9724a53d2c6da4769309) (k 6 12 0x2ad0b052a0c7f5892682946bb0b184a528cb4c52cb94ec5c94b84c6d469584753d2313a5894e5ccec9b4ac4994e58c6d86454c327ab6a33092531d2e5a62b2a31e53b15e3ec744954658ae616c9)))
(br 80
(br 92 (k 6 15 0x4994ed337ca5a16959065da3a58a0a3692f176b11194ed0b5dc151a162bb42cdf23cc352b641dd255da16589b2cd0b14287d3364ac92563d936d5) (k 6 15 0x51b0c82946af34c848fa3a93b21c351f51d4243f1253ac92c4b529685916959926c93b4ad86e115e5ab54ab))
(br 77
(br 92 (br 71 (k 2 2 0x354cf) (br 143 (k 5 9 0x8eb4d2342c21d768eb3442daa9290ac9252a4a7a6494a6acacc311d20cc969a16e1) (br 35 (k 4 9 0xc96792658b4c69b7cab28cc3) (br 26 (k 4 6 0xcf20cc91b4a50bb33d2b42e86d5) (br 197 (k 4 9 0x3353b46686bb474465aa42a4ac930c166532b) (k 5 15 0xbb10c8912c7b66abc6f1fc3259acf4fc67a7e8d294c30cf4299215ebb286cf6694a2c5aa59)))))) (k 4 9 0x7d57a3a84b24a5192b130ce1))
(br 71 (k 5 14 0xb933c929468c92b1ed72c322c6f9064b9823d828c531b4635c9063eb254e6a99e45c2cab) (br 92 (br 143 (k 7 15 0x64922a714e2b0735392c831ec42c7b0ec836f9a6a307d2d52b1eda651a4ccf0df9d8966989737e56c30a36c99e6f99221cb1244976a91a0c66f9b2609863da8c6c9aa67a94933b84665e9ea0a90a46d5304c317d90a0ad313d6aa6ac94954ebb11d4ad9aab) (br 179 (k 6 13 0x7f37d76a50734b906b124420d76990fa3d96a4cb3c354b133c8d225064cabc37d766487637caf32506a31be588be67b0cab1866795647) (k 7 15 0x11b2ac1eda6619565f156618a391c9455ceccd26667a568d95e3d8a737cb133d862362bc7f4be56d34993d1ed5b30d1b4ed4637cc129cd533e165154f14a5190a5a8c95387f2bc462d4b35125ea799e6fced765583faeccf2bcab17c4766d0c3251d4ad7d335a64ad8624aa75d8cd558c319295afa8cb4c53aecab1a84a4bebe99a9eb4c67962c31b29ea4abb2c88f8b))) (k 7 13 0x35460a3e67b6469b2464b84848c1325c2176d930ccf2569cac4b527684b24a2b549599261b84fb3d03e93a8fb0d922568db0ca347db270c94176b5a3a55b4ccf609622c2b7d5525648a292184aec4bd215d962a5475ab19))))))))))
(br 54
(br 69
(br 98 (k 5 14 0x23d4b194a407591ab2c394a32b10b19ae5da958917475354b18ca8294b048d8ea949aad9) (br 106 (k 3 5 0x9d9c284b746999719) (br 108 (k 5 12 0x15e9b91e4ea3abf3349733c9d92999a464ce6ebb11e5094a6bb0cd3) (br 112 (k 5 9 0x274b12945f95e52962a11861fcca32cc38d91e30cc14eab46591e5f9824b8b14e94224d5edd) (br 110 (k 5 15 0x24699a7f459aab3296191b2ad9a9dac4991ae35e52a0b051919709) (k 6 10 0x13255986a1424284d24c8ea284cb468fac10a11af1960a12a50bb475095052941582ad11928494a36ad2ad9ab1))))))
(br 81 (k 6 13 0x30c936b9a653996c1284991961746f2959ab108c942b12659a52ae430d5a6b9962146515485a9572c9186609ae59cd71bd96e1) (br 93 (br 111 (k 2 3 0xc35151d) (k 8 15 0x30e4685dbc61a5c670b162d723068a56e5248daa34d9f48c6992691d2c85a4763a785ca8b3346c61c8ede34cc3296ada8661d3ebe4f0d348d338fb0e354d32751b4b8cebf861a96192875ca432342d1b4cede2966bb4c8356ccb4ad4330d1baf8fc1aeb92ac9d0fc66d16665169628363958a8a67194e6772f04bd657235676498ad8e84bb4d9a4d89b24dae7f055a34891f4ad2449d5c9266e8d96b893658b924536cf)) (k 7 15 0x186335567305399e736191e49956c1186d91b267062b0d9a30db2971567f066a12c10c58d8d64db0d4e12e32b34794155a32465c244b942e130d6225637a5c4b33c8321c7b32c48a3a5698a95a6cc35c8ad30cb91726ac752b35d56d30b1162b9618c34ad36334c512b4d90e61ae5a613aad314b12e596df))))
(br 49
(br 69
(br 145 (k 6 14 0x996c92b609be679aa629361cd1b3559abb24ca59be8db2c6f95e6797e2b4cb609b2a312b32d4e5d8cd5698ad3) (br 154 (k 6 9 0x35c56aab1d0dda2ab2a7ca46ba3b214e451a664d89d47ccf6194b69b84285825696223d29669ab09) (br 73 (k 5 9 0xc553c328ae39956d70d346db262a428cc746999e65983090e62b8ca4ea36e1) (br 172 (k 6 15 0x19a5f8ca42a649d2c46b95ac136458b148c8bb176c332dba62974609ba848dd2b5b22b4dd70854608e1176ba13a5da48c5196dd9089c5f9a634d7662986679564b09b25caf85946699966f) (k 5 10 0x619565da84891423a912c11ba99274265b260b1418aaf33cb185946659a66f)))))
(br 145
(k 6 14 0xf6b921c2e5621fce643a9e6faeccf0fea732c6f996a304eae4a15d95a6098a539973b0a765b84172cf5d9469b)
(br 55
(k 5 9 0x659ae56865d2d1b2373f53b4c53849ae596a31364790b32d46df06b54da697)
(br 100
(br 101 (k 3 4 0x126df17ccf) (k 6 15 0x19a4b1ac5b42d4e4190e0e13369f0b1cc6b4ad2ed323c6fa6c37ca785a8c6693647e3a8491f9d90b56d434ee9e2e4c56f99ebb0b98faa61785dae5be2f8e65bd1ec3))
(br 154 (k 6 11 0x30466a8421c512350560ab411f554945d66ac4828539964da34959221cac50566ae490982dd252a4a8234d5584b5437d8651926659a6e1) (br 73 (k 6 14 0xc1464d90c5374fea78c58f88da56d32acbe478ab2ed9e65ae49b17635a16659324d95651b5c659625c9bb091a66b982678cf19ca337d96e1) (br 37 (k 5 8 0x6a986468844d99e558eb29504e1176419964d8a76199e304894255759) (br 172 (br 19 (k 5 8 0x30ccf2acb8a9ab11564e9365394627489424d95d9625d) (br 10 (k 4 7 0x828c5374bab90ba4c91ac1424e1) (br 46 (k 5 15 0xc34a4999091ac8b02b09bab91066bb0509176d938441976b1) (k 6 11 0x28ca730c2b5b27b33cab14461a165594699186e10c2ab4912ec8322955454c52c8b93164217665e1521b2a9ab1)))) (k 5 7 0x2e4ab146c11824e890a34ab50aec51b2c94a826c982c5)))))))))
(br 44
(br 69
(br 96 (br 106 (k 4 6 0x23b2136452a46bb13342d2b48d4ed3) (br 71 (k 3 6 0xa52c4994ad2315ac3) (br 141 (k 5 8 0xa733cd71ae5f94e50a8c5f99eafb2c3fabe67aec24e7e5799ec3) (k 6 15 0x284d342cd72fc3e94a23e9fa5e3795ea5414e130c9932d14284d75296a62d84564915153b82a1232ccf30e3a314dd4c8a73154a58a7466a76578a52661242e3b37)))) (k 8 15 0x4f64648d0bac8ba4f66acd24ca2a9e5c59aac8acb754f2d66ac30a530d9a5a98a6aa3a0bb9b89194a36479aacd11b6e98ac3588b13553321142474996295a252cd23c9d589aa0ad4a56248b0c49aedbb191425d99614ea11e44ca259a225296ac24618509aec334ccb39ac230ccb1ae65b4c37ab249c2e52126c333ccb8d8c342d1e14b0b48cd332daae10579629314c835f92e6796b0a739a94831aea7a129313d4dd1b52909949626ac8d7612691afd4614a6baecad28cb133da628c9d2c44f479334b16e8d75098aa50a1275ba62c8d86d9))
(br 93 (br 63 (k 4 4 0x33c56a34d51aa66a76b1) (br 111 (k 4 8 0x2b290ae4374c534e8a32473acb0d3b1ab09) (br 103 (k 4 7 0x2aa0a9d1ae932b47b1929b) (k 7 15 0x14356c61c8cb1c2c61cec6ca6a217214e4d94257250d5b163234ac49948a521c932c529398d34e87350cd348dab1f1635c8e60c92c52d4149e17ae45c9267312729276661cc9da5882962b95153735676282949936352e572f)))) (br 105 (br 81 (k 4 7 0x46c43c2d1f1728d8ae4e9bc5cb7c4d8d67f) (k 7 15 0x284ad2c46b15a6a99a62962162259fc628de935ca6c7b15a10a829aab92744e572c51c2b14db3c2b4b149b2c24d7260a0c2c4df49a1c47ccf2568de7c9e4d88db349b38485936b99f8358564d9974b4cd1bb785b11a4b3fa9c12d2b20c7b32c588d24291a3da6d7212c9b8d8cd26cc1328b926d3a2c4e697053ca52315d362c691a6d7239849cfccf8d91f37e56c3)) (k 7 12 0x1ae9b48c2e5925894e2e4895a82792e3fa9c67669820deafb347f8d9aea30f64d9291ba4da3c58ae5be2d92b16ce609aad284a71ec5b26d461b24f0ae3997c24d463392e8f33e36c30679cc678d8908d666a973f53c6f4b85aa4c8326dbe15a8cb24b90ca5cb355f3054f1bd46cb))))
(br 39
(br 69
(br 98 (k 5 9 0x364c12c42c6526a8c347dc424e521a7374a48f355b232cd38cd744754248d822bd6321) (br 106 (k 4 7 0x5553d374cb48c8c8cb91aec29d42d3) (br 108 (k 6 11 0x284a75b43897685b74ad464284dd29e8a568a128ca72b6522ed0b34e6e47d7461a561aebf8588dac29ba533330d7669d2435e4a38a32448bb6e846d37918ae41926bb34d5a2ed4e45) (br 110 (k 6 14 0xb11ec8733c2766615ea7c8c9c9af5912e524a4974fe3e8a899294af67b0c568ad65a569309333d871b024d8666ac48935e521af29225822c632142a51432984aec35dc30b) (br 112 (k 6 10 0xb129ccb0b1295964797e539f45f9ae8910b28d7e538b129cbf65a849aa9230c99328c129cd7292c34e8b18d88fb0c7b2951ead) (br 90 (k 4 7 0x23cb112b6599e5f8c36b95ac1) (k 6 15 0x7d20c8f2fca74e99a24c9d4491946b0435cdf34d1a61926a12641f48f29d09464659aea160a94294c324d0523582ad2323351219d424791911ecd5697eb1)))))))
(br 101 (k 6 14 0x274731631b354294c34b8f6439214152b4994f3353b48d3333d762ed467d29e67d9c5d9266191c649aa669622b5c2619ac2757260962c5146d7) (br 105 (br 107 (k 1 1 0xbb) (k 7 15 0x4acbb18670c947146447cdf95a363d8b527576b384b19cbba18bb23ae42563d9771f11d72830b1669c23252b5ca2485a36358c35d90b4ad1b1ec5aaed72a10d62d8f64199a17d2e5d946146c1334c961ab446c7b4acbb5c92b2ed0ea291b618972844b1bd9ac5)) (k 8 15 0x964acd62da763d99e41b7c3da7695a5c29e762873b398a725ca6053b54d733ec73b418d714a4e942539ae7314e6626a25e663267695ae4570c9509625390e734a5860fea7284ad314c391aec6c8cd314d95399e0ad679fd771b0a1212dd1b2c526695b257630dbe2e4c56794e9306294f4320c3f9bf3324d770b1722c493365862b45cb34c337c9db25762e5422ec91b248d976d93854e2e47f304bb11b174d929576c3325aea3))))
(br 34
(br 69 (k 8 15 0x90b14d5374b48c5584893744b99aad948dd1c46b95e892b6921bad7334c3476421af334ed238cb041baa7ab2608c8af2aca9edd9ab0c9ab36522ec8311e559ab718c846dba60b0ccd90ac42651923e94ab5826a88fb0479265bb090bf5893a6b94a264b12964a448a320cd313ac356860b2c918962eab2c31070b6eb84274b1928e28c9122fcd746ccd24641926bb34d5a294d714a4baed0b6e8a30735dc7d4e126bb34cc35c58ad9) (br 98 (br 144 (k 5 15 0x9b69a37054a4d5488d3b18df8e9ae37d76b91966f9768e9866bb2455b04aca9e3a99ab1) (k 7 14 0x58aa29ea3ab927a35ac22e53b58b2464ac258c6494b0485986d90d32d4df2ec6692e5dca57237c619ae359aad31fcbb649826cdc421c5d5d46b4bd3d22ab133652584c12c632a0eb45c992609b22c53d4765219a8a9566ab4d634cc30d928c9b236572df1fcbbb8e642457294a824bd9230db24a541365835d)) (br 92 (br 71 (k 3 3 0x28c97186df) (br 107 (k 4 6 0x24d1b2ac61c5e1f8cd67aeca3) (k 7 15 0x13661b7d5f53d2f1055d98655b3c26cab6783f9f0c326d376fabea78de97a7e1bcbb17685b7d2f33c474312643956174cd4b8ce6f8df5d8bb19d2f519f430cab1cc4da56858f6419863707da62563db4c1eda69b30cab4b8cf338dd2c4d536458b24cd10bb7b0e3383c25c8521c91618e62187c24ccecf5d8c3242bb6f8a5324cd3043d9bd471f))) (k 7 15 0x18651976559627d0d348d4f192326b9c461962831198e9c22adae8923c388b18ca6c7085d9ae51b0512294b1384cd92870c94b5328e235e32cb0a3658a3618b11634b4bd0521d825a8912d282a32b12659a13653b4c9332cc30751be524793aa34bc61ac44c92e47b3592192a32c487335b2ad1b2608c1364e6236c342c61aaccb4b8fe15ac32d5be236c34eccd224d719266c24d91ae3fb0576dd))))
(br 29
(br 69
(br 154 (k 6 13 0x141609f471374ad1e4894e45a9822347956913292723c91292c842ed963897e4e4a7aedba4a53b3855ab12921966b9c33334e7b09) (k 7 15 0x931ba56b844c95ac110b6e98a56b642fc79335bb0915a629aa6cc645041854a4495e46d85b22b61247420af24495b29585511134142435e66ada471960857b74892b5c35d0fa6e99a948a0933595ac4ca4c6f0fa5391e56a958213a4cb5c5299a6093add19aad29db217f0b28ccb34c56b0dc349069a4661aec8314ad7475823153229edd334af424c55889cb7489495c321))
(br 144
(br 107 (k 4 7 0x34ccd2d4a528cab07f34d72bb) (br 142 (k 4 6 0x2863e91eb955464982c5) (k 6 15 0x2ec70a2465495190cd354df5d906246bb42d92b9232286c90c920da6679465597661c7d729b216558f68f10953ccd5d91b61956dd0c32e5925db2c186c9304bbac9392ed9ac5)))
(br 154 (k 7 12 0x304d53347922434d33a88c360ac22e4cd35e52c917295a8ab10a321d4b4bd926694f3353b51563390d23c8c3649ba6a91258d0434c7932466b055a27a35b2cd5448b13053d5c86bb04792e4d5a4c248d8fe5189da56cb6f93350c569af1b4ada6e1) (br 164 (k 7 14 0x448a2389ae6e95ac9424d905535449274cd38ae432e821fd4e32e562ac9328da6c1186335a651b84324d51928498441a88c93649b32cad38861b2509366822aca334ccb6091b25cdf19ad328dc21d172848155726595ac917265b54d938899324d52885db250936682354d9b0843aecd31fca3608df1fc2b60a4d99ad328dc231) (br 174 (br 112 (k 4 8 0x2d4c132c5191b4a6f2c8ab453ae465a24dd) (br 96 (k 5 8 0x296794bca0c14cd21c5c95a47996a30f297a0a6690e23d4609) (k 6 15 0x2e4892aca3294b52328485a94a42a12b91952923cd50848c9125698a31648a5264ad6cd4430d1d35d92849b341))) (k 6 11 0x1cc6708326c9361996df1fc4994e2b4b133536d32ac559264d94ebb0ab26ca73f8ad6f89b35d1ea3))))))
(br 24
(br 69
(br 108 (br 164 (k 5 12 0x1948f2757e6e9aa67c2c4ce36beac2949aabb02e8823c99aa524d59275ba5fb0cd3) (br 194 (k 5 9 0x69cdd2915b1b176579ae2c57e539cc295868f3549d) (br 204 (k 5 7 0x33c52962c328cd31aabb11d328a739a52479ab5d) (k 6 15 0xaca828e9944c94e51ca45294e7323cd50dd2851935cc561a1651976464c5948dd2b636479ab7126e2665229ce6479aa22aacca439d14425296ea7a56c6c8f356e3ad)))) (k 8 15 0x334d53143159a1768db74c5618cd35cd5475421ae6a906a14cc8430ccd4765224b29252dd2b6b24c8bf28cb13351215a874bcbf28c9922432cd328dae66a3a61ca6920d348d76339963ab34519a665b5c65b0c62c7642c119a8e959619764cd96ad8dd304d591a77191325094a3355a3356214256b356a504c14a4996e8dd6ac244e494c9555524fa494e2334cb30c9d2c5422d45893ac332c60c2dba42c61a3d1b2755ae1))
(br 93 (br 111 (k 4 11 0x28cb150ca1649b262ae462a3b29274d5) (k 7 15 0x41926a5a66671076f10613b3348d0bb788324cce2aca31ac2b14c2e4c92766691a176f13b871565199c3f1f085dbd9f8fd3c69a6697883c392334d1bbf987af92342d334bede20c97a6cce19d6fa78fc1746b2c4a38498a1aca34be3a356762948d3546b6b9fc498f6558ad32d5519ad71aede1825d334b11af0e1622e8fab91acdd35cfe20c7b182ab15656a4ccecf)) (br 111 (k 6 15 0x62abaa9a86b92b5a69d87f95a6d230c52d526cb0b13657239b0c1ac9b1ed868f18615a6cc2d3b30d231ed722e596a3) (br 81 (k 5 11 0xd709b1ada66b982559fd2f093619b26ba3ccb1966f) (br 105 (br 85 (k 4 5 0x3397c6bcfc8e8cecf18a7f) (br 97 (k 3 5 0x19e9b1cc67c6d2b) (k 6 15 0x12c828f258cad1b0ac6f1ac5c9622b4b13f8932f8b137a6c7b15a314b14db3c5c9626b9828306f49b2c1bede49a1c1734b4cd1b47ede29eb1b349b514e19f8e1424fea7))) (k 5 9 0x304e1364619964d95632c9b669b267182429222ad3a30db2730cf4d9567f))))))
(br 144
(br 19 (k 7 15 0xcb1ae418c3334cf1b2365b1567f091a6d1b42d726b996618d75583aa3ab19073f07d4ed328c699964998647946df14bb7b3e34cd531469b351d3f88fae49b35ccb67a5e6faec334c3509124c86aa84894956a176cd2bcc32fd62216a1464b19be5da3658d9aa7ac5ba26691a84b162832d770916346d5348f1665b34c32a6a5a369f95ed718b1d6093d1966195edd495c28b) (br 14 (br 69 (k 6 12 0x2b28294ac111294b345098b1d19a4a63ad5142990d591c649ea3227aa56e9ab0908db74c561a123159ab127a30d1b6ea4ae1) (k 7 15 0xc92ec70a2525464559862ecc32ae8630cbb2acfa21682aecab30e3eb923c0d32091c66de4c3153699565d9871f23d723ea6c2e5926f9aaa118261976d70c92aeb2172d348cbba794342e3a176b96185dae5ae34cbb46cc392b144cd1b5d91b61a46dd0e135d094767eb794b48e9e518d73797646cbb678b9315becb)) (br 69 (k 6 15 0x4488f2ae72356323153258cbb50b341768cb74d3b196aa78ab46d9a4c91b32d82c318a2b329414a5608cb6a8a14ca32d7161509aa30d8b1d292588d79ea324a5ba6ac244e67a30d1b6ea4ae1) (br 101 (k 5 12 0x35aa699a173f5bca5a474f28c9f92ea79ae6f2ec8d976cf1c284a3adf) (br 110 (k 4 6 0x37c336668daec8db0c2857723) (k 7 15 0x2ec70a24651c525187191566183f9becf177291570b4f686474c92ecfa2ecab30e3eb923c2374330c52d53699465597661c7c8f5ca6c47467668b9649be14e8ea36358f64db4cab6aa844e555186c92eeb2216d348cc32ee9e2acc32ed9a182d32acbb1a65dc6cc38eb1426cbb2ada66187f33cbb1be362ee16d7))))))
(br 154
(k 8 14 0x19f5bc9bade6ad2d330c95c9ba2c4c1244c96693d565ae19ac1354b13768a48d43a7ca449549375722be48edeb95f442eb36123ca7ca5933914f325ae30cddac8a13563aa2a721929cb0d63411be4d8fe518c35ac67abe9ba9ecb26ede4cd439f8c335c7f33e362d74332d330c333d5a8e9af1b12653cada6e10bb19acf568c119a65d55a95fcd72aa6bb84c99e92f3353d5c89eb04e13569309186a78914ad9a5a9aa53cb0aab1d5144ad5f4f53f6b8ad1aedda2a9f2960a722b4bf334df16246d2b2bdba5f9ae4e55ac324639a6c4e91ea30b530d4244a4a56b4dc22665d9a650d24a8a52ad0cd3866669cf6128b)
(br 164
(br 19
(k 8 15 0x2de7352c7f19ad30ba64926bb28c5d9726e996df29642da647ca31bc8f4bc7f9990bb790938636374cb6fd74658cd28da628ccd4563628d2f5d8bb1463c99ab9374cb6fe64699564ed8634cab859973f0ab23c9b398b63f8a732c9330cab698cb30c8f6f8679363fb352f1ad0524d7629c56b7d4f4bc6f23d46090ad52a3a16a60c2ca332cd330dc25149d23e721bc2fc737094697a4d59948792fc69b845fb049bb34d5848c1354d38c85f9aa67c2ccd4ac2fe6641926bb34c294af2edba5fb0db28b)
(br 14 (br 69 (k 6 11 0x125474659873d176698bf61b645696a6e99b390dd2d52f49afaacca4b58e1266b21d4993852611e7d32ca12b54ac10dd5295a5a982668d370a3a32cd36ac2424d86659a719) (k 7 15 0x274ab15633cab30e86414d5bc89334ccf2acc38f861a5e43946e1244fab91568f052b24d53348f5ca6c6197669956a113346d2e34d3b1b31b42e7e294ab3f842696d330c508d6aac6edea71a661a16558935db5c46d86858c15588db0c935db74384c1244fa32529464e1358bb28dae326aacb)) (br 69 (k 6 14 0xad4ae4aa0a7a8eb84a9ac3390de384b537526306b26aca411e4ea3abf354cf85a5625e8fccc935d9a623ca12fd86d90bb35d42384cd3655a2edba6ac2499986659a719) (br 101 (k 5 8 0x1be67a7e7d0e1504fb791be6694682d5451b5c212ad374a5709aa6b) (br 110 (k 4 5 0x12621aec99a7e9da36c3) (br 86 (k 3 5 0x61b84cd30451986c9) (br 107 (k 4 5 0x28cc10e6c314a6aaecab) (k 6 15 0x4f4714640e2489c2656746a99a4edb44da18669c491304e18f891384fab914e4ccd35d94649956891568f030d92479c491385728ca6c8e9764899217c6f1fd4ea1))))))))
(k 7 15 0xc52d464a122d485294d55c9b236483510ad6c88f648ad848a3265726aa4435592849b3410bb34d723365235e8242db2366121acab8ca848d91b4ac5b698ad4ad56334875d85f33d9623ccb51b043657226912508b94bd5a6eb8424ccd48d599494a0915068a509956114e73142b0ca48f355b22244d28465b7447ab5c237452ab53d848d32eccb56c3991e94c8e328b)))))))))))))))
  · exact (br 101
(br 145 (k 7 13 0x28284aec7f28cdf1be4594e2ec9722cdf629355067a30616314c999a1c84a3abe8c1315fe8d8bb2c4c55c91b54cb91f8ff31dc4588ff648ff669474cdaa6ed34988dd4c61214cdf5cb3c28e9e6f8a753cdf6693622d1b37dfe3761329) (br 153 (br 107 (k 6 11 0x14a335721e4cd549565ed839fa3e9716e4f1526698224c4b54e7e2a73fd799e8f9fc6097255a8c6096e8b) (br 67 (k 6 11 0x334e109cae6b22e54970a122d70b98929a7e4c528a585ad694a829ade4649c242e628490ba796c20dc2b1a632b) (k 7 15 0x2e28fde6b22dae56d05328eb2b6b343568ea682dae51b85cc42ee8294c2482a16a684b9488faaa51a7a23708e13553746e6230447cfecd05311aeca35ca1363252a69aa4dcd54a5c23553798a1216ca337cbb5c867905c984e2dae531424974f10958cc53384eb85310d68db35091524e90960956aae2d2e1aa8dcc4316a63d886cd4582968fd660a9aadaa6a52b1a9eb9236a7ac64b98245b3494c25765f))) (br 149 (k 6 13 0x2ed374fdfe2593655dae9314b29cbb37dfe259af730305fe4d94b415ad76ab9415ae7e22c31a9d418d90763282abad69292e3fdbf53) (br 133 (k 6 10 0x11b2eca30c18d9465da7f4105cb355151976abd3c8d946a797725126a705353e7e151a9cfd464195349ae6df) (br 169 (k 5 10 0x6aa2c8fa8ecd274331164ea4ca0a4a37b0ea325c45b0e37a1241547928c54a6831b1266790edf) (k 7 15 0x18755d8328e12e36a7a5c26cff92a824591f84a9ebb12e94897c1cfc409fedf27e8f8ffa38d78da8c28dfe2f9ae1c2933fd2935e37730fe4b91651ae6835ac3fd1622d3a6694750576505464dd311477f9ae70d0494a6e98c2451cff4c4cd31a9e3763))))))
(br 133
(br 81 (k 6 12 0x224951c2329f652c58964389539956cd14a08c3ea36536ec495624a9128320a4a96b432a59a3348323d82b90998965aae6c6172cd325febf) (br 93 (k 7 15 0x11b50916cd132589510b54c8f71b2bd9a38ae4494a766b049324629a8699926bf2529c93246cc12bd7233ab893c5d64b14629623157255b7c62c535c8e214d124a936cf1514b4c15c83068630666cd26e524e95921d56dd) (k 8 15 0x314a5608b9dfd495496ad737c6b97eb68733fd4e2051b3fe4acd05318d7e53b84409734ac50d8e520ea52ccd4b285ae70b74305c257814d8254a5c5b9c28b0deb18fa45abdae314e12bcdd6f97e930608b6976b97e0ff53b349fafca10811959a529c2dd45a0c1cd3f10cb519c7f8d8e13346320d23458cf2a45ca4a4ab14a1a8e20e36d7579312d4ff2e4e1324cf05ba8a7e968ce2e54937486a5d0c5c91e7f98c6e85cd4d8a679cc831ba936fa6c2fcd7988d7314255725f95e6b98a39aca3a18a6095f5906690b5962cc4d71071d2e8504a75337c53a826fd0c5659ac5a627090e579af3318283408669be3cae5313051d9a860ccc5fa0dfeab)))
(br 145
(k 7 15 0xc92fc16eaec38cecd2d462abc295925496a1735a92a9ab3572252a1424b927a8cb257e2e5821731d2947f94a539728eb258a253375fc3fa9c4ca1258a549b0cd2449b4c919a6a52bf2524cae5aa1729695e45b148c92a5cb55be50c9526c6b67840aba4394e6f96ab914e5a972cd2524ccdf52cd65459352d3652e87096eaec608b7304bb2e4af6e8733fd7ea3)
(br 149
(br 93 (k 7 15 0x8eae5554f4539365f8a12e63ac911d5c85cccc9b9731d64b14a591db194999cc4538278fea70f6b55aca3ad7b364c1fd4f8339a4a51ca51f4b1ad4a3d756ba1860c145f9ff291ff4799b34b99337fa62df12999a4ab5a8edd) (k 6 13 0xa735cb72d4af0b0b628ab1502b582feef475b481708458b957ddc5c9c36d6b89f95ea5a666fd1e621bea7275153146320e3a08b53b3466afcd713366b14837faac5f95e93))
(br 93
(br 161 (k 7 15 0x11f6ac24b51029923ea72ae0f8cebf14ea0b04205325396aa0b145ca9253b245a936a0b3c0ab6a94a62a53595aca3a3ea5a9f4d1aa64d8ab399f05296a7cd57253c3f92ea7b04ab8ff632b25194d2c6da0f92f1b1355c94a4a94262932af6694d4a46ad0535848c529c2e54929daa6698addd1d6b5366333) (br 165 (k 6 12 0x62dbb26ccd137a8a3f7333c67a4ca318a3ea3e5651f0c1cf99f47535356694d5045cb3d1f84867ae5511aa679bf475ad4d9893d23eb9324c518284916cd19296b7dfe4d69f33) (br 153 (br 53 (k 5 11 0xc911238b04b52c427acd4c57ea12544f6924ab54df132648ee9eb1460916578bf5352947e12dd) (br 41 (k 7 15 0x1fe9adad4f2aea7ad79b09ba3282b54cd37cc95c8b937ccf4a8df22542334c9167da9779bb557e4144649eaaa0b4725b294f5416283e98a50ae4cd29a94a3f096ee2c1056ade4a930572508b9182cd5f8cd628bf314b92bca9648af6f8316b2b926acd5adbb73) (k 8 15 0x2a2354c933cdfa3a7aa6ae437d727728429a7d37d725352928e12668cd37ceedd1711a49e0e7475dd1f3faae6fa9c3fcc6425313992651afc2659a5a9aa64882a32cd11a408fad537cc91aaa95c85c96a609be5b4a8b92a4c1324df538b91ab311825cb358a14e6fa9eb9182cd0faa6a5217264d1c8e8fc25ba3b2364e9823758a64949325fe6f84f55c5fc6d6307f4c87f53b048b668b90cd265725f12c8d5794d292d537e6373))) (k 6 12 0x1925c97e318ec31a6cb58c633136431425f98a6799ae994c6498a9ba3f731095c98a4259267a4ca3))))
(br 81 (k 5 8 0x4e96ad71825496acf09567a52cd12544b24b11ae4d5252c59ab9) (br 73 (k 3 4 0x2d4671fcaf) (k 7 15 0x2fcb923eb38bf35cc535ccc6294e636ec25299a3e7325caf669c2275aea9dcc33cb11fd72508acb5d314745ca6f476297e27ee39cc7f53d0c55ea647e869f8c54fca714f6367ce629cfe338c52c4a75a862b3ca9a867f1ad5e9b1725493a709ae578fe19a42a9c7f2bd368318ac994e29c7fb9b7641862d4c6320d368b))))))))
  · exact (br 74
(br 112
(br 101 (br 148 (k 5 11 0x2a66250a3ebf64430d53674f4989428fb349994e9d19a9e8d7afa3ed3) (br 92 (k 4 6 0x99a4c1fcd36fc2c92ac49d) (k 7 15 0xb12b461a744e8f256b7c53a163fb34c10df33662304b237d338f9ae892364f5154d51db0931c895d5acc346c8fcccdfc493d4770223f3343d1b37ee22373d5151d4d7724d51d26685a2b316044996371cc91b30cdfb493d42e82a90df8f88d998a59a66fc7c8fa25259ea1749))) (br 105 (k 7 14 0x5a4d9252b49b33112966a0aa5d246c929524b24a5493acf418d8166c752451eaa8fb250cd94866d24d2526d22ad124c9b2ad099569aa589b24494a14a3ea9c8966a6c2c5865a8992d59a52a8430d4b2155a5794a6c9820f29d5ab5c1ccb526458c953321702494b5c9a9624cd9ae87f275beb9) (br 133 (k 6 13 0x1cc5f95a5396a5ca4ca09728314e5c9ae4f8af093329aa8b5f8f624c9f41957330ff27e677b0b92d4cd57d5c24d825c89319c8b5f9573f0b90ccab48d7e6c96a6684195647afd16df) (br 85 (k 5 10 0x9aac5be54afc5793ad70b12bdbeb92d41e442aa4df4e95e3594ec3116cd) (k 7 15 0x141495b2bf3749d2d4ad334b735c8f91519b331737b13a13aa735d52669ce1e334588935f9ae335ba738d8549829315256ac4cd15aa488fd2437a1e97b5ca154a741527323d7ed94582a48539ab647ac49327a258d61da5258d1e4093aa7115398ca4eb74ad578d92e4ad6fb0c538d6a38d947e1e275bf23)))))
(br 108
(br 105 (k 6 13 0x4154ec32449d1869b2c4a298aaf15ea12b4618fa92ae42bcbb30e8269d9163d4794b5c52932304632e5aa42e82175a11732351e5331) (br 133 (k 6 12 0x1235799a7fafc9735c2e4d598a928a8ff1ff3394a4a82899a94d75a477a0aec94a82ab8d5504bf6fa7e9b0ad579765c929504d55f93258a0a93) (br 97 (k 7 15 0x8f3110f46c699896246d694ca8a23731375555856996a2b4d6243a8bac493349052cf452cc63643e4692d0423887aae999cd912fcb18e24eecd2608ebd8e657c6dfea396355c9dc3e47291421748f48ae23893213a8b43d25a09635142bcbb8dbfe5305) (br 93 (br 130 (k 4 5 0x13b294b9252a0a4ad72c24f682ff) (br 146 (k 3 5 0x6b99a99294b1) (k 7 15 0x4b4691d4a8a654507fa9e7a62972a4b5448d476f9fe4ca66b1246b09625ca1e8d8a6dcd71155a6a25ab310263234ca9a99abf3d7fa8a4f545546766ba1f411fe2989da8a7fa62abc8d0fae91b35d0fa094799ca44ce5315))) (k 3 6 0x14e92afcd7334b9)))))
(br 160 (k 7 13 0xc3156cb48c99246d520a4cad48d932b4a46a3a1630cd30bb98a76d53fe52b12b430cd78da46dd2aa3ba92b4a7a4f57e47494a7e5dbfca565899aec43e7aa9a4dae3fdba35cff0d74f4ddb1aec972bc3fd973f8590f176d7375861ae61a6498a3b4928a61a3a58ca46ba25a6c1) (br 164 (k 6 12 0x5bb0c8b26d4e3f912cd2d424b295d899449474cd0b24d296a93ab937451d0b9a91b34daa4f4be90bb9a6f5d1a65396a61e1c43d0b356eac197f330b56b9a634cde9ac9652c1) (br 168 (k 7 12 0x4cb55694d4989966aca430e7612ec34ce8a7fb748ea6a132bf16d1fd6a9299c5aa634394899624910df5a6969788166c74b12868e881baa5e34d322653350d9a58ca58a0aea66bb2bccd98a646f030c743d2457662b7daab9312b4972224992e4b530d5d8e9629a8ad5b4dd2d2a726465ad466b0eaeb0ca3acec3a1e9bccc37a6a58c9652c1) (br 96 (br 176 (k 6 12 0x53a247d0cbb5aa4c32e4b52e35d1ab3327e57a364f5475d9a62ecb15758632ca3a7b5d538d330d6a16a61cf5434ff0e35c8eb34d32c64a336b9b133f4d54754d3743e6729) (br 180 (k 5 8 0x20a58a3b1f2bb0b51c32d236196a1a66f2371f4d4ddae8699bd352c64b29) (k 8 15 0x4cd5d13305474794d429d33264d5c4962a92ba61a66b9135247876193d5a8d8cf4d2b036d0d391abebe9ff311819eb6ad8b3ac293b4fe631f4d41491250b76ba14754e62d0db454e62b6d14b1185a2adadd4d66613346eef5d1a1aedb437d149e865d5e77352c64b2907fb2ccd3555251d3342c5ab157230cb517d9893550b3ad48ceea6da6ed7451d539897da28ff589ba9accc2e4a1ae86fa2a6a58c965371))) (k 8 15 0xd337ca91be892646f9521853237d47b4b546184ba0ac32ad336593218699cc4c518a912859a5695d26462ccdaa1a47d4eccd3542d5ae5799aa11c5ba4ed453fc2bca2aed1525d862c69fb0ccb9d9337fb744ce6251c9748d86d3276d558ca442e6a8e85a91a4ca6692922bb42e52265251be4ccc491448698d34b97654a944b92257ac44fe3e99a8e85c14a5a769f93f52e8e85c742ecaf4ccd334933828d34c83123a0ada4b8a3a5103218c149298679408cb2144cc7c6f2a479509052852258ca58a28ebb2bccd23e15669cb4af4fe16df11262ad35d0d38294d34d532be1687a3733082cc5615b6664cca5aab9)))))))
(br 84
(br 97
(br 98 (k 7 14 0xaf9ec6d0f4745850216379584b0a849a204ff2da3e9228eb24d73892353853ac440a46bc9fecd41597292a624c9db249eacf2394ce494ac213682d927a669ae3350507726d2655ac596539b3312528ea0ab9) (br 92 (k 4 9 0x10f37ca70915a4e14e60a9791b37d7ed91c2c1) (k 7 15 0x1313eb6438992b12741f4cd415b258982649c2a726c669c28a94e0df66ac4c129c9398b2c364bb56ccb3eb5c4e89d415965f90f53926292aacbd670ea4dab6456923894ebf12953c15b209d579bebf4bd92325825a894a367fa9d9aa10872fd2f20ae110e82b053a20ae135d2f3252643d1b53976ad)))
(br 85
(br 112 (br 92 (k 3 6 0x3f9bf1f42cb516a93) (k 6 15 0xcb2d4b7335153050b5248f26c9d1be609aa89045afcaf32d12d711f9989f9fe8fcccfeaba9659d432531f13ad78d95edd17e1f4dd14caf37cd54496e4e926a1)) (br 96 (k 5 8 0x2be8a32c7d989ff3318aa49ba8b1ba991965f9bb41) (k 6 15 0x1becb2fc315336592f6b97e6f8b135c40a62c52859a196ff25ed70a1628c258b35bb29046cbb4fe534314d531aa7f9ba935aad633529998cd6f8cda48dd37c62b3672b9)))
(br 101
(br 112 (k 6 10 0x4551f0e645a8249cfc4f916c7839c2c8b35e7e4d5398fccc2830599a2a9499a58c3c9499f23f7758cd799abb1b19a1728d2949b5f962df) (br 100 (k 4 8 0x21e1e5fe52cf47f94ab12fc4cc939eb5d1d) (br 156 (k 4 7 0x514ff1334fd9a6b840b34d724d8b2918ab9) (br 160 (k 5 14 0x3550509e9ff1b43e6213f37d4742d3639cc53b3fd8ab1374bf14a8e9aec1) (k 7 15 0x2054546cff266d519a2c446aa691b356a284c56a8936e8a9b5c7d3fcdd1ba5095a62b350519abfae816363669ff2354c836f8cfaee204b7b1b34d799ca48296a1be37a6649ca499c14a5628bb253336aae44a6ba538669af2999b0415db1906a9a666fca59a35dba27a49ca58349)))))
(br 93 (k 7 12 0x17e97ca50518a4f54952c98c152f5cb5421d2f414bf94a82dd13252a826a949474d54a541978a1314dd2e29ca6653ae60a4750512998ae28ea0a8d12991a657ed91314a58a419125c84392699ca49917e97d05ae29c8b35d33505bac113a5794a978c5438a1236a5a6696b15fe4bd498eb244a5ba449fe36662b1) (br 145 (k 4 9 0x29c7320efe2c70e49aaeaf18adf) (br 73 (k 4 8 0xaf15e5b9924cdae2bcb78290e29cc92dd630b) (br 133 (br 69 (k 6 15 0xff14e6b9cc8306b994a3bfc9d23d375f8d9354d73155e182ff5396f332ce970d73155e99d5c334dd354b53154e374ad5b9334dc9d5f8bf41cfc5f906df) (k 6 12 0x2820bf334c7631cd4e4caaeaf0a710e7e970bf355726ea920d5648ba40d8cb88d27fe0cc62fc66272ab98c33a98872c4a754ca6334872fd06df)) (k 5 7 0xc92b6c51b2cd2822d48b3989922d06bf132af131a18813256b476c6a7))))))))
(br 64
(br 69
(br 108 (k 6 12 0x529224e99a7d1c489176578bb9b8c32ee4a5849a38b146294a41a84b1216509be58982334d75d845652b150586dd1055d962498e12c5a6a7) (k 8 15 0x2bcff4752f27a988af44aa266da4792644ee7a97aaa3352f98d246e8d33760a2be7a9799b1f45166ca46996e608b76b897ab4833348f618d534cc34d8ab26cc36e83eb4c9326d0b37cdd2bcb73554e2b4a72dcc365b8469a36224dd66897a74cd61996a106299b31b48cd354dd3c837c97618c2b62df1f53657b1424ccdd9d3d619fedd18a34cc34cc25cd8b53142cb74ad28469224facd9493119a4cd0598b1672b1))
(br 85 (k 6 15 0x125272a8a3f335d89996b2958a92cd35c286cd4f46696a53ac652c55042ba6fa66b9669ae65cc423cdd2b59a4cca765b046099666b8483) (br 101 (k 6 11 0xdd2ecd5252334d75264a253234cc836fae49d0cd35e6637824d8a6bca5495564a53b049ea963c962c91bee1) (br 93 (br 110 (k 4 5 0x2a2d90b15c93366ca541) (br 83 (k 3 4 0x1933d21d05) (br 80 (k 4 9 0x494b524a9919d9a3358a6c9beb9) (k 6 15 0xd923ac90990cd254cc8287e33a8a7316a4cad692a665326677669820a68eb358a267316a894ccd256c9beb91929892537c935c9629b)))) (k 5 8 0x25c70abc64ac41f4995792566829b34a1ac4669cc836fa469b)))))
(br 59
(br 79 (br 85 (k 6 13 0x2670f162628ce879cc15b33669ba272cd629967f0731fd62850a4cfce68793350cfeb5274335722e562970b92c59a629ba99aec3f93a83) (k 7 15 0xa735c304fe42922669336f92ecb043ae54918c9f8d67310e836f810f6331ae62190691b7d3319c97659270b2764d8a13660a3586aa76b94c5620fe879cc53d0c43cbe43d0b39ccd9a24699c3c64b7d0ebb)) (br 108 (k 6 12 0x5b96241b26998f635d26355374a51d91aec5d9bf0b0e19ea0a58b4c508e2534451c4bb1fedf6e98ac3) (k 8 15 0x1236fb0cc534c91354a396e9a9aacd0c36f996ff135449425686d5c4669c46fb2ca70758b3118a6ea6b4116747d86196ff2dd3566a6230ccd11f3162ce482ad22ad124c8bb0b643a6f5d15a6e9629799a451a66187f43d766d19abca629ecd6525a4892ba5748a2c70a3fd3b9aca6c23549919a97ca6a235466a5f29a4852b2cab14b8eb4c5db0e82c12c64d98658e16304d535ccb274cd8d8c335d0b32c6bbfe663052f8787d13a891628299aad23c9b15a61a844e95a5bb2c43b5da632cd530dbee1)))
(br 54
(br 69 (br 112 (k 7 15 0x6e99ab123ca12b457473609be6aa249d35c1be8dafd6210edd2b53a1425b9624cafc9d6cb0c6093a508bf61a4c5f8d961a469b0ab6693a1febf6c9ba6a9ae266bf2bcd760c2c3355a4d942d30a539a367f9aa4e4692253acb) (br 108 (k 6 12 0xc526248cb79491d9b86b95b6327a9491a30ccc94a63237f931315aabb0fa388aaa62a14957e415416e89d284a562b0c17eb717e58a4d239491e4ea6e2fccd7f89898abf6ac2c4a5aed3) (br 96 (k 7 15 0x6aa66aea3a891e49915799a7e2af731ff6343d335d89ea8ebb1775743e4624d3d8d8a9b34d5559a623cd761ca4448f28e932354c537653511aa1a661b35754bc9acf653490796598a3fcbb4eca4932c36e8c5375ab41) (br 156 (k 4 9 0x1f49361a3edd29cbf31531) (br 160 (k 3 3 0x31498b5535) (k 6 15 0x2bd1525c44936cd2c666a8407d6ea8586579565db7ca71febf34c6f9a61f467668c32ae76c50dd2ed5e66b54658cb6a838ca48962cc45153b3fdba669aa3566351)))))) (br 85 (k 6 11 0x569ba29ccb98b34d531432a6a988611fe922ec892c5aa2bdba3558a4d4c59cae42ec7f1cc83538c24c93592a82c11123f95e6f93ae1) (k 7 15 0x2fc1cd0f19c7f8d8b9578cd1626c94ac56fa469b06690e48a25aa628a1234490677f8e6bf31462b55b217e890ff5fa847fb15924c525588af28a32b35ba1ccff1331f4994959a5352c1f59a5f26c92936871326fa4a4dac43e87b1cd4e4ca4abf5caec2fd922e56247682356621fe9da3b414c5823349d37dc2cb)))
(br 49
(br 69
(br 108 (k 8 15 0x8291abb19a58a0b0b34c5b9fec310599a4a6f9294dc653fcd55d8bb8d9a651c62adcff61892a66bb42cd318ac30e898aec929bf0b34ca396e7fb0c63850935347137d7628e7faa7332669fd0462b7e16698ff2dcdf618999bebb2670b34cc30e853cc4d72aaad0ca2b9fedd3148b7113f37d7e6a98a6095e82846a3b232dc9311b614dcd53fd76699875d06e9ae9323e8e926ff3557616ebf35d862ed0530da627e6fafcd32ee1749) (br 88 (k 7 12 0x61a7670855abce109d3784e5bb0f0b291c3411c2668cd62ce46597e32d8a568cd30465b54b33115e4a58648c272dcd5668c5334d5988cd23cab9c8994e459708d3354cd1bae13046371252b8ad24a6764eea22666fca561a28cd6546ab7cc398931226824ec6eb867335) (br 112 (br 97 (k 3 6 0xba35ace43a5e9d) (k 6 15 0x15e2b4a755936cd35cd52451b2dc5688f538ad55ca735caf85a468db045595e539aadf11e5596e4c9ae50b4c669826fb2c37d969d)) (br 160 (k 5 9 0x30c5fa9661da4a4a96351a699a166192c6b9866117ea5d4c9d9873d) (k 7 15 0x2ba99a24990af2ad1a4c9635e4bea467fc2c3e9ba56a1c69cdeba132d72451d3ff0a6193a1ae65afc56b352f1ba56e148a4c53b3fd459aca45f6ba30e6a26abf08a9a9aacd4be522cd44998339aab9afacd19b751873d4be5349)))))
(br 85 (k 6 13 0x1fc2f97e7f98a6eaec972bc6ab7c1fd9a62ce441929998dd355324d64aa0b04659725fb844ece194a8237e621bee14e5414ed319a93b5049acc4bab1) (br 101 (k 5 7 0xc12744ec3c324c1a0a4a3254ebb192708b927562df) (k 7 15 0x3eabcb129cbf17226acd6f8af8da469b0cd4158a2257e122cd1aabf4953931482a4ad937d72245416e87fafc19c994959ab9172c5375422448d1d45cb5499a4acd375822ce6ea1c285733d0a2609426eb341839f7fb0e4d8695caae3063abf6489b3346a8df6ca62b92fd62bb))))
(br 44
(br 69 (br 112 (k 6 12 0x14c830ad304dd589ae305262fcc16cb0ca718759d475f8bf6b8bf304872c4cd57aae29c49a52bf9f8bf2b5bf0b0d551529539421132956b4c5fa96252b1454751fca71848d668b12b5a652582cb) (br 96 (k 6 10 0x141354414d28e8ad98da43360a3aa76891ae5f9ba98a6426b795a6835106ba766acf52fa0d24354a22c4ea3550b4767630e0ad9) (br 108 (br 105 (k 4 9 0x224bb29c9b2848eab4c530cb1) (k 7 15 0x20c5096235cff499065046ea4a3aa9ab0ac537163293564620b9523482cf666bb1624e88d127052c5422823ea94931ac91274711854168a49a844895e66afdba08aa51429d6b8a562b0c2751a6aa3a294d566ace1babf588974fd534ce0b0b)) (k 6 14 0x12303ecd5be579764bd1586dd13551c7d2dd8662cecd51352b4fa338c329ccb46f36479aacd0c358dbe5fa1666c672c27d66bfc8d91e24432ed26928489265ab31)))) (br 101 (k 5 8 0x16c7f19cc125c928a653a66bb1823094e9d0c952e4699906df) (br 93 (k 7 15 0x649425896a6f9aa60a4a19341495054a4c162bfc295256c9be629aa60992b91626e8d643abc46d22508c21847d495b22859258982cd0a7b192947e861ba5c9833d334b191cec28eb52c5354149e96243b557260933504a76c9bf31) (k 5 9 0x6bcf5052fc364c51cc836f89320d5e1b2bf2dcd70e6878cecd12641abe369b0cd55d364b9bf23))))
(br 39
(br 69 (br 108 (k 7 14 0xd755494a72dd2b4c54c45ba461ee6617edd4c48f35c6ea84c5619262b5a62fca13147fb76177117e5b88ea627fc8c5320c934cd762b4e135da65344561d74499069ea6619add0469c4df5093a5bafd8635ca769899a7e6fafe1749) (br 88 (k 7 12 0x9911e34d4e9284bb0d0b2edba5698b291ba62ce41be60b0d3b2465bb3460bfe5237466b16720bf9c9f4a1374992b5c22fc6998665b14ad98dc4878c33368a19b1b48cdf4cdfe33662306821ba56da437d0f4cd969eca4d31a689708669fedd19669b867335) (k 7 15 0x5a46196a186a12446ea34adae86115a98a348a1875746d0f34e6b2916e48c834f926891ba6288a98a642fd2f94d446aa161aacd2fd2f94d2426369ae88a30a929a88dd75494d67b411825a91e12cad5b9426b8ad2dcbf65a360dfa4a5e9d24d862d453b04dd27e6fafe16e1))) (br 101 (k 5 10 0xdf46d1f172649c26b93b331ae430fe4e92e609be830ff5d93a4ba4c9891d6498323) (br 65 (k 0 0 0x0) (k 7 15 0xbf0930e6bf5c93b539ba494c129ca1374415475ae6651e862fd0549ae6ba0389f51f5c9125393d629bb291724494e62ce4629bb41228a1374bf1ba64ccca3ad652d0c5c9aa609926ea4e9217299a46cd37c50c934cd72a0b54c13266abb))))
(br 34
(br 69 (br 108 (k 7 15 0x2fd052527f9aabb15ad318ac3082b74ad4f4c594af2374c59c8dd554c5b08c3194ad35cc520ca798e1435e629291d5698a584c16e93d262c519aad376bbad0c54153d94ad270af2b08ad35cc529e6234cc3aee6430c6529e626b89ca52bb19b0b34d5a0ff5890a4c95a66ca5512c3416e8d562dc41ba5fa0c9eccc935d8dd618ad6984eafe1749) (k 8 15 0x1e489264568a723d313145dab60a2b6ea35d634cd5348d7e234992b59a2ecc397ca44cd5315acd4be53491054be52576d2bca6a52d2fa4d0457866398bf11cd717e73558a6334b74189d8da462dd234d8df275962acad2d5a627586e1112a887fa8a3fd453ea3f2925244aab516e844ca55a1e4bf224ad988c12b4dda08668f2dd2b4899c81ac7f9f51f6e8992b59a6a8cd62ca4629aabc99a4c95b31131b4a4a6e95a4cb84628996e8dd70ce6e20f25f98a56cc45e66299262709829286b2ce3ca0a7d1ff1f6e8994c55a2fe65cc53b62ca45698a384796ece70ab1)) (k 8 15 0xc94f4bf09320d5e3346299a7320dbe2450f19c7f15339a1e33b34af8da6d2313324d236093a126c13252e48d3320dbecb0c93364a449962fc52912d9629ba224c53758219add224bf5886f8b12455d3e87324e3e62ca4c92868f98b3913324e3e244fb495caec23cad669765f99662a829c90b0dfa1abb292d67fe0c8594e5d94ca395d4d6533316244d4c334dd37d4e85977491ff395c86e9cd531fe5acff98ccc66a974950582266118b9398a747053a3e3c1af536553d62d452e667350fe39bfdc22746693a7f2bd06ab))
(br 154
(br 69 (k 7 14 0x10b44cc44c53d262ad94b34c88abaa2c3356765799a4cdfedd1ae32ccd3c8cb1c50b44865cc487cec9dbfc98d165247d4742c66a7b29a4b04284791ae8ea2498a3b4960d0430cbf334ff6ece429e7a928b1304b09613e892a1554619a73d21e8fb74adb4855b04cd34c65a75120c28a9beb12666fafc9295a6eb348dcf652604bf4bc539128db354b37e9235c8fa2ac324d2326c4eb2ca2b4e72e1) (br 112 (k 4 7 0x1fc5c99a6b97eab24c99926cb) (k 6 15 0x1332eccb24a1ecec5e5734594929a4b345cafcd71aed55042c4559235da16cd19abf32cd75ccc4a2a766ba625a8d7a0b04246bb20ccb9da3ac9)))
(br 164 (br 69 (k 7 15 0x69a16d519a336ea57ccd4de7a3565f2929614ad74ecd59ea5f410659ab3358c835393a27ac12bcb54994b336364d865c1487335a64e55d37ccd618d317ec185b845b8d729cb1afc5fa5e82a4c82a7a5fa0c46a7b335d8a14bc9d1c42760a66b74234df335424c9ba4e96ebf618bb52d056989faf6a988d54e666fafe16d9) (k 7 13 0x15e244b519c7f2be366fa6c3e8d629d424d9ba2c7575f9573354b416861726eb353d1bb052991f52ca12fcdd999250fabf2d4c1374c949aec334bf14c872ee3335e66498df41b2c538ff5d8bb225aa6ea7219a9eca5413fd8214ecd2fdc2ab)) (br 24 (br 194 (k 7 13 0xaf2fc1cc836f95e366369b48c476525c672354cd30662bb176589c26693a4c582cb0ff94aa2589c29caac6e9691a4d9a88991a48e9aa5fb66624146ca164eb8672082d74d5374c5509324eb66525446c9bb39314365867fca5621052c62ad2b025d891286bb29265828b) (br 69 (k 8 15 0x2646594e4c8cd2658a13325508c3335ba30d471a7239eca444933310df5fa0a133293fcd55d92342c8354d364bd671e53d415a653586d91824894a56ca720ccb508a19290b535ba3655ae119a5f8cd0d4276287fb7d0b6e83553d5f90653aaaa10df5347161a165db741c4a7375223094252b148dab5b215a7117c8329e621c4a115e42d9b39143891626a8a4495a4690bf5095a6ea645f96e5694ed97082ad1a35542285155a963293842ed7e58b6450a658371) (k 8 15 0xe142c60b2c0cc6b91926374fe127291bb4160aec6a8ff94a829c9c2ab0b15797e0e641b7caf1b25799b1b4da462c4bf58d4303f90eb97f8b998ccc94afa37dff231ba64962935d8bb1e4cd26641b7d962c551385410dfa1a6641bfd6b55dc42d55e5897e0e641b7caf1b266c6d3637e460e3292c42c652c91628ed046693a7fa6f391055ccc494b05762eccd27429e5298b0596252a8a8298d1c0cd1f998c139906ff17557c10b5579625f839906df2bc669b31b4da46244991c4a12c4c132466a773923b4119a265726fcc5762ec70b3453b049d6584c96ac12c5414e47f93ae155eb437caf19b1b4da4628525192c53746cae576334c165894d1c99906ff558a150494ac2a0b044766264ae466b842fccd5db66bb99))) (br 29 (k 6 11 0x12954531504d90b91d4a5375766590655b0465b842895a19a892b4a5608614c46b9bac14c83657e66a5e43ab46bb75c28b) (k 7 15 0x10b06690e5fc8c534cc939489118672314a1376820d95f8a6b91726097e62bb1be648a7609c2cb0a9a67473fe52a09c2ab2d249421ac28fb14bea8ea11425ab74ad94866ca579a888332e622c699cf57f5a5792d34d37c6a8d566b22baace82c2c56b4c3769a6fb0db229cd732d3113441996a1322b3a969790ead29a85b75c28b))))))))))))))
  · exact (br 154
(br 74
(br 112
(br 105
(br 92 (k 6 14 0x4945aa4aad4c52f4a42873d4c55b1f23f7f48c33c932c55b71099d1e3694a0c16a735745aa14dfb0b0a2366150c7337e9250e630f099c6d2f47d3a2154b4993344b5c67a971d) (br 107 (k 4 8 0x13d4e9268aca44be3e276528a9a452a2509) (k 6 15 0x8fd548fa66a1c3d1d19e538ea3ff1ad4b325888116d371829d44ad223f49348b184887e3c9d4de52ad2129495645a844c57f5693352e8e4f54747eaa425235ed735ad152ef3387a3acb)))
(br 101 (br 145 (k 5 6 0x2628fab484d546793b949255566659d8f8fc3d1d) (br 165 (k 4 6 0x33cb1424539632519f1d2b315) (br 141 (k 6 13 0x730ce3f909a68b69baa42c54d16d528b21454a4461a5c3fc919499926f412459e4cc9899e49b0e2aa30fa28f1f23a3f43ccf619595268284a74cd) (k 7 15 0x1cc8b878a74b9bec321e8321ebdb0e929295451d4567ea313daca925449f35d715853d5ca4aa0a12142b3c3c92b5d47949615c5415653d8acccab9065552542529456675b094cce4a149aacccff8fa2b53)))) (br 145 (k 5 11 0xbf0af37d5a12658ae4a129c33652dd8784e91f09aaa3ac315213b59426665c9592e67a24652a3) (br 153 (k 7 14 0x9d0d72fd9e8a8854ea8c60962669aa6b27a6e9cc7b1468317e5095a2fcb5334cf55a2c609aa932b2a49ba17256a747515ac5ab6932c53d376362c4a79282c94f49544539ae6ed64791252c61e6bae63e2cf0f24a49b5cb3d1e524f62ac3) (br 141 (k 7 12 0x2e536458d727d1db99cca998c5c93a669828316a84d0c6797e60a4c22c94c94a0ad59e17ecf2e526505094e8a1374b58aa8c2dedd28b49564b7ab649941a3cf53a0add78f648a763e28cc12bcb5123290d79e8a356aa47910f474e6b9678b92b5621af3d3762ac3) (k 6 15 0x4951d4548fb2e539624fc8b9899ea3aa28ea2b0f13f539426eabc8aa1292a3b5737c4bd9e58ab69e93f8fa5343))))))
(br 110
(k 7 13 0x53d4530d594bd2d48c2d4e227ac09545788d61d648a9feac97e7d0c353e9238a0b4503c9d4815c6c24ce92cd6089eb2282b5cff334c350ca4097878ea568c15d88daed472b7328a94ec316a53a6ca3bfe52b1)
(br 102
(k 7 14 0x659aa919aea3cc430cc3492b49127a1868d3569217e8d1464a30c409ab69644409ab551125497e61a345397e7998b041761c8d68d94952a10fa286662045d91267d85a92356a10b40ad4d54cf2211abb2242357669928891a6cf11a0ae815aa4abb1bed598899a4aa7ca692b92629288ed54ad525254a46ba04a3cc4699fec10513051ab914a40a52a15d898a244f5293a94ac10d294a854f09)
(br 92
(br 132 (k 4 8 0x1334f529224204c15d85d9272951e62d52c49d) (br 96 (k 6 15 0x929862056b5124a5aa2485cf43e96a6190b4dc91176651e43519e61408b50c22aa0472126cb34ca3564bf228cb57497234bb288b54cc9996a8d2e88da7687a7f252775d1a6b54ccc3829ab29) (k 4 6 0x2c3331f53d5745a4fa47c5dc8dbf31)))
(br 90 (k 5 9 0x469628919e22a8117663490af30cb1988cb22f0235cfa34d232923a469af09) (br 96 (br 132 (k 6 11 0x29c8714e43ccd3d4a4a10ba9d6664493358a6232a9dc6d0f9e9692852d94b2c9e925125524ea9d5c6664c652d717e8ea4698a92d5) (br 148 (k 6 9 0x15e61ab4bf0912b491a670f618a324c8dc8cc37fb2c7f8a161b4c42d1b4594f3e88da8c9334e4a53ccb6185fab34949666d71ae999a6d5) (br 164 (k 6 9 0x61b3d3b0c3a8b6a8aa04c68c38a9ab7123e54e2b5910b4cc896993daf91d2048dc548da6640b2d3db892528e85cc461a6228d654f236a5a6f1d679334f5ab41) (br 84 (k 5 10 0xbf1316193130cad7f8c4a7a58b02accc54acb27a528a9a2c6f276c398b5cd5) (k 6 15 0x29e2bd4f314f45450b56cb12264a35cc39e9334feaa5845d224d55046359da08f4a5d548d27e8aa4b052a2151052262a414899e8c6635913d2c662968d744da417e65cc52dac8c32bed279))))) (k 6 12 0xcb29d330a753cdf98ac5410b3d453351cd7266bf8da3a2673b2fe4646d5348c659ae5fca54798848aa2bb4ce9309)))))))
(br 69
(k 8 15 0x3fd96cd33c48d3366a9cbf17eb51332ed476695e2fdfedd196224a12b59a5793324c8da9e99c2dae15a6694acb112cf1964994b24caf85b5cd598b0432c8d9469fa66d7355824ccaf4b5236ed0465a173927a32ca32acbb66865b059e6f9ae5a832e46a9a8f316ac2433dae6697e2366fd4d731625fa8c830ad51cec92a5267947336593655b844c48135ca12244c4ea61ab6522669daed0b0fa52b2c56942c30a798a9284b3435ca73e8409567d33512cf6089e95b295a84c509554fa44b2c8f10b32c7198b34bf5889fa1ea5b2c4f597331479e93d6ba62569431b07d2157e50aac9e8cf275ae2755a27542c3708bb13d98b2c91a6c8f25e43b5ca16a8d7050aed1b579472b59a51dfe54c934cca36bca491ce44ec9d8a8cf2c49d24e368f936244d7559294f51f91b85baa9)
(br 64
(br 79 (br 133 (k 6 11 0xa135c35e4ac8a7a52c2398ae492aab390a7659ae2b53366b0403db8b3465bfc9b2e250ea4a79ff7f35e52dd05aa8d722e4a15784ed156eca59a6ba3ac9) (k 8 15 0x286334dd37d464951f99ae49b284a719a1f46b67898b34c95d91e19eb92c4bb098aecb15cb35564d8bb3554233c8927442541a490692972a326dae53c6c1c24fe4a37a124a5bf3b24aa8a3a8ddcd4633d3da5ad621253c6d3d498b931f1b2370f19a849af294b4335c29cc7e660a3274cd1fcdf99a7725212a0b0e37a671b23699c7ea6cb0d52f94e5089eb042c59ab91728ea7ac9355963985db34f643d06498af35536334b515ac923cb95185d8f641926659fe4dca5bb23)) (br 110 (k 5 9 0x305722d4ab669fe2d5336bca4a523ea5894cccb58d92991b8541) (br 92 (k 5 7 0x44b85092173111a70a0a66ca45299a6aa9270a133d) (br 86 (k 6 10 0xc32ed0b18649a16d714682b2c94a7284b34b514624ca72758612253a8ccd65b8429d464983ca7497a4ca761a468583a94ea327596276aac9) (k 6 15 0x97275967096a32d92669f464994334fa9b23c4a5092d4c9335a93eb5c42c0ee7d51a0acb609625a9aa32d9a479363854e890a3415966496a6a99aa1)))))
(br 59
(br 84 (k 7 15 0xc3274cab923ca711256972cb14643a5ed714e588b165936558a16186bca4b14e616cd0b1618c34993619e60986b9558c19184ccfa6ba52aaa473d23691cc482ab482ae596e10794f596479364bd3d6b8ca122b0ad4a737d49304e1247095c942d5142658c356b241af0b2ec35e662ed4e5ac6d23949239ca8243d531571b1468dc8dc2dd) (k 7 14 0x2459a609aab91bea126c29666a5b74669065c8cd539426b8c11ae84ad48fae4b133546499361315cb3449962d55dc6c51af6b9ad64188a976a3a8ccf29e7624b1b33cdf4eea607d35d724e95725252a7a770f4b45c99b1b1931599b2c6f8875da36304cb375464dc8c29cdd11b98aa2b92844951f5caab3966851962b929494b351d35d930b))
(br 54
(br 79 (br 133 (k 6 9 0x2c49e8b12fc8d98ae45caab3919a6b8d798a82c10b93fc9b2767fdfcd794b744ed71a48a3244af24cd794a82c9) (br 93 (k 6 13 0x46c334b15c9362e4ff5f9429ea4a1bf2328c9317266ccd436eca4669962f32964ce46ea73410a74957254982659bf31) (br 145 (k 5 10 0x374b92fc425419999e9ea628fb2c6aa52930cd8d9ba9b) (br 77 (k 3 4 0x15e5c99b1b) (k 7 15 0xab6ba25554c5251825796e5f9ae668f641992ad19e588fe1c29d2c4cd51ae4a10fe4ea9c9312547464c551f28284c6d46237935cd6b4988d9becf1bf1547ea615584a92a0c6d2d0cd70a731f45666cb))))) (k 8 15 0x4a48ec25390c32bccd47582a092f33542c909493aad146932fd865591f47596e1354bc93a33591356529c89d225c2b9192192669af29609723256218699c6d2f0c38dca523455c20cb2fca154e365c66697a2ae1a08d724cc34ecab32d331418dc3d2f84cf4156c119a7fac4a19485caecab32e7219655ccd4f708244ad8da5e4e646e13250ba0b74a086491b1b475232c458a3acd356129cd543e956619966b9be848c32ecdf2fd625c9152c5c232cb9195ab31))
(br 49
(br 84 (br 97 (k 6 10 0x32541236e130446ccb538bf3253a5da84679964189d29dc266846a9c9d6491baaab4236cd53a3e67976588cf29dc3311c2b9) (k 8 15 0x424aca62a08a320cb924cde324d5334b92c6123245b9726e89b1ccdd64a8c6eaed4f1b1ba649625b8ff53972252a09ae48b74d5325762c4c941864aed4b49870942a0a126bc6d573319e538bda9c6097ecf47cb151906498c9355772307fb7456b34d519a48b2499a9ed7948cd354d737e62304c9a0a730b0ab20d82648cf70a7252d0f2ee9e1f55b2377342c38531554c935e3685d4d23a0864a8c5d9472324d4e2c52923687cf6122e4c9375becb)) (br 133 (k 6 11 0x3c91ab92241357291172a10912fd72aace428d9a659aea0b0437cd794b742c4bf28d4f5c95e46d9aa09ae2fe3ac9) (br 101 (k 6 11 0x37ca5a8c8ddec7f8a78d9af7320c2c51527471172bb47d4653cec5d99e43ca346cdf94a7a8fc8c46cdf6791b37d4fa3a3f53) (br 145 (k 5 13 0x2e4bf0a70ac5f5c8c95f9426eaec5dc6c375767b1769320c375768795e9b) (br 141 (k 6 15 0x4546f60962669563dab4679123fa3e27546b9284a720c5c8a647a4c2a6cf4555e49a6c3549d3044491acd5c936334b124d42bb) (k 4 8 0x6e83e943254b49cc7d733323b43))))))
(br 44
(br 79 (k 8 15 0xbf0876499a478a4a4aad20c7d225ae334c95f9731b15e5a9626f9925f8dd2fd470b3546f95e498670cc73244cd2bc8324e3619e6ac6e469b1234cd4942458b2446b34c15c91219ab94d8c137d421aab9224a12a4c1212a098250b24df5385099b292764ea8b39305416eaec14b929be84cec3864aa0a131b2366fc2d46115a5e4c7f94ea59af735ad0b4983364aa0c6d7b55d4b2530937ea61498d9726aa2ae11c25fa0a669af294e5410bf8da5a94c26662e50926299a12c1212a0b24d537646cb) (k 8 15 0x19e588cf274b161850906c349c6c375826a992bb26e2e55599a46cb13935e523a99e82c2c2ecb95092258982324b52e4449729eb0571246129c88da8c53a2a58b0c8da96cb70dec354c94ed76192bb8d8a38590b48d3612f234cc8319ea36589d2c5862ec84c6c98c2c5197267b2c2e53a58b0c9f67067912d72fcb919a6a9729b1422f9726e9cc8324e36505398598728299c6c3eb049d37d09658cf1424d9ae65a4c609729d2c5875321e8e88f94e58a8c93262569ae70972c38da9630e764a5095066630d7324c8aa8f3b54caaa82849733352d96304dd325414e6173f))
(br 39
(br 105 (k 0 0 0x0) (br 79 (br 93 (k 6 10 0x1095fb24b53349292644996c119a60a9c649bea1236334c937d4642d2625284a727d2851f99884b34bf304cf37e86b9272a28b93365260a82dd) (br 101 (br 153 (k 5 8 0x49494ab4a12c4dd334d51be28d2537dc26a99ab9) (k 6 15 0x2968594ba9a4649c944952624aa3a986c9294c9d9ae6f5ac9199e85d054f19794a7b0919e85972df246a7)) (k 5 9 0xbf19a6491e6797e33c7fafc568fa92b5c42592708fa66ae63633460b748f2fe46a3))) (k 7 14 0xc90f619e58993334c4679630919e58d046e99ea78d8dd32616a3089518b1355063d92e4cd5348c975b8a348d4e43c82a96a14c5551627fcfd26cb1965f8cf6b8d70ca94a7ae12d43053a4694e49b2453922cd1828dd555a334b12d4e1988a7274931ed42236978938fa3ae11c26fb3ca75cb0c5f90930dae539962e4cb29daa1af29505ba375921867fca4649ab094e6f6bb)))
(br 79
(br 133 (k 7 15 0x4c44c596b112958ab429cd72fe525da85510bfda8a7d84fa5694f544bf92a7a52d1b2fe62b90a150d2347d7229d122e4fac295a92aab3914e4cca7658936b8aba972529d3366b0427ec590f7153d3b27e9b17eff0cdb8943a92767fdfcd794b740a794ac4a32fd7214729669ae4952d45451a7b290af51d26764ee3ac9) (br 145 (br 81 (k 5 8 0x32c56b24b53348f11f23d9260ae494a82dd2523a99ebf) (k 6 15 0x29ccf10e262b9424c1668c935562304d62e53637d42212cd19aaba3ac93557e1625094f29305416eaec5da4c66a0c336362a4c13361e2627d2630917e43a9d762ec932751f4b85cb2531335becb)) (br 101 (k 7 13 0x4b9be1f46f53ca737cd7b9ad69322a2e7255046f42636a306a99a7d19b2542637530609c3251925cb7cc9c254614641b3c92a9f1fa994f3b0a7aa43ea744ea8ca293a8ab7dc229f2935539668bc8b7254b51b2849cc7d722e4a9acebbc6d2d4a61221c55972a3335af33) (br 153 (k 7 12 0x1cd4e3a9c2cd0e1425725397ecf17e9eaaad519ad7092b5d825892567892906ad22592668d762cff5f89d2c572a319e4797e9324a1ec849612c5aa649f484a734347d72334c1538c937d421465f99b29505babb) (k 7 15 0x8fa3b43048b34c15ca8c33c7f5c8b92982e4ad5aa82cf47e8616a9296ed70d72bd5a44b244555a44b34399fe8fafc58ae5462c51547d06212d52745308539b3483538cf498b51cc398cecd2bc8324d36304b92844c55d4257250d0c5899250a4c5ca8d771b)))))
(br 159 (k 7 13 0x262a9992aca73154b48f849cc51d5a94e4f612454b1556831b23f4311b45546a9cec6e92646d962e4ad94a12556833305fd853d5095a0cd53c6d532c49350e6213ae129d72c319a6f9aa94992374c9a0a730b) (br 169 (br 29 (k 6 14 0xb929a46195413fd152c5462e4e641c6c930b94dc2c9c893569926bb2cab1ae4197e26c931829d4555a33d72c3) (br 133 (k 3 6 0x649af294c464d0539) (k 6 15 0x11f454298b5505092e45b518dd2e4e642506498b5425561c2ad4c4a135cb961c6c5555b559262b4b961ccc2626bb3c9d262b18d87d4c62a46d338fb2c30e36a58cf554c94e59646caf47d3723))) (k 7 13 0xd5325090ab32c5cb0e5229f3356d294f612c11965584e9aeaaab4679aeb961b84658e25f929385bab1216212a38db2646d934185caac5596e5fb2c64a12bb42e662671ba193343caf1babb918bb2c586141425773307b8da8c50577430a3658dd5dc8c07970ae53a5d962c31d864aec51c2c5f9466fb2c9994623d6a6faac47a869b19e58b0c2ee6651a86918b9618ec2767))))))))))))
(br 84
(br 145
(k 0 0 0x0)
(br 169
(br 133 (k 7 14 0x1ba50b85410e13fcd565cc4c9525390aecc67eabcdc41666a1a6e5d45c9c298a777f1574ed69ac9265bdc482a7aafd8ca79c2aca773918ac99fca498ae299a7664aaaa385fefa8aa8aaacc5053253d283291926095eafa673ba4c6c515555766264a9a18331a4a7a2c664da55f5ce531f) (br 101 (br 165 (k 5 9 0x2f33f47cc92629f992a6c25374e53309ec263e47d3d9fa8f1b) (br 141 (k 6 13 0x4ed31141b1a8e64aaa47cbe47dae9dccc498e12e59ec325264ad44f6767fc241c34761830e32b9ca5416b9fe2d509212aec7c4257baab0eb8cce773f) (br 111 (k 3 6 0x27682c7d3951d37) (k 7 15 0x27f1533d3d0d7556329886b99aa3c64b91866bb24b0b84aca82708b11ab159dcc54d4f67f331374144fcbf33d865c85ba8f3f27f71668a3335af1999ca4253334f67e67c2423298a534f2d498ab6b0c255d9f8e1354b153545325154f4589aa64c6470a62b8c16671f)))) (br 153 (br 165 (k 0 0 0x0) (k 7 15 0x1723b1ae67d248c8c58aa3f5b5ac7091933dae509054555a62a2c59ca122ec6364897f864972d9225ae16d5b5b8d7324ad2fdbb56d9e588ad0e15f92a5095a5ca2a58a0cc556d871b0ad92a50b0cc520c538da4c6286ba0c6b949a387fb8817a32aa6bd6e36ab)) (k 7 14 0x56cab9fc649fc7d0f21e1196293a849631f18b1511f629726bd6e7f3b20a515095367e16acd2e4c33246196e64b5cb6a7ae10ad3150561abb5919a58ab309145455056196d5a86ab5c26d61ba9aae11aa82db683499486aa2b494f42ddaea4ca48fd34454d5a4bfe6230ec3129678a5dfdaf3ff2eafd05091092e75d8fcfe771b))))
(br 174
(br 159
(br 133 (br 143 (k 4 10 0x37546377264997d246c7294e4c936543) (br 142 (br 98 (k 1 1 0x143) (br 170 (k 2 2 0x58d43) (br 188 (k 2 2 0x1ab31) (k 5 15 0x59c7d50c29575565965797e6f96e5a99a6a9b331287a90cd3666385)))) (k 6 11 0xc9292bc9634cece4ed4550857d8d3362ca462ce44ce52a2cdc5c57f09520efaafd8e533150c32555998e132546384c949a871b))) (k 8 15 0x11d47c8ed6cab2528f9924a4c96289cca561515b24a4ab8acec538c556d1fb98c92ad7349a862fc94a769ea3ed7082a265229e7a15a898fb346bab68fdcd4351864b149ea62948e6a724ce161c6c1931547dae2638366ca75f92947d1922c1c31545a328da3f8b0d9c8a9e832528da3f5b50d861bac524d1f30d573323e4c4c324ca731494cf45b50994a9b1fc1853a3ea30c15398ac3d18c324f2617cb78fed756cc54dee65d5672fc4096e499922fd75c7ca431f0f4de53595aca0aaa33633475351f9982854e6f9932917594d6c6486edf555b19871f2528fccc2959ac50c94c5464aa9b159d8b1cc53756c8e992a6c7d474f696cb))
(br 133
(k 6 14 0x32464c546aa2b3115f5ce76aba9e2b29521c5eede67afc4a97e7090f6728d4199a0a5fd319bca5391151d5a5514a56096a6a8a5afcd76c9931d10594a7aa1a731f)
(br 141
(k 7 14 0x35cbf27d4aaad051d0dca335959d618aa8b291426097284b54b505ccecff516525363284b7426c60b3e524749a4a509bca7a4f4ad464ea2951d2d555355052329b44b349492945676356b22863ac91094a57925284a3a9db5c459568f136a5cc498d0d9e4c49eca48b27d26e1)
(br 101
(k 6 12 0x17664a9b1f2ce66a0b1d2631516330c8b8fa628ae1c971c2a69930f186df0c98aa328fccc8fab69ea674b)
(br 153
(br 85 (k 1 1 0xbb) (k 6 15 0x8fd6d3b14256a2c2c2a5b651a9e99e5a9ba6a9928c905354c93063e2e4c987aec9d916252d92d4b9464c922a8fb0576a3))
(br 165
(k 1 1 0x13d)
(br 157
(br 85 (k 0 0 0x0) (br 111 (k 2 2 0x4a4c3) (br 135 (k 1 1 0xc3) (br 87 (k 2 3 0xbb4bd09) (br 75 (k 0 0 0x0) (br 93 (br 132 (k 0 0 0x0) (k 5 15 0x28561b190545b266198264a871f4e5374c52f105b19931d)) (k 0 0 0x0)))))))
(k 2 2 0x47d31))))))))
(br 179
(br 159 (k 8 15 0x5cca32e6a1ad48b163095ac2b4bf518e614cbfc988b28c5c93abf29e5a8e6b7b18299465f8bf41b7d1b2ae870b13b2ab476b97e4a4419c347558b92fcdf2ae1733058c24b537ec62d4df25e1660d1f51d0b399471be5a91fa7c2dc308fd3cb585d8c9d9565cd6d4616a8fa8ca0ad673c9947b999b4ec8fa8d73a597323eada7b098d8e146c46e62a2a5b3b22a9ea5b0b3245f62ac89631cce13261687a5b29276b5c24354c98aa1694a134199b2c554a564972293294f5c2129326b6a3ceccb4cd0f142b091d98c6d8a384c91be6597264a36c54ce3e0d46110651ae4adb5c4ed31c8af62e5c31b2b620d5b8da1e8fccc17ad646eb699d0db2384c92868da1e64b1462b2d62c3) (br 97 (k 6 13 0x97a8f191766cc7499c3c97c7ccb082ccca3364bb58e3e98a5e56e3a94cec415c22959251d553251d21eb928a52a1eaab5db21fed72b4c95d96b1b) (br 101 (k 6 12 0x2d4d5414cd949293262a84a3f332129ca2a98a524b9054e4c94550b29f29999336fcec47d2db1b26b98df505054b50f99d2c28f6335c8fcee6627b3b476131b) (k 7 15 0x10937d4b1ba568e13256a84973b5c6c60d7e6b90e9d905505311bb29424948d9204a14c4ad82ae4b52526eb049e9295cb54c95d91f2ed57330c198a8ea7a765145c9922acd56b9c33353c99cee5219252cce2a2976364d838f8ad1aea3a77332d499dae370b))))
(br 184
(br 159
(br 133 (br 153 (k 5 12 0x554a17098264a93154f465a365ccc4aaa9282d0458531be96355eea5668aa494982a83292872d) (k 7 15 0x304c92e4cb1c25c8b94d90e7fa8c32682b59cc6a8a1282c51895869f31131bea837994a5a252a0cc55b524acde63a53ca5de56b8fd8c65a36bd9564ec872534f3fd46504c53988eb7c732bca09fea3b1e0c37c731fca32bcbf2ae52364c99c9c21c2a737ca32acbf9891d968d9384c98fa3743)) (br 101 (br 165 (k 5 9 0x51d3b8acc51f4b51d11fa3a82969fe8ed8c4c549325398aab773) (br 157 (k 6 9 0x53c543554e952665a8d553b34385461bf29669d41c47d58cdf988d533632555bab10c34cd624a8a79bf294759ac5) (br 153 (k 6 15 0x2e4c1524c90c5204a4adabae0cab668cd324c561a125c9836bca4e15ad4d18a55ad6656ea51b063859528d7f41) (k 5 7 0x1426bca4c1a7b3147c336528ea3f9309360e52ad9af73)))) (k 8 15 0x3153d24d0f47c8ea128fd6c8e9be8f8b151a1e9b2ac192a735cb519a4ab16523991fa2897b64c55c9563149b255452ad633b27a5c91da185aa82cac5464a9c20a3153a82d9136b15191628d2624d56384bd9c2d924c1895a5c98264884b351f2e4e6a72329892a70ac5871b29a1925cb5cbf6c91f3f8bf364c92d54ead962384584853854f6b9192e4e15fb651f21253db256972609922e5c2a723e56e7645b144598ab1618ad9168db0d26374b935c70b0d5733)))
(br 133 (k 6 12 0x20a9eab25bca44a9466a96e8297b27d395f93353d72d925235572dd13353e526aa3a27b15a0b044cd3b505058da728eb845197ec9) (br 101 (k 6 11 0xa0ca4abcc4a0ab73d2368c8ea8a915a38bca7b1b4651535682284609aa8dcc4d794ccc556f64f929ba9753c86ac56b247ca1192d79e91d4a4df66cec47d3146e76829334b6824563b4b) (br 97 (k 7 15 0xd92d4c118365d5751f46c3ca5451825ad048fcf4e1129abcc48d8ab46d732dcee2acadc6cc65e48d956a135d55bd8e11b26796a70afcad45ccc8299b46c4c636b594e365392d5764fc791b25c55ccc19d2f6c992bb37cee4746096a64ca539bdd0c8a92f47529456f6334e1324df3b8e12b5173b) (br 153 (br 85 (k 4 7 0x4a9ba5fb3c7524c295056e9aabb) (k 6 15 0x3fc9f47dae3fce12e4d71cd7ed91fc3995a51dae43a76cf16fbd8ee4596aa70b73fc81414a56c8a58ca121b267a63055c96a4a4dd608cf252b96a992bb0af0c63bae4ad284d71428b27d7693)) (br 85 (k 4 7 0x3043f99ec9ae6a19271b) (k 7 15 0x5654b4f52f2626e95a17951dec3b9cc9f538c92fc771ae5f9826794ea3a08cf5a841a7c77b5a12276a5abe29936ada8c7320d935cd16324a349873354dd6446a97e991baa74246e9aad3926b9a2cb50b9295b25a9aa9f325771b)))))))
(br 189
(br 164 (br 133 (k 5 9 0x1c2a712951ac6b9d3cb5252df1076b1633265333) (br 165 (k 4 10 0xa308ab2d739da5a82a1e97ccd43) (br 141 (k 6 13 0x1727f936306f2a714ec9ae68b2f2cb2acb529a33e0a709479493b51d4d4a4aa8cd96555573306aceeb2a69fe8ec244188ed8d934ddac5399e849825a972455924a5c213699a84e1585b2c3) (br 161 (k 4 6 0x12f60d2925a8c945414b594b0c4163287a3f33) (br 173 (k 3 6 0x1872f454ff53529) (k 7 15 0x95414a302c84a0c97dcc94a8e8a9aeaab0c29cd941858542aa9ec8bb9882c65154a482c7d762137323e84aed47331296e9aa61aac948649aaa6c64e1415094e53743d1515f2d5428fca44559a82c7676cb)))))) (k 7 15 0xb0ca5470bf589822f2a7384b542546c9850962609c2b0ca4b0ced86426e71b15b8ca3a87a363651d46cb1519568fd0c94a8e4656114262a86adca4e125258c25863852955ccd4b08fa8e8aced46474a3ced86b9ad647d47b1ab6354c9534e12c66495b87ca4aad1e66a5b2c458c94e4d916acb2fd4628ce60c99e9bab0ca539418aaac3154f52d1929bca6670b))
(br 194
(br 159 (k 8 14 0x11f37ca343d2f5ac5191f2dd6cab252a299a3253a5c8a14c451ab282ae5b2285315858a58cec9495641ae6458ab49866992a745493365466f53129a82e443258a499cc4e90a82a2a2b526e12d5871b20aaaa9a9da8e1927fa5ea6a53911ae731619dab74f2d58651cc355ccc66c84dfe528e88fd84e12d68e47d151fcc521251d1f3990637d86b122a5898acd0c953a2a58a8e7651d5f4754d23e96a2b3b22a58a8d73a58d506aa8a2762b3bacac50932456cc1b1f63ac9465897f2923f4d99b2c508cd366628f91f4e5612c2a2cc52d454515bea7af329b18cb27264a4cab1cc64a5a8fa3aa3c98df20cab29e6fa8f060c56faf237ca3a79325aca4565ab5263b314b455c7d1ba188dcc4c94b415ab92bec664ca6670b) (br 79 (k 6 10 0x50ca309b24d4e5a8832ad7324ed684c6c5c8dd2fca15d9573314d4152999866ccc8ec26364553d4ce96cb115415325396aa7929999bf0b) (br 199 (k 6 11 0x2aa8fa1298aed6b2accb25aaf92d82933a3a3a28f3394c6c424c35dad64d95628f33424b58dd0c55d325396a6fa9e4a6670b) (br 69 (k 7 13 0x1095d95f6337ca32ac669b2c316a5e5092d576658e12d4cd1315fb646baed8630d262b7792b78742546426e71b11d8d8b1a0a51c7d3d455974b0a597e82a7abb30db25a94d66929295826accc2549cafcb76c95a5a9ba266a7ca5824a5c30b) (k 7 15 0x8d26484b847099b1d1424899a4bdc298c1460b223350598929b0c5435d76499568590965a5ed507320d435d8bb36546498cd30460aecc999933558a3abf1b4ecdf25f336191b29a94a0b3323b4b6585bb64c938616236a364d7352c9b24d43193332aca1a5e99b0c9e99acb13382a969ec2f9677)))))
(br 199
(br 133 (br 159 (k 6 15 0x4c42fe62e1364c92bf374e4a794f50d5b29f615253db194127c912eaadbf8cd64a73291fea2cb498a8a53ec6a3ad71f28f1b0d5366b2a3abea1905a498a26270b36f24c6ab1d) (k 5 9 0xb558c50d4f94b7c9bac6a1d5c2637545505a0ad65ac6c64a8e53d6332652364c98aaab33)) (br 161 (k 6 15 0x10f27e8f9bf5b11f9fa1e9b0c92fe823b9725aa12619299f9271b21e3649316acf2c636a31478daac4fe363fed655ccc5aa1225f454c50999992364b532586bb) (k 8 14 0x5262a9ca1296a335b149a295a629fe8b2ac193412d56bb193f2d52632439a3e6c9fe4dafc2b50e4db3c5068e848d99fb5d4651d5f3fca3ccc64cb44fe82a6cc498ac31d6185c9ba62d1c62c3c51931566e6d755c6ca094256d476ba126e9725a8d7414b96a99247c50b742860a4a94a98ae4b5304d5326664ccdf2d4c961aec1ff412833f426528f9572de8fcfe624fe6e18264d254706eb84aba0a92a6a73154145acab9fc645cd5bb1a9e5655756d7753d63a4ca427dc28cc7e66cb)))
(br 159
(br 133
(br 153 (k 5 8 0x29255547709b31522ac94b45e54953d43b199329) (k 8 15 0x14153c57a9c5b19c6089d5fa2c8ea82514956fb2c669565896e5c9ba2b51d609b22e49b2ad7e28592a315e5ad41658a7304b7458cd374c1325467327653c649aaa71bb4137f062d71f15920653314b432e6315262aac76c68318a5b9726099225cdf65864b7c5cabc8bb19755bd6b15f63d98b1ca5374b51f1725098abcc77462c6aaa3e3a942cb364c951a4c2f36332652aa864ac7299ea729b8acd8e624a65a052b34d9354c5accc5495563a5563743))
(br 101 (br 165 (k 5 10 0x22a9ca771f4dd2d22a6299a5fc74a0c6c4de2a58a5a4763e9ea8c9ba3773) (br 153 (k 7 15 0x5d4a4e0c335759492a5896e528b16a884ac5933b13130ec68796346d0fc195b2eb8355cadaaf6115556efac4b07639dd64709936b149586534d28aa6ab2a4a1e4c4c9526aa96a3628b29324b7ac69dd663347276d5ad6555795b54dc1995ba96b2528ddd4ee4ed8322ae116270e56b214ac12d4c90e655b854651d6330ca35ad7f41) (k 7 14 0xa0d6d5f10f2d509949098e8e12d68e4c537a0e0c2deafb0e52a389ee0dff9b0a4ac2b7ab6cdca53129b1f618adca53147d47a3061a13592c4cd94a6e4a63f930e67f9af730a52dd2a2b2c51d4a761ae651d1f41884a9e7314e62b0c83668a3ab64263f6328e830fa37e6262b0d6229d83162a6ab2529931f14e58d6c6fd1c61a82a7c55473b))) (br 153 (br 85 (k 4 6 0x18a4eb5d0f51c6099a62972c3) (br 97 (k 7 15 0x4651f1298aa5a8ca3f5b032476ada9cad2e4d720cc65b851a9c5398a5c8ecd720c565ac51d845bd6c832dcec2fcb728dae64a1ea3a861cda741ab71b1732f8ee5f8462fc6698aad1d8c52fca34f6daa4894b5cb7ad9068b) (k 4 6 0xa3e0c6ba8eaadbc43ec2aadcd5b))) (br 141 (k 7 15 0x15547c66972335568322c9491d55d0c579569314e35d313256a307294c53ba096157cb18486b9b264d049ee1d09d98ff4ecd72c49db655b47ee63651fa1a8c29ca1398ba58919322a16496a569294753123ac962947324ad6097207394a32c5274b9305ae35cc92628e975b2414a2a0ad915a93263152c5c2c3) (k 6 13 0x4a4ff4748ed652f21e8fdac4751f37ca32d91d47f2637ec75b2ac5698a19a609c264a9c5ab5cac992a3b165217473292e1a292d4c4a135ec229a9c8e26bb155628ed9304a7315733b)))))
(br 79
(br 133 (br 111 (k 1 1 0x129) (k 5 15 0xa34dd4351d5f8da5aa5d04416835729cb517f6b53c564e13feaea3a9f33)) (k 7 15 0x58d4328c5f942192bf35d1f192634d8bf4195761cbb20e862fee62b526558ff61c5aa12d728284ab4b951c6c4ed43c3a6e2e68e2e4a3304c9374a11b25a9ba64afd765ccbb55ccc6f9061aa50a8282c649d9af290ab9dc7e661ab412c6abc242aab6afabae1d479dcce3647d3d1615ad159da8296cce96cb))
(br 69
(br 133 (k 5 10 0x4cd392257e4a55ad92d435cff94b746b9aa1af296eb0453e6651e368ea3ee1) (br 97 (k 5 9 0x1a32b6b31b13b67926e12d4cd1472fe36d9196274cf7096a669771ae41a85b333) (k 7 15 0x424a09326fa124d98ec62ed0661d4b37d473b082a347728b3d6c97e679825a9aa42470c3cbf20a49ad6a6c7d964dd47331aaab05320a5fa0d5b2125aa82cb0b542596931a74ece651cc69bb18a6a9ce1504b523f095195756c8f9ba6096a6aaec20ec6ada8c58d939db2e6655d7f4dee64a55b105304b535576424b565d8c9d95687a8e4ed973323e9bafe4dee658e8eada8f471b)))
(br 59 (br 229 (br 133 (k 3 4 0x129267051934b2673d) (br 101 (k 4 5 0x1334148ab348da528a9af3d) (br 97 (k 3 6 0x37d5f53d434bd33) (br 85 (k 2 3 0x1335cd43) (k 6 15 0x1054bd4b0e64182dd052654ecd35ce1266a095ad92ed46c9c6d431335da869314728d938da9649a869b))))) (br 209 (k 6 12 0x2d4a5a7a82aed730c18d9bea3286ab24c4edae56a1ea38c132577331aa9c8b76c9c264c2c4566652d1b9893352ef22675928c99d2ccd6bb2c2de8fe9d9b5ad7f4ed478d9bec3) (k 7 15 0x2654ecd35ce11475bb0ea0b64424b56b99e6f9b220d436a992bb098ccd092d4df5da4c33e369b0dd8daac2ae669d96f67d7f136cf3fe366fb0ca38e15352951d375bcdf99a96cb29633e82b58ff999bf0b))) (k 7 14 0x2528d0d9949d5412048d9096bb848da16c919e6e9929e97ea587f9aea320c9b8d956374c9858c9374cd6589dc6d87150d933522375420dd5db64cf30ccba0a6246d2f70c142e5054f49526cdd35d76499562ed1d35cc985996d5)))))))))))))
(br 101
(br 153 (k 7 15 0x2c4e112a9ea5d1504eab5157094a4897e8c9622c4bf64972a311f518ce458fe28d7b42d3d4b8e113aa5252c2926d78ab0470a12b187d3550e4dcb19ae63e1e9bd6458b54bf94a9a5e58f5345190763a38b1a6e5f8fb2985b348aa5a1934792a32df) (k 8 15 0x29e9d3fcdf23e8799a6fd8c92dcc8ea3ea32ca262dfa3a3e09d3f962334c92c4d7290b1274abc1c546f91660abb47182589925c9571f51851c7ca3916ff18287aad073b23e2127f0cd64c9752e12aea9f1f9dd4c3f99a4b87f4188310d3a22a7f2766b9ac92916a0d1c4ec8735f06a3d4c64c7d460ae99aff62d3b3164aa0e0dabb98b997d8354ca3146ff26d2653c6c09d70992a32364bb06822628ea3e5c8faa3a78589ba6297264ca52d0937098a64c75be58d4f0b))
(br 85
(k 7 14 0x15a8e982cd2e4df17f94a3e96866ca572dd19ac52fc47d4356850c815693650ac475012b98ffa18b1ba97345a9d9a14e518eacd5f822d9a4e96aa70a726c676693abf6a9ae2325898298b342d4af5cb5d8b1b)
(br 77
(br 157 (k 4 6 0x1cc326528fd4c830af35ea71b) (br 141 (k 5 11 0xcd0cd20c5b1cd7e6b8c51ac7f42d5e2e4c94256b530a743d9a6c9ae57d0c5f95e93) (br 95 (k 0 0 0x0) (br 91 (k 2 2 0xb91b28b) (k 6 15 0x22add3fc7194a72df3852d474d90ad314731fe528eb240916296b296f8cd386626ca5a3fae51f08366916a7)))))
(br 73 (k 5 9 0xc92fc648d96288b709ba3251b539294b51d23a50a5ac96f88b5fc2cd7) (br 81 (br 141 (k 6 13 0x334d909d334ca2dd1211292b04e2334fa334c95a89d5cb5c27489424996096a5c99a35db29505cb659a3262a2d50a1b270c950922c7d22a4ea1270ad4cd2e5ae58ab4364652e49d6b8e6bf) (k 6 15 0x4cd1d669295ba5a8f9824c96ab9172e1172df17299a5a8a96e8fb2416a5cb34c9948668fa5cca56e96a3edd1925c9c26c93abf)) (k 5 11 0x6cabcb50ad66adc4a489244a14e59a6f9c2a7139669be6c83bb1b1429a66347290ec9db1906bf))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, true), (79, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 80 = 0 := hmem (80, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, false), (149, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, false), (149, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0xa40080000000000000000000000000000, 0x413c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x840082000000000000000000000000000, 0x433c760000000000000000000000000000) ∧
    ClosedState 116 238 (0x840080000400000000000000000000000, 0x433c762000020000000000000000000000) ∧
    ClosedState 116 238 (0x1000840080000001000000000000000000000, 0x8433c762000420080000000000000000000) ∧
    ClosedState 116 238 (0x1000840080000000000000000000000000000, 0x8433c762000421080000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 92
(br 152
(br 112
(k 6 14 0xb136427ac32ce76c593bb58d934cf630c992d537230b13664699cac9584aa6a5acec6ca6d2b87ca4a3ade60a7a6b84faac7b678a5d1e67211824499ea8895949b31d0b133d864c96b1b)
(br 108
(br 142 (br 98 (k 2 2 0x174cd) (br 82 (k 4 7 0x2f4b8b06679195edbc92d4547) (br 186 (k 0 0 0x0) (br 202 (k 2 2 0xa317b25) (br 210 (k 3 4 0x1428d91a85) (k 5 15 0x114f28c922508b254a146d3343e90a691445e64abd235b5)))))) (k 6 15 0x6956d28f7551452c9b4ee4695a324ed2f92a36bd04d8a2309829eb2aa512ab114a5edd646628b12f53b929252f637590611750a628c34a9252556218a92ced8b4ad1b5e945575331f5752551b29))
(br 94 (k 6 11 0x494df51cc32527f1455d5354959a61a9cd706fa9f476995e549ae53b142cd839da968db3c466763364624b3b94a5733) (k 8 15 0x1771d25f291794f54a929596244867abcdc48151e6a12a8913492d463a4bcb517f3526a4ca5652cf1262a2a3c75295d9125ab5c46c5aaec7f949354ce7a4d51213ea71fcbb176998bb5a8fe1e45aa45692a4a153ca428ea79ad449287d9a96a8946895494545692864a5aca5322654715246932cf24b298e86d25345242bcad648d216fa9f350ad43cbb94a66a8c9562cd27a9792a5646ba52954853230219cd73c9832912522b2a914e50212922afacd4846909b229e6e234a5c6d2c8a32456259517487a577d1568d90f225239593e48ca56248d2f1a667ac54a24b4b53ca5a5e669b5656435114b5656d4aa422fb695656dc2b2a5454b5b76a264ab33ede48481656c34715d4959a34ccf97ca63ac5))))
(br 156
(br 98
(k 7 13 0x1711a4c91618ba4a49696810ab5e992529c4ad93655a76a5d44b2a9652e3a2ccc35ea44a11512e9ba27a569b91da7cbcb2a46a38b0d1da78e8acdecac9aebb2ad2b94c840f317ac8a1486533d1365599e24b455654f6989dacd5b34c8ca428ba6c9dcadbeb1)
(br 108 (br 162 (k 5 9 0xd5af4592a5492ba4f51d4bd2bbca9e8bd8c48d0e58a5ed3) (k 6 15 0x3851937491a669791794a5687a328ea1458a3bb502857e9e96363428b14e93d2c5a7a524695a328eacb950bd3850a550a138497ac6fa9ba9434d51aca9e61d3f9da3b25)) (br 94 (k 6 10 0x1252764d8fe35d4b4ae661465fca6b69d13b470a1256a5acd9261a9c6fa4a9997eb115b3d8832c52f9d8b32a696cf) (br 112 (k 6 12 0x26a3e96a8b9174993d30ca4275866bccc999fc4d9792cca1649ba4853d61a9c2d9a65154b3dab643d569db3c9a9ba5299eb1) (br 100 (br 90 (k 4 5 0x1036752d2f28e99a4b21) (br 82 (k 5 8 0x2b2908fa9f35c5d9a6a10fa509ae6d26e99946b3) (k 7 15 0x11d465210c291c7d35c8a35c7d286ba5964224ccf5752159850a529baec8933cda40a1422aba90871598b350cd7b2954a5962908d75fe5495ab6266add64bf486c2bca933513a518f25c551aca965f8b394259a969acec206ce9a9675958a4325))) (k 5 9 0x4849999ebc959a8a8f3514b652a248942991435d8e6a595659c8f28579619632957eb1))))))
(br 112
(br 142 (k 6 12 0x4854b284324b51f51737d3a3f8a4cbd21539215152729242a5a46252959d8ab4ee5ecf0caa2a92d9) (k 8 15 0x54467a5e4d963170cf8795b231632b46d471675693564a5616b674ac13695baab258acf612ce28cb1ada57792ce95a5f49878479b22b56267b0cb58d8c927cc1acf1b1af5b1ae7b8bca44ed6a61d3b4ad864c84da363d8c14d6e28315ea8a532b0dd2d51e2c8faad918a8a52ad26694b5e2f3d11b5ac41aeeab52e8e0b694a8e55a36cf156c12f53e11b94d24dd648a7ccd474a51b6b84f56a4a90a6aca52f149bbd1e5721))
(br 108
(k 8 15 0x19546d755148bb5499a5e2c4d78b8d54be1f590a3b0d334a8b126eea334bd629aa4ed374cd452ba51ab2a2cf64628e9fa8ac38d85f6dab0a7abb28a9ea471b8bca445e5252a5687d24a292a162aed14a299a851868ba54c5948a89825c46d58d954a276a2a46a3ccc41936df0a55dc5daa31565204b0d155d5ec645da1e142810f238a818cad2450a140ab2b4e54136951946d215037d09dab361244bae0551409749da8aacac65219abb244d74ac95ac6ca46579524be9bb59528911ae95d857b25145294d5a4adabca325e48d191329ab4946525488529ab492e2aec6542644619440359540df56925e95de491c644aca15292937dab4928a29542103c12b46d526d28cc96a225eaca049d29292ab28ca948b8c2d5315831d)
(br 140
(br 142
(k 6 13 0x4ed2548c1429b56e7e1926ac5cdfa18cd9dca45399b4724a91a76cf22ea7a4a91a7e56cbb278bacf93f48f22c1a762ad9ac5)
(br 148
(k 7 15 0x60d9c8f03eb250aba99a11e59d25514f5379292a2b69751cdf6a848d1c49a8eb8a7cbb3258b590fa8b9aa56dbe1ed1b2ed87630cd3166635466b15be255865c58d20cad2ec48b62c992cec628a330e363d8d531576d7236334d54d89127aa1544862850a1aa6d254812f56345)
(br 145 (k 6 10 0x2aeadac6a2aa33b29f47163a885ed74dfa3cdc4ed9b6dd9253cacaa33b54ee22ed3ba3ccc6094a589476a95b3d) (br 139 (k 5 7 0x58cd7182a514a6299ab1266bd18d5dae2b19aed526654676544a731536c9) (br 169 (k 4 8 0xd7314cf19eadb0cab99a9f3b) (br 172 (br 95 (k 0 0 0x0) (br 157 (br 155 (k 3 6 0xb328e48992df49549) (k 6 15 0x35c6fe2cd5515611922ccc55da1e6bba230a85e18d743f4e304b16a8b1204c95c4d743ec231561a3a8b3316255d5bb898229f3356ec2a2c94a8a8e61a4b1b)) (k 4 7 0xa79bf2d2866fa9f374fc2c5715ed9b5d95733))) (k 7 12 0x52cec5168ebd125316c2a4975336a2a3b242a2a4a7b3b99b0e2ec9b56ca8a929e9333b5ae9e3e864ac48933dbed526e9e8a3aa2a2a4ab10b3649ae6097aa316260cf6765fd9435d4596a7e9b9475446acf6775f)))))))
(br 144
(br 142 (k 7 13 0x526a22a2d5596f2bb2756d2468d94f5868ea194f52e6acf25e2f32d53d735868e2c3475b52f5465651e86c52d2ceaeaac8b529cc337ec20bee1d6abca2e6fd846fd66865cd9d2c2afafa5d55959edb43abaa22c2645a56499ab51bed55969329) (k 8 15 0x19e58a5262aca14f292c67a18a3e8895aad2bea04b1286c92f6dacd4d49a864acc8f4b53759ea24be8652d5754d2f50d8a2dabc9326fd0c5b5792af16cdcdc6ad265254c4d52d48f36b8aed4b1514b4c35da96c99986f932af30c9b096de5494ca6653986bb16750e937b1799bacea4ac261c6c2f66f4ba3d641874750e5a0992968ebb16e669eaa64cd3d9a93351ca18c3a3c6c45e867b9494950d3d51e56d72e26a9474f6d618b654cc32532678c74715151e5e9ea67712a2b9a669ba8f59163b2ae3172b2b5c8c35ea248e66a399f355d8b1d957154d234d49acf4b2a6ab8b565ed1d365b467a66c95fd632669aa7c99b5e974f))
(br 148
(br 88
(k 7 14 0x24bad2fb712f426d3e87992a389643eb627cc951e36355775930c45cdf6297e679760bd91ab25bc953d669176ad146f9862862e25a365dd8c6f9324f5862c30f99a362469bab25bb34c325648b1456d59b88b39ab0ad8b264b3b)
(br 80
(k 6 9 0xd337ccd23633576d71762658a5e9ab450cd62897b253a1524c97acd3254353cec27725649aa2a32f3358b1d)
(br 96
(k 7 14 0x4ec94b5314d5092aed1bacace34d9a519435f8629a666a046922ed5b085c22ed52642f8d0cd34e4a2a9aa5a98a2cca9c68b41aa79ac8d511a6a9e45a9ae5d6367a17653c94d53159a494d7354a92d57e4308d1a4cd25ad7356b211ea1b3c53a86cd3567735)
(br 168
(k 6 9 0x204ad1b49d24a854d492ac2b69173f92535d435d94ecd1326fb548ea4a264915d52a4cc9945d259799ac5)
(br 72
(k 7 14 0x334bf4bc5f94634d9abb1495aa5a611767f192a7146931593c99ac50bd636ca96a8a9ab0a4d4952d4d523a9ab7ac9a4826eb279254cd62e44594c8d155dbc8b551495a493f5164bb11924696a4951d35692a2a6a5b4af90a46d1535c8e842f48523725356b24a9254757e518bd3549562853b4c9dc6d334fc6f94f6366d846443d4b4b56a91b408cd6283e9ae49b5466cd4b53159245cc94957b81)
(br 64 (br 192 (k 5 13 0xa911b59c9923d566994335d763f8b52551245d1b4958acd18a92af45a8cd9a98ac9) (br 200 (k 5 7 0x5144a98a37d874cd9b610b5baa6aa292b4919b3d) (br 208 (k 5 10 0xa3a1eab20cd70fa6baec8917d5a6c2c518abd24ab68cdb09364298ac9) (br 216 (k 5 9 0x5153f1464a9594758a2d58737d254cd9b6119b3d16aa292b49) (k 7 15 0x595450c54a9466686691429acd8411bb8da6769aa6e9fa8b250b4dc59b3d1274918a6499a31146aca5e0a35a9be99d859a35ccf5164a9e97a6118a5eaa4266cd2cb6715359b09374fd4527e61929254d545724a925693c1))))) (br 56 (br 192 (k 3 5 0x3542d4a3b0b24c5) (k 6 15 0x135496b25f9476114e49976494c2b48ac9e535154652f4852d45ea8cbf26b69b0b243c90e9797e44926d5049957593ca5ec5)) (k 6 12 0x59147354e88926ca36696a25ca342966c92545a8f2be9a492a6a1be591fccfb3a865983da74cd2a5aebd1be8ea2ed5))))))))
(k 5 8 0x4bd3b2a267c5d2b26b1b2f235d6745ec24ed42a8c942849ad45475d896d8431ace92d459f1d))))))))
(br 95
(br 142
(br 108 (k 7 15 0x2925e9492f4a997a469cb32c5a569d1192872266575c0ae252571a88a14fd190ca48c9683452721436912c4c5379b22d73262b3ae78b1426290a4e5654dd6e7e4c5255265e28325284c5283310b78aa4aa2d265645cdf506872916ba498a284c5949152a355316621ae4398d52c6f4593749292db30aa49b4bd9294591c6c0972b4a4cfa48aeca55162a32d5) (k 8 15 0x2932922a5393a16ac2a2a67cc4a1292b0b36525d856d4550db6ac8de67ca58aa918ab2a2a2929289d56956cf354db54515a0855b3ca72ec5ab2aa0c56625252b4b495cc4abc5d2f0de49ab26dd0c354df3f94b048d8a149576237495b4ad8a98a284c5b08a8a42c5286a1272a0d84234ad8ad2495ade9faa297a829cc965252555315aac92829cad62aea130455ab5411555d4e531a19414e531918324c1cd916305b612ac5c5a87290db94a8b5b3567f19))
(br 152
(br 108 (br 148 (k 7 15 0x9197c23a468dd8d7724a2d27c8f0dfc8a4a50595496464953e9b12211a91919630b48f2e89291e9b17d3e7d2c66da36959cc245b137ec656a1caea2a6fa66959768da4acd2c695b0c30e36a1a6695976d7) (k 6 13 0x1871b4cd64a2a36bd04aa6cd72b4918d91e9b892c6d375e848d8d712b52b58d04aaa8a99a6e95853a6f1b1627391d343991e9ba4b2f)) (k 7 13 0x4a4df4cc2a62ad7152cf1b65e99e0df6daa44895e56a56b1948bb2be5ec51154cc8d9359595661a66919bf295493d4ccbd14348d3635a365597650ca632cd16a8c9123e8b25692a28c832ecab5283a9324aa4b29294aeaf22ecabb5a4a52cd59a3358a5049923458a95b615350e369fa6695ca4a525292cd5aec1))
(br 162
(k 7 12 0x142c5504bd1aa6ea821b6bd2525eb34d5508c52b44cac2cd375222856150553191863755e629aa1234fd334adbe67b0e52b113211a9128652284b76a97a465250abc8e52b0a82a4cad552920dcbbabe67d58539bb234bd17b1ce586256bd234379434aeee46d434dca5aed9)
(br 107
(br 154 (k 5 9 0x4552b545254e52154c8baa6a195a92ca44948d4a5825e99359) (br 139 (k 6 11 0x26e872954d4b09badcfd394b4464c13653a39a52495218daa75915b99a86a989b54e524b5296addc94a825ea3256d154a4d5648bd325b36d) (br 166 (k 5 8 0x2f652a94e431652c90a0ca5795ae369cb649eab2a1a7e96a7319) (br 169 (k 4 8 0x24b294e55927aa892949559a0a7f1b50d33) (br 172 (k 5 8 0x4e5214b51b3652527a96aa29fa7224b5b99a8729) (br 187 (k 5 11 0x5254112b2ee52b794132929399196aad73350d4b) (k 6 15 0xa4cad575f5514e4b6cfd434cc23667d0f1e50eb64856795a969f86cc6d21466da46c8dd6d6752d2bd3d046a957232b6cfd434ce5371060ca52d3263692a428cd956b1639484f6db2995b02a5a875f)))))))
(br 172 (k 6 12 0x1390c59cac49caaadd272d918a375193153a328e68db24529aa48e3209531576b8ac6c148652237213044fca5524644f97b25375924f5254a5b2cd) (k 7 15 0x27ea889099f2954e72c51b71912991a7a4a67e978918d92346e56d92326cb7495a4227ec52851952652b793fb09234acae48cca36c5b398c1ade90a46979269ba99498db242445d9497a585293559216e64a4a37ca58217a6aa44716c8be9374fd6e284ad64ca494971295659ea9aa5c8c94cbec645525050d25192b525648de5bca45566e95a9723bba6acd))))))
(br 110
(br 112
(br 138 (k 7 14 0x2c247a6e32a36af132bc94eab0ca4796125737538832449f4ad56c11824ca829cad45ab542a5792435960b5c45a3657926419561576762d62cf0cd2149728cb5126d243d6351d5535eb24f440a7b2f46d2b4c9532ad4558672c314e60952a98a954d022bcc19ba36c9) (k 8 15 0xaf27ca325687b5cab1fc8928e9096a6689baa3215056164a9cb4ab24c8b4ab3356096a267355159a2acb56aac45899a51cd732636979552d4a92b4c991a1e14f5356d5898664aa3414bca1cd455cce42cf1aa35cad99a6e2a655a6eb516ad5304d730e4297a562565693ac135c4eb0ccd2862bcc36b95acf8d85696a54b3c53b04cd256c3566473d09d29e4695a2e9082d6468f4bd0f2ad21679ae54d614dd9339))
(br 108 (br 107 (k 5 9 0x3266666c650f454648ad2ee8325064b3d3f9dc6d2b) (k 7 15 0x47a2ca346c24b4524b6f5293b26e36bb09d54d1b4db245299229576c53049c89524a9cac4c114799a5e92a46a325e91ac6a1a984aac5635648d5349cb26c22ed174545dc96de555254e433d02bba29459588cced3d4952b8db0ca8ab208f58d664a26ec92c5618a847a6f4d32632cd)) (br 144 (k 7 12 0x1aac92d4c54dc6ab168b1925aa6c45c7d6a9421f4a74eaec489619ca928c9824559228eb19769cac43153aa9b26b22ecdb26d613168f116b59b753a7b0c2473d495615657d589191d497a66a99568dac69a46d922a4c922aa8d666acd0bb2bccd315521335d98a5aaa5aa535418c94157d5345d592b3356091533d92d7) (br 96 (k 6 10 0x4550f4ad2f2771b237254b42c48dac85dd658624ab12359a6b86bd9525455924ed1735dab191762ec8ad8d6d28e5d993596193f23d4f4bc53976af9d892c548bccc8daedaf41) (br 100 (k 7 11 0x9bc550f4ac2ed5f33e771b4bc97a3645676acc94619af2d08dc54a5496764952b5bd6154d1b619154cdaf41292548a336d36276b1276a357851aa6812751b618db6b88acdd1b66c645081b4db4eb0c20cc39d936af22ed7a98a926aa49529db0a6f39) (br 84 (k 5 8 0x67aec52abc5791ed526c5db5c58ac24895e6bb144de9a5ceb2cd) (br 88 (k 7 15 0x8797623d1b2aee228e8f1f48ae644795a9d46c56a37712c96343c97274bb409594ab0c5d93a22c7910223d16a32ec47a75862ac9d46d5ecf176332a0a548f57936d518623d1b2ad5ec50dae08b254d7d584ab2c31bb8b324de9acd) (k 4 9 0x205869d36cd72b4d51bec529acd))))))))
(br 107
(br 74
(br 108 (k 6 12 0x1335353b0cf4fc9b6186197731a0a8f1b4ad0f0a0cf59b99c5c2ecada085d96741529334c4b7ab687a57415ec944085495acf43dc2d38e64f8ad2cc9f3786f2049351cb2103913847327d3729) (br 112 (k 7 14 0x9ac852b56445d6aa096f51d835095a45c4dd067a4f517498fe9886095a6a97b4145d132914b90a5298a5629298a572987ccc9aa52989294c63a52c7b9088f2749f294a9116b52b47b346c5ab6c38db3c6097a4eaaa4f49ad65214c48f2631b548bd11ea9b489d46d12276a3a6695cc45adb65315) (k 8 15 0x992569eca4264a5629296aab2a90bb2dd526696a56d244a5525e96a9295b410c55497b3113da085b63a52d05523c93d316d24f4c54c8485124c96d9e8591e64b41ac8892835928299a8846d2160d3b4f59ea391b5d9219991b1d4a58ad0692081acad254d8433e2aa89359e97662c6c8da669298b53988932bc892d47327c2bce64cd1744857a04bd2dd6a45d3f6113e5a942959176295a30cb598a4bb92566788b45c994496a398db4ad3fa322e27c893a9aa5e9338d19e2bd1233d6a3993e6f19a92b0a56a929e88d495694b6b2494bb98cd652c1)))
(br 146
(br 108 (k 7 13 0x8bc6539544296775902749b38cecc5aca3298af42751b9db245687d316b22744f9d4ad518c5284ad2f59a304ad2867b292329c8a599b49465395093952ea24fd4b5658246d3f4a53b53e631d1469e8591836111b51a7b191346094a6516e5da8502232a528485d684c9224e9927d284518f2a59d454cfa50a948da5251a7aada48a999e652b57b41) (k 8 15 0x2422852136d7a4899b190a9aeea59da4245d215ea6252521121419594649951b3c93292bc8a5ac97b15161a7a7695a36bba08cf3163a13da0d6467d25319a91b4ccdb4ad5f0cf9daa24657da4a829fa7a9ad944e98a55d3367a2e49a7c95a667313a6da7a28d9e62ad652c104fa8d3a09d3063b3f46d3b6dab26691713b3b4a49dc6d9e4a430d3b3b998a12daacca4a0a536f129504cf9dab31b8a8bd16adb52d194858ac9))
(br 65
(br 152 (k 5 8 0x22a5997649aa49dad65da36c12528db648d942e1) (br 140 (k 7 15 0x909b64daec5daa4a1067ced176a9413a87535652354755553246a3a25bb946d1d2de8de8d4ac112667842cec9b46d46909b6c90cf2ed0e46e426daf42ed5399a528eb3416e5d936a346ece669335351b4a67ad9) (br 158 (k 5 10 0x25a9aa424d652c111b4a521609215996ee13348da52d918266a726c9c2a1) (br 164 (br 62 (k 2 2 0x36d21) (k 7 15 0xc9234992a475294cd354e13645199a6da42a11aa45545356c22ccde2dcbb4d8a36d4db3366a36cbbc2935aa904274cdc68de4d8e19a9346a94a356da3358536d2150964234a5608a54cd92679766c99a71)) (k 4 5 0x176a313594b6ccd22a94a6721)))))
(br 56
(br 173 (k 6 14 0xc9364e10c132546a58f2669b6a114b36ccd508cd328db334fb615b410235ca55346c9db384b54749556ea3c945a5894aa6c1325b666ab46ca966d99ac5) (br 182 (k 6 12 0x15b292f4cd1176db144a5156098a66cc436d8b3917a9899b211592951d4a515608bd21cdb6a99b1923a28d599499ad906db16526aaa6c90a5364bd988fa28d5ae1) (br 191 (k 6 12 0x46cd5514578892b54659986cf24c8ca7496a7290aec2734745e4264b1498a72d9062b6ca36185698a98b6d6a36d6757e2e45e4329) (br 209 (br 164 (k 6 15 0x11d245812976ac133494a6667b2490b84d91336aa2ab294b190dac6d82709b294cc4364bb5092998e142949d60922549926c99a2ecd9509f428ccd36e3652cdb335021c28ca8cd91e53aad) (k 5 11 0x1291513663694cc494929988d498e14a12524093aad1b2668932ecd950913611b29099ac5)) (br 218 (k 6 10 0xd91b294cc4649b361252890d5336431913a94ab49099ac51314d46da6a95ca5824659a4a494b3d9228d217095551494c55b349) (k 7 15 0xd90d98da8aa98d994cc4544d98daa694a2440a524eab4a28bd28c91324cd176c1364ca304c93646a4cf0a4a54536ccd2755b191926c8932ecd950912366ab611b264a52c516a669c26ca8a989458c8c9384d91b3194c6aa324cd3644e9766ca846ccc70a1464e94ac1244a9324d93348a99a5d9b2a13e830d9e5d9b31b514248bb6dca4465466d9b23ca755b49))))))
(br 164
(br 29
(k 7 12 0x23696a564d51794a42c12429492646ad2e13642768e8db949f58264826d467d1e53d6c99a26c6b0c927582909f49b194c446d5311da0a6a9d0cf5aca5824c8a0c6d535149d4a5b228cdb54c368b54d46d40ca46c88767b02b1c6d92136bda36a32674b4f5c2ad)
(br 47 (k 7 12 0x5ddcc5d95f431ac2d516498b7264a52d4c96d8d95da24a9cc466a429c992709b225a43e8290b04d9242e19e852b04c9364cd8c9f4385459ea42668b5335b65da847085dc6d02a292933ea630519364e1478709b33d1e53aad) (br 11 (br 86 (k 5 8 0x1c24d4b540ca5450c98a8d6679766cc6c9a8ea454cf6496a28d4b1ad3d709b29d) (k 7 15 0xc93366a3362a324993a86789ac924499334a95a94a166679265db0519324e16aa246496a529aa66a724ca42549c26c89492114b045aad2e13667a0b36aa2a3ab04a52a4c9364cd8c9f46aa6a3262a30a661bc649c30f2bd3a454a5335b249976a1)) (br 2 (k 7 15 0x514a5182d51ac60acc4e9325296a04da0b0428c65aa4a51b274d5648d5295c2275b289236a9a533112924229609c26c8c9274b5264a5334d52a4d9192e1448c9334d58c9f49a8c93362a3f93a4988b52d2b24e66454a5335b25da84708c1384d9479155153aad) (br 38 (k 7 13 0x1d4b5334a9192d5384d91aaa299a7092b998cd6c976a10e156582669b33d19b311292d5826aa7226b29274cf649c26c894b0494a5690b84d99ea8a7d0d9336aac28d93362a456ca304af2dcbb6aa8b1923a52c94a573d708994659a6c9351b694a755346d92ad) (br 86 (k 5 8 0x26a8e91a52b049493ad91469eb8446d46a599a455b6c9) (br 140 (k 5 8 0x324cd1aa5062a52b0466a7ad91922caa547582668c96aa8a59) (k 7 15 0x14144b04a912944a6667b2490b84a2b6433cd5649c26cd546c97648529384d9448745a8ea669aa52952709b36d129504a560921709b33d182709b2304d99e9152ecd9aa90422582709b2aaada36483311aa591294553a3f9b25d88e9aa6791a4ca42c14e467b24a9384d944895a42c10c12dca14e99ee13667a7d))))))))
(br 173 (br 29 (k 6 9 0x365390816497a6c98329252e11612b5b25a9aa161a09f456ca5824ad2945cad70cf42c2bbb0652a8a72c5) (br 98 (k 5 10 0x48aa4be50977608532954436e52c927a649b339) (br 86 (k 6 11 0x60ca5510c194b24d9252baa96e14e470a529ccf49ca7b850bd9494a64a3aa89b24a5c29cde44d53da0ad270a7355) (k 6 15 0x4e46dd8435555454a54d529285516084d652c15a99a2524d28495a6694a2e67a25c29c91b4a5b33d)))) (br 182 (br 29 (k 6 12 0x1367a56b046097b414e4315833118aaaa63210d52951d6097a66c642f6822b4a59898214719554c540b641832954d5a3ea424858ac90b72f9294f4a356ac2aaa62e1) (br 20 (k 6 14 0xbb23c609526c8c91ae32aa9f46d9765aaaa891c22437368c2323c6b8c964448b3310d5295829c9b264b146d99aad0c94752d8ca72949b24a582909c215ae133494b04d99e8e1988c94c4d93058a4d) (k 8 15 0x3e9d4b59494ac135454912e1364282d54743e91ea56099a1b65d9957a4f4cd6c993191292d51331296304e19e9b666ab430c9145db63c9339099a16a99ca521608cd6c92164b14664816aa72709b23253936494a7ae156aaa2d45e9c26cab66217a9eb64cd324d51122c8db24cde359865691ec18c8e1354b8a4319554fa24329304d92a24a55390922bcb258a4d05aca4a5609aa225c26c8c1364d64840b2668b88c6097a66922649b22f4cd244c9364ca531ae3254e621ab2916ac136490b258a4a5531c31b316b9a56652969e89e3ca755a48539384d91926c9c29cab55515a6196b3117a30481544c96a8cd2f55a358bb36537191c26a9218caaa7d2426c9823052198b149a17))) (k 6 13 0x364cf459266d9775d21e6f121499b646d0f5da64b58b76d9a65dad49e8f22d4b76d9773b0e14d4799e85dcf4d624cbb6db0c6193f17))))))))
(br 98
(br 152
(br 142 (k 6 11 0x13928e37ccd1475653fb4b6e52a905ad2d3b53e2a46cab586a2a389dd74b549652c10abbf84aeb59f60f6ac88cd36d4f19054cbcaeb6ccd496522a636d9) (br 148 (br 96 (k 4 7 0x979b6450b47514e1beba99a4acd08b2ad9eaf) (k 8 15 0x254db0db878df9595a4fac45a8f22d5527d1be5a8b530cdf54a6c1e4b5408da2c48f1be9f29d375492acd24a998a25a95266a240d2652d5b64a83a985a697a790f48aa4ab558a445e92a10f4d8faa9b6ccf26ecd245529912a5395e4d99a36ccd54a8433532619be2ed5d4cd2a37d0f2ecd330caf132cd13eb128491538a3b7d335766f190f236cea4a97a4ad472f4bb1bf23645860eadb6452f564992f52208a4a952991759ad9)) (k 7 14 0xab66a7c912ed331914e5d9222369127cbb52b04246994ee6e8db6448523a3a5e51d6348a722ac4eec255a8aa72faa28ab4ed538aed4276a7b0957a322a8ce445a94e54e4690db454d619dc96e2b126e87a568d8a92dea3a6e998c88dc8d47908955b56f54c8cd14ab27299cdd1b58d3433d5234ca91a655abc9126d6230ca52bd53565710cfa3d346fa673b8c84da3c26cc391a56aca1e6546db2bd)))
(br 144
(k 8 12 0x67a5ea76d49ee452512ba6a729edb4a8a7ab794e27d1627a9b2cef651d2f22ed613ac93557625e9ca66a3d4d6161d3c5549ba4b192c4575258ca96b2265195656d2c69a14b592b2b1b295d142b4cf5a922ab2de5912669ea9a2d451245a55897660db55994b3497a8e95a869486aac347454a1ca494ce5524a579275393053251d2f4a543253395084a52d4e6c261686a7a9c8daff5525e9ce44b7867d0d2b94db5931d)
(br 140
(br 142 (k 6 13 0x12513f4ed82549429524a28ea1ca47323d6f355b2355924fd391cca52b623d3f5392a6114e4ada55260b6c284c1a3a864a4ab9d860ca4ab9fa464ee4acd) (br 102 (k 6 11 0x1762e29948ac22ec5da945d6089f28a92a456359145918a7abab0d1cbb9bd344c8a9265225446d9864cd8d3b29a511564c975420bbae9529960858ee254a9c29332a2935374956329) (br 97 (k 6 13 0x27e968d92a5711525bd845ea52a12f8d92a5611d91b23d4e2864adb10254892ca4a550cf46f92e5495e8d91e46cab23caf538a2b7cd392ac44b53da6899a770f2ee52266b295) (k 7 15 0x6aa46aca04a12a454ac454992309421026ab7d62136bb274a92ee37b04b15285da2c7b5dc6f06fb6d3d25502a89429b2f82a4d532502a89429b0a74d99e5b90a55ac4d23043664a9b3982edb62eac24aa044d90ab12b2c13ecec6dab23796214e52b6c950df4d982b19da441573b2768dd8d62256ce2e2d558c58d954d4a67a19e69a44bb326b213e87a72b1162912868aaf))))
(br 156 (br 108 (k 5 11 0x47492986a7a8a3992252892ca5458eb6c5b555a2a52a9a6f2f14b3d) (k 7 15 0x6da5ec30cf4ecd3564a749586b115291163451629d922a10929573b5156250abc6da5f1d14748d170bd45c736dc74afb0826cb39dac40e33bb6b0230eb239922db4bc97abc45d3f50db65465f1d9486da5ec358c4bdb73ba9a6ec9)) (br 148 (br 142 (k 6 11 0x244cd285852e22c2ceb0aa12043e334ee67aa44ecadd1d3f50db6244a14955197b2445db62be5e66a4ac1) (br 102 (k 7 14 0x37eda9f4dc91b0912810b79595a878c8ad2a8db5612684d6b4521e4b55a448932591b637986a90f26d538c8b7d614f5335e5179b8810a5692d64ab11564092558a845e441174893c852288ca5e6fa50b04645222dc9527ca940942d9) (k 7 15 0x91b7e56b1162912846488b4cd25325622a40a7ada6f156f8c992ac44c887b7d635124aa14d8bb2ba6f8b12564a9b48cec64471408db566c24892a51d5b4f51b4ac24b79b4b4a496fa9690f1beadc8d1487a46a389729d256d96f3b1474b5235958848a8adb12ba295a9dac54228a92b6d2f4f448977596c93f54d512b7471765392558cec95a4b2f2dabcac21c4a758a5e92d6592c3))) (k 6 11 0x192a89835916d3065e9285164aaaa04b6dc46a94e92d76a31d11d4cd2548ae260c54544c1ac8aca95ab3d2b29e99b61))))))
(br 86
(br 112
(br 158 (k 7 15 0x2a4b4af244952a9a3d372d2811526ca8a9d4e4544a8de549679625048b6cc6c33e8aa9a6f2f26e8dcacb48ca5096a2d2c322f2259682654a95d5852d223eba955153591ca44c9b2b6a92b491b4ed5355537a098d5153594a7317) (br 170 (k 5 8 0x1333664731247394ac6795640a8a5053a275b31d26a99a7317) (k 8 15 0x9db3d51364c693616a95364cf0c14a9928910e6bb38c32ccd92f44a9795ab0440b25465450f50d3745e5e5d545594753644aa259a6151b45d632905aca4ab516ce97937a59633922e26c8b2f6ab56d3b2b7179492952e5614551945b3ca467b34d98d852e6a97b3c24d6a3a92aa2b0b29236a2b0ad98e828c6b67c5ca2c752b9cd24589b20cd6c99e58d153723e463665626c49cad8b16b3b257351363da56614b54d67723948ab2255120426eeac2ca4d98e85192a94b3c51a96932c5513663731)))
(br 100 (k 8 14 0x1b68aa5f2929cb154d1b13a275625395b4cc7713ab12dea68d89d2041ac7f8a9b353162918b18c96d1f4a12ce4b2946d373b08ce056d142a19a48a93a8dd9c5d6da3e9e492a2a96cbe76af11b9da942865229294a333b8d929248449524fdb47d50ca111267d2494942aad8d02cd16257936668cd22a99abe6e133a9adec31412854697abd3b4f0c221cc3609428a9255b4609429d94915544186832914471252a132859c7d2cca19288755cb362d255a90b2916728652c5aab154084ae2a6c8cd67d24a5d04a08dba4ca6371d) (br 108 (k 7 15 0x5d99f1d50421e8298af450a62cd13110f91926bb2dcd34d9222846566ca45e99a0cacd94d4c2ccb734d4a5e8929be8c90ebd9899a26c508cacd94cdca8a92988a38e8cf2ed0e2de7f4fc5f2dc9f4d922594b119e3b6683f99ebb2f4c1252cd32c6c2657a58a5234cb72f433cb32de8246ee258cc54a2445063694b04b32de3a0febd4d898c75292842cac59a8f1825b9369d) (br 102 (k 7 15 0x11d114a51023484499e409e4b48f45119498df582489424cca4559028d93244898a2ebc945929ad66595496db6926a14354e62bca8b353c8492aca39126a16a857d94ac4252c13a855a6250923294c94a24a98a5255dc4559b56319) (br 90 (k 5 9 0x2524a4ab67c7446d264e898a6a811649567b0c8dabc4c586d3) (br 96 (k 7 10 0x758a91b589764eb0c157318aa3227e531d11958a9423cabb491d2bd122bd524ec8dcc4b3a5f1da485297b3b2bc2ae83314763209ac8c1b9db0c23a3655b4e4fcc51d94b3c64461c8c899888f27537a78c3464fa4c54a4a63ad3) (k 6 15 0xcf0a9679a62a4bb22491285b719049495479665193155b7ca733cbb34d8606b22cab6f976c343936b1)))))))
(br 169
(k 0 0 0x0)
(br 80
(br 83 (br 112 (k 6 11 0x22d5ecd19ab126aab22a9491655acc598f654b64b713a2c53d95875ad86b9d92f28ccd4f4f624556c3054a868bca59abd12b48e6eb7a52336c2c9) (k 8 15 0xb704694a598ea564a5618792929522c323a5351b52922bb26e2ae428e9494651d98a6a2ecab30d21949521744ca871d294a96cb3443d8627643a9e9f107630faa1cac94c3d9ab10a994a625894ab529e98932528992959a26ea5275b2c1054a4a8bca4b112a8ac64478ca55a3694c859a4654a242cd6faf490962978b14bcaf9d85d87b61a747d15e914de9e5e95162d7d5843e97b2517b354563a4853558c54676b1c6c92a6b2966892b353b46d4ac9)) (k 7 14 0xe1484455c29096a4e8e158b4c26daab713a58a66bd09d24cb1525c2c323a48a6261b044ee529992658b241d48ec9497a7a52d24956194b24b2f2c4a3648c193d0f6985251920daa4ec74c360b64294916c96a6095e47592bb))
(br 77
(br 89 (k 6 13 0x5486f1270f23db2c30d649b7cb7095275b258b4cb51250de5da8c95465b2909622558670af49ea424aaaa2ed1d8cb548e9862ecd91f69212f2ee77290bb9dcde4ac9) (br 100 (k 5 8 0x1431b27d5543a91baa94a8ac64364e290866a3b29364fa54515aa84a6b2cd129a0ac2a8c76f325) (k 7 15 0x40aecb7129476623883eadcab30d222dc8db0db2cd2746ca95210955d9bea90948f2469f4892526ca432511b39892a450f2bc642ea4238a32ab668d961ac40e2ab24b2958ad42832550c94a3731465b2908cd5886520519548d9484b12a58647437a0c589d5b6bd03eb3466a556a19a7d2ac89255620f67d2256e6c89490255cc53d61894a6e409573130d7ae1)))
(br 74
(br 89 (k 7 12 0x57a3a54a4248562d52d42ed1d6a986c111e32895d153728a8cab2a4b554a5544a5619d9170f4ad86d907b67ade499154f92227551152b4ab24fcf4a8a7b17132b496a54c54d9aa898aaa6f9b25e9a7151b294c8e56157315255119ea4ca63ae1) (br 112 (k 7 15 0xa9165513648913b1ed2b9493e5d54b27e8a1870f27d569bcc42528f50c5987a3a4893f91055cc61e8e93e48e14a89b251d2b5bd452ad3727e636d23a9a8bab3eaca96668422cc3d1d1524ae527527e636125e9ba6299a566c855cc5439494b9091d27e2f4911e98a86aa9234a521958ab2dd3f3d) (k 7 14 0x4c5551f48f1c5211296195e38a42a92444881b1ad8623a4fc6c814a52645881474994a494933312369ba95a616e4fca5352648da6e9aa959ac1182b521e459a6b10cd21e95b0c8b2ed8258af409d9dad695c3cbb2458627d0f2ed4a1c5512459ad9)))
(br 71
(br 83 (br 112 (k 6 8 0x156831bf2b0f6459d49f0ea0993b2ad061f53e4ac94a6f3b2c8c32433d33c8d32cc4b49464687b22cab98a7a89) (br 94 (k 5 8 0x98b35623358221ecd30db27106ca2d9a5794a890cf28d9a1d50f618cd5794b19) (br 108 (k 5 9 0xa52dc1327d8e94ac12c40a58c964712a52558b348ea5624b2b87922c3) (k 6 15 0x2bc6f23a6195e52894a3a44a64a566b042bcc166aa40754d66369059244f3a53048d484614b29095229f1529485b88912a4828789b194942a6629290f8c9c44591a399468966ac422cab58982b5)))) (k 7 14 0x67b8545182c32bc16a58b3cbd709526998226e7d2f4a56ccc436662384af4c66e1a657b04b53569289052b64b737cc3354c19d8d93d956a4a6f190bd13b8ea1e95a95b290861af5625a88e98645a56d92bd8325))
(br 68
(br 89 (k 6 12 0x232d52d4b12f539324ab092a33293559254929355822568cb55b31d1b33109da33296492960952af2529086ad549f2432b9e8c12c4bd364cf29662e1) (br 152 (k 6 13 0x829aca4b55492246d62cd1525a97a4a56b46c8b1cca32ec65669a6c113b16c7b4ae529b83eb0556e11c21b4a9304bd8d8e6d9) (br 161 (k 5 10 0x9ac74a523a57ad4a9135649524a642cd156e136470cf48e99b19) (k 7 15 0x949b2cd474e15845a94a5499a6c9654d4a5708cd364a50ea4fb867a4a49e99b1b1c3371c28ede43866ebcd3c6c99a70a7b6d15e8ed8573d79f46691dbcc946691dbcc644f4d9668d99da3a70e2c649526085d96a5488d6cd25614663a121a48e2c92445bd9351584a9365196689b93b3d7095755))))
(br 62 (br 83 (br 112 (k 6 14 0x12b187392ac4ad826999a4ed6e8327c9cab20ee459030f20c9f558c12c4d9334c31ac7b2ad2b94a6f311372756f2ae7b5527b49) (k 8 15 0xb09568db0c914744c53d51e365593a46d1d8c91d94b3c5891a2452b1251ee524ec3c8daed8630cbb104b13048117660cdc9d528a0a64a5252c11764f89f94cc5198eb64bca52b505acc491486522e29926248933298c88d122996c894a647560810e8b36cc394a36571455651b988429e65290a4a1ac8b8c96a731861c8ba6daad622444dcab46cb52366292ac5212aac19ab3466a3aaa94a276c3276af2529bada90b342bec25299a9bd3c8da52b0c764ac9)) (k 6 12 0x16290b248e986d91926c94690d25371b25496a304df364c1aded327294a92cf70a8a2d4c161860b555f3d0ab4a5494ddc2293294ddb3310c3252a2c74a56c96a163294dd9325)) (br 140 (k 8 14 0x5654f514aca9a94b346cc74475291d5754559a4e90a4d02cabc91475922f51d2bd8236d754f5b20912148dac97aa6c6cab66d545799a3368a428a29653d52d0c94a3a2057a52894956cd58929124736c88d956a560cc46c97a335823249eb64c128a55b36aa324d92f4c1a186caf42eb29564bd47552cd14a5eb06626519e699620a761ac57514a5da8d3d6c9822ea8e96261ca537649494dc91a2e274cf9dabc52d151d6a8679866caf4a912957a3a61b24c115e8eb54cab3) (k 8 15 0x5eb84c12a4d919a4c9222f448b358215694c3d214ac558b294c747527dc223443ccabd6ca9c4c97a5497629582236bd305b2365668316a5e99a2d4bd33529bc8c92f5324eccd60a422f2c9484bcb04cd19ad93891b16b414e52113a5e99ad9aa8cd17a6094ad9484b198830c915e96217f33d3d619c53a2a298a83452754ad9484b518657b0457a3a27e958b31d2b258b0e522be6ec95991d17a668cd909b3551b331192528c957acd0725)))))))))))))))
  · exact (br 88
(br 132
(br 101 (k 6 9 0x4c519142cd24a5ab24669aa5e87d928e217b314a93127cc950ca44f93b4d5418796a9c8599f519285933d) (br 89 (k 6 11 0x465250df8ca62d5097a5a951c6325083eb554523e6292b644aa6a5e9aa4ec49d4e4b291762ec7330d8254cff4a5933d) (br 80 (k 4 8 0x14a831fe94b24b7364b52f4275925a97abf) (k 7 15 0xea4fb34c90ab46d296696e699866ccc4bd1b25ec94649b24fdaa6996e6197b192529c9fe4793e6a9255ea24951925a9b21fec137cb5364bd9299120ca749436a4ad92f6622871b4fcdf8c8832449f1193e88e98a86bb37cb52528b8df8cb54bd4a8952d44aa6ad52f512bf))))
(br 127
(br 144 (k 7 15 0x5ea8cc324c1423edc5352e2c911945b54c1288892857a55a52cb17a85a5e95acc5e8c930636354b532576bf094a7c8f2ace6278c32cd2e2372529cfe51ca3aa72b4dd7b42d4b6f892a6f470754a53661966c9245a6c5) (br 140 (k 7 15 0x25d8641cfd6327ed32ec4a67f4f1679faaaa7ce4314a1699772f4dcb797b6f8ce3f92e314b36995b193295ac5165298d6428d4e61cbe7f430c132546599415aec60ad2457a65a8c7317a9cacdbe5dcec9296359e7659e86c798b34c6b4ed43bd834e8e64ca5311473b9fc6c4f93f51d8765c93518b1b2cc53f8b34bade19b254ee365c46caf4992629b926c50de3bacda753) (br 146 (k 6 13 0x1691575695957d41a39762ec832ce7630cd320d7f2eeb64dd5b53e1616a66c6cbb37e572915b9d93f4acb6ab25f8fb719493f5470ac9142669ba1bb7164ce4a9a168d91b32cbf608df42d1b34d8b31) (k 7 15 0x1864ed37629ba34ec264d6328c568ad325ba3267a58d8b3f2ed3785ca49faa25da6e4fc5067f534dcb59536faae5dcecb594e42c71a0d2e2b311b29493b98cbc9e8dfa1a6f2d27e6fcac9a9434ac5a9ba56a7b9561c509ba6086d62de4515156e850cacd362d06521865490a62a2a5aca59219656b0454b14bd988bca8331262ad2843faf695a9db31b))))
(br 102
(br 110 (br 140 (k 5 7 0x1371cd4311551d8c55a86bb125478e70f25292a8b1b) (k 7 15 0x152acd4c8f4dcab46c419474ae7e3993f1cc8b3fadeb193b58d465448b143635d93f5bc6f23d634ee36256b1b0c30ec6b5157b1a7f4f4961f29125acafa9a862d3c23c774b932c32e29ac951794b0447a361f4a729e56e7735155152772594b2422d1e55a6e2b33f4ed632c6a32eca7a770f94892ca451a1e8f4dd9339)) (br 98 (br 140 (k 6 8 0x614a9484ada6f4d121a6e244f95a14eadaa69b7d0e651d6343cda25d1546d0f54ca432d25399214795771) (k 7 15 0x13454ab2bca4a4cdc54d073b69919e848936249567914445ef292a84da37c8b1f44bb4ac3495171224b912b52850221f635e4b693e5964a6594edf0e6459a70bb8847cac9f16a1ea450f54ca49292545e52c12f2a7a4a514c8db53d16ab487a50dc46f9159fa1ea994ce45e569535892a55928f291496902daad65890b3714a47a554a25c4d3165aca9b55d28ab5357119653a6ea7ca56a27d2b4c54321)) (br 101 (br 140 (k 4 6 0x399573f0e655b7d0f24b1b) (k 6 15 0x225be61c55235e52546c8dc2c8a9133d07dbca9e1f64a205252d5919e89f5082ae6292cd44507a509128156ca45092998d4492a52c11424dcab98ce4b68591253929a8998a4a4c54321)) (k 8 15 0x324ab4a42d5aa9ba365586fa3cab3ecc494ab2a8a724851b98a248b8fa38957252522773f57c9f8d8d337cc90d6976a89722c792df1b47957190559b48a90a815c4164f222481648fa1e51f252e292a6b790a2dc87a2152564cf6520ea5289d934ab5a66a790454d6528d95651556625c5850b241a3db21ad324ae4a5566d0df47957718cab42b9312244592e6fc65aa5593512e15c99124a21e935494f2beca4c936436ae247c655a9b07947a524ecc3959631a74f30d061fc6d6493e28a5164b2907d2266a12a4a52cc436c655aa1))))
(br 97
(br 141
(k 6 12 0xce5b92e5397c5d9b251e7e4f5bc498ad376de6f039a2b634edba509b22bea35398a8f1824794223d92629b2277296ec3c398714c4952f4a75496a24d16bf)
(br 71
(k 7 14 0x2f4d91296ea4a4a966c110f1cdba6294e971826ca2c48dba60ce29d88aa335b1395564294a2addb187953a8c4955a989425982b49191a2b6d25648d6c21653256292a28aad1c495285152cc4892a92b16324ae4256c7d4645f4947128438922bf6482b926b3285b2df)
(br 78
(k 6 10 0x10f2f4df129879465d88b26d6e50d0f164952852edd12537ccecb17620d925b96f454bb60ab424ad9325bebf)
(br 57 (k 6 13 0x4c922548774996e4bb148318a609b29512e5b91628dba6ca846f94765e7695b2cb793f2b8d664982b3093325bebf) (br 43 (k 7 15 0x4c49c9b33b24a96a56ada2a90a1ebd1be87a82631bea7c5d6f0c14b931b78ceb185085e1d8a73f519764fda62b49b254a1314cb4c441997634acb1cee1e2f49710f50d26549224bb148c95a50accd96f97f2909b5694e599424a887b4c5492a429223b9664bb7d8a252ad254b3609ba6c97f45) (br 162 (k 6 10 0x2a46f92b252ed31364c13740bcdf5694e5984b926df0936fa2c6fb4d8a08aad254b3609b24a5ba81) (br 169 (k 6 11 0x314952b4aca77254c4dd06fb1aca109251bf631692598ab251d8356c6b5e96f65c17cdf19ec74756c6b0d7313a95b1ae7681) (br 183 (k 4 9 0x37e526cc5c989ba0675ee1e6fca51740c8d43) (br 148 (br 29 (k 4 9 0xdf091b14a72cc869718a53b4c87a8cbb) (k 8 15 0x244832647724c37d2f43d7aca88a8114f4fda62573f4b8d35189289722d035b091459666b24dbe24e1e25cdf5de9c6ea4a9d8ddac9252a8c548854b14bb366622ed575fc4bcfd2f0bc5992edf2c6c1a565dc3d038b146315792852ba384bb14a1ad848cd96fa428b1bea39dcbf2ccd6539761f1252a834b14ad37455b18ad48a622c617afe879be20e546f9f46fe0456a445d89b2cc976fdb45d85e878976f83f4f16a60cc5022d)) (k 5 8 0x50d592c66f976958bb87cec314d96f97b2315b9f97648515365bf17))))))))))
(br 82 (k 7 15 0x4eca95e45997e375764892e519a6628ad32cbf60c643146adc4a9a0a6ac918a6496b3914e9292a29d4223d5ad94840f249b14b742d16116488f254b15be4b8c52dd4d699762256a518bb6c8d34ec752d58331) (br 152 (br 62 (k 6 12 0x8ca44b332c6296ed321e48aa448848aa5212058ab52eca3053c6d3f37d255f942569a62b576d91995c535a085dd06f24c8cba796ac1) (br 57 (br 108 (k 1 1 0x8d) (k 6 15 0xfe3c926c52fcb321e5997ea906f2fc4997e288f2df62a444896e9704aa6e4ca458a5bb4c489422689099c9f1d41e89a9b92a9162ad4bb28c8d11e418b24a8b55f966c1)) (k 8 14 0x2b4831669532c60afca72d4126528d89734d392d4a94093729d1ec51962c92ad50a74a91b56b648792e23d466989743cd31294ec7540a9a47b7d8a4a4ab5a829cc518d52a5a2c5aa5c5a966df34daa11ebd2dcbf6ca6c2048f6288f5e844b14cb164956a9b225d0f126df10f62b4c55ad42d5be4b9a6d5365365f0cb2fd7a5a9b2538956a88cb7cc132a3aad42654ed362847a8cd311669b1462956b518a5b92e5a9425f996d53653669))) (k 6 12 0x8ae65712a487a2a1673f928c529ca350cb32a6cb355bf290b3628a3244a92d49d6497b3912ea39661fc8f51a1e14ca31ccab354b332dbf1915a509666a96ed9)))))))
(br 108
(br 95
(br 127 (k 6 12 0x23b6354c2568261a124c93a5e9290e7314ac4f5095a2f76f61c8b53c6c265168494e4395d425262991b2a52b39906bb) (br 97 (k 5 9 0x2742454e5b93a2a493284e645845aa4cf1b132495094c5422757a1945754c8ea7552df) (k 8 15 0x2ecdf1424e92c60a344991a375dc48cb350c3e2854314d2320cb3258df46a1c45a3646d37a584b5d9be5f09bc8c8d14d4320c93439a445c5bc96361427d2cca95d9be730a7265aa4697a1aa8ad05530d54568395264a727f5d9492320cb31396158a50aaa98a339504b07d238ddfc464df3993a8d8e853b15494646a932a097a94cc68a9107520d5348d1622cb3338e60e72915246c75be9b11622c8fa58e629cb3285be13259b5459942649cc98a4b295d89350db323a91d8c49e2c509ce3709)))
(br 98
(br 152
(br 94 (k 4 8 0x4b9a687a6c8da948db0c94a468d9aa9114eff) (br 142 (k 5 11 0x92d7427737aeace26a4a958749ba4a311292f8e253dc4bf8e253a6e29c714dcc2a9) (br 106 (k 5 9 0xbb304a134ca72dc9b94ea585a2556d4dca7b0a946994eff13e509665b94e9b) (br 148 (k 6 12 0x56df4b68e29b92a929d41957d14275548b45b545494eaa68e4568ea45137494ea51174b89523785a284a72dd3699) (br 160 (br 52 (k 3 4 0x4ec9ba4a27d2a99) (k 6 15 0x5da1e568f6870c23e8ca4dae2548da3f1fe8d873548ca992363288429552368b42e2874eca585a995296f4f69a392364dca77f91446cbe9ba4a5109dd854b0b54a4adfe5d)) (k 5 6 0x1234b4aec951b232878c329e361e5192e90f46ceb4d))))))
(br 102
(k 6 11 0x915c482a4a9ed448ad8430d614dd53459372ed61b191da8a7f3920ab89378ec641d451232b68f269265225084cadc9f284952a50329)
(br 127
(k 6 14 0x14350496d4495a872909ecfe5297a6e2529692a9bb7c9734e864fe76a9c645065e8e9374ee53150bb94a570b1864ac9330d7b2ed4f1b)
(br 142
(br 180
(k 6 12 0x34cb324c9b84fa046153a6cb88a74d92c4de9ea0a4a5511b3564629ae6699265f1255e68238ae2a8982691367309f91e699775b4ae5229e8a1775bb7a36c310260854de5255c6827d)
(br 48
(k 5 9 0x9b97b792055d12d9b8bba29ab195c4285419b850ae363a2ce461522b8a8260a4b59)
(br 59
(br 184 (k 3 4 0xd528695ca545) (br 94 (k 4 8 0x224496ceaea57411442fa4471) (br 194 (k 4 8 0x604511c49babaa15e4c146448af23898359) (k 6 15 0x5057914339565513552922e959374a5256a4c1224a1ae9238c959aaa0492a3238af2451594086222af28ceb4a098287955465039925295a2e37d1b43f3259))))
(br 191 (br 26 (k 5 11 0xb315da0aa2b89429b17c691cc2cb0a5eae2a5252a2a36c3) (br 4 (k 6 15 0x2ba5489f1651522502b88222ccc3108622f4ad28d04224a540abab88a35111b538b79ba4454a84c1) (k 6 11 0xdf1fd364fd8ca7182b8a728cc8c4d8a52054ed30d6b7a1653acca2a8e34eb6b794e8db0ca58e659986b192330dbe4dda687a364b))) (br 172 (k 0 0 0x0) (k 6 15 0x2a29cdb4c8af2b89838546525282355454dd255e6ba555025eb0ab8892d15379c96d56d3730ab8e445eabb25949434ed5b495378c95d505855c4ada6e92ca49bab7192529bce7824b))))))
(br 97 (br 172 (k 5 7 0x4951b11b5494a59b2496a2a8da44b096194a36bb) (br 162 (k 5 12 0x5daaa9ca8e95d05711d4a0a643ad34a0895d06c2b88a230922bd2724892f37d7729) (br 167 (br 169 (k 4 11 0x274bd284e28c92aadca5234bd25) (br 183 (k 3 4 0x13d9493b23) (k 6 15 0x712844ed7358d2350e52a0929504a5be8c08fa3492287ca7168125291ae6b5ac6a195c50d239499448e52b5ac67321e8f21e9d))) (k 7 15 0x151415711844e87794a36a9a442045194922a09f423c9db0adea9a36a511e4e8df4bd0f91a8629e56a9a362a6df57d2f13b3f43cbb46e77951258c89b0a26930a918e691102289227d9496548d910e6b294e91a0e2c8c8714ae1e4ae3692e044b5154ac4ea1f23496c2a9ade8dddc0bb9dacea3c3d1794a0aa685861f2945e7a8aa4a64525a08bfad2becee736d)))) (k 7 15 0x37d4b43c5496e6fd4c731612761f231256fb2e87acd4324a2578b4e49ca1c929cec234c9f4fcdf4d895a4b41a59251396fa1f232b75350c6fa7e87ace76283254f44ad3746d25a0ceca2ce519bb8a1ceca2ce6da1cd5350cb32728d95b96a7a4fe32a8d16c65e54b25a3cd849b2a6b1a2ea196691ceeb227f194944664659a86a9cee9ea5))))))
(br 86
(br 102 (k 5 9 0x2aa911847127c98aca389d47fa6441a9423c9f25d4223ea2c9) (br 127 (k 6 9 0x916f916a3262a712e538d62150651aec4c8975db4c5393e8d9a651861a08a350b24699465d8a33e89f28d16c1) (br 77 (k 5 13 0xbe125a7cc4712465224a6e2651ebd274508e2a89291429d4de7652b24b7) (k 7 15 0x8daecb711ac13245097a598a327d8243d1b5da1c28b1d1be8b9168f46d7a0ca8dc751a4c93a9105f37e9617c53966dfbb88eaa298a76591a74b2149da622d0b2a590a3b27e4f9be499b937326a61164c94ebd08b519064993ec13251e0bd5196e69a3d0f27e36a5))))
(br 80 (k 7 15 0xca8da522950220c53236a37faec58d3b8e92264931b7a4624a8f4a49d69aae28d238d9930f291dec9f90c64a8cd34b85f4bc8dbfd76c30654a4572049d3e8a5129526aadc4949b8ca40a527d12e4d8e687b549d8e84b94e54b549b246624a8c91b4a48ca752549d84897a1ed313ebb212df5284e9033f1bd2f43d6316f879cc4093252b7d86b3) (br 77 (k 6 14 0x8520d2e465252554645af4d307d50d319f9a62049d3fd46c32dc37cd61be6bcb86f43cdfb78254d54b8cf3f16f4f4bc8f1cc37a8cae85926b3) (br 74 (k 6 13 0x2648723612548d314d4a619febb1315d92254b349f18b5546aa367fcc576bd04553475117b790e94b549124abd8488f42ca713e27d2f9baec27d76369523cb5447a16bd52895a5c730d649c3d86b3) (br 71 (k 6 12 0x66a12df46e3292912bd34c27adeaba364951928d2ec3236299862649d69adc9ea32418df28cd32ba4a28cd3c1895b4ca337d4e4c49785926b3) (k 8 15 0x234bd236cd30cb3282408e2aaa622f49d4c4879bec31024ea95672506495341544529a66199281244b208519686bd388a532481244bd1227135840af485504a9246aa30c38af479244a59884b94648af4d512f5da7e4bda64961ea559c6426525106a55d93a29491275a61c499214912a59a12ea9294994c52527586464a5494a9648c9354852a487a94264c360c9408649c3d3f37d863049d84cf43554a94a3a619824895331599f429446aa5764e846d77092449d698911c5312a59a4751b204ff6494346555494668d28494a8d9437fcc57a24b0909329cbd2a4a56aa4a4ec745e8a56acc56689))))))))
(br 132
(br 148
(br 110 (br 93 (br 100 (k 2 3 0x92a84a9) (k 7 15 0x4f502b54955d334caabaa6a5446e4aa292ac10614aaa4586ca42a4a4aa8428485caa8a2d45aa6944125409ed415ed4d5099a449828ba425d16a928b5575654954228521255827515d4a8932ac9f6096a50d52d5)) (br 83 (k 3 4 0x20d3918654b249f) (br 73 (k 5 10 0x11b43d464fb042a582cb11b43d46c321e4fa72b52acbf) (br 63 (k 5 10 0x102b5354a91aa91a4ab72acbf039cfd47a9a86918b72ae36879469d) (br 58 (k 5 7 0x2424a8e6c1334a38996696390ad418365495024aa429d) (k 7 15 0xbf324d51aa5fa2449512391aa4d0834ba72548b5494d5448cd324bfa190c5aa4a6a8b5494d52fc9da38bc4b94687e5c0bf5a92a6ab5d7151cc98d85453b5346e1f6f0b52ad2e2754632cc987d6c9c9122a443d475aa4a4aa25022e9aa6495c2546a8ca4aaa5214e9844b8d7326362de1e6b)))))) (k 8 15 0x954d4750b35d8bb2dd522fd322fd82264c1b4b545d93544844d4d524c84aa2582b516a6097653b3454d436b9665f97653af412abd1f6eaca84e4d72eccabd1f6ca1765f912bd9890a13a5d8b09a4875392abd5a8a7594952145e93331262b2a6a42de59a1d48564a842fd3a2253117e44a857a3256a3029d2250f2cc9da1ebb21e5d8bb8db5cbf608a735d9b2513e5a5414b5ae615421773b177435997e0654ed94451c43a8fa608e33517649a146454260c95922829aa427d0b3484954bb056a13665ad4a92dc8daec4ca4298a9d9b3d))
(br 93
(br 158 (k 5 10 0x24b613346eaac4990669986b189fa1a771b14e14b57d4f90a9d9259bfd45) (br 168 (k 6 11 0x558e67fa8489204b6a922566226b3125e98a3b492926bc651218421d6698a24d740931131aa9aea0a5522d513b6aa8246d232ab3b4950250b745996150a4a5053b4bd254e5bac9) (br 89 (k 0 0 0x0) (br 178 (k 6 11 0x1324294a4897aa722446daf2513a5e96a669aea114a649196a96abf25e9da728794591a4a283234b51b4968edd) (br 183 (k 6 10 0x29c53a2453cc46690f46d316ba54ad93529e7f986bd2d4cd53a846094a4e9525096a64afc91a2e878d730cab97a7229e61c8d4b46e8edd) (br 188 (k 5 9 0x90a24bd244adb0448b2429d255e96a64982a1192113194c5aa5aafca6a36648a3cb5aadd) (br 193 (k 5 12 0x2aa4499a5ec646497b2513a399aa55a36dd4c46691b6ea548b96a669baa12b6d71ba5a9aabf) (k 8 15 0x262d535cb5334c1284529425496abf2366ab74524d74c525448d74a8a92d4c132542244a12a4b53257e5055921e91a3696a42d5325ba224952fca690f48d1b4b5216a992dd1c86a98289254a12fc6ab749ba113153ab6928d744899294a9334c14a917324892d4d750864912d52ad1b6e9d49285aa9d422f5252d4d56b92546d0f21e92d6dba9d2b68d94915b254896a9526697b19495315391b2acd75091b0898cb54b55f891a42c3b550f1ccab46dbb8d))))))))
(k 7 12 0xcb2fc4c91a3a88d9d5859a94ac122e4fa1e528a59aa9a9cad4495823e93e528a137552494df5f96ac914aaca6a4d5394b52f26b2114b19495921a692b256a1863f952c94e49f6e891ad4df0a35ab345a942d31be8d916509525aafc5195269b0c5188169919374d54d5525f96ac91239888dd0d252fd424c51954850a0d3264af68ea7)))
(br 100
(br 140
(br 138 (br 107 (k 2 2 0x24b3b) (br 102 (k 3 4 0x12290a9cad) (k 6 15 0x12e518b346da65d8d32ee4a2ed1b56d4e0e73b6fbfc8da76ac86294642966d3304bb46cbf4ed599294ea50c59d8a315ad3a98bb7f9254ee36c3))) (k 7 14 0x46cdf34d3f1869dcf57923652a3b6f23669d9469d6c34d865f9675124aba9aa1d48dc948d9a6d553ca4237655d52594a3a528a36ba4c4995b878488fa52a3b3f4b8ff4eca730e362471d0e6ff0ff5495ac36f85ed6c9bd0c2bb254dd4a56966ff15a4894ec369b148d8a11aaa711abf8e862cec5397f1b7f8a51fe8da9cdd61846e86aa8faa72859abb))
(br 148
(br 102
(k 5 10 0x7d23d3d1aaa1494285465d9864d94e54b7422a81304ea27d1253ab42d4bd44a16d7)
(br 107
(br 81 (k 5 10 0x21e47ac64fa86932247f24a4552545d5a9d2da8eac292a7ab5) (k 7 15 0xb517f286ff2b6a9a873f218b530c56972869fdbc2b6a9a16430ad2eb7eac61a8685ade5b0618575b54d7350e7e50d0b2d99c4767ea9ade859cd633569f84fa785a98254db4911678b16a54e06561ac7f9d8932d6b70f0c32fd424f95a196c53755230d6b1b))
(br 127
(k 7 14 0x504bf5444dc2ca898285c552117a4e8811c5216289d9e925a49713055a6ed641864c9bb1b6287346d213a96d524dd8a9592864a4110b46d21629420ec5119ca898359928a1a49ba5515b42d1b30a5e953436292b46e4a56d2f3055a2b515a4c742ccc320d2e39ac6314b5274c18d8b3284b0ae290b157649561285216f9f456cc2b0e9be548ddfc7762a9291)
(br 142 (br 86 (k 5 7 0xa11f426d461f52e544a169d6ca89423ecbc3ea4ac1) (br 164 (k 4 8 0x50c8f53a247d24a3e9aab32fc929aaa1) (br 146 (k 5 9 0x852747d26c60d7460e645396650965850f2cb8d34d8bebd) (br 98 (br 188 (k 4 7 0xeebfb2a9164454b22a1095da55341) (k 7 15 0x14750c257695497a226bb4124438922aed452118756f2ab2d84388c3d7440eb5212f4a9b0ed42cc9b29d02cc97a28685db642664bd38943a914254e742ccbb4097a90921b0e445855258591488a95085f2864385)) (k 1 1 0xd5))))) (br 72 (k 5 8 0x918b31c4cb0eea761b141bc9b6290a9aa9231676a1) (k 7 15 0x13f58c59c3ca314639a86df24253dba51d2354e4a274df48d5b50c6f94e5dd8cfa3153545443ec67d29253dba55c08dd4949aa2a524ab8115256d3a5d94e7d9d85c682a3a9b2327eaea43530df4fd8a569bb4322a082d34858a1a6c52d4e2538b3524aa37ca73e84eb15766ed8c274a98789d2a5be5194e29d773bb684d55d495828aab4bf2a4b30faa722a91a424e9216fa3669b142758a6eaeeb2c3))))))
(br 144
(br 102 (k 5 10 0x11b9eadeb2aa285a9c4c912929ba50aed15216d7) (br 142 (k 6 15 0x14722e5ec2c14d96a8ea1a73616452f10f855395553d6137d961ff511fe5fb6a6ec50bd85aa28a8fb49) (k 7 12 0x69a7e8a9465dd8c9edb4a9d3c4797e4ad6610661a9c92afcb33e861946a72ccbf5089fa5e95db4a3a9e958c32ce7e97c944fd2fb19666fa9ca98e661966cb25f3762bfc494a13761613261aa4bd2d58a8a93d51c7fc567e5dc4f96b0b3163645546d7)))
(br 156
(br 127 (k 4 8 0x8594e5dc952d4bc42d515064b1514292a9b1d) (br 155 (k 4 5 0x5f4ad2849fc9434d4e6e976cd) (k 6 15 0x51d0b5448128491a866ba9e3158528450d263a66dbc13e4d94259a04bd2a45994a5eb4d8a9e91d336162cccd5d85497a8bb142863a61aed0b4f53b6111542ccd4ee4a4ee564554f97a4753)))
(br 168 (br 164 (k 6 15 0x2767fc6d3f4dc9da9f354bc4d62e5db06a3a869fa5e2ee771d4b47f93b53e6a668e2b8adb3d26a97a5add10b8e8cd9ea845ddfea7a3b25) (k 7 13 0xdd2aa9e9ba569c4a111b54d86495ae7f922554a14963a8114292a3a2db6327f5953cff47503ad0a9cf515619fe8e9b43567a8a8ff5b54f92dc414a6ba244d2b4dd3067a508ff17f62d54a18ed74aca3b35)) (br 172 (k 6 11 0x12d4d496a2e92cf48ec2c9aa8e9ea7e6ea4a8ec5492a5a62a164543f18d1760d5f61892d1c5698a52e4b0b4563a4dd2f475fe23687cf492d6c9e9675264a97c567741) (br 176 (k 7 13 0x2f437d0f34cbb52e4a2ba8bb15258ea6b5b2be1af1d53d7b470df152a521e9b9d93b58d6d6b8a6a771b7fcf45548518b955d4a54d5258e9ff0b11d4950fa3a5a4d5374b517277259e86aa6ab2c748ed3c8db5e1749) (br 180 (k 6 9 0x5dc752d4943fe3687a4b3d0a14963b0b4548a96f54d156188dcf54742c92c55ae4ed374bccaadb25455fe22b493065ea9a9dabac54963b41) (br 184 (k 5 9 0x22b635b54f236a9cec9ea169793f929258abfc58cbb24e368ba1e46d35276a9aef258aa1749) (k 8 15 0x7fa6f1542ca392585a6a58d912a67aa111b4dc45d1261c748ecd5258a94f5956d335154d67a17b1d53c8dac6d785b048da8e8a89795361cf6c65bcd554d254deda54cd742e9e18b6d2a6a4c9487a6ea9a373d1554dd3d8da5e2054992c567642d2d4dd2f26f15293257f8488f25493faaa4ac50b6a4a9d46d378b89ad5525ca97b0b24a30a925ed1c4ee929a98b158ed0430cd73fe7a4f55a4bd2b54c7f91b6bcf58a2767fcf5154d5ba4f52db689ea6b1b28f1d43c224ad60e3aa7c2ca9a6a95a7a4ad356ec56938123a97a6a6e8fa1ab1d4d4bbc95424b57d4953560854d4957e7a8ad8d6d4dd4f0a9628bd858bda3a2b1d125cc952496bea6bfe8379))))))))))
(br 96
(br 148
(br 97
(k 7 15 0xdd11ead2cc9eac26ea8622b0f3ff2e524cb5b46bcf437a6aad1ae478ce56906ddb78ad2852b116cb2cc8623c8329ed711ead32e8e1ae65a5ca334eb62cd329d21e43d5b4ae2a399a66b11e4a8730e64bb5d4227596284955a9520936f2de690f46987a8ed7434c5465a9ea92055a25d4359a4c24b614d4fa5e8ee246ada563590c96a0b35568a78e6d75092a2844bd3a4b95a6925e878be81415babb)
(br 142
(br 55 (k 6 13 0x2fc4fd6649a564fd975cc7f9dab665477a1a5c8b1969d93b41ac632cbf5bd3f498bfa1c6c4e93f4ed1b65966a314f2d6768dc3c244cd5696e21d66d3) (k 8 15 0x126a1d5d0f10f499a6a1b144f91e87acc8d94f87b2c8ba4a5a8fe45afc5d8e6526ae42d163f8a350e3646e1e2cda646446d2669a86c510f6ba8451ac687b2c4fa1eb32fec22c73b14649c6d2b34c9bd0f9e51ca7a5e87cec8dc2cab9664b9a72b16a8bd0f724316e2fcff27d7645931494a151a1e699314951921e46c8b28cbb43daea1236aba1ecb30ab8a4254b148da86bfb08b469a1e46d6f43dae46d0f6591b50d7e0a3a4a247128217cbd5aa843e99a4e88b254645a0b5a4a252546492a8427e3687b2ca1afc878d))
(br 102
(br 139 (k 3 3 0x35c5dd3d63) (br 76 (k 4 6 0x1bc37a858d16e4f9422251551956dd) (br 146 (k 3 4 0x691445587f51a04bd) (br 69 (k 6 15 0x13f48d6328cd351cbb0fa859762a467564431bcd3629ab5d24669efc8d9a7b12ae6990b8de8c6e92a569429ea339515a62e1c2b4d785a3779) (k 5 9 0x4fc3c7334ca314224497254c55b956156dd409aa7d)))))
(br 127
(k 7 15 0x1aeb48cf5b42d264ad673f27ebdd0d6313f527061cd2b57d3bb9ac62d6871b23656ec68b2c64e8fe85a8607f4849dd1b86b1d1c1fc5760daea3cfca0d0e36a309d92862d8cb328c8629e7d4948bb0859c954f22e6abb0c6a17251bcb522c9156966d3)
(br 107
(br 135 (k 6 12 0x13f5248da565bd45a9d04056972dca322ea624c8b3075bb189d2a4c59d896aaf3b5dd3c95a36a9c94013d3b53a78fe8ddbc97455465bd66b5) (br 159 (k 6 13 0x2daa48e2419968924c9d4945b6a695ab6a1917b195b50e9e31676acd84158934595358ce650e365185c28ec654ca39d88b2a505356a3c6d1916b15b684ea4b5350e8a45eb2dd0e6a992659a8735) (br 141 (br 95 (k 4 6 0x10e2a56e4f9cc4fa0d43) (br 183 (k 5 10 0x264b531b5355c5a9774322f612dadd4d450d2e659bc8f) (br 71 (k 2 3 0xa38af8f) (br 199 (k 2 3 0x1436ad47) (k 5 15 0x12b0264fe4ba8d93a3ae6ab84bb067f42ea61fcbb55ec60fe972ec7e27cbf7f1bd43))))) (k 5 11 0x50c86a7b5650d2b2d97642d4f39d5c8b0fe9791650d2f8b84fa79336312117f9dac31545ec6a3))))
(k 5 13 0x509965e92a5b9565195a8b1027d1174f27e45ac6314ad256366991587ad44dd8a99))))))
(br 140
(br 138 (br 173 (k 2 3 0x5fcbd37) (k 6 15 0x619ff41564d52835343c5068a9fa634758d3d4143767e69c84668d34fea7372b255abe5e9ab2f2c61967f2ee824c93f929873b)) (br 158 (k 3 4 0xbb2eea5334c3) (br 163 (k 6 11 0x13b8da86d731a414b2ad3745ad4f50487a7e69c94aca828e9ab8d2c86ba2c7d2828ec96c22accb43cd3bb9bac527e87a3646d5b43d7693) (k 7 15 0xdd16352a3a69a1e4bd3758d3b4b46ecfd0fadb1422e36b19a65be1e31a6a90c7f86ba9502a0a0a334adc6964b29ab61375762c6699175dc145dc7466b54ea35d5558d1d34d0f0b25f9babb3f8bb474d7334914491b43c8daed2751))))
(br 152
(br 133 (k 7 13 0xa797e7f93e35c8f0de47acd2e3f9730bf29ae75348d16122b351d2c514d55d947631411ae62a64bda9abe1265e8c77368e96264b52bf41a18bb27e6f1b03f2f55a59b4c9babe21c81414a52f6825e5691aab1d256a2b48358cbf458b34c865a6e6ac769f3f) (br 138 (k 7 15 0x816e4655543895a659056297e4148dca9534bd05bca2c0df835ae7eafac6ab84aaa5b95e465aba9fd648d9566a9ff49a583f976a92ba9fd646ad267632cad1f4d52f4628fea5a9d044f66a6a97a2f6821a57141541354bd296f22cca0ab4bf294d7a4ad45e47d3a976c30bdac8bda4949224bda0c9427cbb4ad0f294916297e99) (k 6 9 0x4944ca4b51125a8b5ca8ab4b3099564896a93b82869565255763a16aa7c745ac8d0f2b325a3b14a5852987414d63691a433d)))
(br 164 (k 6 13 0x8ec2c8e932aca4a6ec553d2564950fad921b2892a7e1871b3fe769091b9bdfc2bf1b4de76ada8d538a859ac6a9a2ad713a4c8d65db0e7a4f5635b54f1253197ab8925b4c74b8bfe1741) (br 168 (k 7 11 0x314a109ac956d4f4dd2cd649eaaa1aec56464a30dba14a619646dbc93b3fcc350a645e58a496167924a97a566b8ff9d922555594963a8916d244cd47512315253c8488ff529054957166b14894c88b8a5928924cb1489ac889335bb21) (br 172 (k 6 9 0x1bb4b43ca9abac52bb472f2b096792a6a8ec546b9374d5fe5a63b0b13554dae294991acbb61cf4336168a8d726e99354a50894c94acd2feb4c758a146d730dbb21) (br 176 (k 6 11 0xff58c7fd056d53c62aab1d4ec92b349aa3a12aa29ff0ba0a8e23a4aabb41629419eda48598a6e9869e8a3b14dd4b42d31d629bb0b4543556d6b9873da0aa452a3a6188eb14bcc9682283253762a79) (br 180 (k 5 10 0x10b314113555b58b1d095514adb69455964a9d8aea42c521662c963b410a1c6cd5a0a8b3d27ac3) (k 7 15 0x23a85a8e456aa6ed041ab416bcf4c48c39e92142d6f56c92c5496a4292b5cc8a449eb12a522ac3a0a64504dd4c9e4b68d758cc35b67a187555b41f459224a16b9873da0aa48a8c36e8cd152a53558a4d67a092c85323c8992975a54a6a5eb5c6295a6ea4aada2a2653585bfc8a8f2c3a0de4514cd628dd22a9ea1741548d513b3fd8a176d730e7a2aaff30d798a8ff5b54f5149159617412f53371)))))))))
(br 140
(br 80
(k 8 15 0x48a3a82a52c3156a293282a3a949aebb1055da7aad0a946cfe102a9458829028daa52e29a8eaa61e48d75116214aa21d8c7fe1d6f43cb3c6d7628a989028bd054d24a9b94f29125289268b995a1c75a620430cff40e540d2ad2ee537d17491a7675103650a794aca991334d12639c15bec50a32a49722d1b28edf5391b43c4aa6e929168baded312923d867fb7d8a15a59b4c5508669a468b2471b5daf44b8bd45a2e8d94e23a87b14b72cda66f99ad5)
(br 72
(k 7 15 0xa735c22c9737d1b23515539aea91fc890fa56aec69a7e34d1b53937268be3feb648c9bc6c7fd6efe34cee4dea656d231615048a277614c5713a8511d465408c38294a352468da2a6115b51d168d91b4ba1f5354b141d4a330e2a30d53628c5234a35d8ad8eec54caf45488daa50f62976dd)
(br 68
(k 7 15 0x355ae4850abb34c3557642a94ad1bebd28c6297a388c590b3466b745d9365985db5cb329d6e294ff0c240b0294ad31d35c19cdf4dccb25463314858a568ff35c87a6ca55e8a53fdba14e8acc4714859aa9)
(br 64
(br 110 (k 4 8 0x1765bca5156b94a315fea9) (br 106 (k 5 9 0x5290a6baec56d8a21ec5134b79e8e25d8b329e2aa9) (br 98 (k 6 15 0x6be8c850c324ca7458e632ca74de3656c9b46d2e54d5b878ad97d372cca75daa47f9862cd4348d6f024d5b2955523585391d4bb619ff5b54b7c4c54a619fed3) (k 4 4 0x2d251aec4a54e29e2aa9))))
(br 60 (k 6 10 0x13235b34dd075455521c438a659a6ea9c9321e3a95a4ba426b8452559a48d1b54c8792e6fa366110f1043554e5243e8f3148552c5) (br 56 (k 6 12 0x3aa2ca32648aa9d52bd1fe8e9862a5ae5faec54ab429cd754a7a3f87fa3655a9c952b576cd3745698693) (br 52 (k 7 13 0x4a90528ae22ee52c5294ad354629aa6eaa4bd0a517687a36a910f46d528b23adf34d8a2364b976a96ed041be399168da1ea915221aecd36289b94e65aa4d356846d8a5d8ad8aaa4629457b3119aa8a2a6e97b21) (br 48 (k 7 14 0x2ec61b4c242c55d90a4ba94a3176539595049fa5a8dd1c6ba3b6f2364fa726ba1f1517687d6d8aa92b430cad37d4e628a71fcbb147a68b227f0a54ae287a0ac518ad718a8ac8532cd049a94cd48552dd) (br 144 (k 5 9 0xa94547f9866b8a9528c342b14a884cd3505628c55da2acd3745da2abd) (br 152 (k 6 9 0x33435d7666aa4a52b429d528a8a2bd2366992e5d9154f54348cb0c6cb19964aa6f535486fcfc434b51b12a9ba64a2c5) (k 6 15 0x1be21576c5354dd07f9aebb629461fe6bab23e86b9051b9ea646bb551d548c528c4fd8aa95295a3146b2ec5d9457a1ae5d94aa96ed046a97b61)))))))))))
(br 144
(br 76 (k 6 14 0x9eb5ca526cffbf8459ff294f6da30d4e9bb1422d8abd18a53b3454d3d6293a7d252294cd35d3162861955254dd3118a85a52cd5a8d7335aa2ecc54a57aa1) (br 72 (k 7 12 0x9497665af451d4e859059484793b0b0bbdaaf2ceca57aa1085d24a91af2950b5432d129c89b9d47faf4d5616521ab2942ca0c5435d26b18730f929919677f236a18cb29e169ba2a6108b46efe268a565866ca6da9bd4d52c518a3351554986dd) (br 68 (k 7 15 0x1aebb4a49b99692b14a31ae4d9fe5287d5653119632cc31d29591252b7a7b6d0ec438e65290a7125f3762aa42ed4294a2a21ca126d31142d762ad4456924a67a6758a29d3d0815aa7b2923653aec5a97652a6e92b1542cd14916afa66ab24d849946d752a0a4683aa9a82a6ad719a43d3c9b29542dd) (br 80 (k 8 15 0xa530cc6936528c2bc9af0b5949d1ae2f98652acabb1fe414551d432ad5758eb03292525e8ff24ad7c08948f29714ed32ecb48c2a91a65d89bda5051855228e15558e882ae279534bd9889cb4cbb52b14a49522364bb2cb312e45b5e161a62cc74a9538a9628a4ac31d94b546269254a729eacaa8a1615658d7a9ea9c7f256a1d26526b8a1aa29ed253910b295d9654754d2a440ca58acd1762c6692527d177816b82de5253a16a32ee9e28d365285351b5d98a53d8c5dd3d9add) (k 7 13 0x29cea6baf4932ec5ac553d3345e94a1cc8717c75295fe4a44d4554732ca76189894b7f2528adb4b6a6252b2dae2ccb688b539969bda453996b7a6e8a9863a2049fa37055654d2feb4c748da7ea566b14949ae1d4b0a6e8a9848294a0e3293aa6f5314b3d629f48d94e5251518a8aca5594d54d2b2d512651a95aedd)))))
(br 110
(k 6 10 0x2d4d22d4e222a69516825147d508c52dd153026b45d3ead502314ad2dcb54cb5c6287d28d6a5fbfc3150253882a0542cd)
(br 106 (k 7 14 0x16acb0c2a72825a8505131ba985dd0444a8659ad4bfaa665256622d67a2374122cb545d422176145c87a864f9bd8ad722e4b93f48d166fa6c13731286d20ca4a8b2b0cc4c31d0b553ca737e622d67a29cab5092acd) (br 102 (k 7 14 0x262ad0815aa7a50b2a56a6a8292a890d798c5432cab509fc22d1b0fa4a8c66265522414c31352c906bd50a9c46cd282a7ac886189dd7539456a69b91db4d845a9429bcf50228adf4fd0f03d476c31b988990ea4c90204ad43d03aa3b614c50234994a1414828d522c5) (br 98 (br 169 (k 6 11 0x15b6f848a8a935bc4ad1e1e8a84bc3d6f4fcbf8db0c4567e8dcc449b06b7ab61176130c438da16d7) (br 158 (k 5 9 0x43c40ac20ec6fa0b0c1a53b61a854524685a3731176504a18dbfc46ec646d5b61a86d7) (br 26 (k 7 14 0xb0b3ac2b0d4f1be288106c2710e3a164443cd25e9034161db461d644fc215ccbd61a9eaca445c541bcd145a9beff038aff6d0ec950644112a91566c217ac357450922b5c2b5c8d93714e5a8a62e9bf7f5a6c243d3731) (br 180 (k 7 15 0x1c489644408fa615158e88237cc323a8128d848d88526d1b9faba35d4f17a38b0cff2047d2ce95c76c207a3ed876a43d1b2248ed8481ce90f59c85a373fbcd042086b87ce37130258cc36159d584938e8cb56d9129c95a2a848d93f43cde43d3621e692daae9d44f476c331) (k 5 9 0x8b32c6f26ca78de459cc5314e29e568d8dfadb0c53ac6b7a1e5da16b308b1e51b9893723))))) (k 6 11 0x6bdfd4354c35d0544936478ff26cc3538df5f8cb311ae3fd81475124753a5d8c3538656958530335b0a842fe51d2576539121d553226daad))))))))))))
  · exact (br 97
(br 98
(br 108 (k 7 14 0x2737122a92b02516729120a24a9cc5d53acd84549054b522c0871b88794b5032924a5c88f255711e52f408bf28c6421c4e9524dafd054bc8d91e29ad89b2fd1b23695a3c77929174fcbe294af23c48a752a43d714fd2b1854f412469da362a4b9a99234e65731) (br 92 (k 7 12 0x2429743c4289e2572f2c5059c8b12b655ce6b22ad1b4ae624e4aca5e82d7487a733f45e3214f6ba568ea5c4d8f65590e610878dad68e93c55a573990b4c4851b11d90a0acb4ba1ea92b232d624a92b908f619d0f2455b2425293a4b1ed1edf) (k 7 15 0x1973926491ca422c675093a428a1254a732d2e11687a84ad6f8995d8a15fc29254cb48c64af10219eaca04409bd23438458f6df33d7e43ccf97a0a25e82cec6fd6e32539056586b9be7126ca10cf99a465f1423d88fc6d3655b2ca790aa4159a9ca52b45c26cab4ae533922a9ca2f19485a643d524ac4eea68b84b4c5472eb2395ca494a7f19484ff6f88b2aca70a1458814892a7fb7d96b1)))
(br 92
(br 83 (k 4 8 0x2744da8d2b0b14152e2da3651b64cf) (br 103 (k 5 10 0x1969da86df1ec274993db4c4e9a71b2fc8da3c24443a15a654a1e9b) (k 8 15 0xbf4bd0564542566c3394252127290946e11460a1a3c6c9fa5e87a6d2b69887ccc51e4298cad2328e95cedbe10ea321443b7d96464e1adac412e9b56d1b4ac85699431312650a48cac55cedbe10aa36590f28c476723090a4752b4bb4c12c3b18cbf20c87958a33db7c28c875f5233fd4221c972cb2c47a1e9c95225ea1385214bb5d3b29156264714d92b1a6ab6f99637ccb5189091d709629712b4bb26b7a72d32b24252a5f962df28d3b1f0f64a539708df4884b8ee41cad1b58842a1d055492f4154a4ad231624a90ed327e95c3d1b4d84a86a2aaca42a0a92a443d92d19e77392768dc7546d9)))
(br 86 (br 112 (k 5 8 0xaf30443902a323cab11a5594628c8b47a362ad1b69982b1) (k 8 15 0x25ec12a4828a1424d62bd2a2572946cab2050e518a92844ac25bebb1fe20430a2aff3b88b204a346c9e3fc772b845a34ab2549b2f838a2ca326d2b46cde2a72347d050ab69a7f2527291cc492a630927e7fc65be1028b15cff2ac25a9aa0457378ce204572ad0ea322ac165ac4849322a7311e549264a94e454e2a58c6458c250210e3b8f65d95e4daa492c24414a35d8d62bca39d996c11369aa2e24ac6520872fd0594aa45fc2451a0a564954150e254eec11365da2eb18d8a3182d337d1ecf0b63fc8d9027f91ec14248ba7eb15191b455172a49957976a7)) (br 80 (br 83 (k 5 9 0xff46d2166a5c48d963da3a3aa1ea32868baec1eccb4ba56e1) (br 107 (k 7 14 0x2fc95a862a61c4c246a2c21b2c4b0aeab99890a0a978d91b22c24a8b9788b10d7f33338954a51f4161e4bc4552a97b851922b2169a744a692aaa32466669da562ab91143b4a2a52d2525909214a459264b0a6694a6292c252a4660abb) (k 7 15 0x247194253adf3345f9fe2123da3245a0a90a5ca32428299c45d2b9996f8fa2a87063519364390947516bf4eb2c2ac58d3195a2dbe8d8b5139334ce8b16b0f10e45b7c45d026f8f221e674590ea365ac4bb))) (br 74 (k 7 13 0x6f1a8be22c7b518914db64990d92796a6fac437c856ca429d091a8db290962cf1194852960a122527fa368baec5dcadb255491c74a1a470f10a4ecadc24750f67a9c7088133e620d6a7274cf94a4233d2227632245318488a96a42a2c55b7d62cb06b1c48f16439293294e8795282e90a60aee124c84790298a4aa512e42a75b2129a48f29d365c2d7) (br 140 (k 7 15 0x176358e29d242a92ac48a6246d6204915cff549614eb64cf264549be67ac4e2bf11b48db26785fb645fa42a9265ae9b1622a4e22733f5745dc5db246d0f67a9c60922408a343cdf45d6229c9c90687ac458a0491304e2cb13a1063ba5cbb6092f54866b64cf538a9335092059665) (k 7 14 0x13618a622897ed913a5a8a333d4e6690933596c13842a48d264a3495b22ad6250491265214e89592b98b64cf1465593ae153892b65210af50d1b58b8457946a74788b16ca313151976a74d840a746c976a948454b04e16b83fd164190e4695622d36b11462d95260a9d9671)))))))
(br 101
(br 145
(br 144
(k 6 12 0x564471372ee3a7fa6684a851914742c61409096a9ff310df8599eb91093fd4235adb2904fb7d722e63a4a5fec5)
(br 149
(k 5 13 0x13a649727fce63e5da8f4b2626089d709297f972b1172951c24965251d292e662cd0b9275bebf)
(br 139 (k 5 10 0x1094eccd2725d992a1142952528ca36ad19270c9447d3a4e56267ae555172c5) (br 154 (k 6 13 0x139424bca3e53ee287a3a14309649535654b9c91f70a83251622c4cd5d5424a8b3ce4c9385736113370d54849aa5c8a7a8aacaed712770f9488dca71a4a6f28fa1731) (br 179 (k 6 13 0xa3ca5555352547467a3ab932498ce447c6aca663092169cb846ad042e4ff55d1b98a9a64867cc54d84947536524254fa09634c5773fe7353) (br 184 (k 6 11 0x70de56155470cc4849c2aaa551925240a84c52e48493356d728d9fe173314663e2ea60ac6524c4b967898aaacd236bf5d6162e4a93fd8b53) (br 194 (k 6 11 0x4644a5430912250b24b914e45b84466c6c6a72aa9795553116e45b151fac91b5f8b9494c9424e1a585cac58d5950b66aeb53) (br 199 (k 6 9 0x4a4b912a50972a313342d1246531539095db348d9bebf3142cb63495395556247d0b18498a72755559a18b2955541426eb53) (br 204 (k 6 10 0xbf0ca4a8bf355425ca7cc511994af2b29696457533d12ac98a8b2b2519dc9c9312e494b16b2274b537d7e47d9a4a6eb53) (k 7 15 0xa3dd54b1524a56547ccf848cd5654b609c28b062ca552648cf3157228250ca43566250c7e124a4d7c6cff60a7c62a3e304d637d1b1fe8b26d6234cc125cdf4a84c68a5c942aaa4ab1518b1b7c9d46d7e5a858a4aa128f3155492a3284a671f2730b6689cd1d652df3321264a671fa584968a66ca541426eb5313151d1f5e6b238696232a11ab312e59a5f8a3a73592fc9cb349c9ff4b5d6a7a3))))))))))
(br 153
(br 92 (k 7 14 0x242a5a0a419562857e7f43c588439fc790cc832a53e55b7c44a164fc4320aa594f90aa58a9727e2a5120c2832ac338f83fa7d1b21cdf58b3490a964aa0a184df4f895a5d0e5b97e9d0ee439ae262408f650956c547c56a24414964ad0e3da752e47ca142c9d5bb4c9a8e12433147ca1588989427f858b128482c7d3aa3) (br 112 (k 7 14 0x1af49585251ab3128446aa654e6a8bc7c3a91a1424d98921da8e24a855a853b928abaac544a9292ad9a9093e5fc2c9292a15641b4d5a0f2df50ac43f982429163352e6f841284ad54925284ad1189737c8b19a9c4953143c8bcdd1b2b8952855622e90a9d02a31531dc95234a3a48a314658de49cd55429d) (k 8 15 0x28a3598a50c653932521085c6cab2058248512508b1314a90b12f8b1284969daac90b5522102c12249ca56528ad31502509aa9143cc42eec6988a0850df52d94a1d4b485822ed21286320614e96a970caa593a9f648c52755333c8d0bb33f068589f2dc4ea0ea647d572152d5210f4b8fe4593e1bc9f41b052ad71aa5fa628b844cc46b9428bca58245529142bb1d44f88d50a24918c860cc4594e48291b29194234a342e5253a848a8aeca51228d4f1954894a2ea1159989c455a7e90a2f1958b34988b89aabec7d312869235d0f4e5714b567a09633258d4e541a9a42505314869a6aca354d21948d72b495192a18b8879426bc966b09)))
(br 105
(br 133
(k 7 15 0x5bd2d10e177474d5534ddfe59d5b54e3e2f85b9471f4dd8755e9e54d372a71f53c6e55c5f53d1f4dd2b29c94514e13352e27e5f5584393d47170cd28cab5c92122ea3708a35897664b7c28d6260992b5)
(br 149
(k 6 11 0x1856fc673fa7f2921e9fb57150d5949415898b5b07f25cd71be7ec7abe6fd1c879be58992bb0e18b83354cab5a9bf1f)
(br 141
(br 139 (k 0 0 0x0) (br 132 (k 3 3 0x4a494c7d37) (br 90 (k 2 3 0x66ac4c9) (br 55 (k 2 3 0x11547cb1) (br 174 (k 3 5 0x8fa2a6297725) (k 6 15 0x3853143c9f90e29298aa69abfd8f23b3f43c7fc7f464570e4fd35df9053fd0f4d4c2cfc6e59d212dec2cfca725))))))
(br 173 (k 5 8 0x3854142494a32495199f8afca549465098f9094666f53) (br 177 (k 5 8 0x1152ceaea7f1f1159886fd1ca7cde5262851d165196f294fe3f53) (br 181 (k 5 9 0xffa5c852d4650f2628cb14a3a128baec5699248456662a0ac4e13269715) (br 185 (k 4 5 0x8b2df292ee4fdff153143fe2a5da8f4b) (br 189 (k 6 10 0x84a3a7fa0b1f2434717258992c523209d90a93352333f8f94711284c7c9d9481be8e8fbfd453862a2e4d73fd8b53) (k 7 15 0x1172df3f08bd1aba536ce4e62e45e7f1f27e1dd56d98f631d1c22e9ac549fca6de324242b57f9414daeea7ac49d242529257098264c549fca462d8f4fe4aa0a9f19a38a4a6251355172629adbc45dae55571a7cfc16aff51cdf98a7f4b8fd4c1ff4747e7e4546a9471f8b88b963291319fa6e8bc5445d36559bec52629fc7ea783)))))))))
(br 81
(br 133 (k 6 13 0x455454d50520b851fe70d24909c35527e6f9028d8df2b8a9b7cb555cc46514a385be3854e8bab43244b8fe5f96a53a2ea18d9be304cb25079165297089d4a56960a544b5216fa7e37d3aa7a2eb9) (br 141 (k 6 11 0x12933d830875396215cab3fe2a5da8451d5b5d8a1588e18ad9c27694c254242521928c9293095695d4252d8cc7c6492557632a0d542c58d4d63e4fd539486f22cff29cb54962b311624ea2eb9) (br 169 (k 5 7 0x47ccf2628aa336361c24a7f2763e8acfc4fd211223acc63e274ff8a9312559f4b) (br 173 (k 5 13 0x814dc9d2acb922e2ac9d29caaac453d1c8cc55739f89cc7f0e5d82bc7d6755537b19495561f3b) (br 177 (k 6 14 0x2631547db327f830a293a7fa52d19734927e3e205612e662aa894c7d3151c5c93b1d4b515b391525207d3a5cc7e7f3b) (br 185 (k 5 8 0x29cb58abfc5897687a323fd314de2a678b3a62a394f3f43e533b) (k 8 15 0x15d454426bb934b517252a7ace8ff0db33462e6bb0f10f8fe1c64d678f94e59e8e8a91f59d15e1cfc4ee8e22e8122e90a74ff8f85692aff2762a22a4863eff277464551f5586f9628bc7c9d5cd2c51f265cb365589cada8c9731f27296959aea2f93109327398fa2aa3d2c64e3eb2a2a29cb5a3cfe777b22e96898ca565159948ca5c93a8caab1f1fe9493b159fb0e45d875d9315561e2f71f4552127d5d22a8fcfc509028fc5c4eae69783)))))))
(br 169
(br 49 (k 6 12 0x23f0942c8f892c7cc533e968b15266858a162db349d9286baa49da08cd244c1274b133e131b1526782c529c28ce649530b33d3e2a49d5f956df) (br 25 (k 5 11 0x5f96a47cc533d16278b71b09da2a85a2636ab8ea62a5c47d165898b4b116a5906df) (br 17 (br 165 (k 4 5 0x11692c5437e6292c7cc5) (k 6 15 0x42c0b66797e40aa536418b5274c13f9562796f1b06093a5ba0cc58da2c27515316369710655845d8e5684a76df)) (br 41 (br 111 (k 3 4 0xb1c2c7fac72b23f4b) (k 7 15 0x42c92aba8486499cbf1dcab5a84d90655e0d672fcd7549820ce9f27882a6cd72e44dad4c13fc6c46e2a2129289f1b8f98b4b13e19e58a2ac11aea93363626284a92a2a4b1f1aa2bc54c5a5a2c52d6f2131b8f88da262a4fe1622d8a97)) (k 6 11 0x1171ae4ea4a849fc4f16c09d84a4b1f8da2c46e4a8b9168491bb790baba5c2fc8bb1a9e2c70b7fb7ccf)))))
(br 177
(br 41 (k 6 14 0xa0aec9f4fd2b37c4a4b184a8225c6d0b0b14a4c519aa751d5733d1603e7fced2b42e7e8791b4fc6743d821af4153ca708fa5531a596290c257642462aa4b90b995ac5be63) (br 33 (k 6 10 0x4fcdf43c4594e424df66a0a58cec43cbb53a826fcac4d8cf458de539212c6131b1bf0b276276abab7098da1683) (br 49 (br 133 (k 4 5 0x13a5da9ca39fe64b7d1b) (br 141 (k 5 10 0x136464c1385175d34645b1eb8a42958de53d04169a4cee3eada5309) (br 149 (k 4 9 0x17916e7e5da1ea71bc649727fb7c94ab741) (k 6 15 0x14733c45c7ca0a12bb37d0f08495264aecdf2e63e87a524550fae86fc7ece2aa62acaa714e6fc7e7e5768f3b23e505093fc679fa1e43e975b)))) (k 5 8 0x1095046743caea82bb0ff6fa832b27628258ced16169a4ced2956e131b14713aa3afcbb6fa370b))))
(br 133 (k 5 9 0x53e2f8327c8baec7f17392a2f1b4fca794f3ff06df) (br 141 (k 6 15 0x3fc5da2f3b091204a12c5194853a609764ec98a43292ee12304de4955b51cbb456ba275472c4bba08e14a4b12ee2f83) (k 5 9 0x1153fc3fdbe9fa6287e0c67b0624a849fc675ec8b9f90960e1f3b)))))))))
(br 105
(br 98
(br 88 (k 6 9 0x132a7a4a9b2ac48a724d8df9889ba7abc05794e632b4b92545c3f8ee30a653643d1755ae44852e4d956ff) (br 108 (k 6 10 0x4947f8994da94409369d2b48b1324590521d368f1254d89b4c9378b92b56aec4cca654d674fd5b1ec9b4acde655532e62eaf) (k 8 15 0x92a5cbb24a9b92a2ac9b49452a8ed71be6abfe42a10532529cc2d5b0996ba3b1b1ae14d0f2b10b6b90e7b4b838a42a794c959bc95b7d175792521490a56610a133a1e428b248a649ca57174d8710814b90a531fe496b28ea72611218ea571755ae49c91e35cff08f17c972ed22136b917d02308e35943941ba92d565552457128450977195065e53cbb474a797741a58a1274a50fe4893a9b12e8aa668709b5c8be3fe4a9ba3c8eb3cb69175ca6e3fd5992abc8eaee42c9)))
(br 107
(br 140
(k 5 11 0x4851f4fc4399a8ba52d5a5e5cccd630bb1dd062ed69a4973431562ae3e226524bdb353)
(br 92
(k 6 13 0x3dc7c4956b4ccfe8bc2c4bb64243251fc9945cf69d07f45e166c8994ea0c53e166ca1c859b24ea3c0b682a247b4ac7f9483d93c974e5b285abc84a2eab)
(br 86
(k 6 12 0x22caf16cbb08d16e559866622ed9a988db64892ec559c44b95660c2c4b96ec9a59ac4ba9697916235534795e559e485894994493fc8f6c932525254c61208a85a5c5da2c8f60a544b91f05)
(br 80 (k 6 11 0x4bc548b23cb72ac9087f4b91655c2c1d4b52945a93555a48be2dd06892426089b3056a145168ba74525614961252d2f4cd632929ca124cec4b1a3692a6697a539b2371723655d0e42bb) (br 146 (k 6 10 0x2624eb644e92e5296a47b04e11b25d982559c44e8e259132849762ae2a4c51b4a48f6c929122d94853a95) (br 152 (k 5 11 0x4550b16e57a242dd2ac1244992ec8fa530912ad9182708956c9946c98271) (br 164 (br 56 (k 3 4 0x13ad9324c1) (br 44 (k 4 7 0x8313482db46c96a949c24ca1295) (br 38 (k 4 4 0x484c912a9cb845b92ec1) (k 6 15 0x2446cab3414a5212650930452b8448a4284982708146c932609c28480a170ab1496a52a0b6d18270d54416daaa97c9491e4b8a523caf275b290833a24d9708893661295)))) (k 3 4 0x2b2e1264d9))))))))
(br 80
(k 7 14 0x2ec9b992388e12ecc126664c26966b1e43849185a2aa3092a6b31465fe45e1270ac48da56558994d90f4ac46a7251d0687a572551455354955887b26441a8c8f2dcab0559cac695956b1858328aa4a984858f695b7d3ab9)
(br 77
(br 92 (br 108 (k 5 7 0x9ca1f5352ca5aa62c48709e4695c94408855191da5a5e4396309) (br 78 (k 4 6 0x13925c85121929856b0b24863f17) (k 8 15 0x58d0f48d1b4ac3862e37a1292870c5d0910a994488294633505a5a47791052b30c7c92a12584e144d6c416f292877849535ad5b48c0ec274fe3e95c9499129a990fb384f0944d1c1c259928a3a372598a8652d39273251852b8f92515482b354b185324c498a9b1f123218484d6731f4ae2eb111f3089a5893123e98a8b2553c9891e8fc26a60ef3123c3bd0f4623d43214afc78af216f62445b2147fb384ad9cb14854346c4e24aae8ee849fca1a36af1d85925343064d2d2354d2242c7e2ecf))) (k 7 13 0xc2209224c4914ab64255b31906fa7a4a712044a8958ca6440a82c912a4dc711fe47a8c22d09329fe956cb8492a529a9635e5374ad359883f9234d52f251bd4f22dc28b9794c5634dc8fc5d3584ac44c56305))
(br 74
(k 7 15 0xa5057cc4ca2491e1c5fed9244baa4a204995d9b28fc241fe7f1bc5f20c8b25c8f5288f20522c10832edfeb109aca5124a6163fc4b9948f6c8ab58b848dace958be4ad4346d06256b1298f61122cca4d92c52b4c50b5799e06692b646cc2c8ea1e9d51895c7d0b2756e3649d47844c7d0b23d56b9)
(br 71
(k 7 12 0x1fe8a99e55a564246ca6e8abfc67acf4fa595e6b1fe4895e7908b6c922708d97f95ea318257c142f9fe4c842abca515e95a5c87a5656aad1237c9922616484e14e8a52b59e21695ccc958df25425b2b9)
(br 68
(k 7 11 0xe11bf090ae25c832bcbb7f9572f12264982791352edfe4d6122aa8ba6a9770ac42ecc17f9325794b051324e848933315790e21c6317c471dd564a495a730b3652e4d495a5c95a1eaba1895a5c7fa9eb1a56831eccf0be23aee7faae3eb9)
(br 65 (k 6 13 0x244af33c45a168d88b7fa8c7f9c32f41425cbb7f9c2b11b25888537d3a11f2651785a56b12747f9fd2e6788fc6c7b2621fc9721ece66c2d460c28f9330b14682b656eb9) (br 92 (k 7 15 0x109256ad84eb7d338597cff53c46c98a732b589b2531ec244976c8594e96208d5b25e1616c3fc2ca6a3059858f60f68db64b10a63bab6c5922b3c2d468733c3da56859623f93a4b8a309995ac4cf2989d46d0b23abc2b4a50f69720a8d6c9320a63ba3e7f2661647c991224c9653ab71312fa8e3b88e1025291a5f11c3bddc22bfe3e4cd1747e16ab) (br 59 (k 5 7 0x2acb720a409464c9a43f916679765ba443fc572054610ab15596ee1) (br 47 (k 5 10 0x1beff4b956579166b12e4595679135708454952209e459569fbfd2e67976b10bb7fa3a5295f05) (br 29 (k 5 10 0x11a6b2643fdb28490238835a2d8264a944b89758a16e11324ba0a5191aaf) (br 23 (k 4 7 0xa3264529227f8ffa795e2ace26b) (br 17 (k 4 7 0x4c916488e12449a28d5e2ace26b) (k 6 15 0x40a3632a8cbb0b125aacff2bc29491122ff12224d3e4a25ccf2ecb72ac7b1fc812649aa0a92a444596ee126848a8c7b22cab3889125ca34155e6b)))))))))))))))
(br 93
(br 98 (k 7 12 0x1b26492c77185210c24acac6bda497a429588c2c72b495b23653250a32256876491b50e4263167ae9314e6961ff314665e364a14a89ca32a5254af8b8a92848eb2494b5643230ff46d2b6c9921fed9284c9308d70a6a5324ef33) (br 107 (br 153 (k 8 15 0x5490e6108d1dd4133e929ac243091a678d68b0ff46a6484a6a8b92f48431e8c3fd9d7b45cc222e3f21e5f1fc4f21cee254874d5174688ca7495364992959e830a1308bd9843b22d174192b48490c243745c8b2d4ee284772584c94a836784c4490619e8311277a4866d252145e321326ca0e4a1fe8325c7f035318ee8b12c8d508235164ca1d5a23242328cd8ca4a1dc3fd0692e548d50871235251de9628525978d653242849b28c9a35c5856553536f2101d9fedea7a1f674ac97c5cc2284d945c964d4952b4832959e33) (k 7 12 0x18284d245264260a12a1464ad21256db55b25433c50d75875e516a78389848ce557f235324c6129298cb1ab68f9834968e4d5174648bb64a99d9172828bc6e864949926250a4ac124a8bb6450aa61683)) (br 80 (k 5 11 0x2948c84fa1e95c6caba191bb791b2ae2ecd37cad) (br 86 (k 7 14 0x4cc570c1849526506e255328124a4ca6a4262f371328bc6c2b2b2c951950491a164388731329194c6522474b42d337f9434cc4aa0c46cff52922a3a48949fe954bcb19588da94af244b18bb648496210e654a422e62b3a5658bfdb2df) (k 7 15 0x22a30a52a92648942460a5482a5e99a2e9193390c6422519d192325c834588d4f93146451c8f1e2c349bd891a3695466e215e52a550549656465258bb644a6624cd4348ca30b22ba5c415196aa362462583f7f184ca47dfe89232a560921254714c84c913314ad712567145db2cd232849254c5494adb2df266474cd1c459aa941bc89d1c51b8f88e99b552431f50d1228d174bc8bae2cd48632c9)))))
(br 85
(k 8 14 0xbf0972e616d705cc6d52c516a2fcc535cc119ca64251729c4aad6374314e2bd3f504dfa992522c6bc24a78d98c21cff6f95e4584e916d71ae5cabcc116253b36368308db34e15c95a60a8ca3a6a284952e59a4a4b96a8a4aa4a12e5ae628ad6085cb345fb5425caf2d51215257a2616358a14eb5c172ada32d75493ac58dccc62857a7e29e36bdca5470870b316860af5c92a569fedf3145093a70a9ca08ad6fd4cc60cd5098aa9097538fe62ae424a90a72b92859a62ac437d7e5397256b86663845c93f5d48b46d4ecd355062b5832b)
(br 81
(br 141 (br 103 (k 5 9 0x64a1f1924a3091f84a665ed4e8bab447a3253936489329511925536bf) (k 7 15 0x10952d175394a425212fe324751929ce23fca75090b47c8ca92a75691f42c4fd1792a9d72c91174255a4d8ff384b92bd3f15e8cd04994244dc95175f83851d4c64a24612b95b8311751748d4ed90a7494e2262a4aba90a46a78c88bb64a74a88a8712649721c7b6485723d0687a9cb1509254251727e8ea1e64a9c53c2c879224fac572cd)) (br 153 (k 7 12 0xe325485174653107fb24df53962276ff59d176c94b67ab4a11175393a589176cae47fa963dafc59d315f91e1c290932bf3052a334bf5084394a57b64cf0c15055e52b2491a2e40b855a25292a2ed94846cb84a12429193ea39229cb34479424eb25730b) (br 157 (k 6 11 0x22e9fc946793284a1e6ca54649626c8c96f99e29cb1364cf59d1791ab519066c2cc15396ea122e9a8122536f96ed98591727492a5296c2d92b9) (k 8 15 0xc1504ca38a2f25484a5a433122e90c6447cdf5396223c2bcc68b87647a6c6b28aa9d2d9e58cdf3fd4b59d176cab422d1753a84285365295e4793a7fafc3b8c93363e21ea7948c93853a296a9c7d43084d4e973115f6745db226d62b906523cff5f8385bebf928c12655509d3fdb290932bf4a83854ec926e32902cd305420af26ca53291e9484c63a968a4cfe5291b7cbf7fb64c115e52929205c24a5257fb245295ecf5687f27430ac6a79214eb245393ae12c41928ea9c7f45e7e29d172a95ecd1394a492d25be9f8a58bb65730b))))
(br 77
(br 145 (k 6 12 0x18a5688b29cb5b1adeaf0cd364e145d2c629531626c98a8b0cec1a7d175f95a4c51750cc52b445afd9e2fd6e1dc3f96a9f6144a6437b19a64dc45c95aaa9aa64cd5173654f1b) (br 149 (k 6 9 0x6498cb7b18aba2f6341abc16e57d8d06a1cfc36525315ae5c941494af29cc623ebf284ad2bca741941574b545e871b) (br 161 (k 6 12 0x25c8316d4e4f8cf3f0ad4c96345d4e5aabc378d933532285312556a8b8c93149743cb50b64fb34d95389fc2c3312d531b25a9fc84906675f8c53650b14e63578af10d9f1b) (br 65 (br 141 (k 6 15 0x47d3106125d154e99a46552d70cda48d78ca63631163fa7c6ba625552545e16af05fa2caf415b2b720a668ea3fa845b942b92b490a3e36662a7) (k 4 5 0x13f2bc8b0c95f96e29d5f63)) (k 7 15 0x45932af121a0a12b3882abccdaec6c7fa3e5b99e13131516bf9f92e2dec3c955e18a6cb5c5c98aaf21257916cf0379fed92d4cd3257e22d0f2bcc567925464a491738a24a3a3e38a4a66a84c56b94e375323623e0fed793e479ff1b58d572be16d72dc8db3ea73b)))))
(br 145 (k 6 13 0x90a5670a4a262d9484b13857e710cf38a3ca5a4215e7fcc57e890d95fa5419adf5f9824b93ea10bf25cb72bdb260ab44855e8e94ac5) (br 65 (k 6 11 0xb1162b9c94a4a0a5f96292a244d485579324e96e58a54304679feb13866237e4aa704a5aa7fb34a53854e4f9bea10e15f98258a0aad) (k 7 15 0x16254afc7712eaba24952842fcb76c94290962c518a5097e678cf2bcbf6b86a99aa71febf35ccf2bd5b1fe40caec63345799e53a048da6f8f51d35b998c1c57e0af33c792fd12d7a4a6e162bf23c899282bcb719b5c534a8669525893abf25d42292a3b54cf19a67a7d4e0b721d7e5295ed90af5f92aa5b5d5a17e4155ed9484a12c58b33))))))))))
  · exact (br 97
(k 8 15 0x2527faed7b54d2b26a8ea531b1192553a19ca358b2c65ae4a708d93a94b5d2a2ed1b2ad7253b3c4a4a5476da46f464cd1bc88a55c8a3a7a8fc6c94a0a8fccd236595e07a6b9223ac6c21f523a99c64476d18461dd964da468b2365591653abd9e23ac8ca49525699bfcb96fb145b4cb2551d628c51229526d9e10248b2c9b20d621424158a9ec6c50ca54ecd2328a9626587fa527d4d515539156b88da56a735c4a52346d4e65cd5152154217c284753d93695a3629932a70938da466fa66cb62b246452909d2dd1524dae4116435d3b554a94e0d74e97e53a569223655a54a79891f20a9d1becf29d72e1)
(br 101
(br 145 (k 7 13 0x109336de7f1721194abf0912e662aa98ab3b3c5d94e22cbb21266dfcfe5f92e5f37c475165191b25cdf17e6fcccbf8b0b7488b12dd064ba962e5be4251d2e5762e5474f2de212b1324935bcfe5f8a32ed9e9b18a3169a7093d31652ff) (br 153 (k 8 15 0x314912ed390fe67a3e254b94f55547f3ee11052732970db467d39acadacd0d5558d56794770aa6a682ed82baa5a7382cc42accf4a51f39c24669c22e42e53733b84cda38b9253095d9938b1aa60a0a314cf4a57214e49147672dc8b47dc223e5f8fe834e494a459a2852984d8ca6a0a608c1414cf5c9921be8319c91325c222d3f3059a84d3c45a9e8fb6e4c67e95867a9e1f9c3474a541d98e16bd4f47c338be45946cf4a6a607f3f47d4f33c9fa9f29c187759c3f1474d5539f97d1f55854d313fadcbb24d4f2ac5f15637b3e16d7) (br 149 (k 6 14 0x4fd571ff474550b15d1af412d4a710c535d8b55ad419f8c1ca51f8dd8c8f9fe3fd6ab58ff3868253a4c386828311f51e36ab92f532a6df) (br 133 (k 6 11 0x14f1f16fa38b1c7e9ebb0b1a8e8ea9b0e7f25c96b7d5717b518ffc992619a6496f4fa996b5054fb1cfc9ea624c56a374c5556824fd4f1b) (k 7 15 0x2ed09504cd8b9a58cd28567c18ff35d5651d1f53d37d98cf47f26a326e137a3a3f93a581bca74d9ff3f11f9fd2f06930b537d41a394950637730ffd1ace22d6718d5d5068e23ab54254f5067e9b84dd4b4f531aeb0e8494757d8fa098cbdacf8314745b1e938dd8c4754f9f91622d1f4dc8ecfec6b9dac2aa48d1cc95898a1bf4767939244c98a93f8f9414c53d47c6b993290ff386825ad1e3753)))))
(br 133 (br 92 (k 6 11 0x106ab2bc8d92b6093a57aeca314f6b936519bc6293aa7976b59f42ec9b6a97e2ed8a669c267a9c1aa62cb4b3c6ca15d92651ad4245364194637576df) (k 8 15 0x2ecaf2c493162ac932cd33cbf0bb6a94ac119226294a9d9a7d13d678949d47f29d9a5d8cd2c4b724daa2566699e8e9465da9d829517e29c95668cd60a242bc8326cab2059a648b52dcc96aa842665ab54e1326aabc8b7266cd132c11165da664aad45ab866216e295824cd9a305c25aa548da965d926c1dfe7a2942dd42d52d46097e3e96ae114249b2692d70a5416622adfe6689b116af1ccbb08e97d5e6ba4c57541a99413fd265aaaefe18c9b14c731ec6faec7faac6b9be934a9592447d173459271d09126cbb6a91e2ee37311be49936ff3354ec510232652326365588b24c6797e64ccc26d025ba9a6a8835299249d8c2fe675913633d774f6b88d946bf29cc1354d72866bb3c8a94a42b25c2dd)) (br 145 (k 7 15 0x579fea72a645afc18c7722d29488b92fe3a64b3c8e8c54f462ccd296a962252d55c9825097e12f62a3250bfd09475921aab926cc9678459675cd3c6a9434b5332269ab890e304d59495567c25babb19a5b92937d7e4758250976285920918d8f67321c9b53cbb253096e972a3) (br 149 (k 6 12 0x629ba66a9cbf13ad723a23ac52c59a5c88eb14a12e58235ccd708c52e5aa106e12825ab5dba6faac9494a8e8956296a5c84cd2ad7262c51295aae5aa314bf6f899ca54d294d56e88eb14a137592bb) (br 93 (br 161 (k 6 13 0x5fa643ac24a72d4679dc8496b6718a534d4b26beb6ebd8ee46ecf595c8d52647759ca6a6b7b6b85397ec90ead584a6333) (br 165 (k 6 12 0x9bd18a66323e31a2d6728d9360d7324c6bacea7a62305fe18c6b9dcce3fd162e53a172d53261333) (k 7 15 0x2d68491228d6b470dd35d1631ace1cc8941926b9d5c2d68e9ecdc304fa538bf20612a78774f452a52dd2d494ae5ae29a94932d7628dd524375496ba5531314989fe57a9d3d14e8d34ea796a6a5935f6f64f6ceb96a84d5296ea32d7254bf4c482982b91ae988a65ed72d56789aae5313fc989ff2d6f835612dd284bf294c53fd9333))) (k 8 15 0x318a6458fecf116af2fc31b5c4fd4e27ea75797e18c771fd9f430c518a9d6b8c62648b678c51312e61245932cf57d4c5788953a0c19a52afcd710ae1448e13a9924248b3844aad414a94902b56b922dd304c96788e90648b34dd3254e32464b7562a303767e67a9d369319a16add2dca12e4d533522335063a98aaa81dd9360ca329a864db3c75266aca9a5293347e8e7fb1462943999069d6b84994645b3e3aab)))))))
  · exact (br 69
(br 112
(k 8 15 0x4c53d6aa530b12241aac7f9aa94957331a63fcaf49949164954a5ab2b2b244a7a98c8c539be58d5e54e7e42c9320d5620cff4d92915eab9988f51895cf53149636256b38d53feab0b11ea39188dad4cd61afc47c4e9ab554a89b2dc48d2b58982ff2051b35662294835c5550cf2b4e67a147245629ca57532571b92b2c455465792e42c8d9fc64d4b8da16cf5a92916b3d2253a0f224a724cc95494c4579569516e57a254a4f46092b3132daad70b7999094e90265a46275468591e32d491679cc8c57cad0b9485393652962678b55fc2caf6a93f4a4a4a72249132b42467b0d560b235cf4b1d256747cb1a0c84a92b1a4467a3e2fe16d7252b491fa4cae36dd)
(br 96
(br 101 (k 6 12 0x1866b94b410bb35eb2848f33532a84c7430d1f8da56a9d7c469531628ebfeb2b4a137126e91a6a84871619ae8eb3c1ff47a5a6e4d5378d91522656334c399c144148d30d4235d096e9099e98b29) (br 97 (k 5 9 0x94ccd2b19f1b0fb191c4b0a524263620b1bb184e9273335ea69588f91b74415ba4e8d6a1) (br 105 (k 6 12 0x6aaba5da9c2ad2953b343e92a871316291e418fa3152aa512a948994a58b1d1474bd41a5a3a91a530923a66894c74a524d4e84a84ff21647535b091e25ea62934b5ed6354d0b7f8a131652d7) (br 81 (k 5 9 0x8fd2dae5094e6e858a9ca1374d766c6c3354e99a96509bb23) (br 85 (k 5 11 0x42c5fccc8f2241fd9aa117e50a0c50a4d530994659a8eb14cf212dd) (br 141 (br 73 (k 3 6 0x992c57ebb374cf) (k 6 15 0x2a6abac6998c6d70a7471ae5094e6ea0c6699e6bc747f8bf3fd1f2163755db1abce6374d74186e94e28e7cff63d1f2fc8d4f4779986aafca13147f374ff9199ebb)) (k 7 14 0xc76355d6b1ba8313d495ae6ea4c9498a4c4c56a9ba3b884b751a9e99f3310922499234774f4cf99ac74b2629e96354d4f47cb1ae74b252a4aa69eccdae56495525294f54e1aad7295314758a2fca129cc56686b9773347d9e20450b5dbb0b14a4a5aa628bb24d9e33493425bb23)))))))
(br 132 (k 6 11 0x11a61aeca51768ea52a714a892042ad768e9ae94a644a596b114e465961769d51cb14a42a29558cc5222554b26cab26247c8cd34cb540cf5dccc65c8daa2ed4b29733a08a5448b5276524a542dd) (br 76 (k 6 11 0xc3176519872334c85956698bb2ac44abcd504a5ff3348d76bf66986a113720e624a94248ac45d986355372eda69185dc6d294dc6b84aab1a66fa4cbf355421296996e47b351b2ac2fa4a4ab0d62c5) (br 140 (k 6 13 0x20acd24647d3746d3348d960cb6995f534cd3723cab46d8ab12b2a7a0aa08cd91a36dd08369a463a8dd5d9aed5) (br 106 (k 6 13 0x17e6f99b0b34c8aa6653b2c4923b291e4252a71fc9120cd785abc5faac6ba62c50cb989ba19731374c5ac8cb29ca1565fe1973d5659a3c850b3652b1) (br 110 (k 7 15 0xbb08faeec6c32acc52bc23ec6cd12923505295866694e6295e5d92991a9685d3c4cc12a82aee52c99698a8f21cc9d23e73632c231515949564ccdf4e6a75961847a6e55d645d90695adaacca44ae52479573907d56502106cb2ba3647a259ab1) (k 7 14 0x5254a4cd56bb2bc2bc873ea9c176ff46c7346956bf19653a24c30d7244c3498ab1648933855a6e672254a5fb1410544b2ca75298619cbf24d8ab5069565293e882ab29ea9aa524469ab2a74489bb2d1b2ae62478a74a53612b48cce5d873204b33926a54ca382a9a890fb290b2a750834d1b2bec646eb2c3125a9ada9b91e558671f54d44848a0a559f46794ab2cd11e55a6ea687923cabb8891accc58ab1))))))))
(br 59
(br 74
(br 112 (k 6 13 0xb130cab2dc32c65cad63338d321497274a337d0619f0b0fb298eae47526665a562d5a685b5c42cea22a94b4c9728cdf8e92530d22a70d720ce6338fe4b83791e49c6d2342d46dd) (br 110 (k 5 12 0xc3334948d23ca9e439225299aa1464267414091a32d23616526ac24565764892e5a9beb1) (br 98 (br 88 (k 4 5 0x112911a6678d35599c75) (k 6 15 0xf3294641cc7f24497274658f661aec4e8e4578282b8f24d914a1175050af1d409aa2ed4ab90498feb929da6475be8c8ea990a14994e4b97633ca51bd96c1)) (k 7 14 0x109244a11324a505265a62dc932949730c8294abb6b846da699a96a767b0420a5da9ca323484a9582cb14232ca129d82b509352c971fda65d8bb15d866583fa94996793a2fa46ca446cd51d1a4679129966ae465ac4589566687d16294c244db7d7212b20da66fae53214b50da691a564c926a7608d32dcab5090b6b894c2596d5))))
(br 98
(br 93 (k 5 11 0x874156a4299ab914224c649d2449294ec11725093a21e3ac9) (br 105 (k 6 15 0x1148730c930b9334c34b926b10cd5c8c28c8e64b8a0b7cfe4c9ae9b0b91c532b5274264ce8e9193a8b96baac2d5729ba84b1a8e64aa250a56324991c4b9183a91d4a18e8792458620a9147662a7) (k 6 11 0x266ab32cc311b618fe21c52d9282a5ca76586ba3ab926556b519250a7495a3a29c4f3349765a46c10cb21d86539264d849a6e16df)))
(br 110 (br 145 (k 4 6 0x679beacb0c529aa94c24e1) (br 149 (k 4 7 0x4b93652ac6cd2c6b692260992d7236e1) (k 7 15 0x94c24a5334d75d91e32cd7385261ecdf32d47331ae65aac9aa822cebb2accb94b0c414cf65956a5d4c244c16b99a4a541b69050cb4720c91708aa94abad04d516b2984c6c17248992a32349726cab2859a528b9244c96b8b9325c30b))) (br 101 (k 6 12 0xb1424e11825894a709928919a528c92ecfa356633d19244a12225494259a70c943364a650a4a7ac1424d538662710e1356624a4cf2c5312c87fa4cbb3e8a52accf24daeb91ab19) (br 107 (k 5 9 0x5d91267ae50911b519265d986c114a6093ae10b72e4b56993661b24d5) (br 80 (k 4 5 0x2e469976cd2d42e5a65b936d5) (br 77 (k 4 7 0x649a64ad1b2ed9a25d0b37cbb6a94ab9) (k 7 15 0xe13546a9c33119267c9464c6429c6aac4991f4cd14eb56986aa4a60a9c932c4a55d8c9294c151867ad485295860a35da1658b34c3186e133d56b91929285d962d529572831fe8e83fd6ab9475927094a2659a8905a89a6a8fa9969946619568f))))))))
(br 54
(br 74
(br 98 (k 5 10 0xa5aca5244aecd332c4a5fe98986b12523ca845359523359528ba94962b9) (br 110 (k 6 13 0x2bcd2388f29d354126523cb04892451904e957955d5c22e91a6a997090691547d619226b99a84a8456586275c2b1) (br 112 (k 6 9 0x990c3a3d64619974923b6d2565898265cf465afe95c945195e5293a6ab5c4a489858df3063e37caf6792b2bd621953ab9) (k 7 15 0x4c9498ea6a2654994a8453c2484a24911129e93a94929294656699e1323ea8caf27aa56b929252d73354233d7e14f5928555465494f44d2249d65b0433d3252894a351d0a11869a44a528ea4a9966ae452cbb658d353ac432d2221694926a735d829893142484b2d624a413284cb56958cc5722fccb1e4c11515dae632d5))))
(br 98 (k 7 12 0x6e85a66ca461d04a51123ca329c8c34c4cd3aac491112668cd948f2c10ce2ec2f19cd70f296a4652177716a4b1528cb26c8733daab9053942bb4ad1b42ccb5c82749753942bb42ccb7f8531732f619aec9) (br 110 (k 6 12 0x2e453956588c335d72a30a12249b1d56e5395658a745c8a36b9351d55d618ab30d9ac10895c93f66a12df10a5c8b110a92ae6b24a5230fa50ae69e14648b059a305aebb) (br 80 (k 5 12 0x22ab8a524c8eaa721442b2ccd2944259ab11621a8aabaa6a2c4999294ab9) (br 83 (k 5 8 0xd32c4699f49d33c752325c8eac92324c5192629b2c572d5) (br 107 (k 5 12 0xa5a8cbb4e95e3a94ac114a42ae428c992958223a65495355cb3444a325cb24d5) (k 6 15 0x4e97652b0444a32b11825b94a4eb84d532420d566987a6494a6a899294af2ac731aa831be5332d7632c473f935495120d51f67ae444a3c26acd295724e8b91f5aa9b)))))))
(br 49
(br 74
(br 96 (br 101 (k 5 12 0x24ccf23a48a1cbf2ecb90fa9d2848d2c428653090cf2c55d33636c3) (k 7 15 0x15e50b5c212d55793a212d525c9d5c894a7ad553942172d5628cd6e84f4b284a65ae67aec264514d4812359a708bf2ed9e09999aedaea310b1298ea6284c6c43aec9ecad4e2dca3275755c85ba649728daed32de99a5e579fe6699e698bb27e19b43bda9cb935e36358d72e656c3)) (br 112 (k 6 11 0x3493d5b54994a1244b34156a7669ae991224292e5797e6eac420d2b6196e449aa659629d1a64292e33c7f2c55e5193ab9) (br 110 (k 5 12 0x3542ed5332d63618af6b8815259a84a851922458c5d93665d6586b1) (br 102 (k 7 14 0x23a6aa646ad24454d2409326aa93291294cb142d27d1842b87a9953d7626d9e4498a92ae47503ab14a74c91218a995c9aa48c641aa8ea6a2bae44c942bf32d763a8cb449290bba69aa94a3a992854f09) (br 92 (k 6 15 0x23abaa046995e2bc14b11763f90a2b9be991094ac3f8bea78f6990f62f93284aac9b5d89b4892e4cd4f26458c24bf5783faec831ec9b2adbed512582a74a3) (k 5 11 0x18637a7b294649962a848908fa9ccb48a53090cb989298498ab1))))))
(br 98 (k 8 15 0x2dc968654b4793743c9ba5d6565215eab26ccb1325793653a4abb8285392242aec6725f2b35cb76a832a5a991f4a737cc38eae429da65d9294759a4753aa108eb4ccb30cff539364e9421ae50c2d1b1ec6ba369b171958d68ca36c3578cb5b85309c48d157fc645095e7f1be3fc7576c90af29c9d5d85c8bb98a9c9d698ff2bccd4755629c9d65b0424e1621699a36d34ac9b32cab5c8df6186f9872b244759898237433a859ab1) (br 110 (k 6 12 0x2acb11825b956508c35c8c358a8c5596e61a569715665986cd11b61865a4755494d584a742169e669ae504d54a6120be8f99f3358d1b4ad86bb2563552330d6d4ad720ab3aac4b966a12df) (br 107 (k 5 9 0x64922cd0cb5192e57b0420abb224cf66ae4e10cd5c9c2851765b9424d996d5) (br 83 (br 106 (k 5 15 0x131032a3a48cc51f23ea212ba4c7c7db29629e96eb912346d76499a71911d69a84cb) (k 6 9 0x509122bc913eb24328c933e4a82ae492a2ab10b13994657b048e861649be709d41f51522592509c29d)) (k 7 13 0x9d384c32dcab18642ac44496e48b34d50ca92a0a252bb33c2519651954679959a2accb0a623847a1b24e14289924c4988eaf33cb732daab910a34d9a6aa3c589c26a824d0ac920a92b346fb55729b156588de61833aeccb30cd31fc935c89b32daaa1))))))
(br 44
(br 64
(br 149
(br 101 (k 5 11 0x9fb5c9c9418daf6c3a969f9beff1926a99a4898242d731d4c4e1) (k 7 15 0xaf3342d4cd398c1374cd4b95e314dd385bec348c3155e2bca16b89fabc974d9bf0b23e5785895eb949489254a126cc5668c925282ae4a1069649826aa9dfe2a28d95eb9112c16ba62bb1825a9aa58992334538fee14c51d5c91250850b24b96b882b345c942c2aab1d0b55cb5d8ad3))
(br 159
(br 101 (k 5 9 0x18a8590b9990b52e3e870c5b8abe5119a3e9124a93354d8a58d5342dbaa4ca453a1644a52e1) (br 97 (k 5 9 0x29c6498a6b8a0c25ba669c31b1baa99ac334e1a1ad6b1a369b) (br 105 (k 6 15 0x266932c4c5b26c1941b1ae6bd90bb5a66a18d64da36a713951d722456351dfe6691b555438eb14a7a8299936d7) (k 5 7 0x37c62abc649be6e99a6ba8c6f8af2754e519ae9b))))
(br 169 (k 7 15 0x1465b95e6b1465792c8324c49c2c6a9a652a6c49b0c42c2b12c5b6990642cb1518355a6cf1a72328d0b24ab124d362c586b91925296a6a8935ca8437d234d86f1fc8725c4ca6da61af1b1be9b61b1446cdf42d462be67c6d86dd19e6f91f3fc58b3cdf518cf378b12449d3f87f972a337d06172a343849ae466b152e126b91beb14d88726c378e167a8c4ea5cdf619293856ecb) (br 179 (br 39 (k 7 13 0xa692ad60cc6b28c53096d799aec46d43284d75da0c5098a6b9470b1ba57c8c64882a525a95ebb33cb15c8d550829a5d8ad30b918acdd0d76b58c511ce18d8dd91b0c33cdf99aaeaf85c9c282cce9e19e70cce164ce3e19e70c8d1fa593352e36cb) (k 8 15 0xbb30d0b0af5d89b42d9e28cc358ae45c9aaa10b969a168d9765b89b578bb474fec51ae6790628d6e478e161b742849d3f8de419366187f5194b6fb2c42cc3609aa709928c843abe1f8cd94a0abb09929576479365bc2c37d366195ecf2c5724cc5dc8d0b1ec4d8f64b95ed30b55c962c36286baec7b46c8db0d0b6e8b913a51b24e1304dd2c451d7cc3658ec61a1627294a0abb24685b3cb15c9422ecaf30c9b628a320c51adc8f1c267b0dba1424e9fc8326cc328d9611ec1354e13244d99e5191e61962b9464891763d93626d86c50fe5b91e4ba1646cdf51b749198699b2c7613)) (br 189 (br 19 (k 7 14 0xcf51c6c29c838d9be3d98b230c58db4c6298691a6d4b0c59993669a9691aec5dc2c30d4e4d946cb0d75196e5791e3d923418d708c6b28c6ba1691a0c84a9d7614ebb1ec3dc6d8623f3357d574dd1b52d964f) (br 9 (k 7 13 0x53c6d4b0a735c8f359063d8b6d31470b046b9906b58d7a194662d7320ca329e1691aec48d76258b63db0c99a168d986cb1ae35da61af3328cb5d0d235d86b98b1b16c6b98a69a46bb6184ec6c9737cbb0c535e86b1b4d4b4d92318ad385853ccca330d963b) (br 29 (k 7 14 0x6e972629ae48e86bb0c535d774b1ec9b0a7286b935cc55d8f64d85c98abb26c7b91b0c374d553a3a5c98a6b90635d371b0835d9625b8a896eb9224954654e3fd1d1d4cd3058a52d1b1edaed31a652d4661ad6b19474152999b2c419ae2e4d7315a64cd970b) (k 7 15 0x3db4c29d463d8d741c6c1ac8f1eda74b06b539470b1ae1cc46538d6b994635d06b58a735ec612c7b5ae8635ca785a46bb1612872958cff5d862ca515384cf3d87b9194320e36c316f5257353d054a666b1abe9baae4cd378d8ff47696cb)))) (k 7 14 0x2e4a131461a9e660a6b9284a737d9335da63759b91aec4d586708b133cbb5c8bb628bb34d731876355daf1b1927088fa36a1ca505384cf5c9422bcb729cbb33d8a385ba6bc2c4c69e2524e9ab4f33cdf999394d5338fa6e48d334de36cb))))))
(br 149
(k 7 15 0xd54c4a511d174d54a58ab917228ad4949aa52972cd11d4a59a2ecd3474c55c89ea5262ae5aa9924466b74890b98290b30d158e93d275aac11fe1765798248b5662b118230cd74c9514f692354b13765218257a4d0b20a57ac572e1)
(br 159
(k 7 11 0x35c25caf628935c94b46d4ed30e18da8c384d38d926b5ccc35cdd384cd8d8d64db0c8aa524a53555498d1cd79995551e3607f4735e968eb2c2c4a5385223a93127a5cb868e374cd386aa132c12d4cd384b91726fdb5553163b0b)
(br 169
(br 107 (k 4 7 0x1a657a4c27636a316e5ab2c6292635b0c9b) (k 7 15 0x2e4bf18270962cb1265b23c5198614ad330d1b2c70b5c94230cff147636591b32d0b6e91b32c5cb4efe19e58ae4a122a94962cb19685b76e2830e142596509ba62d542dc97658cf12ecb16c6b619462dcd5424cd3853612ecb28c9e910cf37d464d98619b1b52d0b6e8cd4a58a75))
(br 179
(br 29 (k 6 11 0x28cd30d53057261996628b16eaec5d9be99a166186133cb1275726ea0c91a171d0a51a4d55c861b0532849c2d7) (k 8 15 0xb98d6299460f6b5ccc53a1aec37466ccd435da0c374a15d98b23236969824e8b951c2c274b93fd76b5a462e4c52c4e18db0c30576385ae10ebb33caf25d8ad3163554d799a362ed1d91a96cb05c93b332c66bd0d4b5d82d57e629ba6baee3628e162ec58c6cd7315362bc3d91f3316270c6d86176489aeb915ec56984ea0c7b1bc731fcd337ca36589c07b418a73352d4328d235d860aee16176b191eb911ed76991b5acc58a6bb6188725cb730ca36584c4d799a9635e86518cf91aed0b34c3163685a6c28d763d936c313651b2c4e13))
(br 189 (br 19 (k 6 11 0x42c5b1ac7b20c5196e5794e35d06bb0f61ec838db0c8da96cb14657a966fa6613ab9314d7698d7618b7858d7658990cec111ab92c5763b) (br 29 (br 133 (k 4 6 0x12eb9224b1172389ae62b4ccb) (br 101 (k 2 2 0x4cd4b) (br 93 (k 5 8 0x1124d505609633334c51d2c6695550d826e9625c98b23) (k 6 15 0x286afc6caf53d2f1ac384b98da8cdf58c20e363dccc20e363dc8c275726294ed31462e4d758da628e469b1374b)))) (k 6 11 0x518ff9197352c66bb0d75da0c709731b2e69190651c2c07a6b5ccbb538bb4748f5c8b721dae1628d93ab941b4c20d76b58d691955474d720e36c30bb35e669ba96cb))) (br 101 (k 4 8 0x8da46bb66c99a62a0d8d55474d7) (k 6 15 0x2d4cf37ca130ca7314dd998cdad76337d33698b1284dd31646bb1762d821c8e32942bb2fc8f398bb3d86eaed061babb47526334cf374e12e5463151d35da71b1be2c482ae57629cd7698a7375470b))))))))
(br 39
(br 74
(br 93 (br 149 (k 5 9 0x23a948992bdaa66ae44c98653ad692a82c118248912dd0b94a5aa619bab1) (br 189 (k 7 15 0x1bb29334c52e46a9625a93d5c86a9728ca6f092536317241abd9a47cdd62ccc08f431f51f5c9426b98ad332c4266625ca7699474b26a6e98258abea7aae20d935cca38fa970b27a589422c4a16e98b23) (br 209 (k 7 12 0x4cb3442d82d732c929863e99ab92c4df2d442d1b4cd72659aed512361a124254258b74609420f6a55d572c52ae6fb264256b30e36b999337d1b699961726594ed531535376662e4dd13253b04b1858a1142dd316478f) (br 219 (k 6 12 0x7369daa6e843c256366ccc99b4ccb17e6794250dae629096e9971b1be6794e659096e98b231bb0b099669ae658c3335725896a6f8104e62eb22b935ccb6a94b62909304b137dbb67) (br 229 (br 165 (k 3 4 0x14c6b314dd) (k 6 15 0x37a44d5d474dc2fcc335e12508a7b55725896a225192c5ba62ccc519295356b5050599b2c999674dd5f60d6bcf9bec9ac6d31965094e1ad55285ba62c8c30652349124c96237d2553d730b)) (k 7 15 0x4cb34a5b5ccb19e6199ab92c4b537c15e731754f645726b996d5172609324ce3e10eb9a5b14948a1848c360891a36c358b74b79726f869d4f5cb54a1212b59425aa9cdd316662bcb15ad9337c6296333698cd65866ae4b10b939b222eb54a135c8fac2c521258b7499b2e3632ca129c58942dd316462e44c94ea0b04b1376178f)))))) (k 8 14 0x29cc537cdd15e95a3a2368316e4b99b2b18a4e99f1d5c8af2ddae3350946c12c5bbdb1f1d23b2b53b4ca5833daec1334a119e5bb74a72e6361ba53c6c7b91853b04b528448ae4dd85a8c67a460a69132a6285329d236319a62d545398b1d1826e99a8304bb04c54e99ed78d841c6ed65ad5335cd6384cd31491304b1264b995b0c699462e4e13545396e3f94763488a31ec9721c93338e133ca320c67aa8b3a3eaab846aa0a61a47311beff9588da1682ae4e133d0925684ca5158e83148330d4a5aa5ca32ddaecb))
(br 101
(br 103 (k 4 7 0xbb2747b1fc70a4aa324ca7) (br 112 (k 3 3 0x29448adcb9) (k 7 15 0x29c46d6b2a74b4ce6a9589328dfe2a74f1fcff37e462e4d785837b150b8ea1c4b86490a6e9063ea8cb12949d0faa1438b45d94aafa3248a122ecc5608c1b89442d4b72c572428c130cb72c4916688516261b35422dc5da3aa124c913049d2c4a7628b52e4a13369235ccd425bb290cd5c9aa8c9ba3356229d8305)))
(br 105 (br 107 (k 5 12 0xa52fa2483134651c531464a10e2c50af62a3e858fe294a12bd76b9) (br 98 (k 5 8 0x1636d04baeca62391eb910e6795e47cdc30d922863a264a15d91d33ceaa7) (br 80 (k 4 5 0x84b24a52d442d0e4ca52b9) (k 6 15 0x10922531177191264793211e2facec919c4b2ed6a17d6711cca23c9eb04e1529851953d14a5796367468859639359cfa2bc4728c8f6696eb9)))) (br 97 (k 6 13 0x314cf48c4e9626798a5c887264cf53c6c5094f6b2d66b1414a5ba6299a0b54565267b74c53358f998dd29e4635cc548ca78daec928e2539ae2ecdf5c8b96099a58cd725cdf6e9c32b) (br 81 (k 5 13 0x2ec9120d09324a53846697664ae48f2846e90b70a9c53b3c47c60a74cf2ee36d7) (k 7 15 0xc14ba3a8da9c9d37c6a9be3058aaf0b1d1e9e6faae2e4a1374cd1bac533c25caf5c94212d0b6b8614f46b14d8b67998b96dca764d5737c6e99a262b96798a6bcce864ce9619a4694ab928449a66a0a4ac5374a78d8dd29e4658d9360c1ed72258c246a7a678a720d3d19ccc424ff35e66218d74b1af4311a67a7a6ec8ef62665aa4a6fae462a8437e3aa737442e86a0a4a99b5e56bb))))))
(br 34
(br 74
(br 149 (k 6 13 0x283492245d9a6619bb29085a67052044cecea8ca4a5628df6a8b5475253159ab90bb3048916ac55ca644ea92449325265227572e11c2315325f48d5c8e13fe52b1) (br 159 (br 133 (k 4 7 0x8e922c126494ac448ae483) (k 6 15 0x35ca184eb5d86419265199b1b5ac6b8d755547336375358ca194649d2c3346b906c38d926b5955314d755ccc315228e91d5c91b2ad4b26dae41b4c28294ccca399b1b52d220fcff1fdae41a3acb)) (br 169 (k 7 12 0xc12e455afc66b2c495c26a99a5c89b30d8a910a337c9d2457266aaa384b16ea0c608b16e98a751c234912306524c8c3ae71b12f0b52d7210661a749384b5c6598a314ea19eb933555375062644e99eb913a49c25ae3b) (k 8 15 0x62b4d2328c5198266a12750c33348f986b9316664cd63698d3314a7a18c5918b985aec449328497262c742dcd53357223d1f5fa0c314cd3557218ab94c8b74947570a12d7186082b92fcb13155f30cdd5d858b74c53a8679aab933470962dd41860ca4491a49918a4e99eb9177096b85db54c113a8e8af30576b91c25a99a60b2c2ed726089158b14384b141976dd0ab26ce6a59766994657b5c4e334c113a8e8bf1ed1f5dae45c96260b143fb2c20dc2589825db745d9a65195ed7186186c1264b12e57633458b75061a49918a67ae45c977096b858b74c53a8ec2767))))
(br 149
(k 7 14 0x608cb31192708e266c9432ce164a62262cb60a24649765a9aa66982d71aa4f49ed0c33c7c5295ed75d882b54c9498b5295123252530d62b90cd9493235ccd1a66593653c14992a2b0a631d27ad5295724a4892e56217661996ff35c948a24cc7592c50c13248d2959a6b9c2dd)
(br 159
(br 133 (k 5 8 0x4c49b19260a246690664ae4609322c2b93052233853abc1f932b947592c51c2dd) (br 101 (k 5 12 0x8f861a74a3b7929314a74b90a66c6d6b58c6ba8e31652a0ccc9ea3f4b) (br 105 (k 5 7 0x834648926c4cd4e66962b905b1ed228e8a72e59226daec5) (br 153 (k 4 10 0x6e90a539866698a49c6c7b14e35d8aab) (br 165 (k 3 6 0x55d4ca723b4324ca3) (br 177 (k 0 0 0x0) (k 6 15 0x4a52f474384dd619363754630456374d71e8a3308d535cc518a61d285ab0c9bc990a3159b1b147476376b0c53763753)))))))
(br 169 (k 7 14 0x4646f95e7d0b52adae892168f0c364962669aa9b252106ab52c9b32d9e85891354c958912b919a2e4994a5194884d95e91b1aaa17291265199c857ae4c16b939265193a90b34cc319ecb64b141c275a3aaa304b12e5921fc976bb743ea3219ec94e46735d720c346d724d982d71d461b258a0c98d9be35b0d0b2adba17270b5d392fa5bb25963b) (k 8 15 0x495191a6a5a165598620c7d5dae46494a6a84299b4323d729b03eaed5561ac6a58df2ee468da16dd1ba8c852946bb5cb5c5444db35252dd7234d0b2ed9226d0b2ad6242cab60b1452d3769ad68dac629e664ccdf33d464cd86cb23224661abe20aec892c5725b434c7330dae648732bd76b92477f4958a2ed3337d1b1464b88f8d9bec342cab6e8b913a51b2539266d71871d658d330d0b19e2bc5728d76b90bb225729b192588b72bcab2ed7292afe38b1435c37518fe1fd766fb74abb0e518913f9becb1385dae4225729b1622169b5cafe928e2c518691b743f9be51b2c106bb5c862c6d4b42d3630c9b42cab6e93358d4b46d0b6b8b912ec9266d71871d658ec2767)))))
(br 29
(br 64
(br 149
(br 112 (k 5 8 0x1a66f95e3fa9c3ea4ad71be34c9b2acc3538af44ae4dd) (k 7 15 0x32cd533494b5c6695e336523cb14dd1fe6b8ff37c37d2e4a936cd948c50ab4b936cdb2931468dd5282d36d4c5a1a896ec53363a4143f6aae46b8ca4498a314df129829052d6cabeae28eb343094e62b5572990629365caec5cb0ccb7f85aa5c9d26caf6b8b93759a10ab90b9a88cbb396ec58eb24b09722e4cb668948f264b149512a44a9c66ae5fe35662b1))
(br 169
(k 7 13 0xcd304b124ccf0d56994661b24ab4e461ad65599c4e99e41a1649936558c92e49361b5c5897260861a36b93049b6b8d330d92c50c920c938d8419931b1ad8685956dd156274cd2944999eb9385ae9c8b12dd92cb)
(br 159
(k 6 13 0x4cd2e6f95eab23b6b26d63129c1a3e9ea66b1b4c51d92669aecb146578629d4831fec90b56293ad74752e374c535c9b32ede66c6c314d7505a6475974b0d35c9564d8c919d8a34d634cc67659bb0b)
(br 199
(k 7 14 0x1354f42e441986a7315765188355ccc2ed9b30d36558f623b43629aed328e94b2c2e4c364996628ea419ae8ec6c53da6b99beb7ad6b1a8eaba365548f316670b0bb6e9432868ee2c7d5c89b2ed8b2323a6485798651b256312e57aed392171d5c8ab19e6faedba37c2b96e4baed394759617685d0c7fc6daf67)
(br 209
(br 179 (k 6 11 0x304e1354c918284cc51923e678d72465b09d7658abe61ae414abb4e452c75722ecaf23cab609624957564b1437e168d8bb23e5dc6d2f61a46dd17258982274a364a7242dae42e3acb) (br 107 (k 3 4 0x1973346d0b) (br 98 (k 4 6 0x1d5390ff5c982bb175ac9fec926f1d) (br 101 (k 3 3 0x46daf2671f) (k 6 15 0x618d5729ea323ed0ca1ebc1f54f8b11c8d8b9496171f0b133d7292a3c2ed1d5ca5433c8f5ca6c91a1647d76dd)))))
(br 219 (br 179 (br 101 (k 3 6 0xdd16cc34e46fc74d7) (k 6 15 0xc12c5474e51d32433caf28cc364867956519064392e5796cc35da7242e3ab92c6a5a4685a36dd2965198699a5e4be86d7)) (k 7 13 0x172629aebb1ec5d94e629aeab1375194761c6c37d1f35e66cb26eab9ae97ac6d30b929cd7698df2bccd6196f1af1f8dd0c7fa3e678b92665ab148ea9da6a18cf65d2c55933699070b12f6ea329e9722ed8b23)) (br 179 (br 101 (k 5 8 0x51ae4b10fac10cf5193ac94e461c7433ca32ae66d7) (k 7 15 0x236858bb61b044aa4a328fab53345db55193248f8cf6b842cab999a691aec5d9be699568933cb633d1e52d1baf8b161ae4136bb186d75c857ae52564829aecab608c958b140ff335dac64ccb7b5936a586796e978febb918919bd054d51f57e3685956dd)) (br 101 (k 4 10 0x1474dd7360d6b46d63212669af33236a3266c3) (br 133 (k 4 10 0x47cd718762c474cc8f5c9ae62b4c99906ab) (k 7 15 0x18b2f4d53751d3d176588ab5398a6bd0c53dcd6313d23e1a8fab9374c535d762ed463d853b4c8355ccc33d76579be29cd71ae62aec7b998c51bf43b5ac62e4d719ac558da6c327a2edba33c3eaed721ec9b2ed8b230dd539ae18ac9474d719e2f95f436190627467abd3629cc535da71b))))))))))
(br 149
(k 7 11 0x66ca437daa668d50f21ca958a3f93ab91826ea244759a2ecc56a8a5a3ebb20c53b4cc360a643f8a50eaa732ca5abab9698ab14ec3578a71d4c36fb8470ac2988dd449323fce19493337d2530ce123572b1)
(br 169
(k 6 11 0xd328cab42c58b2c5593266b142c49d5f9823058a751aa589822ad0b2c4c16e92319b1b5ad0b2ad7283085ad4d5295c26698a15e5a9866793ae1334d55c8cb30d82d7)
(br 159 (k 5 9 0x1aa5897e62982750b985a528a98b1d1726ea0c65a961c2609aa9d31636d7) (br 199 (k 7 13 0x5b578ae48d4330d0e5b956518b14baec5c8cf555c258982384c16ea0c8da16629971d23665a16d713655a166e996628b72fcc5304ea21c9728cc332cd318b2342d7653d6323ebb554bf4190b11e858fab9314cb8e8d319f1b42daf7b) (br 209 (k 7 13 0x1433147511f99a1691a8662aeca191e8f97e830bb2750b1f5726598b1d25a51e6697b5c6e9766ba3b3502d8826199ab92fcc50c31fd62dd5d83d5d4dd26685d8c91afd0630cb92648aa16e1425ae32d0b48e3b67) (br 219 (k 7 13 0xb133d7265b4d2328c5897e6298275109608bf4c96221ca35c8c561aeca189b8faaa5fa0c658c1b6ac25c98b1d13599ac6aba5ea1b5c5f98a1725f96c7530c1fd72c5162dd5d8bb19b63246bf1c260962dd4192330c5cb1461b2e3a19e5fccd2f50daf67) (br 229 (k 7 14 0xb91d5a691a1665d1c4cce651986b5ac6658c591a16bb2c65daaa5fa0c5c99662c7431572c48796093284b5c659861a620ae4bf57cc307f5ca52448d638982c537576304dd182c53a8d52c4c11a6b18df2bcab6a9866099ab91c260962dd4192935479294c126499a5ea1a96b9425af67) (br 154 (k 5 7 0x212948f2c1212ac8d794b84385bab1216668cd30d76338c36ba3ab9) (br 179 (k 6 12 0x314354cd104c35c97e2e58a2c5babb1822bc57d1d7f1777119b635c861b84c12c5ba8321630d7248d962e58b1d1a657ae26a94a1c33352d724c8cb30d822ee12d7) (k 6 15 0x6769a165599651d1d7f58cc323ebfaaa5fa0c4c9825891f31572bb196b088f42c7d5c98b1d1724c92f57d82172bb84b5c264b9a38992c462ae5762e5552fd062e499385096b8c55563b71)))))))))))
(br 24
(br 149
(br 64 (br 110 (k 4 6 0x669cc671fc6b853d8e5e3faecdf) (br 112 (k 4 6 0xaaa5453cc52532c498c33254eb9) (br 88 (k 3 5 0x1926a982ff172cd) (k 7 15 0x1fe8294a66a628eb14448bb94a3a1742d16a99a4a53c141adc565264b0ada42d5d98c745da958ab9097a3a87265055cb54698d730ce635ccb5d931476968a8bb2accb30d9ac112d144d57f89b2bdae2e4a18e99ac9)))) (k 7 12 0x37c37d3294b145d9225755e21c9b3fdbe2643f8f26fa958ab92d4a4a522ecc55cb349499add11d3365234cbb20cc34c9294f4c52757244b04668f242d1529d324f549948c12bcdf42c42a969d5cb842e5c2b1))
(br 159
(br 64 (k 8 15 0xa4ca5514f46f94ea0d2c62acea1dac3d8b76318a6bd4c6491d51d3920cc95c8d314ca72dc57a6cab628e16ec2c698f61bb0b519566bccc2d4a719270b7c7f85835d824e9cc8534c51b3464b7e66156c54f51fa5b2c2ac7b19a6fb2e6626d6b4bd1da1b0c5193a3051d35c791fc30d82912bc649baa30a74e8f23f8b13149d4894169e4c649ae698d7314afb7e94e61866babc6e9c29d1aea30a74ee4d0a32467474d7a589b2bd0b2c48eb159b1b) (k 6 13 0x2447535c6b86f8fe51a448335d96334df69cccb1aaa8ed0c518a4a44d7475a6a1d2c948c5aa883424e12aa33d668e224c3274c56ba3b1b19a524a32e5223a86fae4c58e9070b))
(br 169
(br 74 (br 107 (k 4 6 0x1964dc6d0b18a608e666b4c519a6c3) (br 58 (k 4 6 0xc12165589b61b74a1182c5) (br 65 (k 4 6 0x2c4a115e6fae465a16b7a2ac10d6cd) (k 7 15 0x13655b2cbf1fe9899ac50d32fd3657956499465b17e8f23284a524155d4553524b75a3a441e84234ca348e6c659295250948e34918ab13aa34882dd1d5f69dfc5f936628b6478cb26d236318a4252355)))) (k 7 14 0x2acc32453932451986334df4e43d3844b20d3655ae44d946424b569986d70e635d2f0dc6f2dd463f9bedd0ce5186f3f8676fb2c85956618c9304cd294d55c8b94d8b9508d31ccb71a68da6c8db0cab628a32ad2330d3337dba274c12d4671fc19cfea316ad31929c92241b7d9613))
(br 74 (br 107 (k 4 6 0x730e64daec37b4ca3266af) (br 142 (k 4 6 0x42d1b30ca11becb1bec5) (br 58 (k 3 5 0x28cab284d319ac5) (k 7 15 0x314cf2e4a325e64686a58629ba7f136afc69591878de286e9fcdf33cbf2bf6e183714275230f36bb13d91dfc6995e5185f9ba7f28c7b5dd8c6e98b5519ebf9461ba7f33cbf0e63fabd762aca330ca19a75f374e11085e28d0517ebb1e87f2bcd325d1c2757258857ae4bf708c353ce1425ba83)))) (k 6 12 0x2ec679566189915e3ea0c5328d76b91be2ed1f1771b42d729b172a109b5d9576994657b5c358866b8a64d9566186bae47169b14abb0e518b51bc613f93352dbecb)))))
(br 19
(br 74
(br 149 (k 7 11 0xc11827919a690cd1fdba33583292448919a5a9aa60a645a9aa668cd3049d448dd494f24c8dd52652e10df708dd448c54ca52b11024c962529be6055d2149d2bcdf7084ca66bb1c2df6a95d2ed824a51d3559ab9) (br 169 (k 7 15 0x66a6d2342ca314655b2cbf21294870c949ba47754546ecd68e2acc328f3652494dc71a910e65192665a477f1365791e5f8cb48d8c62a124650948d54398b63f89d33d4626d0b5783099a85ae5a6830c12c6165098a559a6750ab23c9326ce619d574fda633d462aca324d3334d5ed7) (br 189 (k 6 12 0x39906618cf2fedeabaec39c6ccfaaec3b4c35cbbb7b0ea31362fc9b5dabca1afe5da3adf26635d96b18619476f64ccd8d833b2c339465b9ac83858d342e973f) (br 199 (k 7 11 0x18685936559cc6bb4c918b7b78d71ec47abaec678dd30ccf35cbbb7a8c274b1316364d839cccd30d739c6d2326d76af0bba1a9e65ad68fa66df069c755551c83858a3c2d6b30ccb9986bdbd93336373f) (br 209 (k 7 14 0x34c698c36f95e51a457f19661d8c919a6750d533ccd3f9be578c36e891a867f26d8a33d9620ca35faec61a46b6a62509236598b1d1a66199685b5c8d90b18763488ea42d4346d0646efe2e4c58e8cb30daf3f) (k 7 15 0x464e1424b928c33d4657986698a333d97635fc8da16699096598b5514623da6579bea5d1c46caf5f996212c88cf91ae4cb6a98261857ae491284c162894c25babb2165d956509a63354f629d48d986508df6598b1d1861ccc35d9576994657b5c51d9618635f2673146c9a14cd8d848b0cd332d7f476d6b18cda5ec34cc8edac8eabf1ba18489aed31aecba584a72a30afe51a451d122b91baa0a0e173f))))))
(br 149 (k 7 11 0x384cd1627099a894c4385972519266a8424da68d89357976d72523ca724c9224c5622bcc335d92c515f8d8ce5d8fe6fb742ad628e99219ac5214b594862a8f1d295326a85b936cd354cb093aea4ad73760a24c7f225c2b9) (br 159 (k 7 12 0x26d6b1beb5d0d4b1925acdf5c93650853a6cb72ad8a385bb0b1c26985cc2d46559af3314137e160e63fe4ccd37e663151fa5b2c15eab5ac6fb2e664d56b4bd1da1b0c26c53b2c649aa5cb5c98a3ac5374e6314a732d93428d53849b314dd35e962c50b3159b1b) (br 189 (k 6 12 0x46d0b23e8598667976b923691a969b284588bb26d72bfa4a38b142376f0dd4657ccf5d9bedd30eab9becb1368f8ab8599e42dae2bcb730d0b2ad8a30ea337dba28c9b1beab2dd9753) (br 199 (k 6 11 0x57b3c6f3148f0bb46d0b5ca6ca11be5db74314bb8da16d732c51986c5ad6106bfae556172d30c95cb7ca34d94228cdf6e8579471b34c499a70b6b89b34ca30cedf2dd9753) (br 209 (k 7 13 0x858af28d76b92da9294f4bc5dc8d0b5ca6c2ed8aa118620d76dd2366998685b5c3f99e419ae28cd730cde5bb2c4e55620d39325962ad1e2e47d1d536334c91d542196915fc750eb3915e61b258a28c65986c91d4836e88da3e99aacc362c9352c619a69b42c51b2daf53) (k 8 15 0x305251c57f0c548afeb191b42d929ca3a2bc571324d85e7f28d76b90bb5ca84559866f86fc24c35db746992f23c6fb7aae57b5cc3aae425875ad41495331846f3f93352dbecb14661956192a30cf51a0cc327241986ab2dd964783559241ae4754d8d52e4c91d54223665b36915fd5515f391fe7512661869c2d1b30d5ec9628730fea312cdf1567520dba30c9b32cd3196a313655abdaf530e292afe2bca330cab20d3947457aed7228c7f0febb37dba50d2f2bdae2667f37d964e4c903d4888924c6141a7246d8b42d92b9156499366994657b5c398b7518fe6fb7451a3e3f91f999a66fb2ea7b7)))))))
(br 149
(br 14
(br 64 (br 112 (k 4 7 0xc3494cb37c4495e6fa4aa715e2bd2644ae4dd) (br 100 (k 5 8 0xbb46caf1364b95ed71aecd1762e5062e58665bfc132b533485355725558b1d) (k 7 15 0x1e5969b94ec52ca2ee5226d128e86bc15654f5252649ccc4b2aa298c758a52ae4335311d58ab109324abb30dae2e44d4dd256281e92eb5494c36591d2bcff53b042d4a737c3f5c85aae4c14c8b962549414d2d50c16b99add))) (br 184 (k 5 9 0x5398a1aa70cc591c4a64828d21cd9132daa8e96270ae4b0b229eada335bb29) (k 7 15 0x11d33542489125893d70ca438652691e4334c13867a948c2992620f8ff3867a30d24588919fedf6a982668af42cdf2c49d70ae4348b54ce523c9224486f38532265295887930c99608999a66f9aed53046fb84cd18b1d4a5738f132384cdb4a922c4691624eb845898ac8a7aa4b557235ccd1aa8ab865353)))
(br 64 (br 112 (k 5 10 0x934947b2ac2253169956a714ec326c929866fb2c49841b4c7b26cab30d4e1fcaf44ae441636dd) (br 88 (k 5 8 0x1152ec2e6da6ab341f52d6485db2d82669aaff18a609ab31) (br 100 (k 6 10 0xd346cbb2bc5a98257b5c26daecd0c526ca12e5766b8a714253b14b961996ff14229c8932d37628498fb2926462a1d731d) (k 7 15 0x1fe8299a52a628eb14859121f6528e85d0b44d8cdd49229cc1432cd382dc4b6ac696d944c60a992caa895142cb7b694798c745da958ab9132216a9a5e8ea1ca4aca5aa642ed8b055cb54336c6414a5b6922dd0b96987d4959a618932ecc36b84166244b4d4e6e8cd0b633976ff2ab1d4c596c1)))) (br 184 (k 6 10 0x70ac4c11426b8d52c4a53058a4c4c55b52564712990c12bd26355760f22a8faa50e499628d538562b90e25086935572589bb29) (br 169 (k 5 9 0x1ae3058a99262669c3691c26a99a60d24275c262892b856242d335260a6a922b919a70a6729) (k 7 15 0x11a9eb04604af334ff47542448a15b522588af4f5c3290d5334c13867a3091a94a644a51f2583e284dd468dd3084eb84c19ed2437c99315aa2637d235624bd2342cb1275c22634729b3342e0a544c542e3a2647fcccc394ae422a6f9aa66b84d23c9414ce52488cd27512314d51bce14c8894a446a6582384c33fc5da652958855932d5266a4a8f0510a6fb8485c7499ca5738f)))))
(br 159 (br 14 (br 64 (k 7 12 0xb91becb5ecab5ad1f0f65188329cd3558c935c70d1ca39aea9ca4848a36b9bf4165ccc8ea3e26c8eaae522ad6b9e87b2ae674326aa0a3a2caa0b15474553d47da6a1d2ca08c5376aa948d5374cd3846ac268e2828930c6e9826aa742fab298b15ae30cd7334e114709649298ec6c385964d93d6494219b1d51d3924470b2572554752ac673258a16acd385bb0b) (br 133 (k 4 8 0x252a49465ca446ea0c6e9d42e5c260a6b1d) (k 6 15 0xd7474418b1314a733586499471b2376b0c324ca3336375358c51d2c30e3649ad63143163666b5d57330914757252d15335ae46d1d53b4c4a535554708cf470fed799870d1cd78d8d7a5a3acb))) (br 64 (br 133 (k 6 11 0xd51c2cb26c9eb24a10895256d8ea72354cd488e164ae419a4392ab9264c1488ce64b1432cab669c2dd) (k 8 15 0xc52e4ab28f7b5ac6fb2c65c7c6e8a73d9460d6d720ca734d563256335d5315935d65559c29492d466c7470c9aa9aea3cd4849536b9bf4165ccc8e861a6cab948c55aede30d534d56b8f89b2ad6b9e87b1aeab99d0c21cab62864bfd359ea3e1926bb14a0d1c62c553d47da6a1d2c6e8cb28467334c5376aa334dd418cd424e118b59a38609ba66ca4c31096e89752d826aa742e4a1559964d986c56b89b314d32e4af30c94a12d7334e123262d65922a2b7a8ec529266ca63b1b)) (k 7 14 0xd74747098a425ba6a848a9cc566c6c8ddac186d7555478dd4d63286499474b09d30e3649ad6334c50c58d99ad755ccc48ac6a3891629722ac66c6d4b26dae50e3a1beb941b4c4a535554708cf4723ed799870d1c6a94a628fed78d8acd1cd7a5a3acb0cd2e5315c522384dd33470a446ea82831d68e26549aa85cb8466a96c14d63b0b))) (k 8 15 0xab08f20da65198646c9120d56b91921aa6294ad328cab24a41c6cc35ca6c30cab62a84519068592655a662ac8326d5950c9369986d70a0a6d9b354938da864b9be9982dc6cab4cd8691b74329aa28cc22dea5a8ca62ac64a8c975a8ff61975544d3425becb0ab6297e32cb6479054a4e121294dc455936619479b2523148f374c3a3e3465946919a77f488a123c28d964da46c632c44a3284a46aa4a4b92165591f1ad96509313fd7e6ed1c51d1f85a3669dfc5fd5461946579a763418b130460962dd2846099a48a52c53a8ab28c93126a5ccc4d956af91ed316e609055ab2c5a956519a64bb0dae95)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, true), (79, false), (84, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 0 := hmem (85, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, true), (129, false), (109, false), (89, false), (94, false), (139, false), (144, true), (79, false), (84, false)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
        simp [hcell]
      · have hcell : c 85 = 1 := hmem (85, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
