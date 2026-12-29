import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4` into 2 balanced branches (p = 113). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1

/-- Branch 1 of decision-tree split for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 1), (141, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Branch 2 of decision-tree split for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 1), (141, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb2 : c 111 = 1 := hmem (111, 1) (by decide)
  have hb3 : c 129 = 1 := hmem (129, 1) (by decide)
  have hb4 : c 105 = 1 := hmem (105, 1) (by decide)
  have hb5 : c 135 = 1 := hmem (135, 1) (by decide)
  have hb6 : c 99 = 0 := hmem (99, 0) (by decide)
  rcases two (c 118) with hw118_0 | hw118_0
  ·
    exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0]⟩ hp hq hsym hr hb
  ·
    rcases two (c 116) with hw116_1 | hw116_1
    ·
      exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 115) with hw115_2 | hw115_2
      ·
        exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1, hw115_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 114) with hw114_3 | hw114_3
        ·
          exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1, hw115_2, hw114_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 133) with hw133_4 | hw133_4
          ·
            exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1, hw115_2, hw114_3, hw133_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 141) with hw141_5 | hw141_5
            ·
              exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 1), (141, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1, hw115_2, hw114_3, hw133_4, hw141_5]⟩ hp hq hsym hr hb
            ·
              exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 1), (105, 1), (135, 1), (99, 0), (118, 1), (116, 1), (115, 1), (114, 1), (133, 1), (141, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hw118_0, hw116_1, hw115_2, hw114_3, hw133_4, hw141_5]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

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
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 113 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 113 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 113 238 f := by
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
  have hn : ¬ Goal 113 238 f := by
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
    ClosedState 113 238 (0x210004000000000000000000000000, 0x4120504100000000000000000000000000) ∧
    ClosedState 113 238 (0x30004000000000000000000000000, 0x41207c4100000000000000000000000000) ∧
    ClosedState 113 238 (0x100000010004000000000000000000000000, 0x51207e4100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 113
(br 86
(k 5 12 0x8fa8290afcc340d332dc2fccb8fa665bc242fe272516e4b8a15fc140d56e92a3e60a5717)
(br 149 (k 5 12 0xa33051940d1b196609255049522d46cf058abe51d5c7721d9e8f49d1f26e4ec5c529465e986bf) (br 93 (k 5 13 0xd932e265ea0646525274bd4562eb747c2128ba84b525ca52f56e3d89b65b1c81a3261abcbf) (br 58 (k 6 14 0x31ca119e32cc14d6aa52535495319ca8e28cc19e974608b44d105495319ca7aa39b46397e9e9f44153da3a34bd) (br 65 (k 7 11 0x10331ccf47d1724e678bd8f892d756d2f62f390c74965e8fa2e47d179ce3467a2e8f897a473d27b05535459cdfc609961473d2bb259cdc460996978a5286ba3067a4969a5ed542bcc72fd828d91725cbf5199747) (br 51 (br 170 (k 4 6 0xa398e7d1822847d9ccf54d22e8fa2abd) (br 177 (k 4 6 0x15d18e7d24a8fcf54d2f48da2685a2e4d63f47) (k 8 19 0x84a173d53484cd45f93d5b997052174524a8d9966090a3d29a3e91a9e97a591254d505368fa44e9a5a56d5dd9d074cead3753062dc81bb83aba8fb955f4b39ad216167a5ece4ae91a8c90942ca5a4244ed3394667a9a93d32d3982a2ba921689a2e4d63e5747d53492a3e4bf4635a433d2f6739b24e8ba3e44d1fa3e3446ccb82a8a24e8fa433d5345ac9485516737f1218fa268ba124264a2433932e0a8ca2b71))) (k 5 9 0x7d1b471137b0b0aaaa845958251cf48527aa0d34bd)))))))
(br 131
(br 99
(br 149 (k 7 19 0x17366c7d16d4b57c82dfcaf0e657a060fc575dd9b16c5ad7d3749cec9f9be5f9bc4d6b2a59338299a24cbd89c5c819033d89b2ba2f2f1292529eb028fa9c53af4b90d26aa84b52429aac5262d447e7a66a9d533984854b49dcd1f2429ea96bd998bd4cd1f4d8bd4ed7e2422da9637a4d5ea184a9625aa4c812768fa348926ca52be5fa4566ff) (br 156 (br 44 (k 6 11 0x1194ec5b5559098247e128cd145755985a5e20729465215bcf4126acd4d3f4f64e9793b55e2e90c1494866a84af47e2e3354b9da8325) (k 8 17 0x5bcf48b95e90c144f5264f56f2512697a2f3512546513a99254a55126b1f9d93b54d294cc3d92725267054d62e4cd1f97853b6ab6a6f452ae8fab33d25e90c16166719a9e8813e97a534929f4a98eecd29a9326284a6aa6af45661682a5f3d3384c3e91aa697a2de7a10b90a5298d1490c1449c9482a5f3d22e97cd4ce212eec78c62b92524e763793d51505858938ba5e4dcbf27b7923d222f23290921829171bcaea4e4a4bd1f9a9535f5054be7a2dc2bf26afcd53d15f05488f45996e47905496c62be471bcbf458bd23d5e4f6120aeafd4ca8a3f3b26624d1f92a0a9ac5d2f12f55d37a2a0a9ec2cce4b15d3364226f174bd274860a8487d334bd576620d2bd33505426aa2dc84a4e8fcbd0542e7a47d172e66a1747d5048d4f64a75)) (br 177 (k 6 12 0xae95dbeca47d3353d0bd4f65266912b4ab321425054940de4baf652a086aca5619e8b0cf6128c849cecbc93d8ca132f45caeadaaaa7b29253419292523d5fa6a0a91) (br 72 (br 191 (k 5 8 0x44aea57c542bef245e332541509242584d54167a3e8b72c59a1ab291162c95e34c557b55) (k 8 19 0x6952129a3e91a668ff9ec6490a6a4d53d8cd642163250da4668fa890bfae91a5ec248aa0a355059eadaae8d53e99922d754fd9a0b23495f154d4bcc857b5514d1f48d3353d8c93dac866c64a1b4912848a53355d4f4d51f4bdaa99c5994b2fc6b575051f4819e89a4f4d5214da4f51a253354848ca53254159a554166aa34c55354257bd30cd4f63227a79acad21b47d44a12414cd5756d2154d24eb4adaae9347d2f6abc51191a48933935495053c882a34bd57915415256bd271bcbf45925848bd4152517a6729a268fa5e9e48a8a1aea4e3797e8b27a5eabd09aaedc8c99a5867a464894264a828ba9ab3d5b44d3349ea2a9aad2bdaaea429b199a95910c8b2bd798aa0a1213cde43797f1992925849351aa82cf55d5b46a9f458b349aa2abdaae6c535255d4858c9125a519348895785c5414853d92de5193ca138d)) (k 6 14 0x19d134a194ad2bc8b234a135d1039485aacaf2848fb3d21452b342bb454cd274f6521e49b90a6abd)))))
(br 129
(br 154 (k 7 18 0x21271214c10e2b48cd2754d21632534cd2165284b1a912ba47eda84a32b0ce415dbaae49190a724865253d178f97552c48cf52f84d1c0a71aea6a39269dcde525ca4eb08cd52d212e6624ed658c858aaccb8f93997c3cac8d651a5ea5897276425d54b4be12424bd5355ec90c351e528fa4f2b) (k 8 17 0x5656928729545094649c9215761e9592147d0f2bb294252b97d1494b34849562ae3e95a4e2b23fd7c424b55aca75b926619d454d2f9c99cae95316eaccbe72ce9aa914ae533d066d553928b0f4acc994a628cd34266aeca5aa8f8576aab6ca52b4cd1fa286e4b190a3f299e9299c853cb54a51f4ae8a9ecbe620afad35d2722e96ebd9eaab293561347232a5919a2a9a9ea56989294f5334bd2b84cec94a1256a32465291463f94e234bd5799c47e73553342dd7a3699a46884a52bd2355e7514b9b99a8fa5e6ca729093798ab68b17))
(br 94
(br 138 (br 135 (k 6 15 0x98c849793c5756957e42576638f25e771293647790d5497a6e4be638525e9dded7159c2dcc9bca5230e6ea3a76979374bf0b5325f2b18db4a523566335) (k 8 16 0x505594f53b4dd2747d354845766ea2a6a534246d2cc8f335b0921534d9167349b3695649ac267a2e559364dcb52c4ab2794a6624d51f0799ad848f89190a273d0f294cc4964d46ca53311e9615353d2cd1c4dea6b8ace8ba4225e99acf3d5352947ca0c5d2148848a84a3ced67282a2c5cb36315d94853a54a5215b25d56153490de445d89676eea69624d90b2915d45a6661a82b8ace8b8f26929a42b65222f2b89b29159c48d74b35504265287a38bf2bd8629cb3b7cc38b8c3186bf9d8af21d1730ccb97cac4a5699aab221682ae94138b1212a3c974590ab2ca1415e451544d489564992a429c6aa4cc999671715edf988a0a159d575891415194a559c6f20614e8da3c9025d124714ce7a2ab334a5214d55d1bd2b1725fb7e9ac9)) (br 132 (k 7 12 0x2ea9cca494b236d1334bd2b4e62e4e6537909994b398ba57611539d86a682ad5d539898ceacabece448a8e9cdd6528fcf45c5592cb22bcac2d5252b8887a5243e5664db494ae264a1f9d244b24ad5b15bbaca7521849145cc943d71c88496345d4be7b35) (br 144 (k 8 19 0xd967425e94ef6f237b79e0972ae894de73a2e6da4be633918dbc989989799cabb470854e6f2ceada98cac1e429bc99d5b5319c9730f0b311a53b72d6ab2716c90258ab4589926c8a0b24754acba1925a5237524b622538147d690eab9364e23255a51cc9342a396e64ca6733d15a25664ca5413fcb759e7b4d0b1554a998658a370f94ab227aa6a1f475c931262852663da5f4d648a0db4adadba92e6733531a9ea8a555715955d504aeacb315353d6c892c4897d5541675a95955d535354c6b2b4824d54750e30f4ac3cde42bcdf30ccb388aa8a72226ef2912c652d5) (k 8 14 0x2ab1749d2b24ead43c2ab1758cea9faba1be61a9f534bd5d87a572925ea5979656ea674af564aaa2ea0afb755b6533913b959923aaea9c8d93255a30f756748dce545236a2d7447e72a39933f4ae533d12b94864aaaa3a57299ed3495a1e2892b43d99624d2536b2555470df32e2658c3c87cfd17186539bf2b94b542e53d4ad47b4b323cab223edf1f5176490f46d272daaaa62bf2c498aab5928e9ca1ed490fcea63751b1878ea489924ceab910c98da4eaacf65335))))
(br 89
(br 100
(k 8 19 0x912d4bab1a90929d6b3a8d1394aae2a0df440ab442d2a283254a50bd6af6c292b42eceb890b9f89128caf366433d11a268da5692590d94858af908cb4eca3aa3171465fa7b2992d7454c69624c3ae8ab568b5244ad9ed5416a592055d92a7298a434d26685a2620424ea6b2a564a2729da965967f254cd0bae8c3959512b456ce62e2be6242e430518646a163fca3a768592661abc61afea695838a24812d4950fe5a9220e2af51a34ce9b62f1516a368b526830a44812d4a5a6861aa697244fb35)
(br 86
(k 7 12 0x5153d28acca9a9e9644868a9eb642172132e8a9ea773927665a271928a9ec24a0a768b846a76595067245cc32ac92276a0a271245e3228293294b7535474edb284c9465a764eccb2c840ae295de5692cb216751305)
(br 72
(k 8 16 0x4842129fe15ad574a6cae524e632071baa9a9ca96cb2bc9cc7e433d13f5b93d498b8aba46de509465fe5353d254a3d765266571a089330e5627341536423355d1f451a362f2529a94a8227a89a832549ee2aaa8e32caf47e421468d5549d8ba571524a9c8b7294816c89f902d945eca364495396f90e5b8e27f9b481498952055e5a4892be430533a92919a683e99aa6c6569426e2c69616754d496560c392a9b294268e2c23892b6d4649d9968fb347d5367335)
(br 149
(k 8 17 0x23e2bccb47dfe8d276d514e57a94b105d45c3ca355e870d92d51e4594e52d3723c45b555e9314e5fb0c2bcd98babea98c128caf47dfe11aff1dcaf2fcd52c67604946abcb54984996a44abcbf37d865911721daa15e53a4c87a0893589861311f3fd1a5898623caf4997130495438ff15e933544a982872c4c32c884588af4384e96a8f22ca72bd26618af29ca32c8bc3fd1a6a8af438af499863fcc311a52986af16261b7cbf258f423f4154d4a6a95e588b51092d517349aaaf29d2647caf45d0e24c479be9d2c4a72fd8667)
(br 170 (k 5 10 0x32c6919a952d498a1294a26274cd8b93d9f95d33525536424266a33430e6a529f54d4f67267) (br 177 (k 6 12 0x5bc959d276cd27f055353d141908c7afe9fabe93a98b8d1d0561a7651caea0a12d532e4a31de8e6d2ba829f46ca768fa0acd2762e67) (br 51 (br 184 (k 5 9 0x40d74829f485b354d4f44d64a84a161f4cd8ba26186cb2be42495212429fcf63f47) (br 191 (k 6 13 0x12942d3b2aea69524aa6a2b996b4a9e144eea685d9ca38deaf986859575d0b1a38de8595721216618b9275263baae9d9152763f17) (br 198 (k 6 13 0x49492a0b1714a618fa58c84a8a3f351255053342531455458bb0aae931282a8c25694e66a255452ae4347) (br 205 (k 7 15 0x10514a408fa5e47a268bb5d20a9d10960d3b52e6a8994fa98bf2be433d1266195628b295a5099a8955162f6d26a82a42cd1295a66b4d061c96ba2eacea528facb25465859aa8a233355159a45c9da66a5cd545b692144e9a42e7b39) (k 8 15 0x61466c5c94a4a66a7a952535d19b210b194a133517260ac22e47728cda54c611dca33e8ac9747d4ee7a4152166a9a592a6c7ace8b933496ba909099a8f4a285d2aca5206ba23e65cd461a6a85d7430db265c14fa54d3b23eab42cc32c59a22699a63054a519515214d69a704a999b85575674867b3920a4a5099a860d749d20b7d3362e2755d334952ae42574b6afaaec95210fa588b166cd54d4f673c50b221753274cd63d674a8cd537324a6bac295d274cd8b89d534cd90830e4b5d3356d5154d4f673b7058a8261cd50bb6aba66a0a4867a4944a66a82a2b6d27424d0b4a95660d745a54b9ab0a495134a55faeace30d0b9f91f366433d23e65b368fa9))))) (k 6 14 0x125594af424cd5153d534a0a0b3f24a89a128fa33671734ee4a8cd74a0a4a1e53f82c8446a8ab2aba668cd82c5c3e929ae8b166a9b35))))))))
(br 139
(k 8 15 0x12f23c334a12b51e2d9dc9791e3a8a32e4930ea49a84ee97047b34874b9264e95a8126a4989d40a9c1b29dce6ba286aa494d545535126bfeb58d4886d64836672aa9935dbe848cec48b659a4553520a6cb253a2332524ca11273b3655ab7045a8eba9083ba8e6a0ad3b942a322845a8c9e5745192ead2c83ba8cc62125693a57c6f45a8cda13a46b24752452a40936df1864ad394a8c326e37a8c35ae6234b75188d42c8f4992295ae81272b26d394aa36da08da388d9ca56954d56dbe846a57736bd871bc974588d12f46b0c484955150546a4d0220a634d4a3146339269519248a053a11643a5d3730c43a4c294eea3212d51370552c928468f625a8b2121d26619aa82a055aaf)
(br 144
(br 74 (k 7 18 0x2726fcd4ff42d45415251f4b296b37e8a6aa2a4152f92b3a8d0a72dd962fdb208d6c8b28c8a2409723108d9294e61094551349157d743266a82929464d96aa74325b28c94f13aa71f6522d347554c99a8bf2be173d14a21ecb5b956cd) (br 59 (k 6 11 0x16ea725c85b7cc32b4a52ad1f15a3788a6f94e2353d2245d2b586af14616c6f5b8af47d562ad861bc872bc4bb0cab47e8e43c972ad1f9791f186a994652abe168b) (br 54 (k 6 10 0x51cad192811566f89707f2faacb745a4c4d92e4e95a1bd465c891324ad40b2c21e3a95a8b5b9be2b57e61b641268b4cd566f9971f) (br 49 (k 6 13 0x56d371c5863086130d81929beaf24c52b651f06f37c9d30d5ecb1722344897d2511a712e55e27ed1a56af37d261e481294b92dcdf30ca32fdb228e339bc26f365b1bf0f6585fd0d634ce3e8b) (br 44 (k 7 15 0x2ba9e8faa72b4ab0ad618a7494df49abc4687f29cb737d2610e37912b126cad2e49729c568bab7658b71be5fa16ad16ea76c8589734d14d675915b519a2a2a92a353d10b49946ad5794742d2f58c934ce3e8b) (br 39 (k 5 9 0x2b4a518649abc568c36c8df25cb7498972fd5e0f35f1bc9743c6765a3e8b) (br 34 (k 5 8 0x9ab0c56a2c5689119cad459fecb10f19c752b516d909faae86b1a671f) (k 8 17 0xd932caf1254669a274af9e99a6ca3f3f1966c89fb0d5e8fdec578cb5cd1f9fd9c6197e25ec324d5e52cac5683cb0e87a9c9721eab1be4bb0c9f8feb7498a72fc4eb0db22c4a514e95a3425a7285db446a455d1d53d08f878ea5d1128cab55e1624d9465794e912b4498f6379866765887aef432b54742d2f58c85a4d338fa2c44d966c913b2935b9a3e24cd932c61abea62447543cad262c9d194d33487a8f53c7889b2caf47ef6294afb38a59590f1d4ad14e559865ba4c61b6430d6d8788d48aba3aa7a2e95aaf21e2d8decb1474be8649a671f4589c466a6338ea5699219c752b498b267e274bf2b4a595881294855542945da692f30cab0f51a296ba2e53b0f12661cac66a7a75232ad458c45690230c816c92f2dd0f1bc813fd9615a9aa5285b0c3310f25a7a4895a8b578458e66fd0d634ce3e3b))))))))
(br 159 (k 6 14 0x61d1c51d8649cec89a872f1597fa0aafa762fcaf978d52c49ea8e4a5475461e64a735319ab695347e1e48993a321e32ce6155a99aab2d749d49dcc94a3f4328e4bd93339aa1695) (br 149 (k 8 15 0x12f51c51ee251eba2c4b52fc9eabe6ac3171a3a5e32d9d5ceba9aa3e8715d4d55e6594e9317e32dfe9d88f90a6cafe5e21c6f11aa9a8d5e0d25889a4246f22cb54693aaf0af4689a3ea9d26950afa38de3da7620b5917f474d58608e358de87abccb29d2611acb08d49a8651abc5796264afccd4a9643d91ea997e6fa8e2fd0f438479bcbf43d8649824e122364aaf26c11a9357a8ccb4cc7fb7d2a631fe2550e4d86f23cd921d8649887659b418ca322d5e538ff22dbe1bc3366c23dcd86770a70875092253a2d7e4d92629cad658935789124c9d2b58681) (k 7 16 0xcecf525574cd19a274af426aa911539292297a2a4f553354b194834c55094c52f4a51fb49725a458ca51f334eb47023cd2488b325425552eaacca5194beba1ed652c6da2a6a5c95194bd9b390b752d4652d2616e4d956934ec8a8a74eabea65b4108d29d336ca52d676a96297c3c1b67a1b6ba268fa2153ac9)))))))))
(br 137
(br 129
(k 7 14 0x49d1f43d5f11eab937afa7e87adc639963553d263055bd1c5d96a528832ed561fd470b9a4ab22ecad9ea7294ccc98a52b51bd2c7a31467a6aa5b095ba3e87cbc27e94cb56e2b45953396a62b7978b751d8e2ccbb29cad609296697331d4fab85ccadaa8ad4e4a1aea8eb7415ab17)
(br 135 (k 6 13 0x29cbf21c932ec125576828aa9aab24a94a2ab71252755d4568347459025749536531526472105ba474f1952b94a622dccb1535b8d555d3d7316ea3a5ebf1272b8aa12bd) (br 130 (k 8 18 0x2fc9329c5b9972709ba4e53d4d2637906df0916a9be21643cbc37b7cab15658b544d8b19e8bab750826dbe609ab0b21687137232acb71aa5596e5caec55a0c5ba465a24b3f13cbf9fc49d839ead69ba46df2dc9e96e8f15348dbe4796e6511e278fe4dcb720dbe9b4989badd2f48c97d1c6712f46972bb65b1c458d924c49a556e284934088b2554e16ca71a42732d605496f94e5b98292a4c92b656611adf29c29cb74d8b7354c1448a756a04224ad4092e5b9b5764b4931be4e4cab1a8e4890773046a4dbe979aa6096e9b25e6a96e60d3d8f1722e9f860d1d5345c65a2f2f6397f2b) (br 133 (k 8 17 0x1465db7c6f97e119569065db7e5a8fa9c25b2750c51cbd3f2157e8f92712f4b90f2d12e5094a51a4ebf24e93272a69064255aa713d43aedbe17e53976df4be2a14e5db7d1f26cab6aaf4485be5f8df4be2a951274fc8f3057e8facc504bb96a2a2ba84cfc9fa4e8f26684cbc84c7daa109484ea33919485225dcf490a634d14e4d9724c452ab242d54ea3389b29d772d2ae93c55be27a96ce42965a7560b1c106bd0a4aa6df40aecb30a512c672edbe429aa60b1c6aa725195aa79699b17) (br 139 (k 5 9 0x2edbe3058e538bb4e555b283fce460a5f8564555948a731d7f2363e4be672d) (br 89 (k 2 3 0xb754d47) (br 94 (br 138 (k 3 6 0x575514b5414f547) (k 6 19 0xa48ad32cbf1392b56e5fdec8b31d3f324ac98f2b9ecbc9318eab063cf65f532da37e7a2733daea572918e9fa574718e5bc8cd5)) (k 5 10 0x2fca724c26f294fd6e5589c8abc2a4aa4cb4558bb5ba573d97849ade8e2355d4b646c7))))))))
(br 146
(br 135
(br 139 (k 7 13 0x16e5d98c3320d6b24d535cc13641ab46f579fe1a54123d6e2b48161d3c2044855e951dd1a464d9568b72ecc366a9c51a0a2b65e668794152f335022bca32ecdf30cc6182bb33cc336973365494152f4589323ca73642735d46d1a97a0aaf4acac368a12151a3e95a668931b48d1f46cab4cd3b88ce057354c933646d15e539be50a347d3352b37) (k 8 19 0x91986a31e5052fc2bd4943cbc9796d5367e26ea63fcc34be562b55d0c32dccfa0d34526835315aa6abb471965fa572f4d5160ba56abc42d24a699a3e97256b6461946cb47c7615acb5cd65524cd3651f2294928697986d932ca0c7c9e41455cbd350cf2de825368e4ae5e9aa2d1f2c837b02af52493364cb15ea49b2499962b56e8b47cc62e4a0aa62fcad97a8e61b649316e4697656946cb47cda3fc2bdff5351c57aca6ca932f4d450d9ea994da394d9a8bf4ac51b2e5e8b3bc845f56d3359ec19537f94b2a28a9b36733646828c1aa75d3365e5dcd554c4a55e499b265893364cb368659b25d1e8499b2659b49b5d196526a6228d26aa5e7d03bb3d232b8a32dccb29cd246494d24d9a98d997b366a54d1b25e9aaa65d3547d28e97a3497b349adb64295))
(br 132 (k 8 18 0x27b4737d4f1863dafca3cbc0daff4bd230a521c93578c91ed7e53caebaa486d9f853b2cab2fcfa324499932b9e826dfe5754797abca746a551f276354dfa389ad1d3bb397e4ad4f32d43644a3a869d907675d4bf7f8bf2872b97828e8db3a54a7a56a3c1465a9296cbe462fd2f4f5294fe3ec717e6f89d93b5268e99aa2b2a6b0511b7511a791656f8c95b96a5688f2b51b3d11a9e90648992950a3cdc97a9a924b5495153d5452995a8c4ad33bb92db2afdfe1825a94624d2eff12eaf15ab74dc55b12618fa56afe364a63eb3) (br 138 (k 6 13 0x97abd1f29a53547469aa2ab190cb2fe6e99aed4712151996c9a9acc5b48d11a98adb8990a55291925d52a4a44dd676716783518a2a355d90c5ca392225a912ee322ecb75ca52c7) (br 139 (br 130 (br 149 (k 5 11 0x46d57304af12d354c1679665d9fe63d6c5ca9264d1cd9) (k 8 19 0xa8acaaf2dcc331c56992b28c9244ad2ecb731eb69b0ee4d9475569e524b9364bbad95aa7091326e632437cff4994a5394647dccee2dc8f11f73448b0aeea5d25894e4c956896d6d36544d90ff5d9066495b5bd185bd1c4493656d6f162355d122890a72c906bb8c91698f7327264ab4ada6efe1fe64dcca3ab6771fe5791e89292c4a7264ab4ada6ece5955128eb2cb4692caaf16ed9a7accb9b029d9b2366b6a39794e45b92ed936836ae6bca735d26f7a3675a0ee44a9ed94ecfa2e4bb17347244b2ce5ad46921505395e5652373a29f392e4d93242cdb720592b1d6d47969395e4d9668814b5393255b37)) (k 7 14 0xc914e7d6356d23451ee6d7b36418c95e5454666e91864a9351515274ad9c2527795a9e4b66e1a4af2a2a3a6f674a56653cb34df222b4a8a527711a95baa8c4b56d4fd4157555232ad0b353d5b49b288dd745d9936d13b59ab6b629eb34dd5d2b68e3254935464ab63f210465295b8e251acd1f488a731e5612e52946b331d764655acd)) (br 140 (k 7 15 0x14e52a446fab454d359ba5e9faec90849a537759456d6e51d4c8d489355c52149f1a4a6aa54ca9a936556890a6a94cdd3f5dacc29a9dc84cd4beb694cac2b73f2cb2d58c5bdfd224a6aa0abd4d4d9ea533f4bd235d89797f5b4b52995b1c95aaa256cd5f48dad9455fd5594aca484348de3d99e40a44755fe7a95) (k 8 19 0x6694135566334c94ad2428aa3a8289c48f22cc95649732113d5f69294cd4a389fa544b68e9fa2d9e4eca497347638df1719c97264cfc6c9964e677352764e4b93259f2b13b594892e4cf192adc699aa69b321256c6a424ad1a950cd5f4a3aa32d4f6722dd72c79382be4267aaea598f2b97852913491e4c915ea883ba7b3f54692484f248563575332bd512a349bc8cb294a32acb75c96554c6964acc9595d236425266a9512a528909e6f2c4849d265095e3d936cb2dd72c77f93928e9b94e7fcac958cea7b374ae72c4a9e4ae9223cb75cb1e470514737d3f16d4acde4258d472fd272bc4d68e5b986df5984aa8245b3e5651d514a45b95644b123c992325474ad2b210a3ca4b94ad2b35167a49492e642a989a97e83a397366c5b20cbf958bf25c8f32cb7648972ac49a5a57a3e65a244912ec956acdff1b))))))
(br 143 (br 135 (k 6 11 0x1034244a69237d7358d43909234ee5681d14cd14f37cae3496212a90962a70a7559634f6aa833517a959ab15) (br 133 (k 8 13 0x5f56d2b49ca52bd1496095a6a856c25315e8df50cc13558e42531272b8a8e5db04ad356064e54129ea3a831b24ea38fa465494a54ec3b54b999249b7e433d3349e890abcbf50d572068b94190cbd5a29c4695b0917abea8f176a9494fcba987a19262b34351c9357a7f210ad2ed0649c5dbe45c9cb1d8345141a1a0690a2e336ae18e90a3d4118f179794916667c5c5399a97a2e84c0c5c5499cace3ab1d8231ca4c846798ec9ae62c6062c5671711743a962f56297c25aa2fc28f5552e8649c842fd7b3f28ea48a15d98352672c70794848741ae649c5dbe4856737e372d) (br 129 (k 7 15 0x1168ba125ab3c9b13aaf2ec41aac33cde12eaf458b10bb556d6a1bfc570bb2c6467b135b5b0ecf53858cb5554f61219f234be66cb1395854328e40cbc418b23a85295a8eb1968a733d9a24cab33c84abca79eb0491acaa388496aaf97858ce52f8bab497a428c8468b13dabc9b12e4798e7f95ab31554d642bb11e6092d58b3e2e19f173e8ff33e6625a5e8fa56ac54b4bc9555612d5) (k 8 18 0xb35c52b4844865a4867a9a9f46095a25487485aaa1a9c9096616656c854e50d2f3058f6b0c7304b396a569a91b90ccc334c7968355672d46d2f95aaaa2898ace6a2cd234ad55516521ab6b46d2f90d044d6366096663ad42c65a4e99a4b535484419235da57192465db65aa242a5962d556c5c4e95a52c42962a49615b5496f89765af44fee61aa24af56d215394bcc1a392e8ca34284c92c57a9f8b18b8b12fd66ada2859a2f995c4bd1ab490df8ba8e4adfe32e4767292a1dd45fc6fb3c8d63a2e1844b2356612c4e692c89848d5eac4919fea485e8da8d8b99f4b0c722cb3b8b0a3547b215916157a3fccf659e4bf0b8af5ad566924ce2f2f9698514795a54c2accbd0ad2ad1b9d99e1453ba38ad7fa5f494fe7b090d532d8e2372b4a89dcad7a598952c4a0a9658b552f8b852cb18ba42d524690a6acb46dff15)))) (br 140 (br 129 (k 8 15 0x53a1e95b3cb32acbb09e99ab5424a755dfe30e1e8bab44dd279096226e6cc5d2351a7a9ace49c94d4e54e4f46188153d344ce47399b884bfd332aa999772911e84cee864f4539174d4e4ad59adc9c95a5da565359aaa92a2872956d3313b659a8cf9eb04639fe42496a7a9a90f3feb649cc7a492b4f478bb66c5dd8d3943c4b5358ba6663a0e6e16f172acc722eff4d8b72bcc749c568bb8bbfd6648cc3365294ce56d5094b0e1e9398e4e52b4a50f49d9e25299cdc9cb3c9c95aa2c9e461dcc704090b4da2a6a96a7a56a9c9ba5691c25fecb) (br 135 (k 7 11 0x2fd674bc32d2b29e9a25e8b0b71de9b3b8a89ca7f0b1873ba2865c542e69a4eb65659ac84cd0cd24cd94a45d485c6abab0d966a1752e8da3eb1b352162a27515574cd90a544ec40ab456df49cd768a6684ed966b17) (k 8 18 0x33d5322b2f4cca2acaae897a755d9a8a72965895a60a5f5b25f3396c5c9ca5659c6c9985db1e2b2314d53896a46ad6f866cdd214ec32cdfbaac21f4b5a6b1a9124e9fd546fa125a8b5b2ab454d49484b2dc66e4f5299faed664b424f4d46eb696ace5602e93a3e99a42ac26ad8e6a90a0cbeafe66ac242a44a29ab2b4a8df32c53589585156f90a2d56e911be91a5e6a96ebb0df4beb637d2f94a5b2b63856e6e95b7d572aad5334ab9aab0cd42c2bfa6ed537d57b2cb62eff08f2fccf3fcee2fccf3fd2e17f4920cff438b3a9e3bb7ccf3fd4e2729fcf4cd4a833d0cbf4dd2f1aabb1be916382466ead28cc10ad6aa3660bfcc7598ad091ad98e4e4c79b93959cb4cd1214fd29a79be556b69bd162f0b))) (k 7 13 0x12329d3714e99b1c26f216794e48d8f050c782c9c4b60a90a8294a4eff37c22d9e9385e9f54f37dff1b26a82853af48b27ac733cff0ff30e7a6acbe5210eb3bfd574dcdf33e3696c246f8af23c8b31e5e678a3a5ec729d2708dd1d274bd16cf82c545690937c4551a58a9d2a1dd2724694abe9a902a7458c353c94a6a67986a781891b7c9aa8691a2a4991561a9d7b0f)))))))
  · exact (br 129
(br 130
(br 90 (k 7 14 0x8f2b428cbb9c91e56a3697c5c4e490dc53ea397751e564195a4e521475135253113f8ad0e5e1f51d2b44ea3a56dac98a5f334263e226ad9ecbb26d1b8badca39178d889c5c975182cc752b0f4835b88dc5d5709d20c8f285022cadc9756b3c28479204835b8b725d5a47abc4bd394de364bd314e5375b9394bcb79274d2351d25e7b27284c5532c7) (br 108 (k 6 13 0x29427d6652c5c4c92b37a8e9f85da66d627aa4cbe668492b20cb1a42bb14351e7a8aa428ec249ea93338f98b58d138badc84a2e20c9f475324e8baa7c7552897c7d7612f1f59b1c2650945d6ed7) (k 8 17 0x419aa6595a8d91f172422752184899ab6a49069b58d138badc1e49d243335b9168bcbc4ca128bb5c0b79bb66bbce62e2128a96f179fade16f173f84e676bba27174f91e1174e93345e2a26e42b723e5e48451e270922d2f2ee89c5d9e4849922a8ea43092422ed3b9cc5daea315197a364dd1729e89a6f2f2a2cb46e2a09b8fd778b93daea66a7a748da2a6d9c899a6a4de5e98a168ea37393c8ba93a3ccc446d394e91a46edb372ba8da9b1990899a6a8ece451d399ba3e8ec6c27cbb5867a8ea3690a729a8a5106b19bb2e12c72424bd3731d9656890a8e9bb54a32b4a3a6ecb4e52f9986bc85154593946ccb23699a433727e99a2a8ec7c1b4c742e3e9ba72a3cf612af)))
(br 140
(k 8 16 0x41956c127460a371514360cf44fd2750c7b60c7490a2a256cf35d82484bd4ac8ea5636b0515579768b182a2a2aa68c121581484fa4ea3a24e9fb04839ec4e97660d5c2dc6f274bb2ad82ff456ba534a2a2b5d4772a275153551dc392b474839ff2128e4adfe275aea313b4fd2b7f9aebbb5a64ae89097b556a8418f62bd76c19e9214f451e6b5d4e85b4dcbaa0ea1a768a2aed731c6dabebbaa71f2a7378a943514cb8eccc9e9675d4475469d1463c996bba285db2d070bb9e97a4f6caaab564228e6baaa55d4349ebac68d7556eb3d16289a7b1d60c5c1fe57ac73546c2dc999aa7c1ed278da0cbbae89f2ed2b4e9453fcaead2baa8a4d531c6a7ca2d8c41ed2608bb555c4a298290caca2aee9a13a5d90695add1b3062a14d93b053f14d60c7d175ac15baaced292f2b0cd527b493551d4baea8b0728a2e549aed0e3ab5)
(br 155
(br 90 (k 7 15 0x41d2b2aab6c8531155ae92b4ece4978852653e2c89f3a8a1a369727c8dadd1f2bc90a139b5691b4c5294854f47d09a392144d1faa91b44e57351132bd1b47e6b4d16e5796111a852654d4f89f484c1b88c14bd4d27eaa2756d5367208397ade5715) (br 85 (k 6 15 0x4bd4d0fe0f283214ad50e124e5090ff99a132b51adc5ba745bc7c56a5c1472f146cb7fa7c9ca42a2a4f0710920d2b5b9fec112197a0e455274850799a12af) (br 70 (k 4 9 0x6f27531424990aba0f099ea9a98a8a35e2a97) (k 8 19 0x639e46d162b687f3fd4656c24850aeadab72e89a2dcdaa687f2155ad90d731e129d0a2ce51b41e1299abc6d87d13e99425175b9ae5984fa726bc5565515350d74e62a9a9b43ea136d2424ed0b32e133d5349ea9a42a6aad5189f35d3a27315594aecd4aea136d29e8f9398b87583cf54d2749ea9aad609274849d0db3d93a50966ab93e5189f5b93965ac227e0f3d5344193e6bc544254f4f94f47e8eaa87d3a9af35638a2a43094cd5e97))))
(br 90
(br 175 (k 6 12 0x46d1315b53d439ca52a4c755d12f585438ed548eaaa94a929cd348fab623a9cd0eaaa789fab6b795a27152aaa4a4f45) (br 180 (k 7 12 0x2dab7a7e7fc4c9cd0d2b5244858d5691341d21a691350ebb552b6a7a2695a9223f4d31c44e7651e428f9899f96147d4d94c1c6396d2e54944d2bb7979584b93ecbeab1d23a47539aad14a798e2651b8f9ff15) (br 185 (k 6 12 0x46d290b94c591584fa526de41e871d0b6ab64244d434a557ae9314a45ca92a5d0d6b2432f3465cd863b55262a193941d29486aa5563b4d24285a368ea4f4523e639391fe63d0eaa4fd2f3fe2715) (br 195 (k 6 13 0x9792e60a371f44d2b1439caba4aec25356157662a491f52c6c89520d2b90cbc4851597a3f6b173613028a92b90d3442521b69218992152eb64ac1eaa938aecc549556fb1d) (br 190 (k 6 11 0x11f257155145160ea1c7447ace273134c68eab897a7913425157f898a8b476391d8f898c754d5160f4b) (br 200 (k 6 15 0x1472c2a4c749092184a528f8ad264c15bd17674ae94753cab90a97436245bd635760e8fdac90cbc83abb618ed5458e426cb1aba92f4a51b2bb1da5d348f88fc76aaa797641a2715) (br 205 (k 7 17 0x89a576d1318da178d26b5d47c486ba94a56256c14e489a5e8fab494d766b551074bc8f98e89a0f559ad34655134ed214d56f83a56a1a3e978d957662a48a3ac6a6a9698a8a9dc1d43287172c64595f2f2131faac748f91faaab6898b795c5527) (k 8 16 0x47d134251545d1d5149890789a3e2da4ac1d4d50e3a2434347e2aa2a5c2dc9759e9aae91a56a8a32eb3cbe3a5b489ab48992b1d5160eab24295898a2695db49ca8e95a75bd9a898a5289cd6ba4ad0bc694341caaa62a1a5735a6a3e16ba7a8e979098fdb48fa265cac22e663992c2a7ab6aa8b956e62a4e0d2b8e8a196eabb3cff4bc9c8b28ec7c5bcae2b4b1132560e94a562b63e84858e27071734327f2f8e9432731f4ae2a4768a41d0942c83ade9fa9e7fc4d294ad1f11fd491f5097241eaa4ad5bb093920f5d98c7455e3e63c5697af20eaa8a3cc52f5249093f89adaad91320d1797a9b558e8a5a7e99c7c8fcae2ba5))))))))
(k 6 11 0x25d5711399a12b74fd2f090db63b073fcb3a565b9674acb77f92b979314bd452da4c97b1d83a8ca791d8388fc1d2b84916af04ae1299c7d6e2ddfed9)))))
(br 108
(br 130
(br 156 (k 8 16 0xb334a2a92344e2a9911b4947a30a944ff524dd0748ec2b51414cb522c8e240892a5e91d84713e891d85495a91350d74236a52fcb51a6c23882d5a10d502308e325ae847a94a1a49b492b0aaae342acaf3892b5091b4d52f48d2bb0841c4d4325f2b26e91d76929d05dc4e5e13f179991795a2a579174fd632be4a4bcb32bc2652f258393f4ccaf2ec83d66473d13fd48b19173d5955d38865595815c55d5085595e710a39ea853ace96a2744d8f699196921ed5d5241f4f69992c744de368ea4283a2aaaa7b4d) (br 141 (k 7 16 0x1414844f8af2d52a5297f1dd15525891c5424dc4c9ab410e3214551a254a51768aa92a128e95a34bb6d28290e741b4b5b08b5a0895c96b2a892b90a2a7d1692368e41a2a25ebcc548fd2e5613f1f2bcb731d2f5dd34a4aa251c8fa7ebba69253edf44dd179593e41883526969d107a6a9690ad2132cea9a92e0569a4aa31d) (k 8 17 0xb71475064aa1a0e85a56a309d8f92f83a46af23a4693ac7286282a69b48d8fa46bb0b8aab4d2753d4763e9585dadc9789a2e534a6c953d83ccc9e93d8fa0e89a465366a50d4d8e899c1d37175b6aab1f90d444763e95a268392555446e349d13e6ba3b074ac97a76a1c2d2390d2ca6a86519aa83a4a474978b583db42d533a6a5e2d4fa8ba572590cfc2ed7e639ae5789ba6aa0a569985aabd7597a871f48c9faeb135b89ea57170b797c4d460c34755e14aaf5bc7c8fa6ec744d0b45d964aca0a2e9f6ac542ee2e2831f4dd2b4d52148d1713d99a5691d0d75247615b82ee7a8ec7cd74dc8eccd2b2ba525792d63b231470b9289f2dabeaba4eabc4fc5c4eaddaa0bb9ea3a3ec7d1342c284a58fa2685b1c5da568ec5d9709)))
(br 145
(k 8 17 0x9bc845dd05294c490cfd334e483a928da4e9885dd0c6bc1d294c4a0ce6ba4e6fa2ad7a35d2b4ed14295066b8d72ec5aaab394ceba2ecaf16b094fd3346caab5a28a839527e99d4d5a5ec945ad2524e35cbf9f927d2c5e725ad434e6429995e0972fca18bce63e7f899ab4a149d474e60f3d1399384fe6ead275278489ba57097fa3e8dcd4929fe2b665d0c4d5845ac95715548fa36a1a344c93640942196af4692536cf4bd5d85d8b33d2f67255cbd4dd172de56142b701dcfa49e7a46a5cbb31d4a5f88d5796ec16bc54979825e686614b59c85b98e2574960997432966dc9612515395454949636988af31d3946d278389fa966397b39456271d)
(br 95
(br 170
(k 7 14 0x12128d5a5ec952f27e5db553511a2269bcbd2529a9e91ac12de3f1551489a8690c7492925354b78fa570915e2bca3a58bd63a7e496122428da289917aa38ac2c4f5358fa168988d2f68a304bb2be2aff)
(br 155
(k 7 11 0x57aacdb26a46949485258ea8a4d54d4ad1d4e62b1b11d355159c9158d92b4553946cd5aba5f13056a4f1b4e64a234bda29394acd78ac2c4e53f5192e4bd393058e28b39474a2a72a0c5637172ae35e2a57a4eff)
(br 165
(k 6 12 0x1253551d1826a96f1523aa292753c5ba831f4ed2f8ac6c30cb725e7e2b4a3304b76b851a4d8e24a43d1d5f2acc30bd92d4d1b93c4c25cc735d4f15a6bc9d2f9294749e8a8ac2c8fa2647d4344e2aff)
(br 180 (k 5 11 0x11513955d3b50e2aa2c6c8da2a8ec4d0b22aff23e89a7abc8ad4f53f5369341) (br 185 (k 6 11 0x2bcc722f57545451832f51592aae97c9c93a9b3f1158fa7e93a2f1b17b5ad1b8b92585ce449d1b42d399291350c9cc962a24f1346d09575159a9134bd1713f15287099ea8b41) (br 190 (k 7 15 0x1358ac7d3f49c24f535d963bda862c6abce6d6ad863c95318dc5c1ae63ce64aaea4e94a129fa8a8ac2c4a6aea8a7e8aa3a8dc4cff23644d1f46d3f92a7aaea9a7f92785a8a2ed7127a8fa7c92a3ed78a93d8492544e7341) (br 195 (k 7 15 0x24a97a9a8ec9d5155c84d153f23a6aa8aa6c6c1bf1e236bb27cd7ac92b27db625d6e7fc542daceabb254754d4556a50ce447d1b4e50b27e90db59d272bd5364a84aba534bd5762a44d1713f154267a1395ec95315768b41) (br 200 (k 6 12 0x4f64b274a5315454d4753f0515697a8e9aaa6c6c9ea52a68b2b893d4f9068ec541cd0b29b2792a12ae91324f17287099e850aec9f4962b41) (br 205 (k 6 13 0x25e3fd8d6f2bcc714d8aa767fd5d5151492a9b2726289a4b1b11d4d54d4556a45d0b50ce489a1255d274e64aae8bcc867a2273d2f55d4e62a235315768a42e9b41) (br 210 (k 6 12 0x35489a3725514a2c244967a8ea52a6a8b1524a8ea7a8a91532ce449d574853992a12b2aba9e94d4f62a2f5254c68b41) (k 8 18 0xc6a3b15424a6c6c2dcd58a91742e722656b30d178d94328b1b84a8484a4e45d2747d138eaba2351d8aa6a4768a23e9cc551da69feb511b42d392429cdb59d2f54d92a12ae9094c525a289ca4f134255d9a92145ca1c267a27a8fa7d7123e92aec5ba4ad74e62b4118d4762a849458d85bc55454fd3922f1b23709509254c45b63c8a915792cd0b11f4e62a8ed34ff5af0c9aa3a4a51d4962aa8a8a5852f4964e515258d88e9429ec5d0b9c893c4d1742d4528b390b750e7a9297a9cc55090bd92a6a8ac6e83b9262a8a8a8491d8d88bc550929b1b468ca9c884ea58516446a8aa6d8489de5315a90b3fc7fd6db568c8da877f15353edaada564d27a95237135089ca3685939b6b3a5ea9b254255d11aa6abb15262aed1424ead89a12aea2b350bb27e2aa89799094384cf683af)))))))))))
(br 85 (k 7 13 0x55d6ea19973d15b2528213e87a5a4e2be6e2352e2833d1354d2f56e6bc549c8db84c7447c8327d5e15a8b2bdaf0b24eb5aae22e5e9b99325e92c9c5064f6324eb5d2d33036a94a1266825aaec9fa6e93a5ca35bc4c4de3e898cb4fd274bd134867aa6a8a32c5195e4ba7c89982bb35e2aff) (br 90 (br 170 (k 6 13 0x475134bcaf42c9ca42998510842d13e7515e692655aaea9aa28a2d2c9b9c52b4c1536433f242af8ec1c8a976a68fa56a6aff) (br 155 (k 7 16 0x28c8ec56364852f28e2e25f1d4d626b723a568ad4754d255454b8b726cb33fc1c46d33425214a451a531d83a56978a38aa1659d5913a954be2e36e3e9f04fd2c95485454be0e8aa3e85abc85a4e9aa9a27e2aff) (br 175 (k 5 8 0x24e9c939516daa6c953545444d3f5b93e978aec951d839ff4b) (k 8 19 0x24ea6c95354544fa2e7fa0c5364a9aa2a9723e44d455b93e979fe4e52715a28d3e9cc9498c760f4b2ba98a6aa691b49d4d92a2a2dc9f4bc93939929318ec1cffa5e6c89893a96ad1f59d20f4d5764a24a93c1d134563b91117236dadeb5aceaba2dcaf4bd0722697851a4f4152559d6b9ade8a3b6ab55d92852e4a4971ab8a73073fe9a5355d5b62a41d1544e3b8709c9f4990d24cab64aa6abaa29153fe6a2dc9f04cab49f92a3b073fe977d1274e49cdf59d2436d9291aaea9a41d25a29138a89749d132dc938af2dc9f92827cbf6d495138ec1cffa5dcc3fe268aacaae915a6a0e41d49a290749e3b69)))) (br 155 (br 70 (k 5 8 0x4255e569bc4545c990754749d6091d534d527a3d2155a42c9b354ad32d5e97) (k 8 18 0x5ac94a2e89a3ecb1fedb22aa2c2c85a3e8990744e3a8ada4529324e917494993055a4ce8e6b9455754d9cd0427b214551f44d0b3e889294c1264752155a29657a7ea2c1d33455138ed545291d1d4a5229592b45223a1fc9ab72b5322568dadca58b883abd86a107d475124289f3051d4e9ae41d1f44d0b45d5a30cad5094415d1ea82599c8b728caf8e87d1b51d3a86d9330744d0b45d5a3fcc36b852c249915e6bb0d425b0995b9864e44fc9d19d6f1d1179ea3a9aab47535d2e5e9944f6269aa3a8f9fe85a2e2bca38a91d41e1216b30d4790890dad4d51e9699a770713b83c9c9dc5483bfd1724e8ac2c0f45299555505159c8ad51d1d83c4d2e6f04ecac3f8de8fa5f1d35d6e1b55e52815f2149e0e92c748e8da7535d2e5e9e412699115171bd6e52909579862dcc327d3b42c5bbfd1711528e727fc4d2e83)) (k 6 11 0x20e5367284d142ab3989a3684cd498aba83a5647d0744c5563f334d52b84a2e44d0793cf44bd279e8978f2bb35e3e89a7315)))))))
(br 132
(br 90
(br 142 (k 8 14 0x525154cd815bcdc236b79babc05e2dac7259f84fd7951e931b9bafc8289adcca3d253b9bb3c33c9fa93378dcac29292d2e56a193f1e66e525611e54391c9c5245f9b7614a5825682cd54aadc4c0db4ccb02b6a7f2913ba5ade93a67612c693a97499296736d4b9cc7c8f96147c51a7f4927329293454866e5252126f3982831cbb5f96343486ab170a5d6eaa52d1fb684a49f5504f47e976d1ed2a58d6f5144ed66d29454eec74b9294baf8af52c57ceca147e4628450ac49503d49d5b579429dd2c57c866f07) (br 86 (k 7 14 0x8dcdd4f3fd4341d2127713352508a157db458e6ea7a56a1de414260cde3691a87490fa368631b4821c849d1a4fafc9ba8c91c4cd22fa55d2ca4a6abaa266948d8d2c9214cc9483a42898755f4ab2142090a8d10b51a265f9a45fa429992d545b851976bf2bc8da268fb3c17f499c9771734867c6d430ea2c96f59034d2561beaeac6ce491cd54305) (k 8 17 0x16e83a54208a21eceab109e6a5359c8838a9e49c851cde8a4e66a5d5154d60aa110628cb13ab0429691d5e4a17325e4b57aa844d0baa92741d0ba5c96ca27e3e182b9904391245191e58a564f944790b9a834b49a726913f1fb691f27c45d139c93e95a3f7d8a8c7272b11a60a7d0919ff2b27cbb9292b5652905252ef2b9a925dd16da2c2a292b91c95075a541c6842d59c0a8acc84164579b68595273b2558492a934313e5cd1f27edb071476242c4ea4c8b24fa5c95afac4e056f2ee4a0752645927d2f255bd4183e36aa1a4995b543256c18a85d9e46931a92a6457a2ea324b4382a348da8663a0e7fa4628e2e9088da7291d2483a85799a84ccd6ca2c26928499304676c214ce62a2656150c9ba86898639a499a4ce49ce360a9d)))
(br 96
(br 95 (br 87 (k 6 14 0x35d4b92aaa9b9158fa3448d1b46c7446cf419cd7469b435d554551a8ea7a9511a9ea941c51d468ba4394a2c92536ab44a5415153d4751b2b51a69) (k 7 19 0x1f53d1b4952b51d26ea58ad574a5254990824c9f53d35545476d212cd713748e4a8eab4834686d25c41a3459a54a212e63a0cd727a46ab6822b44bc5c8bcac20d1a25c8cffaaa4c9b84b23a592ee3620cd72ed2b919fe770a31dc932ad1a368e23e88da4c41a8d554948d4755a691475552b35d392ee7a235255555a4958d31d434e63b1f)) (k 8 18 0x93abcc70bb7fa4e8b8b1474ad8384992aaf6b8af24a8349d15474d763a349ba2e63a4e2d64760eaf31d1a6f13a6aa6a569944ce6e32d8e254851f49d2885893a579aad74551d2b48e8ce6b8634748556cdd1a2db35595454f4ca1af372928fc74d5595452173db485d9aa8aa34ad47428e3a9c9ae568b337af86b2bc57a6c8b99e57b2c6395eabcec35ca52ed1a3ea3a4951d56c8eaa24d1f22aa2a6690abc8532c9d95e4763e65c8e9645432e7a9a9398acdd45a0a5c8991d8f89bc4d0b678a55793d274498d2429968f842d543490a8d92ab45794b2bedb1d8392b15b25515152edfeab))
(br 99 (k 8 16 0x2c49d27d0728cb31262d936b707527d4a51b2cd71074ce6e9490732c65a0f379e9392ecd78a96d49d074f483a766a2c63a2528f91f9bcf5351542d5b44d2351daaa842c63a3a89d5d9ae2649b2ecaf275064746d2754215e529332541d1b231334d5154750b48e722734755d3f28e8e9499ccdcb19768ac7e3602aa3d26b126c9f2bcbb0af8da26a32dc3a93e46976a51758fa16abb322ec61b6a664a4f4589465789f4f54b370a52c67a3ea3b1f65c14474f23093b11d589765794b234dd0b49c91c4e4a20cbb1b4529f45d925455451e5323da344dd254c91f1d8d8a1a37171269f2724fc2d46bf) (br 62 (k 0 0 0x0) (br 81 (k 6 10 0x45514379bc6c8da3b0720e4ea3aab1fe8dafc26e92b3e365f9af050772857e5584fc5cb735e0abb) (br 78 (k 7 12 0x8f9feab1ae8ba767fa268fc8c4f96e6bc1441ae29ca3a6b95a0b79b99e8fc6d07508d54693741d1f918d54e46b93e4852321c958ec1d5623ea4b548f1aaad2928ac2c85ce42de6e52551485158fc6e0aaf) (br 75 (k 7 13 0x2dad290c7c7715aa122e4fb2c9191a56a144f9ae9c96250937525271399bc6cff2b290c1eba0ea791ae4fcdc92a6e6126e8fa146ba3c5dc6c3a9ae4fc1d1a515332db218e89baaa47a830720eb712a50a16cb9e87141446e0a149b44494a2e88727c46e0a89368711bc5d468f4494da5917ea12155aaf) (k 8 17 0x2dd1d1aa8d0aaad09b27c8f50d1b46a3a2ac8f3fcb71aa929555b1f11a7723b6511d4f431ab57e7fcec294ad82b2c4767256a3665a845595a8513749eba8e88f26e5552a90b5442aba6b96d8ec1d1b4695a2728391f3d4745b9968396f919b4ad23a3691a56a1542112c8d2d21284b157483aaaa0cf483c7421e469b91f6a89535d1d83a355646d5d2b53d12b27cbb4756e13d48549959b51d65a360bb3ca34369859d5f5aa2246d09e45906369c4a156c7c5b8ad6aa2a8da16cf15a2357d574ad6aa72354ad85b5e0a106234b142d276b9768ec953913f3fd1b49c90c7d3728aaa8ff7d468248fe8d1b549ae927139368e21b4f36d4ab541cc6f468fe419166194a478ba20a9322c1cd26439a4da2c893c951d1b51250ab57eaf))))))))
(br 138
(br 99 (br 142 (k 6 12 0x4ed3230a665acdc4fd965ea772326f2716a2f57eafa0b171965095e5ea4f3d2369c91b17f2f4e676285056597b1325eb0a869c93744d2e508975a97e5456132e0b1f) (br 107 (k 6 12 0x2868c95e12645a94bd2ecaf92a3c4792624c772151f4b8de418934d95e0ee8f95ea55fb042fc852862ea3) (k 8 17 0x9d8a5afc6ccf2ba5eadaa78834dcbf89cbc494de1328d194a12d66e5fc2c5096a5fa0b1716d5a942606324bc7c4ba0a142b7294bf4962685a2f7127e8f88ca0a5fc4e5e274bd8d92f32d1b496164162fa909dcdc2f66e8ccbe362dccb4963e32d57858bf4162e2dca322ecb496e39b0976596e92882cfc8b8991f53d258d889cbd1b496168be3497a6e1023ead49da7a972863e15f374bca1919874ce2e0fa2691a990b789a174d4945e97e492144c96eb54fd5444cd4e0483498ee8f9056588313250a7eda2849917ec19e8b55053d4148327d3a0b250d553da68a15ece42fe46284b5414bf0856597b239792550d3913b8ca9f2f8d8bd4ec8dc8e4e22c4e90a5fa652509d4c90a4794d2756eb58f8275399ea43232d48fafc8fc162ebb))) (br 96 (k 8 18 0x1473723b1749c4b19c8335cff12667a2e45e7217f1b42d2345cb79591922d2b14a5b94645a4dae2fcb735d77571173fd6a690b52ad45679ae7f84ba468daba4eadcbb45cff35eae8509746c7328c91a369a8de772164de2e5b5f93745d2b49d0b46d9e1231dd0b4ba4e99976a524685a6ca36b8a528c51afd3324a27632bb7fcec2ac8cccd27132288f2388babbce95550519188d217e8c9febb4ac52972d7468b72ccd71fe9baaca0a42bf4669a1339ec8ca0c653a12f4b5ac5fd7c2ee4a45a9f2323737b68a6d548d274a6ce49c9fe594ad6a17e7f45c91cccb093fb6ad63b1f2325f9565c8932056a3489cad4ab428e210e93a0c8f9fe6711f46d1629aec9799e5161651b5d1a35d5505b46d1a2eaeeba234b913b1031f42d1a1e8c440e74699e93b16a99c7d1b8eabc8fa3685841cdd414659e246978b9fecb) (br 87 (k 7 15 0x48cbf1967f8bf92a4e95a36530b78f91f5363295a4e9291f465254294f4fd9632dfe6f11e6a9968d93e8b16d4e5258fa36c323697aba4853e9ca3a1029d24c8327d394744f93a8ec7c8da3b2713eff48d6e4dc9ba4aabadc8d24c9b8ef0b49c5b91a4fbfd4625e5b91b49cb725cad394751eb5) (br 81 (k 7 12 0x1574949927c4ca661965ec664aff2fcd746c95a4a5fc5c2373725d9e46d5b555258b9fe938ff13e9320a69ab91749cff11b25d6e7fa2e46abb57429374bd2b42c95a6f1749c49afc4a4bb4fc7992a86ff9d846d138e906cf1264cafc9593955e262ee36b73fd42b5) (br 78 (k 6 13 0x61973204851dcde45b542f438a26b6a9f1f378b6c7d8647d32b71198fa7c91a0b171328bbfc97a6e93a2e0998da7d2745d2e27d1e7f8bb2728ea84aba4c5d93e8cc7d6eb5) (k 8 19 0x1dd9e8b03fcdd5767c6c95a3b2745c33d1baba7e33cee8ba4e8f11f8d841c6d2646d3e13eaea3b1b50845a4f4d4748fa3532bf3fc9384fcfd2713e466571b8f93f0fa508a1a693231ad4d353eaec6ca6abb27abadc5aaae3b90e0a11769a1b5519ea3b1f05da6aba47e7b5724a4cb2c37a4abd11b9196b4f5b87714b226ab8f91f91a36b79f88c8eea1264a548c50af64e2844d933052d48290a5aa7e2e2cca527c5baac4c91e658dea145c47a4e45e4a5bad5fe26c55a3cb7157439126aa9444c3d1e4855ba85ae2aca527c6d2d42ccb5475325296c4f9663554a5a9dc2d65e45e36a15faec27e365367246a3a46d394748d4c91d4789f4749313ea15b8993553906d9ea9a46a3b1f2324954346d1a5569a2ea3a850bf49d176a91e45e36770715b91d8da8448c4fc162e5bb2d7697))))))
(br 141
(br 96 (k 8 15 0x2dd1d26aa8a429ca8a5b8cf2dcaf4ee3b0713992c2d2b22e474adbe91d2b6d21d44b95ead22e8393b1c95f1d5a8ad3285ac74754acf20fe97c5d0b2bd0615b2520d2b5348395e43c751b3715a2b53914989cd55d535455ad0436cb75ad4749925ab94755d2f4dcc79d8a0cd5258f8ae95a41a6f2509dc968f45858a0c94d510e9dc748ed7e2ebf057a7665c753924a5aab60e5749cd162f230ae8fa4ed1d2f47e6a18f4749e4a28eaf2dd27a28cf10a938ca41d348d27656187a3907451331074a51b251f43ecd68f5d3a91f2757719) (br 90 (k 8 15 0x90c15255ba968cc7c9749c3b8db8f8772851f4fafca0a4611a4e9dd492852b8293b2163b1715d2350a20c7b0a14fa5d272329ba16c65344fc14b2494610ac9ba14ce10a3e91a9f3a9171264ba2e8f1327516418499a587a4ba7c26461a587a6710625d3eb726a09f8cafaafa4757928ca85a38c296598a76a4d149ba9e9da26a4c1418479264afb6a922927b5b6bb259c827cdb3d91e5bc7c1b69a1e87b4684cc14795153b190695b90a92c4d175d9375a408c654c8f73b0f65b9a4771654966e91a1432a62d7adaa11374960aa19058bd242dd2383abe3ac7) (br 87 (k 5 12 0x929851aa697b4727d1d10650ce4496328508330a724fa3a9d23e5f85fc852551632bb) (br 99 (k 7 19 0x9fa2c64a8cc427d065dc1491aa282c7448d2e2929d82882a47172648b9b5421f513475355fce423a2691a3cb2d3b24cbdae9234668a31a616055d534bdba88d2fcb124c9727c4a0954517b751883c9f48d474bd1e88fb0ac8c144697a9aa3b3748c5ea9b192489f474bd2a84fa3ab92dcbb47cbd4ec844ea6a45d0b2e68a3f91d4d6464dd4257423d16309334528a908fb4d13e5dc963285) (k 5 10 0xa105bc8479829429cc7d271218292591c5c2b642bf)))))
(br 144 (br 93 (k 6 9 0x16a5fc4d2347417b3d8c97e91c5c6593a2647932cb72763e91c142fd4b13b197fa4647ccb89a3a11a9e93b1948e2ec1) (br 90 (k 8 14 0x83928ef554e42bd47226834e4bb5d1571ec4790689db64a828af47d0583a348988ca14429f44ca353e9c90544d074d27241a744dd0552c7783a4e8ba729d89ba5e91c1d2757c74aaa569c9195cd4b55539ae849a3e57acb5522f370b34156833caf47d5aa3a730710a9dc4c5549daec666a4647f8b6ae7134aeaa5552b8cc969a1574968e2af07466aa9cd748397241a576d5368a2db0745c83a6693a57654ee3ac1) (br 87 (k 6 11 0x8cc2c27ccb41d1f48d1a41d1f42d3b050c206192a3546bf24655899a4e91cf4aba835d536328e91929b411145057e51cd74ae332585846a9b474acad4cdfec1) (br 81 (k 7 14 0x10713e6b8cf41c646593a3b92685c14308ee07da39270b1557abf1475f95647a0e7fa2e227371ff4b2ae7635c41a573b8c89311749cdc8ba3abf13b19b291712513a9922e262ae0e859198ba4eae22ebf474ab41cee1feab11a3690695c6596c1) (k 8 17 0x1354955a157a5ab6ab0720f1d19f0b12556bfc1565bcfd274cc8d15667d5c2e5474ba66cb83a3e4fd3349e268bcdc25c9b274b72ce8e2ccea13a972c4b76b9274ce57191452b56d4d6ae1ce764751723cff65c8c9391347d1d4651711a409325896e9722e4b93c6d22691aca8ea2e7f1fe5b9cd2636c458e60711655a4c96f414663f271f88b5747311742d5a8ea5cb616697127279d917474ff3bafc65a76aba6a13ecb8ba3e9391d1d49f8391f1272751e67a5e8fa0c46a7c4b9364e93e3c97ad78c87535c834d51d9188ea643ea3a46a7c9b23eb716e7916e9d828c14e4498ee8f8aa990608f48d4956297132612f45ea7d7ec7))))) (k 7 12 0x15d11d5d49d60a87454f4274b51ae9db0632a093991c5c60c7c4e4aba3ec19e9192d5414e4bd92c4c161a5ad4a116a6093b1948e3a2d4c14e523504ea0db4bd824ec643d9b7236bc1c92a7a16b259c891b045fc95af0b)))))))
  · exact (br 150
(br 139
(br 129 (k 7 17 0x8fb6ccf2425881bd4b1ee2447dd4b126485519312cd3f5d8b3669494fd4b2cb0f608a5ca51f26ea9a9765b0b2c6093f65836966a325cc16798e14663b3d77bf96547ec2d519e60b16b3ac26b9459f9139d93d9b93b1af6ba3b7c52eee6a94f44d595552754c60d2eca52cdb44e5235cbb2b45798e5999e9115e6f9846598e67a74c2b82b8902b59e8b8b824097a27cf5675649bd2e8e4f5594d59b11) (k 8 16 0x1bf3110251b053f1651b33111ac14fccf2ee60a6e5e99f4b51841d5d11494991619f98267d2d262773f5dd3133ca5b04306963c8eecda9b2c6f98e106cb2fd674dd76b316560aee37e624c68e67828e8e516ca35ace0b27958b7cbf335668fcac31ec2525476f94792a2253c929456fd94d94f45ad676fd1e7651d29b186c99b1118ecb1479bace95b7e96db01fcc7368ad3553a3ccf5be1759eb7d6a13e6aa62df5d98218e5daaebf989aacf59a27aa7a96b1a926fabaabb1caeaf488ad6db6c82ecad20c97abac6afa569aa6ea5b7c98b66ca52d4f55e5313))
(br 111
(br 89
(k 8 15 0x7565ad650db69393531d3f9d93b81d542869f6d8f68186da7e7613a9f65d8c4949926e4ba7c93d0db629aa1acf3b32d6b81d1c4b9479ba92898a3cde0665ab49787729c9728eb8cdc51f87276dad626edb89819ad6cb1ee068312e93a7a65d8d595155bcae9d6c62dc9749d3e242347216d98e81a934f27b4303d26c8f67a3c6c9a8c729d37908834dd67106a70b641b1e262768d20d96b585aacea749d3744db657d2f2cf4749e36bb16eb38a344c3793663c84b11549398ec110689a74585255194e4dd363553a7909f2b49b6d96749d4689a42b5b294932c6394e5b196a49942c64aa499632d493291c9acdc4dcf2ac9625ae42b39bc9094637a6a6393a3c99a8318e5385792a6e93ad68f2b)
(br 109
(br 75 (k 7 11 0x92d0c5f24a9b61c52e864da0c979061d4ad32485a5e83a1a9c1274b40ccfd0e8e4f91551d921dc9327a94b0a8aa7ea70d66c9069fa7ec619e7726c8387cdca7ab2a492f2074faaae2b186d2d592214c726ca127cad2f50658cb8a1eb1ab4c12f46b13) (br 96 (k 5 12 0x11361c7f4f932574399368113c851855a1b56244cad24d768d10f4d9325d9e44ad3751d36b5) (br 103 (k 6 10 0x2c4a1669923092b51cf2a71365893253ae42848d51ab414d3d15a87102a15394743c8d1ed2629c43d3d374ad46b5) (br 138 (k 5 9 0x2f4819039da9ca6a6a9fabe8da771327aa3a77371354f55da3aaa574bd1b4812159343) (br 152 (k 6 12 0x2ed5a27c4fa69855c62221c4e2b475284791a8589465dd374d9b48644d034dd273dd942d4c7a1a3631ca79fa970b0b55697664aab3d085dcd03a6a8747) (br 61 (k 5 11 0x4f5034aca5c2d2913651889a055d4854e2ce2bcad1b4bd4b859b2b79134de534d) (k 7 19 0x13d2970b4a425f7365d1c16a5197620d7250d952951d3e26e93d956f51cae13650d95474691320e5e44d678593d2cf0b4a495acf479f841a8c9b19c89d9c7749f26534a6cac4a547a6cdc53572cb14d4fc4cb1c29472e290ac2a39b244ede85937c3d36ee2ecad44d37226c69654d6e256d36d26d)))))))
(br 129 (br 101 (k 7 17 0x42cc729c9ecdc2bcc39066372d8366c4b4693f454c14f9434fe164fcf7a90a1264752153e3b8fe3d9311ed1533d062b4c12c5365788527cc92354e3d01b539724e8fe578d7519154f8a727e1e29c9f2d89f328a32bcde4c51533c7b26542484af29d9227ccd4195c35d9733e8689a369fb0ea594352d4e594a6c553d9b841d0d6357d1b52d8f75) (br 77 (k 7 13 0xb94dc3fa0ca70c23693fa59829e86b9b4c71fd0f3c8972dca78986d588a3a1697216c10eb31908f495a9ea1889b05314553f46d111eea42c46b9af563f8a1a772953b1ac19314fede1931328cb18a9659e863d0cd785dd44f49ec84b1538be5953d898a79e5078f) (br 73 (k 7 13 0x69226b13542f9ae47a6ea3847c4c3bcde764b26e35d0f8990635c9f23c83c596c63ace6ba6e9fa8e14657cdc5f29ca1266764a53bc59ac6b93e4dd067b1151ecc161c975390629d4920daf0b11e2b6271b) (br 61 (k 5 10 0x4ec36c4c9f4dd2b42c5be96cda368585396eb3b3d315350b95a6e83) (k 8 19 0x7f5bccf29d2b262bb8af8d96595a167913e5799e4f10b67a2acd19e25f4619f3b60d8b2d8d714c8f20c9628e5b1aea392ed651c891134d4fccf95829e86834ae16a3097274ad3353e6793757897538a76384de8e9fa8633caaab3474569e33ebeb786333c6fb3cec0b96bacfab44d3768e76e5a864b14f8308aead6f9db078b2769fa86b3a8e3b94f6b29a98a7e67cac41a570b519ac8da569b89bceca1a7ec1a770b27e44cad4673))))) (br 94 (k 7 13 0x14d4c53f226526969fc2c4853f496273b0b789c6c2432b42d06498794862644ca72f9139f8a74dc6ca7a88c4e621431342d1b8aaeca6a628aa7e27ed64dd2526f135d85396741d0c9fc4e16217315a489a6f3f95a8c95a421e4486ca1e68e6d17c97acba949e9a28e94a17a9216948f48949e7e42d474f53f0b13cc86621634344d1b26f3f615714d62acb) (k 8 18 0xa1a76cb1469ec4ca5b0e4bc2c2ecd98991351e368589320d960a365ced0b46c53d5752e9a9892e52d3f858b3ced4b53c834fede9ec4d3f212164ba2646d1390d248d965142cb20ca316a50aec3d9831b11b89a5d3f35083b98d98980c244996a321eb1c4d4b4869a534f650e6260d94b394e6bc2c13a62608a342e7f474fcac484834fa3685835e168da7e56770e6c184ba9d263d94629cd728c29dae51cec7343c87a6e2629a98d2d8b4191350c29e16a31ec839586ba8e9b42e361069f22641a849926c4fa8c95a1e4fac48a8f6a70f253b059635f6742d474a4d924228db204b1e40a4e26d21206d2891b23658f49d13851425186942cd54497c41926519ec9da1642e5642d3d89cfc399064990b4f56589cc43672f8989fa1f134f4a34d6768dc5576c7)))))
(br 146
(br 94 (k 6 14 0x51d3f1134ed960f2a36dc552116126c85a68db8ac6c36c72527b29b69ab78bb46c9785889adf4d42d129e94d28c48add4a60449286afa462a276a1923154ad479fb1caf) (br 99 (k 8 19 0x48495ae6a19aa9795d21ebb49ecb4d171666bae4c4c242bb694b3c9e9b8d032d771b12bb2afb273369ab301772159ecb4d9da561aa65c851189dbcb792ec096f17195aae97a8f5d2ec972864bd53b1a8b0f2871b17e242a53396acda6890a3695d35670b29aa2aae8da5ea19715255d2bb992377fa3b1a226a1c2ede46d1353d43b2ddc8da562272b4eede43d1b8591ba3b3c25ccd8da4e5999f3d153a39139ecfcac98124502534a9aeb591434fd4757d2389584ace06ba57561cc859afcd732cdb2ae97a7e9ec4ee315) (k 8 16 0x8ab2d4706596e6b99f1b12e679af0b44d822fd5e46d6332d1328f4d2a6b19969f4fd765353f4f577668cd42cef2117728f6f2bcb58d8c150e1e182bb27e16535774fd9a67cacc995e658cb25d1312b13658d1d7f1b2570b49d820b129d1a558f237b2cbb19695c2c9fcf59a26d612c45c59a60b2e2a4fc95a168db359eb30b2b32a4e35b15150ba688f0da852644dcf2a30acd75995c50a23532264aea4e36a3546b58aa420ae5194b4f6a52742d474fd150a349e9a9ba16a394767a7e1ae89a14a38aad61e042986baa6c6d2135aae91b2ed5d566436514987c2c566bb1560887cad2f46d3750ca6abab8859cc85a588c142d1c90ae33d2e222c559adb)))
(br 167
(br 90 (k 7 14 0x1068f9724454e3ba8f032cc59a2644cb3609214d53240d0f3362297b1cb72628a8f6889114d5324465e4ad135baec4ae363b88da22bb638c750d134ad3759afc4dc88a0e069598e5591158d2b40d76d710350d5a28c7b25d774c4b38d8814d5b588a5e31ebac6c88c0d0f3657231a87b0e97a5d7759c9ea5ec7898d912e20576ad4bd11539113047b4be6edb) (br 76 (k 7 16 0xc12cccd256c70cb2e5a52d2d2a9b9159e3659e8697969554c6b22aea8b1b0bf4f9aabbd352f9092131d0f1b70340867c6d7f5a57712bc4aef4d18ed54be924452f9ad1c5d9666da964b949236959b72163a6a18f2152cdb2c60636ccb4d59b1f2ba1475dc6d579088dd75491478daaf214fd8e574abc859b3d27e8188d976aaa8e87b1d3f2b303ae8b1dd52f3035915981d866b15) (br 55 (k 8 16 0x177214fc9f94f4b659ae9f2f427ecb9db1cb321e26f4b2eccd31d0f5194d49966db27e8ad8c31e2a4b95a1aac736e1e8889a9b72933d15668db6cc4c2cd8e4b8db668cb35e1f430bb31c615754b44db21766b9b6b3a276587cac43d474ad8e599b653451a74b32ecd7568a75253750d820cd8a9211e4cd56577a3a3e28c91122c7256aeb06cb4d0bbb2d84a6abe2c53d33477a39af6b658c72cccf16b50e8e3b9ae2858ecb6a86daeab3ab2a5a2765335474f62303) (br 48 (k 6 11 0x11329d1527c5195628d9e5983b966a34f54f03088982db26ecb3560612edb35e36222db35c4fa9e1ebb0a7a3888a9e7a8a99e29d7ecd14e236ad226c144488a9db6d9) (br 41 (k 7 13 0x4fd1f17a4bd8e67c4c8ab06b2d4c67d0c5ececb299a67a8f2b2cc63b6c0f74d5cd4b43d9619e59a8e868889743d830306399adb18f034accf23646d4d2b51181a5667dfd0629a67ad2bac6d4b1829ec0d2ba48db2acbb2ccb71463da5e6096ec733d722369796e60b1cdb33e267d) (br 34 (k 7 12 0x59b0444d8266b6c28db6d913e304a36daecb722a4dc77609b241b5c28e068a9665fd9acf1069796e1262644d4735d2b60b1c2226aaecab638ee44d4320d3e31d7a31ccf599112b4bb31db609165d35612b466a7a5ec444b8bb55b0606a7) (br 27 (k 7 13 0x294a1244751b281102598c72edb6306062929aaaaea8aac21dcdb2cd039a9035e94d354d95fd754f52f90ec49593d31e86b094b97d7466a1e5f9824e851982db6c825d478d8d98887b608c197b6d765b91543c9d206c1365ae3349d206c167833c4d1ee374d2364917667236852dc2b8f64690ec14bd8e7d) (k 8 14 0x43e6a75214609b256a04979ab21176639b2bd2528a91f455479a8d95e8d53657f5d52f4f643b11b240d1543cd931e864f48719a8795664d35965b92b50d82b094352e5f5d1665e89b97289b04a3a3e9eb35b627e87b6c66a2b1b6c89f2cc15c9729e221028725e364dca797b6d765b91b4fd1515a88c0cc1365ae09d2cd470345481b059e09f1a5474d10326ccf519240d2a3a68a32499c5357725d3117a48c56368535a2090b2f0852ed638991395adc17e928997253b058e7d10f28d03335b63351540d662cc9f222db5d96e0dac1365ae3359e28c4919d2f2dca4a265cb058e4bc43d3466976ad18e5997e4fb043666a5ec4460b554e29))))))))
(br 181
(br 90 (k 7 14 0x51c0c8dacc4b9732e5664d88333cb326e3e20c9b2ce564fc8599ea3c3d279b91b40e2611a492e4851b2ad1463fcbc5c60666c454edb0b128e06b725e2ce224ac9f2cc978daec40897c857646cc158d4344ca76d92b3051359afc44ca2a7f0f182a1947156da56444278a76d9654f5465ddd458a22279b65de3e06d7) (br 76 (k 7 14 0x8dc2d1f49c469560c153b2ccf2dcd75193d35d1347cb32dd2f030cf60c5410385d258240e8e8ac3c30596409666ba7412edb27c4b972b38da4e1e52123edb81885adedb32d1b4ed2b27d0387843e5ea6a36db8aaec55850cfd21658a7484cb196a1d1ca1a42a4a3665cf495dbc32ee31547d136d847d1553a8e93b2cbb2dc4796e51b3e06cd) (br 83 (br 109 (k 6 11 0x7f2149fa4e971065092e17c7b25db247972a312f2119642c544295a888326869fa77752863d29ac3997275192f0315a2ccd740e22bb) (br 107 (k 1 1 0x9f) (br 95 (k 2 3 0x5da7cbd) (k 7 19 0xcb2dcd91461dcad0ad3194693a448f21466a7596166226082347f23c7b31b2c8357855906cd28d6e32cc12dd0303091528f63fa2a2ad826ca7c24e51b349d19a8aabd969796e196cd889aa60acc40d2b408874f911354c132566bb0a381a2a5994abd)))) (k 6 13 0x6d91359b351543d030a5a4f432fdb650e56898db60b6446d2f6daecb71438185bc0d826cb5c113369b6a381a2a8799a55d1b45566cf))))
(br 90
(br 209 (k 8 16 0x40d2b22a6c99adb2ccaf1b631966cf2fc29adb819669094d4d475668a68d2db4fd216cab56155cb2a6a42cdb54e9a958eab0aaec10bb2fcb331d06958a3b5cb324f2b26d7250d4b4ae271b14d23715305b69095e49caf599216ba7e63cbc95a6e18e7b69e22444cebf84db6cd744d2b4849f2fc81acd4640ca336cb344d824fd2bb0aae17625db628d7e59a56831ae959365999eb92ae95a97138d88fb6d1b44c34accaf31e5f87) (br 216 (k 7 13 0x97a2260b6cb30a72dd37a68db88c0c9ba8e8fafeb0cacc2a6ac4a4231d214acbf33efe485731b30acca429ac4c598c16d94d58606326361b695d0d7f2cf2f55d1ba38db44db240d1b948db44cbf29a3aab5574bc53b051b8589495a8d1d67b5d) (br 223 (k 7 12 0x226c72368896e89a568327c3058e67acc59a7e67a8c5b92659976638bb4acb744cb333e37030d74acbf44cb38893f304a32ce5e4ad138db6c44d2b46e065989bacd7e5d88da5685977036b8b30c18997e59a571b4bc89add8e226a5cbca5a0693d0c878b35cb6a89c6db75d) (br 230 (k 7 14 0x4ad0b2bcb326e53b6cbf0b32ec51e86db81a426c99aad20655a426397695adc13b6717d532de9ac122a94d8436cc7a18d989cbc6bafe50d4b5bd294f62620c95d4c9d5cc6c819661b4811ae9f2ccc78890328cb326edb44d8244d6e60d632cd534aec259cb347d7f4ac6bae495a7b138d88fb6c6dc4c8fa2659b1e5f87) (k 8 18 0x1ae579665d9b703256cd36433cab81a6a9595e5997e28f0349d1524ed96dd0cc70d9b2b5a9a91329d3709f6717cc98bf53a68eac118e5597653656b72de94a57612275713729d1321ead305b72f0538aa622fefe9596633d294f49ab2ec1a529e99e5389889966db21ecf0be87b1d72106479665fe452b1316b97e95dfca5a7aabc4c6f1b113598b323e5ca5659a271b22659c4489966c112b89add8e2270331c8dacd9e1132e49f8d894a8ea352c9f4869a4f6230313660b1dae1ecb32b49914e3390a4c973931114ac9b9b9664454e5ca8c9b97e59a3f2f1669ba2297b04889831323e25d0651d665fa564f52b89c6db787)))))
(br 76 (k 8 15 0x4bc44d8e6dc5444d2b51d8e4fc3c28e16659764f966c113747db6898c785a569087320d3ecd1351474d6596e1e497608336e30b2e3474f49eeb4814d62303206878db6694d55d8e2feb3a871b43c50db6cd286b1aa63356750e566da96c73122972b59e362c4cd5c68703a394346cb4aae9fd1d772375311f2f0cd306868d95597eb432e063063646d766a52b59d8e31cbb879836b44ee256138a90da59a3355b4d1498d98e4ad9a695b55d51b81d6433686b08cba695a2ce5e3adc61632cb71b687a066596ebb274598cb4f8cb5d96ec10552489a468cb4bc4121c814e94351f026a57d43cb716f5f4894760b1e2a352b396e2dd2facb1d212870323697ab2cd0c7a1dc67b5d) (br 83 (br 209 (k 7 14 0xb91064e931b8b7e1ca7a491ae6d90e851036792740cbb6dab4859b28aa53611b72f2860f679a695a57d4b326a6cb18e4f9664b93ac121643c43b34d9a686da074d56898a2acb428819b667966cb518a318f0344cbb27cb31023cb2d822e2c719a519b70349c659b6d91970f8885da26c7226bd27cb36a843ca36393e5ea3ecb18f132ccbf18e8ab6e5f87) (br 216 (k 7 13 0x30442e7ec7485352f4b31964295a88b6c859b2a3cac889374d65f1326e95895c2d474f6224ad1547c3da7b116596e60935486eabf8cb2dcc1b0c0c31e8665a5e6085ba14493062a52d43c18c16c8cb44c89cbe5215a42d0cc1286cb5fc429832fa38a9b5a979267b5d) (k 8 17 0x176c72cc9f0669470319a9092643a7c60accbd65840a3f032cd9e19a518341f5353c9664b946c13558e31cbd5f8669b2638345d99aad6dd344893a578a34d5695159a6093b4ac42c4cdb0f6cd63863a8ccb12edb6c8cd59c872fe1f11087a7c286a651b1cb347d968589eac6b2ab2a4b1e265f8a349c6caed1531db72f15a54f32c2ae23657a9a863a2a910b8c2d298896e56b345196e7920663966c112b6db648a1b3112dcc14bcfb611722753d6fd711666dd359d0b96d96775248c735cbf4286c976db35c27481818cd485b6cf568bb5b855b1cb32dcd72ec63afd8254c87214c12dcbe96f668be4ae1e1e43ca353a64848a74c90d97d17ccd326a63256f4d6582b531a6aef0b5c4d94d5835bc6096e6d99729b0863c2ca320cb354c63967430cb3058f130a366a4244db263b6e5f5d))) (k 8 14 0x11329ab0b5cb30b9a1a36db17e428db2fd5ab0aae49d2143e5e5baec598ee28e9ed0d2f16695a271b6d92b4857ecd0a5a4f432fdb6286db95a2627dae5d96ed91492c743518b3ba86bc6d13ab85ca2606985d24b921f13a1a8e9a45543b090b1123d92e94a16988918ac6d0a226b099ab3a8c851065e2ccbb115a690b1314d52d43b2ac32b5bb1c26cb72acbb818bf59d13274b12acb7226859565f2e58e598aad0d2b61ca1cdc97b0f132e451e6e5cd4db6c1)))))))))
(br 135
(br 138
(br 109 (k 6 12 0x5dd04992820a643d356a97b04a32c65bc934cb2c9d8a365947093589724b97651cdd1e1735b5d4c14d93b21d3789b7c898639835b44d965e97f25) (k 8 16 0x16e67a55534fc37d434be7660542304ab6cb1c639365596e50aae5fa7c639bebd0d79da7e37d535e86a96f3f1aa5b9be9d63aeca1863c4d5b4ec97d0e7e3354d27466aba4ea7d4b13f3b1b437ca7a19dc57686a5a76c79a9352c49aa7c2829fa6cec53e76c72c75b1575754d4f8da63d2e4229c4eb1d25286ada7690b7d7acb125a1a7618e57976659af7320ca3147830a7659026bd8e424ed37a9851ca74fb2cc79f8a71f44a531aea42df5ec2c1a4b16b98e31c8f35d37a19294c56135ccf2ed820cf4d485314d56f50c6c5214d56fa6ad6a1a9ca3a429a935a794ca6a42989844d6dea1a659619663d3d6b6a93757c89ca465cd48999a90931515624dcec5348d5746aaf4f24dd354ea8dbf03))
(br 146
(k 8 18 0x25ca3cfd4d1966f976a695a911e4a692e6789312e9fa14cb6385169aab94a65c6d754fd762eca333d472375314a4b99f0b57c8455eba578b2b1e57aaf5d0daab95f2117e9a51e7e42cdb44d9eb50d6b926d1b6b2aab9928ea0ac23d5251321456d0b6da8689dd45d895a4ca350d1327e351a44c85ac651a26a9b6c6d95e659be9f256b1946a9a8717199525b695a6a58ca354d438bdf55a4ad3f36c5cccb2bf1ac8866546c896f41b2c869ac1044e8f3f50d5b65889ab6cb90824d9689d6e565d9be6781272b4feb6a3a86cb2fccf3b92b17e959829f54e162b6cb27eadc4d530cbadd0c56d4ab7caccf29aad92e67c2d8e060aeb5ba1b2ccf8b92b44c52511959069b92745d9689d6ccf149286261271356d1765a6f471970b6db346385da5d0a32cbb488a54fd4625d216f95ebd)
(br 106
(k 7 17 0x1b48d1bebd0af6792e282c737d032bc5514a791b69a2261e57681d34fa9a931176579b57a14130abc5556c844f8da4097a2f4f2438a737d2a12665b3a5eb1ca6c0c53abe4226535514af37ed29d23685a0627f4129d176590329acb9ab649aaae6c8df4d60628d658da8a40e1627d1740d76c1)
(br 154
(br 148 (k 7 13 0x22e6fac6cb4ac2f54f6fc4d1b11737d965f9b632ca7818cb37d1195a362baa4a777546e269f1bea79755a5452eecdad66232d634ecdb46e7e449a433d315a55a5e6fa3e975ae97b65182b08cb2ad634eeae8d96ab1) (br 178 (k 8 18 0x46c6587ac136432ca737d4161d838d19e60a62b50cb608c15a50a8890327d5a9d19eb494a4d067982df2269bad54116a6ca4317569b460a2242ef48d8510da596bc81ddc65214911969d60b0a45d41448a727545528b52759f9d10360903489175e54159d134e89d6c84eb7d79b4df4274bb608ad9089d5f579b49f46791b2bcabddd5a1b3435054f2426cab5c598881a2695b8b31428adb4d7446caf56b3abd) (br 163 (k 6 13 0x2ee4ca2f735058b196a797e58cec97d0d532ee584bb9b962a997754cb1a78b154e870325e4ee9adb2d2ae9695765e4be9b13145575321b2aed0e825a9bf1b) (k 8 19 0x2ae8dac4a1a36abd4c65d044fa82a98df5752f54d410dba6a266092eb545ede505535d8cb2ed2f50553538d736d1b15e5bb2d13226bb29c4bd966d9768da276fdf84f976df45ca74bd4154f6a334952825aa2edb44cbe9774be9a5dd9b756f4a0af32133a5eafb8109f4bdbf69d58b7b2cc74ad1b2fcbb36d9b2ceaa91bb7eb4b090346d6344edf771779fa62449a45acbd53d091b2869f504a1cbf2e222aba36a1a7c9f9126915552626a1cbd41c68df45cb50aede69ab0aaea1a369f2629f912692268d96a5dcbc6dd4f06d9))))
(br 162 (br 94 (k 5 7 0xbb31d43111639bcaf0bb2959688a9c24d438d897b1898a8d3adf) (br 78 (k 7 11 0xc740d1712b20d8e8ba1c205171b696790778193e49d8e197030df65a7c65b1cda5bd2b2bb29a4a8c37c353269a5f4a09934d2e8df32d0a1be8bdf62260a5437e0632d3e63929a48cb3052acd15a5b833ade27d76a726493207176588bb2cd7aba3721) (br 102 (k 6 12 0x18e5d9566da7e22ecb54cdb40e42534df958cb50d3f8dd6c9f9219da4e5fa37470cb2fe42a18cb305432d4df959039bc2c9599631cdf5397f29) (k 8 17 0x444df25c851e52109ea1b0481a7ea9846a9cdf2a695a06b5cc84fd229516a7912b4fd2ac1d68df2a7410609352ab505995aa69fa0631c28a7264df1be8d408df29ccb14f28d835cd6354d82266366f936421b681665030959b6315a867ad4c236d82951962ea93616b653e8eb7c84ba50c56e36085828896e40d3fc6992b51963056a5bcc2b1aa74124281b7cdb4d0659bec14688d3c88d4287a0ccb1a8d60a55ad1e4ba26485a4859d5330d051737cdb7d0c72bc90aed9618f032eccb5b8b28cf57aaeb5266362871b58dbf5d10b49ae6b1aa637c972d4b72bcbf4f8c11634855360d055d2ea8d897b184ba4d82df264baac69f95b4dd828d93f88ad5b6146c144428d431958257b2c6daa6bb8b8a30aa852ecb51465acfc6d96b632be06ad)))) (k 7 14 0x3650b2ecdf33cada166c8a76595e5b9766f99f21147485965b9773f256538ab89a1616b1b29d11264b75d8ad8df4129cdf26596c729e8894e156468d25ba9c996586d17cc16f93f49d434ad9f0320625e6f91f751e4c14fe6e1835b4a50b959478986f15adf26596db))))))
(br 129
(br 90
(br 107 (k 7 17 0xf34b42c2c52e2c53e3cc6c26636b7237111324689d2528aadea3c4c479060ddfca3cdc572e4da2628a92e2a9824b4ec2b0ae5b4ac7b4f8833ba8c3d8e6518fe0f2a3455066798e19e9fa86a38ff13146834dd2e1e4ad4454edb08f2b49d28c8d12e91a66362751b5b89fcf54588aec1f4f24e83faba5dcfcaeb049d9b8c12754e9b) (br 111 (k 8 17 0x1e4552bcaea7426e9e9ed6b46d0b4189be4d673344b4ed6629db7631659aa46908a2c5d4f48d0b50d0648d3b53c5750d6542c9648d214d4b35504b46d666d8b14d91e1664099e6919f652350b41d1c2be6a8da5230e4ba969bd342cd43b1a3657cf451a76762548114e9bd353d1f49d5b9371373da0c8ac4c154953da9c2da36b36685d51136cf4cd50a7c635ad9a89ad8c58d1d0bae82e4da2cd9a9f13eb0e36eab28cd596aa242cd2c66da298d5551a1628599a991625d28b119e9d440844ca34d9b682903891b7653494b46c9b36c97304a74f93d4692128ccd85ab4538db9b9454da262375d6748dd349d8ab24858a699a9f8862aac68d93b591463b50e8a19a51a7d652c66b2b) (k 8 16 0x8d91b3063e20e6e25d3789a7c41a8c608f29b13e3d936519fc0864bcfd635684f92264cfc324f656d8e22a711f44ca756922958484cd53a26ad15a8db25561dc9729db61924aa9d2b23d46274a35855723c9961cb499b111e506cf0a74455a559828d946af21695abe2bd3f44d5a5d49d888778dacc29d5a48a5627e8dab44b3255651851d552b0c9a1a5658abd06b7056a9e7e518f244e36bb14f41a3e5d93e4d8cd95841d1c4699abb2264da7c5099b2b4c89d3346692a7b8892944d2b51d112e8a695da2a6a1067b44d2366c6d0a46c12f634193f431068dac6772c71313e5da368bc7ca6a4667afe13141a3e3ba4667d36b689cad6e4d44d94e9f164a694d27d3b9acad82c7)))
(br 111
(br 162 (br 100 (k 5 9 0x32c950c2aa98326f679f891a2e9dcc94b59d5e184d9baa8c65aea8dc845697ab1a36db) (br 75 (k 6 12 0x15e8dab436a9a5e90a8a91a6ce844f94fa38b3b18a36b8d49e92a6da4251a0cb70bd9e882ac92a9d) (br 80 (k 6 10 0x1b481254b48ad489b3790db28d222bd7546d9a4d4954288f554ad4eec4364cd244679f8aa28e56b35152455e58cd7bae5499) (k 8 19 0x95a7a90a774b5cc57ac69f93b3708657a364ec8cbeb3209d3da9cb32dec618eb326cad2de362dd170ee5396e1646966d6c8b94e5b88d5e19a4e9b24c902ad0da59d8ca1d54d7baa0c6c8ad4acd235c9e2453a1a5150d2850e4d92745793a4914e599648115e5396e2b9b291418cc5795d1b4bd3492352c9e2f53a16b59c6c670956690a48abca48629a92a5ea74334d375418f45797a5894e4e89e3d86913c9d599b61b248cf43a96e9515f2111a4fa16cd36d064712a36c95348cd2545f2793a2553d334358f64dd6795a16989364ad47048b722459118b745f1e5f4b7deabc4dd9a4aa7a6dd8c12a9d334d9308d934903751663b8ae3398e5b9af1b419442cc9b2c4b78d8a79f96c9b996268be538d24e863a96248ea6b2eb2129290b34db41994218ce2cc9bb2d5e4e84eab4bd1666bd8c672cea3a2e9babd066f)))) (br 138 (k 8 14 0x9f9e45519cc4a74af12146899214c158aee858aed0d4f0db53cdc1e9b29b3369bb2ccf4709bacc8f5e55f48d8c91a4298d549a8579a48d3556b46d0ba389ad0d5751d3d53d2327b37b1842e87291ed234c6aa8309d539964dd1a16657c14de10a57b2c9b5082da36b31eca336c774b857a7a98d0cb1cdd1b51c8f16d069f0b129e7629e164184ba9c834d850a7c9b6584c4da7927546d709da8d1394a469094d4a66e2f662c9) (br 102 (k 7 15 0x4a58d5a448f1a5c599526d34d2569ec84b88ea20d5b7528e4ad7742d474dd43419895d4ad9e975304b621658cf523484de51d3d4acf35d2525a65690d5415e7b4fcb33053e2d89f16f5a1669199e8316eee2ccde0c562122aaa8f776b42ce8e95aeab13ccd49088dcd5434fca6ab290cdeb64dd214ed3fa39b305) (br 96 (k 5 8 0x2b49f15a5bac43692b3ea9a7906da68ba1bd3a4689f2c48d56c1416e6ccacd7a693ad5) (k 8 19 0x20aa6c6c594d5535054b9466d22e9b9054d4c78ddd41b4ad9eaaa828ad6754d9a84aea93b2df7ad28a6ab4c9556eaaf04fdd51b2be7aaa9928295416e39cf535416364f5052a93133a7e27a6aa0b631b73f4b84d71a12935ba8ab3f51b642f2b8cf5054d49ad552b9088dc085e8f44ae426db495527a82846cf6aa9ac86ea79049c493256aea1e66aa6a0a5d4ad2ea5693f3d535056cd744ad379086d1464faf4ad2363cc866a8515a9e96527ca7828790ad23636312a6925d13c8ad57cf50590a440f34b27f1328e6a13f75695819ea0a26e91e24355d4992b41ed654193e20cd72b49f4bcd43cd34c915b4f66e8d89f9ac16ba9d)))))
(br 139
(k 8 19 0x4d5052dcc96599e56d5c9aa0b4315e638639773d08d3094e34932568de64942a313e64a553a15ebd1348d2d65baae35d63a1a74f3451969a96e568a1b2cb7214a1ac6992b465d849fac7571674dd469e92a6dc468a82a446d98e274ad0a52eeea2e95b3d6593d28d6eb08cbab9294ed274c57158565888a5ac69faee4fd0c4ea7f1155e6a27acb4460a13a56b2daad928e4f88d27d052645d2157f15d41577756589fa4659b2ccfab95a176589e56e1966da353541622cd0a9dd492568c95b93dc999a8293d4ec196bb2b4cf35e7a596769ba924f4799aa0a4f505526ab756a85e96ec713d4d752667265b99acb58eaf2118e5885dd74f24f89aa4e909b4971969d121c6921aea34ad8283ca2335669aac1)
(br 83
(br 136 (k 5 9 0x27ed919b8127a9a99b7513566d8c29ad95d59b2713566da48299ac1196579665d99e6ba9f45) (br 161 (k 7 17 0x12b13acf22a66aeadb1b24eb5c28c494f4a1468d92bd022969b8df4d58522cb1b21744931d3a5799a4acc735d467b09127c75659ae13aa367a3c15d4f8ea4e9ed31454a36595e6b98e851224e86ba7546990db274d76c8ab32d9a3355ead0d93c90a3352208127db2cb4e94667adc28dae558792ad9663bb2c1) (br 96 (k 6 10 0x28c56aac2047d3c9464fb5cbb048c14972ac9fa6b1c328cd3c94d48d56cb0cb2ce0a8a96e5d9af6b) (br 91 (k 5 11 0x484659e4a68430544c1347d2f4f282a26bb0755d4bb3c956cd0ab669776128c3daa651996cf) (k 8 18 0x48b6c6d92290a2682aec42922a33349d2bc2bd9a4eb3c2349f274cd56a0a8a93f2744ea8d3217c98a52cec550a4dd3f17ca1334a2942668c935cc73d8ad2448a4acd7324ae3344ea851b7719a2fb7a3270e334bb9f9bf2acc9b185dcfd4249d3f334a1d6a7c35e4689a7e939859bd4cac9421d9373389fb35454870a55c2c4867aa2d969a257450a1c394f9f99757cf5051294de2a0ce8a4c5294fcbe4a537669434dc489d24e95e1c66a0a8a95a42abc9ea2b632de5bda3de9275bf0e1935d61f0a17666c84915a6b25bdbd2a6b7e1ca2b0f593c945484cd578a124f6f566c74dbf89e8ba56b6485575210992b67acd27e94c550509d2f94242932168a12667a242c92e8429329f668855f4cd56d36eacb042d293d8752ecad9188d27c9559b346695a9109f2ec91668ba46aba5ec549fa6291a2a1386721b659761)))))
(br 87
(k 0 0 0x0)
(br 76
(br 181 (k 5 10 0xcf304255275594613f271dd965bb349396ebb11e4892e5191f5db6cd7) (br 174 (k 7 14 0x9128c5b98f151354c52b8d95a2dd97211ae5996e6792b15659c6d4d13ecb2dd8e9d08f4e93d274854d4c4d149ac5636a6ac227d6e56aec4f97629523638892945b2ad6e2b59ecd07b25cab9a836d9b4f95919eeea99634782a1626f4758c63b529f2ed672de2ac1) (br 195 (k 5 9 0x18ed532c53e7a8295b1b5346399e5bb349a93a8299a4151ac10bb27d55638bb32e9f15) (br 202 (k 6 13 0x8aa42304bb4d2342ec8d123a7c6d4d90cf42ea5b535379a9354f48ad692ab8a4231d37a7b346692ead) (k 8 19 0x17663c54ad274a68b751d379a8610c4912c8a116e794aae2cd09d6ab1a5699666889966b39973d2b4cd41637210ab4e99ac1033cf54d2b4295555348d6a9475352b8d9e4912cf639090a0d75d9666795a29b3d515058d846b5597214e8cf2ec970bbbaa36c78a8db2ec4ae3688b1c95a7e9ba86cb6686351a4eafb054543553aa6cd467b35834f0bb244a39090a197214e8cb2ea33b1d1b50e2a32d436689bc84950974ea9a66cd549608bb2b4a2a74a68b74de6a18431244b24aae2cd2365699b2129a66b06f3bf067b34c14566a2c6cd304b2334c14aae255d1b304ad3364258d3f305152ceab9635d69a5355941637210c19a9648aa7f711968a90a6698295a7ec4518c158d8e31d66246a2a56d544576305b633d4713d6aa86c76594747d0b6b863c54ad2749aa2695a6ecd13a66b0432cb79e95a66c86f3a3)))))
(br 62 (br 181 (k 5 12 0x51b3c9f15a42a424b93a88982ab2ccb72ecae982d7) (br 188 (k 6 12 0x12105ec85156a982c733c908c19bb5c35cb7a685d8d921108bb2a63daca3ccd46f334ab608ab2ccb72ecd756d74c9) (k 8 19 0x8dc848895ad91158d90a6ab1c4db04ab182b31219eaaa9a8d546e2a09d6acf5352371563aeccd1639e99a46d351e64260b6c66ad235e2acf0a3484cd8d891a429aa2a66c6e9a53446e9acd108d9b08cd364ba1aea32acb32eccf478b38bec7364cd2ec8db5d0a1e44f59a8ac6c5590a9d192d733d6e16e5db355a07b54d2f355554d2dc9d1bcab1768d335835d1151dc9f519b26088ac6c8523e91a56a1a2ad53058e3059e484c16d91b135454cd8dd345359a2119a6cd845d22a9aa144f58e325aeb719e6bab45d96e16e972ae6a6693ac1aee8c35db2909826695622a9ab5d7659898a5642c6c9ea868ab54c163915678b70d751d63216bb8a8b32dc8f33d9b1b2b45da6a5b99ac1aee546398218cc7305466691531d7659911305b633515678cf0854e93d36e4227ac733d9b1b2b4988b2a5cb11be6a66b06bb87))) (k 7 12 0x2b44accea3a8c9730495a224ad236a89dcad82c72ec4de7e3c91f60a86db182305113666e41b5c536428a99a0ce56b642fc8433b370e1dd3735cbb31c9bb3479ba8675bcd550ec64d4ad235155345f335822573726e279de7ecb))))))))
(br 138
(br 109
(br 94 (k 6 11 0x4951b14e55a4a16664c95468daec50d463249183a36d909720d4e64859a9c915d8c95c8694bc8d10cc94ed0b1933f51962df) (br 143 (k 5 8 0x127334d923660b1c60a36bb0a9d353d132cd8d89f35d82b517563976a7) (br 101 (k 7 14 0x29cb31ccb11e42368d2ae8eb8aaa29d256b906c70df5396652a448d93f1e5bea30c95594a1fd4b28cc7538c737848a9dbed91be21d3e13353be9226b89f1649135e9a2eb04928a3539be11b5994a4c94e8d0fe3794e6093258aad3e182a6c846d1664a94a79488995ac6f2372537d06cd) (br 108 (k 7 12 0x14e47d8c64dd53fa1a8c2fcb90fea74f8a0cfe8e14648a9cbf648a352c28d3e64cfc795ac1c20c91122c9538914d88329d3e29d0b518a327d7244d76df1072fd135a8fa27cbb6fc6c23459308ba26c913e9be2fc46a7d6ac1) (br 66 (k 7 13 0x54d252cec9a4a0e8559345b4d1b46b9465d26a92e345d9bf7d24a4966e8d1829b9be494c137c41b7741106d09bec3cbc4fd1b5a56a5198e60d4e9a9a8a6aa6535451bf552c94d5156936e65210c1a0e15bd5f51b3b08d176bb81) (k 8 18 0x14315b50dbe51cdc83d2c9e90737c633f1771b24a5c53566afa9e866521a093e97d3437e9a6d0da22a42cd11b48ad290cf73a49492e6466dd46fa869795466aa69ac6c6355346a6a4853566b07722653d33483a8697a36c72ec2449f2ed26df0935da3c2557d4699ac1188489065db348dac73d08349d3448977534bc7f3b19a1aec163976304bb28dbe2ee36106499215c68231cc1a9a5f4d1746f9b482906204954869abea344fa8297b36764d2c285aa6a1a0e8d98d2429aaa63049949b34c4a4abaa373d9de0444d0b6f8bb28e4a83a362057119a479be5d1766fdd41153566935268ba3e8592ed1a992aab8afa9ec9676690df9ba3658d750a3b1a64b1946a39af1b23c8da4ec131c25cb1cdd3eb8aaa64b7e7677))))))
(br 99
(br 93 (k 8 18 0x3ed343d132cd57459d219dabe2433b5ceae659871254c627572dccba9a8ea594b858aec4cc3aaf5352d0b97a3e6709da83252dc559366b92f2f356260a39d95713538a699b3b5991329c7b18c93276b3ad897c4cb3a9a961aa97c4cb917a9da9c5ba6cb3918b38589921461dbe9295b1aaa64ca35973f03788e41c4c5ea772342dbe25e6fc4d2347d6e14241b7c468d299658408a244a0c69234976aa7459dbe5a8a3d349d408b51f59d5f4cd0b3ced1fa6a07325e891906df10ab519b41c285aa9b991325ae148151cbda9842ad4419425ab7e6a44c5997e931bebd1be29a0a4cb2ebb1b) (br 107 (k 6 10 0x83494418c14fe464fe86284831be96cb06f49596ab14e5a8a728cb59d90627e4e9828d658b5495571322649596495471b0c127526575964955632e370b) (br 79 (k 7 15 0xb6239429b2fca5a162848d24ea61bd4b16c43a189d2bd06cb17e0de8d15e8365a8c42cbf519a360d06a1aac509962ac622fcabd497b52f36c68cd1f6e232c8619651dcd4b25c42946ab0a3b9a964b957a912f486ab9b146349aa8296f8d24aaba5f479f8a320ccb17a42aad474e8a324ccb60c4cbd85f2fd4faea7eb3a8a18ca54a51316a6f8fa93132831eca197f0b24a4ca8c669be4cb2eff1b) (k 8 17 0xb529d2557b324ec8ca9d0d3b14bba93b130a73049b2fc4d92a7b28e1642d660ec6c9425ea6c5198c6b0ce219827320cba93a60a4c2f53610cc139907932ce26164579824eb0f5d246a5a9a8fc84bd13a57a0c92aa69aa859664cbaa5e5193a579830b2e250b2efe8da443991b499662ce261bd961270b28c732cebe47c2a69ba19432ad7f0b2768da96518d63995646d5749c4c37885d3543538538a65b1bcab9294346c5b6fb2cce094b2caf2f6ba3651fb3981a9c6d4b4ec4ec4d0747))))
(br 94 (br 108 (k 4 8 0x1ae7d29cbb0a735c835da1689a36df) (br 95 (k 0 0 0x0) (br 107 (k 5 8 0x485354fc5389329e7e9aa42cb0dfb3af631963276429a88d0d67ebb) (k 8 19 0xa11e48527e439bc3c93a5290aa71768d9252dd3e42d2346cee1771b0de9d599234ed0b09a40d554719ca2946988f2bb17644d0b4ed814dd46c99f93b2c513cc89f2dcb32ec598a75d8a72ed933fc78379241245d97cb7aeb6285675613570a2751b2aaa38ce44d764bca364cfef644c9ba7a9fc8d3bb8889cfd431671b1470bb384f90a41b2c41922b328c979424faee6a0a75d90b2ed933f61c6790b7c2ce3651a16af)))) (br 89 (k 7 12 0x4d44ed76938bb8da4c770bb8da4690c7caf13a9f93f93a3626a6f14ca70f2168aaa6a649d5d8bb5788d13abb24582cb122aa8af64b3c9f8cb5ecbb0bb1bd973f91865d1cbb8d841e6acb8985adc567555471472b94e9aaee7615eaa9772327665c4e42df) (k 8 18 0x28d1f24d1332cdf1be9da27470c165a4458c5085b25d579d92651cfe26aea861069b2ee3625d87858cd1874693a55992951555659a3369a591be929b4578836f8913053253cd46f95e2845195e89aae7f71113be8662fa4a5b9569ad7596304d924c9b2ac60b2d0b6b8609b25dc6d135f9131321849929d1a29c991b4ca2ecaf6484c95ea19a906cba9a7c8988337ccf2fc41c4e8e106cb2dec632d2237cb52759228cbf176578df49906264929326fced46cb0a7265251765195ec920d975317657841dcca36f9ae5fc2c55cc16f8c158d7e1be8d2ad97134f8cd2bcdf27e6f97357c2d5348cee13d9d9aebb37ccf1be4ed7e678bb33d5f0b0bf5d94d575be6cc4d0321)))))
(br 141
(br 111
(br 89 (k 8 18 0x6fc49ed5a163494a4e91e5c5767b7932f6526ab3a936f16e6397aa4863a0ecf5b05acd527cba263cad63d28a5a9825917761cb759e6a5e9d492935485068988da486258e762749dad4d225d5b20d5e6597aad0b7418bd4b89312f5b5bec69f2cabcac79b1b69a9aa2ba4e638af5253b2f5114b8a4d0d072d890a8b6529341624d5af85ca4a792d4a196cb3a8659d8e83cd8830bd90abaa4d3c31d26d1d6f0f470b55152163b3653c566bf5b59c9096a83a3aec908c7669aa5ce8a33521418ca32cbd3c96b2b) (k 8 14 0x20e47ad4c12f425d3e67ab423d3e444836397b630b124d2a24c834f8b10794867a92ae58e05d4453a42963454857acb0b3dfd3e9f9ec638c727d963d9070b113648ee6b85ba8e959592b1ae339cc932fe64a571361c958f644a0d3e07b49a16a39ae95ad4a3ae4b763a6c4c8fa2d50b5691a26c9921c832626358c20cda44a4c7b14323638a2a74af2857a53c9b32c9316f130b530626474faec16a3da62831cd134f8a158c832962d9069f4992e27c5a97a8351ca3cad8e15a5aa4d9e1311ec9941cac63c4d76db))
(br 108
(k 7 16 0x29a52a0e5fc853f4d4d72fa66a7a4fd2b29363a6b1c2b7269d94d4fd9adb0cd4f8ea488cda38cd95a544a82495a88aed4b2424ab342e95b419e9415a511b28952f453e9ac76a84ae9a66a7b41829f42d65c9069fa7c419fdb68592b0952e60e4ad06db519365595e36d765b89f2edaeb5)
(br 102 (br 109 (k 7 15 0x11f58d7951d0b4f4a3aea8fa16a697933e7a82a64484a34ca0aa2dac6593d4a69222d74a28cf135334f129959765305af1b4f2669a5364282a6a20b49ae9f45ad3e5d84fc6731f02cb6747d29b491633ba392b6792b2b4832ec509063c98e451f65285c9459a0e2ce7688a3eb5) (k 8 18 0x14da38931de4227e52a342c305074faac49d5629a50a234751cac3592341a22838f68596324d8342c5fd1d2b51b1c958a351d0b24c83ad58eaf26aa48af24d5b47ec60c3251f4b5a394749caf24cb54445ac7e5612695a167b41d8eb314617e7d1272559863cacb35583ba768f8fa8892eb319cab56adc898a344e6a47e4256c4b8bf131ac94a8eada4683049d6e9250a8e88cac5ac7d8e3187d23eb515f2531d66bb2564ad81638c6e7d6658eea9092b2b7455d42875b41947468f285c95052429fcf4a6b0abeaea9e95919e8a32a0a3ce1c9f945959456153d41643793089f19c4d125468b348d06828c72ccf261ae89fa0e6724a4da795b47d3d4145995a5d8acd6e572510b47cce26d3ca612341b1c509069f4cb2c44e563ba160ce5798e3b8b32b55823e4b2b598b52ad5acf)) (br 96 (br 62 (k 6 12 0xbb0ad2756aa0cd44aaae42d742ee9abcab22155a2af354a4a3cacadaaf434fd8f0ad2ed27732ca58a1618e934695749216bb25) (k 8 19 0x1b4ad2741d52a32eba5693b45354c2a6a2beba56c154d11a2544aa3549a284ba93454e8a493b45be89092a1ea349d5f60a256b1d6d4714765ae649c16ba12e559229d9aa644acd7a692156d4d44d5a4d54dc689151d8f2b54d55cb2a148296e67abeba36cc718e5b99f5b08d2753e2c92295a2ad460692c3aca90a0a2ecbf1146b976792566bad4a383a9ae566a79356d23a1947a294353e0a9fa528d2d6114855f8c25a9430af57e8f2b4a5494fd1a3d0c727e86948596f34753d6395a424a68aa4a7e4dae949214a4b0f8d1b66390ac6e643a93e9517e3c8db184a2a7e2bc535346846b1d494fcdb26d744aa66fa5bcbb2d49756427d6542e8e526565d92325daf5d2b6948cba3d149092e2d1434fd53aea8a27f1a1848549e565d9ae8da68db2052148c4295ebf4145d8c2ab1b69717e679b6235964519e6dad55b25)) (br 90 (k 8 15 0x992ba9f2232b07b23c9949a228facc5366a5fcb944e7a9285350e3f92e834968a51d1f908bf2cebadb11115aa147db695a46d712b35cf64f49d24c4867a4e8f5322748d1ed2e5b88126a9ea4a7b0a141ab692d1424d3f3d99c26c844da3e95add7613b45494516cf3d41cb727b69939255a41213da0e4d28e5d1b68abaad34d1f4ada52a3a4b354285999f2b163416ea95a9a5dccf5364a33a0ea38b4a6283cd4a6b134542d942ed4735e4a2f8ee5bd5c26ccf2ce56a3abebac7) (br 87 (k 5 7 0x16e90a76c7026e4295acd7e1852728e85a14574c242c858f25) (br 162 (k 7 14 0x10a634914eb5a4ad63a6abac71762cc9f2342c51ac7325224b8bb11a9125cf22b64ad34971750a1261e4871750659922c74e84ed1ccf18e2e8f24e92b3d51a645345d638b3292db17da6a7a5f4914eace50b1d32530795d883284972643595a4793231ca15faed222ec791a4973089fc84db2f42f4a6c711a994284b985272ec4b97648a6463a164ca154725) (k 8 15 0x28e4f984912344d9f42467a82d2ca3a974d1961748d1f5275d05bd364a6a91a8515d2164abd2ba92a826d98e3c8db102794c85691a990c72cd0664c959629aadd04535334f8f95d1575be9a9fc949ab550a12e529669fc956b5eaec5997a2ba7925cbb29a604ee65984b291a85a142164abd63a8c2cd322cf3d5650529a4c8996a4a741049cf54d415335d15d4cd3d8e2ca82a6abc851a4d49034a4a6433a16bac73ea7455dad9ea0a2b2990992b53a15a8530cd54d18e4999705aead60995da9b3d0b5aee7b7527b651594cd7424ccbaec169f69))))))))
(br 147
(br 109 (br 158 (k 6 14 0x1be50a3eb50b4dc5174867650a928f96360cb3d5b3464d5f56905a6b642936366a8a2c6df47d6a5d95b6ce1c4eccb47d9a3368641cdf4bd436c99c4994659a873f) (k 8 16 0x54e7ea71bd171e4569432ce7e50c7f1cc8333b7c9fb56ba8f2b51be3caec4ae7ebab1c6f8dfbe94354eba28c6fafb2b2ed47a6b04b8af2a09be526d2908ada3f2b5fcb0a9b47a28c1966ada8f3f1e4b5a8363c694747c6c976ada8f3f12eb4b0563c28b1a574154c9f8f260a93451be53da6fa2e2b1d6ccf47eea2533b5c52163cada8294a8f490f25267eb1b64c39831faa9296e4a6d258f27e3caaad9aeb342eb65605476f94d2b582306ba29ac132cdf9093b56ccf63c60c7c5a6b68fc459a15d58d474314e8bac6cb37d3f29b110dfa6aaabeb05b30513f30656bdad6b1a765fafe5768608d1e5bec12ec9729aaead4b1a866096ac718d515219d963a48c151622cdad95b678c71756fad46faec5754d9095d63b06cb25)) (br 145 (k 6 16 0x182cb2fc6599e6f95681122649569505da9d176599e29a9156c832b5632ed835e49f977454a5be4a582b30b14bcd56faf44f56f1975baa945948b328ab1b2d2203da9eb6cb1aa97acd672fd76c7) (br 101 (k 8 14 0x13256cf4b75f54d54d2b14b4f6aaa389d4fe5645c58a7b4352ca5cadbf451534ae8abb22e4953d2f54d9d85ea9b259588285dc14f264ced2b6fc8414ea1956b3a495b252a3d154d50e7e2ac83908a328eadd0d5f8b91f58d47a993f1b4a09bec72b717a58b34954d4fc41985598a749a2f5b1669f94557555416b76f47e56cd0f214b8b94f21242df31e0a29a668ccc091d3750e4a2342651a63d2d5f4dca591e8a2a639a87051e4ca2cc9293ec755b0429c53c154b0c14aa065627ca992651a9e421cc931425594ca19575d20d8e4fd214adbe485054f62ed9) (k 7 15 0x2cccf15e67946cd27e24aab5b8a1cfc9d4c8b1c954327c534f65ba868f95eb360969889696a925264cf14d57a22b351b1cd91822c541668b159547a2860c8479275aadf09d94649aea9f90a2e22e4451f28e56cd598b32c6bf47c58d3f92cad8e3049fa2e4164260a8ab34dc2cca3a28b36acadbebb))))
(br 108
(k 8 18 0x14b49b2ca326a94a6e9d893b193758d46db25e4dd2966d892352f6dd0c669ab2b12ba29ab0b0bd9aaba36c952f67a4de0b13276958a33da164ad175d91729d2b142c765c8c9e95a6697a3545bd352f37d8e4ec8b9be8322e539be931066383051a429bc834f8eea32766688d3254eaea9f630793254e29ed6aea9e4ee2f53658a0ced2f5e56b574a72d5561ae5ea8c6bb1c3691a3ea7a58d7519b3f6397abb11a182c7a096aab918bf2eca6b2c1f4b5a6b34a0a9eae96a61f43452aa2ed4fa6b545da7f6b19666b7e56274ad2ea37cba1025eaedaa56cf4659766f95b5d335358994137cb51be5d97e11acb41cdf63818459659bf4d4ab342b5bed58593f07d6094631d4729d974d25665937499065d5464f626df13d5359264d5a4f828e7eb1cf531d48ea2273f4dd9b07146a993f66cbdb721)
(br 144
(br 111 (k 8 16 0x2ca65d342c66a9ba62bd27a6597a45d2faa94b42e8e2046d2f5ae29b2595e1c15a6bced2342d260b3d0a0b3b48cee2b59d5750a6587d19642aec9ed544f54d1f58e36902d73cdd45e9374bca5b0697c2c499966dcec98cac9ec4f0e126afc4c83276cb2ecdb45d374beea671960cf49b6cbd334cb52c92b0aa2cac9299a5ea6b13ad8a6ced4b1672ba38a497b135aca4d2c5ec8e7a12689a473d3349da934d30691d16173f1b629d9636d2b2dcee27ca71e4234975693e4dd6a9db6c4f9b6bb08da2a7f0b498770cba394d5dcec65cad6626295aae5367625c799ad6ccb1ab0b8985dd6d0b91b0420d964ad0b5188342c9f5d92620abb08e47ace9b94f2b5984ed6665d6c599773d42e46af) (br 102 (k 8 15 0x2ac834f94f0b4f424a9f2ccc24ed233794e8babc29d5e8bd2c4f9660ce57a7c914ad1b3f10512b2468223505539334d658598a54fd974d4d65e106cb2acb30b1aad3fadcac55946ab996579670b92846b2cab2cd1348e0ec70871ac8f29ca6982b313792a2e6d468a745cca4185054fa68ce9fb2c27596428ce9fcbc21a1633c958ebb083b1c672eec621689966bb28d821470b24cab2ed5ebf226494c195b3c24a60a5eb7a8b4942d0a3b854c7346cfc0c44346a0a41b1d961769fc9492b04cb49a3edb) (br 93 (k 7 15 0x47c2ba929f46f265261b48d4295e8fafc1b5025693a2051acb24b17089934929b69aae88d6593a9f0935253b4fe4a8fa5edb23e5e8a7a833d2350520a3791b5d2f4b196e5d5634fe9e4153da0d35961f41f67a9d0f29fe348f846906cb47e7a611654d47dc6a14bd2eab1a7e0fa792753fa089d53d35aa32c854d55d2f65e58c8917cb1a5ca52de9e9122f94a670b1a3596b30cbaddd4a68cb9ecfe4ac7) (br 90 (k 6 15 0x36c4993b55ceea31aeabcfc5f96eaf0c112657a3e5310b44d826724a7ba691348eae10a49a3f4d4c892a165e35e0e5b93a16691a27072de7ac7) (br 87 (k 6 12 0x59895c953b52d96919bca695a59a9d172dccf1054f6765b8a6af33b5d50759d4e09f1761629e576f6045be575d2169fcf4bd92a2ec7) (k 8 19 0x27aca8592342eaed295724677ae8774ba8c899491324f92acb51d2c525b65b9ae495961974742e9b3f14da5b16122935245b2f483ad94713e5b2c69f91c469bc898d727e0e504995769a9796f4b658b713e6b907135594d16f3d29a163506af3d4152f494a5d34c224a4fe8b4d2f50a2448339b2e760e68319713599413055d27eada26b193f0715b4f62635e2e9d93d56e7f2515b92cbdb623e98a7f0714e46af2aeb052f3549eade2449f19cc1a394758c9f35e7628cb397c961658ca6b1283cf4cf42ca6a7a82dc483aae97b5e4632d05594bd57442a7e50696516bb4d0d53989edb90ac0945524cf306ba197630c4d2571b2a8f5d4fe9a2953f5ec9656c7))))))
(br 102 (k 7 16 0x4f57b4ec4fd6cc709f4ed6a29ec644cb2339114ecea146a15253b5693daaa8edb2764ed492b694c45b6b313b445b61e4af445672b2529ec8c4f9225693d56c755552b297474689eaaa9151d2b3cb2c94a46959b70b) (br 96 (k 6 12 0x15a4ed116d8a4b6d3bb199613f1332d4b36d765754595d6d4d12352ebaa6a6b2920a6d996a6abaa594d576574728b0b) (br 90 (k 6 11 0x2462bd574ed5aa6cd4236b694c94a1a463b95eab91352d0b88cf45d488b6d0b9e92bc6e0495a4642e9a4e84d676db5691142d239ed142b77349a46858ee9595f5d) (br 162 (br 78 (k 4 8 0x918de9ba8d3d25495a16205764db2497) (k 8 19 0xc925e52ad92ba395dc09473386446942a6da41946d964588ea349b75d2051a9e92a26e5756d7a214752bc6da34652692b42cce910b310b4dcaea3c1b76b3aea9e8c456a6a4a97aae8bdb495d188b124b5d2bc2cabb8d24abd15e3b966ad2924acf5223d17a4f9665346728e85862856d95bb3a7a4917a2b50a48cb34b8ad649544092a568baa6a7a6125650d0baf8b3238cb564954f6469b9472d93d32850a44de28d3d36c95649233254735d2e6d)) (k 5 9 0x7927cc9123c4aea8d26ebd0bb51cf33553489c152b)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, false), (140, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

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
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 113 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 113 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 113 238 f := by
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
  have hn : ¬ Goal 113 238 f := by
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
    ClosedState 113 238 (0x90004000000000000000000000000, 0x4120704100000000000000000000000000) ∧
    ClosedState 113 238 (0x50004000000000000000000000000, 0x4120784100000000000000000000000000) ∧
    ClosedState 113 238 (0x1000010004000000000000000000000000, 0x41207e4100000000000000000000000000) ∧
    ClosedState 113 238 (0x10004000000000000000000000000, 0x1051207e4100000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 114
(br 97 (k 7 15 0x9d8f9365fb7c4653aad46c2d5538fa4298a2e9784c94e850af59a6e5f94f4b4e447d3adf9997d15a2ea9abe96f4554d37918a5c7c5d9573750cbf8dc4448d3a9b956b089b47cbf8dc5450d3653c3c1ecbf8daa22acbf29cb3888ab46d3729c48e329ca74b5568beaccad2d488c6c8154c4b966b94ddbf13) (k 8 19 0x286b731cbf14e5f99e63c4c8d95f2b08b5b99ea095f232225798e8d9830b0834e6562732b399152230ba987fcae964551d3fd0b9da665f8449827d1729922cb525e361ec8aa32a693b54672c1135a6a728cab46092e1ec47a5d161ecc125d324e6665ac6c1f6664b8974c8974594e5ac4626ab06fad7452628fa86a5a4e9c9822754b6f8ff56cce228e893a72275bf3350e329584e9ff235862a25ca39fe91a9aa1a72c124693a7311156a99354e53a7fab4475114e911a99354b51526b117f972df8991d4e460c65434b45164e91a731127296ab616b31824ddbe13260cde46b08bf1b55731e36274ad31c95c6e2ea48c15851f17e8fc6dfe236bf16b372cd4353ca78885b514a1c44ad12e4f8dac146e16bb))
(br 111
(br 89
(br 137 (br 138 (k 6 9 0x2063a48abac727a639fe94c8412659246722053e22c9f41d4c4bea653d574bd1d63a664e54d94a4f2b) (k 8 16 0xad05f99c651d111a497231e521752b6b62b65e9d998f351157a8a7a8f87b07d8cd549a9fe63cacad26a40c7666c1095a5f3394a0a8ead43c96a46533297494ac1cadaa6a3b3523a99aae5364e8fe648f899d9ca5cd52bd3f0c8289d5356d4774fb56388cb1d4908b4e86d5c58e5caa335b784d55d524daab92f4ee669d06720d3a52b1c63b05aa5353d2d2a0cd493a76a5c16a62749ed4cbd29a9e97b2b4d6533915a1ab3515a41a566d2aab1a3a95ccca5a5620d5d3a1a48122456a566d459394ac20672baa758e1635b4f51f0b9ada7a6d2b69ed5c525025c9ff3313ac7608a98c7ae96931e6b390a7ada7a99cac9ac74f21829f1027fab491c7499953adcad6b2d1725452911a5eaba9ece4639225ad570e3fc8b31c91b8849a56c73fc24ea663cf4224ea3c9235147d824ce3321)) (k 8 19 0xcb4bcbf48490cac5fab297a7a5f4759993d9fa564f56d90c8c9d91195865a52592429f9bcb15844ecb2b09634f12f2c6a75b31a58cae471525e5fa468ac749097e91890cccc32a7232424bd214189dd4d4553cae2b1f11f243234ae2b191769198658e669584959c5f0cb44ab33b27a5dc8c9e9632b8ac5d43162a2a5a2ba5ea5b2b48e422ed2f2c491121489772317648906adcce2a13d2d6572132e22ff13348d7ea587fa8b2b48d33909620f34b25699a9721252b1658994a4795d45167294933211224fac5595391d040b06566587b4ae6691c84b15cc1c8fa5a7fa72938aaac75b5cd430ad369029aa431f18ea99ab273fd0799896a3b334849aaa690c9d073fd9623d3941d8705))
(br 97
(k 8 16 0x22a87a5b530dabd8fe87c6c4e90a8aca487a328aa5b4513223d4546d295897657911264b72fc4cad48da3283a5aaf40c844e8f28aa422bcb921eb516aad4088795ab522883ab4b922c9e1e458c54b52c841d5a5ca04c612d5796b2b43c5aab4bb368b52ecbf284b12b4ef17087912baa762623a9d83889a3287ce5694b913a8a8a5796220c25759464ba249534fe72b0a74bb19689a7e972bcb18a8af2e4bb9095abd)
(br 101 (br 94 (k 7 11 0x545454c494a4e4d63698a3a8c92f5161f392722a9222e48924445976795c52f5296253c8421c794e889a751e1e443a7521245762c29d4b89ca56aeaa7132733d233214f83c90d775854e0929129d6315) (br 99 (k 7 17 0x4fc7b2048f21e972429f11b49e0a7f933596268baa230a222671324d3a21e95a5e7990939445212252212189a37398aa9406b89a867f8c641a1c7b4e88a92d5747d2cce5691247fa2e879e54911eb952b0444a2a4f89f429225c9154e89d4e511245154854abb1164788ac3d261f53e23522b1) (k 8 18 0xa510648a6c9323a48a9c8ea3693a3288a1e2b51b4a62623c91083246364091ea52ec5da9e428b0a52e66a3048b4d491a48b92c64223c8b1885322c762ecad2e48a2949d2b4bb2e49e2b4a5176b92c8b1274ad2e4c6274a52e4ad368910489448d49936ad2e50317088a2b3308c8b98c8350d0e0971c48f4ecd44e9fead12d9aa9c9a9164e91248a95150a52e66a8ad744b66b5313a305514e66a48d245457252a5a48c5e260fec122c8524562274465824ecd60a1331324d330937faecb10ff2c912a50fe4b51d4f46f4d5822a8bb30ae6429f))) (br 137 (br 94 (k 0 0 0x0) (k 8 19 0x568f65894ac1214912749b14e245361ec47c6c4296a9b4f9061369f36c845b94a968a6aa283a2ab5214914f93b2b06b569424f97e27cbf4dc5c509622949f284b18d91b47847a949f2c4b61d51d5f8852249719e4b8c3394849d0594ac7543d213c8124679ca1e79444da8a8674ea9487a2a2f92eb50932e866b713952a3abf4d89d16a9f2844561e4fac42062aa692e1e5394849d5c890c54975aa6cd62244852b3c8fe36a945297f1513e48a2acf2ca1e5369339939484970ba958d6b7304bf41b1c2dc52a9e562dca72fe422249d244248b2448969d444c3cf2a5284bf63a2e29c2994e9f2fc2254a4f9622c5422c4a13591f1ac765fb1c4fc5d268b)) (br 145 (k 5 12 0x29cb724c992948aa3a8ccac9ba3e95c5d3543d433fc2568fd662a90a2ea5a1ebd) (br 73 (k 6 13 0x2fd4326aa9a4e45e3ea797e23705a1a427722c9f08a9de2e1228a912bb2b69ba42a4ad4b72958e1072260a912c4854fa6ca7) (k 7 19 0x90a048a8b94dd5b5a92242a7c2fd063197f51d0f45cbfa1b1c95a86274ad286669d89d26cc62988350c13a87234b7418a639ac6a59639da869b12b2fce614e66a1a944694aa163850d0e4f52150cd72b1438290e9b256a74f9211063590e9094f1514eff5eaec098a6c7723ca62f56b8fd4d078d8bb9591f4ad272fc9597e83c6ce643c4853647890aee3e5fc6d068b)))))))
(br 99
(br 141
(br 139 (k 6 10 0xbf20c4ba22879378aa6c4da3a56ec6879165dc2c4153e8793f5c9825e90f4cd4352962cb22a8e976e3) (br 90 (k 7 12 0x3d91f4949afd3747c4863e958d61269f5faec4cd4324c979dd37958be17e3eab0a4a43113fe862dea620a1a47a42a227f9ed31455269b1823396e4288e29827cd6c12bb150d65ba5d2617c35a4c8f4595d12b42aba47c54974dc4c2fd2f8e93923e0a4749f8a976a1a62e3) (br 153 (br 48 (k 5 14 0x9f43d3f4bc7725e8b21d4a5c962cb13f4e97247c774b9212754abb2bc5e9625794a60a2ae3) (br 62 (k 5 14 0x931ec9f42912ab2ecbd2349111f559c69722a609c69d1123c98271a94b1) (k 8 19 0x11311c5f1dc27d56bf2271f08528556831ed0b0875297a4bd5658b2c7f896bb14ae30ab5fa3e24c7f4bcbf47e261630f1fd3f4bd968595919dc68b1428a91511250a1497559132fcd63da162fd7621c9f2acb1659c647cbf28e879068fa56ab2ec87a5e5e962cb42ce345834428a5456263d8bf5da1625cab2c5967182f97eab2eccb38d0b4586c455563da1620cbf5d93111d9671817c895297a58b2c832fc9fcad1f2bc7b38d162909719c85558f6859764fd2f659c612f8995e5faacbb32ce342d163710f529725889cb0515558a15da167191537))) (br 48 (k 5 11 0x42c5b90a5fc4ce30cb4acb92fea622cbb41a8632c4b8f26097a5897e8b20e2646505455c75d) (br 174 (k 8 19 0x26c7723cbf28e82a168aa7acb22a93ac73722a87a0c454c1418be65d4c7f9274302d8f28f2fd262190624c434d9654f51565c4c20d3e455566097a3473719d626338c43cbf4185fa0e2a4990f16e5097a9b2fc5faac9389893c65494c5c685a2c49886319063d84320d5618d435da16718932fc20cbf559271338d0b4586c8c95b82a1e1837f43e8e85a2a718bfa5e5fc4c239aa65c3c60c550b38c7b458a426d3727cbf498cb26cc643d0625d15306267189318c9797f1342ce3458dc9b88aa2d06245153062630686719146589f2148f2fd2f8988f87889d1d1d8a890c65494c5c68585f9069f25ce32f44297a40a428aaac38cf28aa94c122a33ac4fa53) (k 5 9 0x1152ad0b60d6307b5fa5635a4c23d6e5097a5f88f94c4717c608bebf558bf49c4c89ab6a4a62e3))))))
(br 138 (br 136 (k 5 9 0x5992b4bd2765a2c95c5cb523a59d3d4bcda4e64240ccc32cbf9996b0b) (k 8 19 0x136459071338c9792b598971a4b111234a324ad939c84797aaca6a4e2626695d6531584a6c65398588371b04bb2b22ccb105f44ab294a72879f44f616a592f898dc304c24505f43cfa53a084b52989a7e9ba5e95a4e879f69e24c972ec89a944baccde1633f27ca78fe51edf134bc9cc3d27999194a42249152926304894f8915883d5ec4c529364f9825d91958c3d1614f5da57594bd6105d2151260ac3791a449ca62e294c14bdc6cb21e2a74f0da466e25ed04b5c848cab35d1196586525d1641959465394d98427d966f898a7a8e226bb1354c48acc89aba59a6c89aae764bd594e4659674f166611128cd746f9584dc4c9cac2935a88324d7623aa09064fc4cbb49dc6b7)) (br 135 (k 8 19 0x4cd4a4f94c8319c2996a41adc8f0b560d0c225195fc8cd0c8f5294258b54909136084b8cea4a56c12766618235906aec4c4d4814ad5d89ccd0a20c298ce418972250b134589ca93135a860c4cb54ce5e08b6094c89a3e3bad56e88aac0fa4bd165ac4d6e88a6c39906534c1898a5304bd2e4832dc39926972568292d89a7cde0ee3996e2153e6f2992130489a97474e4a3e349ce0c60de450e4282a5e89a976f20b5b3e87352c2c52624c9b39cac4bd4d529215e96260c4d1624ca8ab7438b8298591e51922516398ee13a60a9b1349a94bd1728297a9f25aa2982b1182428c14b4fa22aae66cb0c195a3e5593622f2d3045c93a60c159688c2c20daa2765468695c844ec15962568f90721197055baece3) (br 150 (k 7 16 0x55d822df69615964a5aa13d9c9128b1f54925eb529e9ed049a96b2993c4c89a565dc7d1922644d9695977170d54be42ff097274a53e9564e56155d1655d6a16739224b9b5a2e44d295ad176592b44d174a5ab0b) (br 153 (k 7 15 0xff45c23a9e99ea1a22ab6091125c8d33d0a2745999eab6a88519ed550d271311f88a0aaba328ba869caece3037acce389a5e95b2c44d3a42afaa6a3a166abc15173fc485354ad5659c4c89c2ce3608b338e5e156599271312655cddaa1374f94da7a5f1320a97c651d25f17514a5a4297c442fc2d9727) (k 8 19 0x1434bcd51fe23b4f45e2271d4422ecb829fe29288a328b45c8c9f6262328ea228b4eccb5594145cb92925cc75314461671b0498a2625689d24b94a6224156e979c6b50ff97aae47d762570547596a188fa2d432d6228b893294b32768b89d16aababb04ae9166254a175755988b45d82cb13a588914654a1e5492751d2933d45d1f6099ed51354f52945a2e5ac4626196b19831741427d971371c8488a1618293c5cb771d144465622f116588eb04cb4461645d0571cfc29f474d54123e5b91e65acc6595653c8f47d665ba965f25ccf38caea968e99e8fa7a71b0447d3d38d82b5898296269fa5697a2cb588a0a2b6958b723d26116c12dd412d5571308b4a4a6d0626cb50cbb4ed1f156a097665a869dc651d20a8e88b6a9970b29aa7a3b1138e4f39))))))
(br 96 (br 135 (k 8 17 0x5599620eab2dd16538c3131332de268296230c6cbb1622ae26419265d8ab46cd50fa56a5a592744e65a1e8fa455114edc465a273525f494585b4cb82a5e2accb89a2cda0cb9ca3622d77052c52f3b8834144452f4148955a2ccb42d032b256a1a3e27d969a82660a9f52d773f11b55976658b53191348ccb46e3a14e3196a9db68ab32d1d2e8b2a2b1d3e92b46c4ba2c45aeca896a639684ea5a8b1f4b5368bb2366591b55a2cee2747d4b48ac743e96b1b48c4e8fa8ea5acb40c84539062944e8dab92b49f2c5964152152c5c95e569b45390e9f5dc5ce3) (br 141 (k 8 19 0x7d95a3a41aac4c8facb11d20c41a0e898ad47cad56414715fcbf9338fcad7614a8f65895c4e929fa168b047d3395aac95aeccb45cd423f1345507559768589ca33356b48cc84b4a929c8d25ca33950594666a224b946643b112e466722fd76299989aaacbb42ccc9024f49d9accc4ae675326a9ca634917665cfc9ec86f22a7335252142ccb12d47666bb2d6a695a8ade48a2accb42c5faec4d626a4a569fa0e8aa168b08932d168597645ae83fe560a7338f97ebb44c831132c53f99b2cc2156331d48b21cb135cb72ec4e89a5d97f214fd321325c8b990aad494fc318e70b5aa7c17e834fc9723caf2b7074589f2751d25c82ab4b9658bf2bc32e0a9097e9f5dc5c8f8bf25cb789a865347d8ca2ee3) (br 147 (k 7 18 0x4cd4514d275134f5664f49d8ba577913344d6695c64535765363a95b8c89a328b9fe8a9134dd4324d397185dacc7727ce32267185d216ba8b17671c5c2e549599c66f2925c9c6b54e917264b5168b32d48b38c4e4e35251638cde5aa747a08b829fe899c65d2685cad465a6e2d626719ff5d368a3a3f1345d11454e33e92b2ed2332d17454e38e8459aa9c935b7a6e71c4d1d4567b21) (br 150 (k 6 12 0x42d1f14daca329cacc102b8d5eb2a89138ca6ea6a732b26e40c5c8f9968ea328ba4609f39917332ae7fa5e2721) (k 8 17 0xcb162448fa8e89d47502c294d4f489a751db8959545614652f4c51daeacc5646923231ae844d16ab195454dcb254ca9a3d1d4dc8a4ccee296aba4689a168b4fc2ea3aaf409132c53f2b0af47a6e0c53a4cd0b48d0317097a587faacb52ce669f89927a26a9435a757657b8c22b234150747d1622b333d8a3a2b2345d1fa5a869d9494cc2e4a783a2aaf3fe564551913e27545458b95152f071226ba3b173fd964149708f33ccfa3e67cccaf95c1c59bfc959fecb5584ec142ae65a746d4760a88c5c82cac22f5514623231aa4fadaab87d88bfd763323da7c9332c2ad1e5f8be8f85fa3f6f356668b09f5590665a2e12b5596e53d2ccb459fc22c9f558ab2751e27d727fa5e2647c6597717464ff272ab8cb99c4dc721))))) (br 93 (k 8 18 0x2cd2127c52b8c5e86f8b9c64a4bd1bce345d37bf86f38d17958b34f4bd8589097e4e3f8e342d3e21c53af52127ce37fb2c4f4bf5993d958a2a528b27e422762f110bd9e9c64f84f9c7574e5111c69924642b71225a87f13caf47e2a47e0a26d370ee7f14a1ed16bf17eaf8b92b2fc5aa0a96c7d3d465234c5173fe424d48f91f99886a18e6870994e89945d2225d6b050998aa0a88a2e4fe92244a12166abf16b5e5459f92e52a328ba622671f26cbf32dff214f841a3e1fc9f6596f15484ff5e92113a5aa43052b28297e2f643190659e6b2a597f1571c6c1aa8dd2c35856a950f2b4586aa7e98ce4b525a5ac5e0a48c6aa2247d2b8d8936594746e468b908b732c88a366592632d5147e87211aa90a0a874f87f9ab212431b1129ca3248adcad1aa90a2a875e9c70f) (k 8 17 0x54c41ea6398f70b24d3b4cc4e5115592611b264f243a5e4d18667a177f23691afe7129cbfa9e97c4d172b24e61a4625c45a649f2dd2789c842bc5f1353761a4641d5785c5c93a262665f56d1325d274c8a726633abc9744e0e56c9919e22b311b8e857c6e562dc851e9392c8af4fb8c46c24e5683a2d8611f2b256a1b0d33559058588db0cd542e2e28683a3656b0c9b42d7a4f84b5323c972c32268d92d2a9aeab1498da4641d1b898508b2348f2649b51511b9c9330733e568b0889ff2b559218d92685a7e9f0d726d868594f175a9c70f))))))
  · exact (br 140
(br 139
(br 99
(k 6 14 0x50d110bf95ce48f91f4b5114d91a23ab75097a4b4a15a82f99e9b10a44a3d462673f4c54edb2568884ccfd234c4a3304cf4d917132623da7e2fd8f2aaa2c451f91aec51a5ead99e28cdb4f5830b)
(br 92
(k 7 11 0x26c89a5691a8c4ba6227d8240e46bb29c48dbe9798251abc306564b4992f536265764c54edb0c148db613e9b29e06b71254bc3fb7ca32dd2e2889fb7c9928d1244d434e52f1922892eb79891347e46c3)
(br 78
(k 7 14 0x28e06cf10367a3e9f20695a164aabc07b25eb64a897b2a3a9b81adc12e852f6b6a785233c9a2d52a50d4f21456abcd941856d6c56a6d4b09b5b95e95296838fb0c4464622241c0d4b23f2325f2badaec52d86579034fd4b5da568583c99298b0caf42cbe2b52ea71764c9354e5595953188911c5939b793f52c9b25c9f0c39192f7d6642ed878b6f8444df418d250ab4b554d9f13)
(br 71
(k 8 18 0xdb23e93aef2321691a8c6fc0c5953924757206b5485764ac91518c1538a367c4c21c5d97b636d93636d4610692aec88a8e462bcbb33e1649c48eb69b15f1f53c9ca9e07451b685a468189caaebb27ca733e2609761db74312520d7644547232b64e6870b136a7a3e91c0e8bb505790693aee4647ca781a1624a9b6d891982bb28ca733e27a71036f96ea19755952d888a1b6c5968b0348d0b4190350d4b48d0b2f851976a1d14a2c8e4a40ca342cdb53891aeca329ccf89e642ec536d8adadcaf33cdb2ec83256061365bb6e4627e60aec9733e278b157106a35d93e5794e6796e6da1e13f47e86db0835d9472317667c2cad99e91c0e8b7d146a18a72225ed8ca32ba5ed0db629caf2eccf858b7096d6d6e4fa6ca309a53906bb2bc8fb7ccf81d8429c4393ea5c4d76679034ad6f53)
(br 81 (k 0 0 0x0) (br 169 (k 5 12 0x15ba1a3e53976a5b0c5f9768fc8d2b2225f98267c4c538c18fa262bc0d0b) (br 137 (k 0 0 0x0) (br 183 (k 5 7 0x56cb1ae6db42c4fcc18fa9e3054f030bb8fa5723) (br 43 (k 5 7 0x30cbb19e20d769b0cf36d374f1866dc7c4d99e57cac61a56bf) (br 64 (br 190 (k 6 10 0x4fe8667b0c4484fd867e60ccd2b1554fc7961c8c13e57d6d36a78ad8f94f03182a7a5653c2c8f97e48d0625d4ebb) (k 8 18 0x15b5d6749ca6b2d474bd0a7248baceaea29e722dd239292b29cbf56887889834527a3054e4da3e9597fd124a24f4b53d3f4d65ace9398e97a36c20db7834cd23246c315b4d8ee4a90653c0ca1a9e95c2e8bc313340e5a2fd2b1763a5e8236b61dd064a945bfae69b29c96c7cbf1772b1ded450eb629c6b819034ce9623ec3918a785a5623e95adc972624ba9db627e4ba6260a47455d87c2974536c9ba18a719ec3998a79588fb0e468591f29e062fca2b046d224974fd235de9c305112b50623a56a0f2216b2ed5a2caad306bb45189a2a22bd2232dad8bf50d23928a1a233125cc153e64aeb025d8f29e86097ab0d553f5ac5b9e4bb4dae6b38bb56d0b40e9e13619916b5adcc348c4db6cbb8f8db2ee5615a91b0d7f8b)) (k 6 10 0x1be37e224c9835b2221b2ad4f68683106ad83f4f16e5784d20d4b6189b6d9771f4ac56a621ecc3264af889315b982a7)))))))))))
(br 151
(br 131 (k 6 13 0x494b94de46b335c2f58f44646ab18b2869eddd63639af0b11d23b730a691ead9d63ca1d954225d532b4ab156530be1ba9ea348cb35e96f31c92a7b3754c5e8db616c8a7264b553d25888b348e3edb) (br 135 (k 6 15 0x35d5b01b4c15b98f6333ca354d572b4cd4319e33cab6bc2c9b946a9a665ad4154eb616e41d8ca354e56db0992b4a36ba864cd4ec3) (br 133 (k 8 18 0x4dc41caca719e63b4e31cabb02bdaee6eaf11533cc16f6e620c8ba1a6691b5c2d4852b4a39b9374e937558a337d724dc8356cb38db0c5d91b4dce629d1b4dcbe20d0e20dae2cb372e51b6199d4b4c2cdd6f2e6ad9671bacecc50ca1b5ede5cd7f4f55b8dea44b54955d5d595699b957445654e6c2596de8d9475853746eb39f1254457a5691bae99a2b48dd76b39508335d6b1d4cd618a15a9494f561929be28699b5d3f23d5b29299a7e88a86b32af3727f2bace2c35cb350d2b1d4cd496c223cd74af1611f434aca1b5ede35d5b8dddc4fe562e5256b84b9836153d8c59899c951557565b093d5c94917abbcf55d45636575654f66f4f) (k 8 16 0x9d4dc4785eacca735d56b78399874b58d399b98e26b634fd27a1853dad872734f186bda9b6c5593a56d3fa993f63ccc9c8abcdcc7a48dfaaaea4de4b2319d636ca634cdbab0a5656153d7f35d379692b1b1ae9ba3e25a5097ad72555b1433717a4aacc4d5871f8d8a9a6ec3a186f20d8350cc72e5534dc54eae5796354d7aab48c55c6c579ad508da3eb1a4693723ca75ea8c5e8c957a3eb39589ba3492eb5350b3518b931d4e28d56bd25a9e9aebbb1698c7db715))))
(br 145
(br 138 (k 7 18 0x264df0c149539b9abc2ad375bcc792a3618f7d4f672494b94dc9c9bf1349f3a2ad132cca113adf46f1ebd0c3a197e6b8994965654d6f2dea997f4aefa8306dbe97ab9286a5a8325aca6e27292ab25ae82ada8f7d46ca0ad3374d4cd1259ca6aa3e748de36c624a608a19cab2a18c1a3df4273255f9666fdbc60d4c6fa433789d5c4ddbe609378d9776753d9cc0c6f986a98a9b0c8f36eef1f) (br 137 (k 8 16 0x2869926e5fb7c17f57aead64e499619376f90737f1e4e4df41ee628cc117f0737e3a9aa145697650d325a8b94ddbea111617e599af5d8388b568ad6184ece4a1146852b5bebd08b5f8de6b96a61b64264c337e72a38df2d67ea594b988beaa6c32d498b7cc7aa93f4c6eb110fa55d3f58cb35fab255d110d95593950eae88afcdf2cccfb78b8a929ec748897a8d2de67c2d8e524d92846d2f45bee31d4f57325) (br 136 (k 8 16 0x1715ada5abaa6a3cdcbe95757d47dab2a952968356c1473754c9d619325a86dcddbf4930ac6cc467867accbb2dc66a849ba8ca4a75be4dc952d75950d322aca358c5196e4d2ec4aa6f3f26e2692a45dad8663475284b72b51d5a95b57d7b54d3f524a4a7ebf127a4aa69fd66674529237cc3244a12659a4dd5b0c36557f490ab28c99469742de8d6f959999b6fa2d6619449ba0f595bd3b7519e08b56ad65196f452face97b53618a2a9263e359d5a84e97b455bdbf552c6adb3231cbed0c7da485fd7e9fa93451f6eabcae2143a497b45aa85beface99a5ed16b325) (br 129 (k 7 14 0x11f13f47d36b1cac5148f2e6b64fcb9296b194babd146ddbe3e2e5494fc5bac77f55e5620dae235579bb7c6b99e6fb046f95b22c5191edb26cbe54c8f5149a5593d0ba4cd152a4cd3d5ca6f071455266ea58aed166223d6f37ccf2f67a35cb341d379ac6c2dd86254b94c8df16e56b0d331d95d2b5795d42f355bba4f7d172ccaa7a14f45c956a9c74adcd4fb39) (br 133 (br 172 (k 6 9 0x245692ea52d2237cc2909834906fd7525a4a14a2a0e90a96af13fbfa920aea0d766e5c89ba935dba8428b3579435d342ad3364b57) (k 8 18 0x2a755272a4a9699b5a9fae35d2faa9a373d0a096b0728cdf2670a14c6ba92df30d852885d9426fd5cd92f4304b5639762ec836fabd77b7949284d916f92a7e6f9877d312c8942b497bada1d14aea7a33cdf4fc37eb69bdbc5befa9f93fbbaa743a2ecc4ad3faa9394cdad52d3f5c6ba5267ba92e299a364e5494cdad4feba54d1b9e8bcb0aaf67457d53beb72d6dcc56e7256a6e92af4d9524186af284bd366fa6275b43a2e7c41cdfaaaea4cd1b92892a869cb5aceabaaf15ead3642bb43afb1e9b8c14de7f490799c95a92af457b368b951be9296baea3699a7e0a2b7a86af27ed92f49ba7f49a2e2c2925eaae8f37caf6b92537e5636e0f6326e599490a1ab97a57a928f1ecb8a96a0a9285929255bc85285322bd821465595ec72ccdb15ecf8392b35dbf1d)) (k 7 17 0xcf2dcd91be2b6aa90a47d748d99f6f1379319ed59af3937eae2bc37b1cd76c867d6d8b19f1bb9a8c5f8c735ee617eaf31c63ddc8715992b5eae1459c90a4bc945bae5375eaac2e68d3248757847957255e9b21bf25364765c92ab311a48a828e94137d7a24aaf9bebdc786f1fdb2db2726f88f31c9d2e5671f))))))
(br 133
(br 93 (k 7 12 0x13f1b1328eaaa96c446f92d8da228914640d324b62256a4a12c7b21cdb17cafc9acc9ba5a958c951c9e99a96a667254d3956861a9f39515554b6222266f29d5f52dbf3f242214a127295ab3032f52d518aeb2a8513ebd302accb4af928c756492a3c9f58d4f8d8b90bd9ca751b6fc5418c83ab8da908a9a34972ad5e1566f5ac95b1a4699a8ea64a78189f9bf1d49622c1) (br 89 (k 7 11 0x2d4cd2be2791ea79dc328e68d91f1116a4b9924fb644b94ebd2d6648c92d622272db3245ac465a05c5f20cee46e0622d5ecf0b9a8eaf4b4694451a2ae77364f255b1c46d062748b5588d9dc2f99e9f9932d40cb38be9288367a7ea7c4532c3) (br 97 (k 7 14 0x27c7753cdf2bc13c6f43d3656e9e6b94e2ae262be6e970a34ba228d89b35d136fda44b5338895a0e64e956a3444ad9c897225136fcfc44d5640ccd1cc91569be57946cf081df4452f5724e8e655851aacaecdc96ae64a8d92d46d034c8b92bc9d46dbf15) (br 109 (k 7 13 0x1323d91295d6c40d2e51b3ca7a6e95cfc92c1c4193e20d2e12ed940d46c11ae8393741d3e45946182839953663ad441e3a8a8da4567a96ae446d374ac42a3d4625d3663af46f890ce4df1467e494df8a9434dc47a8e0e23d3754c8328d2ea7) (br 111 (k 7 14 0x1394b457ccd2b29c25acf35d5a20499a567312e508d246a748f5796a5c8b94549d17c9753a6c29cb546d367b28e53a5611eaf26c4ba7ccf0c64fa9e8605d408e65c91eaf2b4a74189755d1528a53cb48dcf51d14f2b33e0617256a7c9b29e268b256264a392e8720e9f19250af57210644ae492256a3ae4ae15a6f27eb3a063ba5c83478b5d0d470dec3cad1d4fc1f6733d4cd3aa3) (k 8 15 0x10723cc23e93253a3457a84b510f1bcaf60a2206b26d029f088cfe26999bcaf83a36ab16a3c883a573354d567b0acd2d4146d434ce0e28689c950746e2a8b22647a7e11ebd264ab2e89641cc137889c94a7d089fa1473456b229d2588a8c274c125d5a1bd332b473286835cd5e145476671111b99cb44ea8460a22af5592d285110c7378e6af5184cd07434ae06083a78e6ab2bc9b45b3c4cd8288a363048925c43d822bd9e8acdc8a915a1a672520c2049f21d823da2aa74d84c8de3d90e266d2970995ca2692c1c5864a8dc54cf45888b3c8da23692268dc54929252d53389c1d56d7))))))
(br 160
(k 8 16 0x1574c52716e6fc7caf99ea39255086048daeafaa7a6e92d5d0ab99390bb255e8b716e6397753153abb0e3f1b1395866e938bbb353d2f48dc9d318fb6c9899e4c4c133e3699867c6c6099f2550e5618267a6266abb1b2f4456c651987256dc3c13d8f97adba982f5b7534593626e8d8e6db14d53b194f43cb9abec1cfc509835eaae6cae71b12ec3a1e9ba376323a9e97a46db2abd4d464f4bd47c495b22e63f1b1b24a94e8fd2d6651d5f54c7b33c6392a8d9214f5729bb6c6dace865795d4d55328c5399e9bace6707)
(br 136
(br 141
(k 8 16 0x1b552559169303459aa62aceb46699ebbb5a3a939585499ae75a519a26b4553d315675b9530235b5b4de8abd2c2a48b4a0d1356ca3ab7795266a5264e061d2d5b55cdfb4cd6638d0c39ba868fa729893147f1a5ee1450d5b44e6a9395b50d4f57e6e56d37bc95357c9bd16725ad35a4ac2acdf4bba6e8fa724e467b36669894b56d5747d492a69ca8aa48ba37cdb7d19f9d2ee59a62cd9add4234832dcab5992ec191f0c35e75b354c5334e55a28b3750c2b586bc9456fcd53329260e8b39be86189d6fad73550c44dbe42b4b334c71b651764cca79be9997eb617f5b2696b2aeadb3ec5cd55f2cb475666e09a5db0cab1bea7adca7b6d5f4194b50d534c4a9cd4a59bea7ce4a9d66272d)
(br 137 (k 8 18 0x4c4b35ad33177372d64cc8b4954f4fd7e22d665e52553d76ab5dcc72ea98ab2b2aaaa796a34ebfb58a72d56b4fd4c4ce72c6a62a4ae2c2ab2664ad63557246ca53eaa555599292561d4f2b93714645b1cb3116d7318bb4dc55b5cc7378a7a4abb1565db5d0f4709d4d9465989ca8f65475554949caaaa7df56f55969297655d5354766e2aca363b3c9fa668e93f9a8aba67835acc18894e4cf2ce8eb5e2d564c53f27ea7aaca7a7e9da99694c5355d559306d0cb498d966ec3) (br 129 (br 155 (k 6 9 0x3372d5d456d95350adb2965618c355e0ca7a66579336b9875312d2ed3eb2aa655d7c5d9562ed8747) (br 85 (k 4 6 0x4b982a726c4aa9e53906b314f07) (br 71 (k 4 6 0x16641b3d5316a53adc2367edb) (br 78 (k 5 8 0x166b72ed6b54c59d1c3d91683966cf12e59936c3) (k 7 19 0xc7936db58cc937caf2cccf2666fadcc351c1bf452f8db27cc35392a41a046d96e679878b27e106a4ccd571932753d43a2df4a490620d0257133264df29c53b0e8a7329ea5a86a38e76f1ae36d4e5195e5d8834cd6e0e64092ea5a9d8753))))) (br 153 (k 8 16 0x4fc234c92fcc616c9db5a7eb305f9ae53dad865b9ac31d7e46853a346f2d424481214895694e4aafd867b2eeaf8c333c5f99f5b3187b33c9a8304edad8663a2c6796e2045acdc31ad69f90a9d61a6c6f90a9c98ea30adad35728d124fd5b3d89b28d9e0955f92767daca798c66cfd66ab1666098e988a2acb31304cf2694514ec7293372acc6514d7cdc811ae53aaed623b9351450956cd15fa291d9bb7e7edb) (k 8 18 0xcf4c52513a5ac53a2aa7271354eacaa296ba9c7ca59364952d59451d6dbf2c78bb5aa66068f3723e28a4767e9c9652b44fa5d3136697370ca399572747d662722fe6fdce973743caac9d061cd0f27e98ab73761837e8a9fa733743d462725c55959696336d6afcdca5c3d27b196b29620d02558e72729ebfabe4b67e146a72651f3713741e6a96c3c5be9eb5c7ea64c4bc93f4b56a61a4b3726f1f28a595259bc9e86db1379f95ea78b31462f5be478b330e965bd5fa189f23ea7376d96b286478e663b6e3ebb)))))
(br 163 (k 8 15 0x20e95c954911b50d8e599075f99f1320e8797656d3781a6652428e4a56a72bd89a7c41e4aad89b2cc55966bd40e262ccbb56cada6f034cc4e57b134fe6c56e0699a5617a37957034ae6ea4937879074c467ab49919f4315a5ece6276517a81a5aab88395a43c4d162ccbb44d2b50e9e4dd2b293134c8abd7499304ad4f52d5aa67531378da7e4de0699a4a878a3236ad206a4a645e9b34317aa4c9626c3157609339c9be25cb34c4cf304ab9b5666ba1b250aaefa55ef25f67a40889144c12cccf639494e53d5cc962636c67c4d57878459bebd2845b8914a9562dd72adc0cbf1252d57e5999f1383c7559) (br 169 (br 154 (k 8 19 0xaba7260ab72b30d3f2b71b30260a573702f8e65790616bcf96d4eb735c41abecf36e86a5a6650d5b8d8c38f8538e6579af432ad5730e6f030cf8da870f2babcbb2428c31326194eeca8d1b9cb4e4573a2bac3986ad214bba2a990d9aeacb39bf84f63703524d9ba8c32cc61d6c50b3d15b5982264a72d4ad5ac5193256b0c631765f966619ecc133e871310314c736d85eb6d4655a66599032075b8d85faf5031652f556c7206cf2ce2707) (k 5 11 0x11327e55a9e679aea587f31ca333cc1899b699ce44e4734ddb65191f59855afcb3156c733e2707)) (br 172 (k 7 14 0x20e819ec9695e81eb446cbbcae0699a0eb703d956cd1b53d818ad4957a96a92db15d33606aba929695ecf2366d95e50c8dd6d0729c539573f2c255ccc56ebec7b0655cde06106adc6e2a2931b2ac8dad73731ccf89a7c59a665bc4b906cf27cab36cc1cde0614296b3e27650d78d96e8a89e8ad5ec6c126364093adf89a4ac3) (br 175 (k 8 15 0x56d4b41d3f46cab207332371321c598b320d492ae0689ddc8d96646cc73d91b2ac6914ea5ab6aac1d0fb2b6c2ccd781aae96a9240d0f29296c4eca4555e4fd1b44caecf1075ad638da1e5d855506a4d0d5b41d1f4fc2856a36d1b56dbf37818419570358d559993728d07305252ac9697a9ba931b89a7c26337a191f4e55b8da1e43d3fa5a66524ada3737819372658b28cab17a6ca069ba931b49626c305992e67a7e4286b3928c5c99e55b050720ea7b7e0633c5cade9b99edf3044cd3d55c96271d) (br 142 (k 7 15 0x27ec35dccf13f47d39586ee619b60f255acc97b5adc9fa9e95a8c5acab5b9ae6d99ec10a5cfd864f91f6d99e95b7c5f8972ccb5b7ca32fa40a669aad7256182853251ce4c14959f130a4c95b689aaf0f2c647d6653d6543d775185167e93b6c9f29eaba96bbaaccf818cf4fe2707) (k 8 16 0x2fcb32ec53a4ab722659889d2d574ce36818b350c20c9719457a28b352452eae19ae250a9d3a55c0c8f91e83a1e92c6d6f77266579665da062d659c6c419024ea36b5c0cbb5ba7ca2ac6988a2ade55a3650cdf46e6f0315b8190a5ea3f0743d4fcd85697a39a728d9570343d07bb8b31564c54f9bc0d0fb2b6c8984244c89c0f064cd134f93344d653d9496d91353c40e269f103899eed65948322cab36d8f21f2d55c274c7899666dd242ccb725d3a40a3644c8355c0c41cab81a5687abeeecf09d26337a1a9650d394f54b8d89899f1b2d667d0e1e33e6629ea5a673937ccda5b452ad1b06fc1b1f378184bb7c2164a4c946ab06cd2d33bba8687a931b0cf4554fb5b06a1cde26c3))))))))))))
(br 146
(br 135
(br 108 (k 6 12 0x5bcc75fc8c5fa46558ab639af1b12b4189b4ac7d20d17b18c72ad1b25e464ae66db1162ad8e53db70b18e2ad7f1304b8a2ab2449f29d0a2247d4c96ec3) (br 92 (k 7 11 0x41e46ab20d1325e91a8c428e68aa3689923304a385b1c1e53f4da5683850a6e3629a7fa672b48d56b71464187d19d0a48e3e23e7d4754da4883a8c9b5e99b50891a153157581263159682f6b6a5a6d234ae2edb06d2254942853a146746c71264b796941137238f853d3c42a6c891c57ac3) (br 164 (k 8 14 0x7fd748f64c97514a18bf91a6625d4616ebf35ccf399234595f41c6c5765656cd729b2bb1a964d5474452f9992b1dc96a0c8f31d6735c2b4893088533582a887258cb11151d2fb4d24afe46ab1568d855d35357f8c1162ff91923247474d51d63851bfd1d46c278bf7fa56ab67855afc9acac8b6bc4c246ab95896c8d332574320c8b6b9bb247a113d8f0b2c27fa564ae5ab38c14b5ae146c117c894b69e2424a96a96cac24b5ca28f9335cd1f33b6c5f8b525d312d7238d8692646b20c8944c4d54134912bf29d56c3) (k 8 18 0x5849aa842fc85286af414848392ba0af45195a4b507444bd23d562ad5e3fd2345d1115e88a8d7e444bd47db62ac8146d861b588a42a2ac35528b9111336ea248a847918d0f5a588df6f24b46d987512a2bede499a1661c4450a5b61ec8a110b4bd234465ad29b55151a36d423cafb89e491f5e4639fea2a6f5114257a5a8fd8499a868598711dc8af222bf1625eb6cc316faab4ab0afa3cde752262bcc6d131472342cdb30f32890b8a870b5454745d4148e5a25b4134891cb4b50c323ce28d888ad29e3e29cb5234cd2b54229e95cb496a56a7a2a83d045465b7113396d8438913212437347f12199a0aa32d14196ae6692151f2669ac47522a2a11434148450c46f299))))
(br 150
(br 136 (k 8 18 0x11348c586cf0b29f774bc489032145c7f8fe67ab229f4d26689a9f5948f22e494b4ed332d6c25356148cb5388451c5610ea46a2b5105a2291a495088ad87722a359266a8a877145f5299123c88b2389426918604fa6cde1652cdf65e662aca7bfcc7898c5aacc751646894fc59a26a793317ec5acea1c8d0b0bd7fb16b79562ad434fefb134488aa34a2df47534e242bcb726e89afd0244cbf48ce636d132fd1e224995598ed9) (br 139 (k 7 15 0x56cbf0c7ad97ea352c67cac958a32ed7ed9b271b25653b270b23656c4557f1b518cf2265685dccac97214556d76679bf591ff514e4db958df2ed7e272bb8fc8c5d94e679595ac469632363902c5885b1efa2638919e98d65fe2ed7313262b081fd45366fa5ea5c4cad57248c2d4b7204f2c0afe36c3) (br 137 (k 8 13 0x1395b5815c5215ac8a9be5c98e2acc7ad99f592ae33f1e0b71556d93ac9bf7d151313395645ab1a6caaede0bf33e92b8ab2abbe855aecd730c6bac57214628ce2429328d17e59ac58f23262156399022da0cc72e6b2157594c549262cca92c71865eae6474d0d26b867d65815c52113e67ce5561426cd64acdc46cce5215c851a7c5aa3d8f0b14fc4a7aaa94d57ea25457d5c94d29ab9989716241ed564b9812cf89469434fd3f4d08fa36a19ec474c7121aea7deeef5f19d35d1a559424bc2e922929ec8d672f6b8a7aababe1bf732b457b3cec9dcacc9abe5995faeaae6fccc5342d5fd1a58d3eb2ff) (br 138 (k 8 19 0xa1bea9ac6ae21c5a9c4ac2990535132352f1295d4531040b6b2349d2fa88c26458911250df42ac50c6c85a4e91bfef62571b3ff3f99142989228125ea5ae295d84f22dc8529ca11a15b5613caa3571129131c320813caba95c6c6ba9eff31c522447f8e655b32409e47236c91a24c342c51accdf24863956a31236b94e8537cb235259104639868925e95d8446a142dc8a46a85335929aa08c483230ded810c3b16345f6b3572f651a7f41257515587f18431585514b9612f54298ae42aeab95ae259d572db3f2fb71918acae29fc8d37a395b2c3712e3578590b46e8339) (k 8 16 0x15f2574114d4f56d44c85311474cda1598b9a349f1ee9a2fd2b4859e4cd83988d759e47592b2af989918519568d1ee9a2bf89989434cd6b51d3e4c523a0d243a97a27e9ab913656949368d730d560f7491e46910a99468be2926ca829cd0c26cad4f539a1b5c6ccdd2e50d374494950561136579be6d9ae9708f2bcabc1b26a19ec26d8663a26b62c2d4a64695043fe864cdae95d241eca32666e478429bea32ef33959af592862ad4663ce59e264ad06ddcd4ba488f132479dc4daca728d089469e4235fe831b257986972ad6655c7f98e5cddcbeb134517359d661bf3d2b5ae5156f95d64a4ab62e5aea1dc44aeb2296b92cf59b6a8b41177564b335d2b6396d256b89af59ab9b33991c2c50636a1a466d8a4a8297c8cdb5dc7d3f)))))
(br 145
(br 136
(br 108 (k 4 5 0xa2aa25129a3ed5455a2eb5) (k 7 19 0x13715663ded1703ddf4ad60d6d2868a6c409ebb52d6da2ab47daa9455bcc7456a24884f09ea8ab47d11abba5e1a986bd674aad34bedb56745eb2554193055117a8ea87724c4534bd63a2f59d4a248ba6e554d2aaa81284d2df5137916f40afa5555124712d49a4234cd2b6b25669a19a8bd668a993325f866d0c5717757e96669be5d956bfa2817b77474ab2eccd37d7f4547866d0c8e99aa68725eafd8f49))
(br 164 (k 7 13 0x2ec5fab250ca1cfd577f81bcff5fa358e5c8bf565622fc5aa7ab961c4c2d4bf63b32c59731d0468a261244a1c48cd5353da0c6ca5a66216ba28c85609226ca722ba2f55d5c6be5c6af4544cb946c2ccc7536ba6fbfe865152b0d489a575d534a28d9be933a6ab4aecf6b30b) (br 152 (k 7 16 0x9c9be2e543570b9aba149c972acae6af0a6a82cdde5594e6364e58e9b9733b47c31d6e43b64b9ace5168657865d7e6fc6d8b56d6f9da3e6c94357573170d95595717e67ced1f3658e5754d5cc4c0f33b215592e456a863689a3eff) (br 156 (br 133 (k 6 13 0x575331be95af42b32b50d714cee6af20e898cf2bc6f1e4ab639666d857b1cdb2cf3215650df56b17d50d66575715eb9a563ee3cd9) (k 8 19 0xc70ed7f2b1ac639ec5ccec31cbc942bfbb8afc496d2f682ab18e5c8734ecaf02f50676258e6d295ebf21d568b11e5c9574ed569b156b317355d3b366b2db18e5c92e2768fd14b931d7651495b1d4647cc728d7e61c5cb78ab2cd7e574fa1568d2851ecbc74b3ae6ae9b25ccd98bc6cca99f47db155c17f3b5651ac7159ab8df9da3e7dbe8aaac77de695730c58986bdce8a123e34b7d566ae8d18e3d1575c559468611c559aa8b44515e50e546251a4d2ae8f9f6da55d9a47cc72bca19ec542ceae63db1163284b35fab2b7d5c50b655614228c9b2ad7a8fa34508a65fa7b1d28e59ac58e2adcd1565da3aa15557313)) (br 160 (k 7 13 0x14522e8ea0f3b22e8ab6a852848aaf44ed1fb68ba4ed1f9e8b50da8514543a690b46e3a0fa975e9b15456d4f51d50ae48f90ba188f47c774ad6d4f4cd8b93f55d1f3ea64be99a285519e96d4f4cd579155154b46d075e90722e83af535336af5920e8da6a9fa2ed9) (br 184 (k 6 13 0x5ea3aa1143896948ba268d10750aaab926445d154688d42b722156fbe9725a9734bd0b3fd1345d15508b93fd174555e2ee5cd5d133fd155e9171568a93289a2e8d30e7759) (br 188 (k 7 17 0x2868babc56af4cdb129aa3aa120e9ab12b9d5450aaab92648bb641334dd0b5d1356d1b54d3c97d0a4992251a42d6a50895abb0b3fd17454b9579772c4b930d133fc55cb13c91ab9923074557a1e489e6cbeaaa5a94248e2483a8a95a6aaea2e89ac4c39d91346d0742db359) (k 8 19 0x15d2daae91d5095daaae431e268bb64a2a7a9b9156c47956c9185a5e16246a5f0711a589871744d152268aead7a2e4ff256b3aa25455d59e2a8bdcd5e2ee6195e3d2f4558ced74ba268da2144da699a5e9e41dcf2bf33a164895e89a4551759d7d579436a50a8d2266fac641e6e099cca376d574cd1e4912b61697a842e4a1858b957a2e89ad6ae22a61244897046fea45e87e268a49b922a10b2449e45d62a83a2e89ac446cff5197689e6c8ba6e89b0e7615b0b46d1345db3591174f4468f2418bd5fd5c22455a5e589e6ae851578397e9ea84217073fd1545eaeaf2869eaee575774be0e4be2a28616b3a268bdcc50a648da268bb66b39123a45cb9474ff4555e3fcb98f8b54c9176c91733a4ac896a4b9429c1269433b22e7fa168a972af2168da268bb66b389))))))))
(br 155 (k 8 19 0x28c46d3b5185753951d65425a8e6db18e2569da8db6ab1b257a36b34cc18cbbac86cd66aa554de5545233d6b5567246d3928eab1bd43a08646ba95d6561288b95e4d912e6cd65393c85d29a6f2046ca7257a5d0610a186ab57d645e92e38ce51a31c4cd439c8d244932cf18e6dc1d42264b92765794359186d95ac2d1f036d7a9ea8f412837d724a15c9315554d5f430e766da374142ef22e30b9cc549aa42225865988d2d4a16da6658616234a12c8b7a863ea3485a66b7a86b5287322d4a1142893488d2d4a104ba3591556e25f94289164aa96b21ac9592b24c559c894499a166f2fa832175509f4bd1d6d986b50b561afdb31127636f3225e46b6eb25d85093361504d09424b966a6ab7592e6162d53b4ce421733b50d0b8aa3eff) (br 95 (br 160 (k 5 11 0xd2ab2365599eb31871704f6b628cbb26c85a6a63498d8b32ed3b8fbfc46cf315) (br 170 (k 6 13 0x1599dc1d213fc9d93b27ca38baed432cc4ed5945d391e4d963b322ac58d1ccfb789087258d24a8e24ab9a479565ff1318eb0a8a5255d3351f7fccc4ee261b3138888ba0533b0a8ac3) (k 8 16 0x1395455f3fd11236a58ffa4a723491744d153fcf3b911545cff8d94623688846a158e7fc4d569591b445153fd76a10772851f3c8816c8c715d615148f36692b50c736a16d7e268a9138b8d98891b1a5497fe9489a2e8a9797f889a36a5b328929688d65394682ccc3ac9e469364a252d434cc5dc6d2b508793656b9b22e3b8b1509132b298a3e90c6d1245d474473231d4b46ef246d113493326b1b3fe92445176ce447f94699a2645441d8e11a8b68cffafc4d563fd11598ff157135da57871172ed39585498d986999495348dcd51722eff4462613355e268ba2b3920e44e2f592c2acc441b288a66abaacc78993b8dd26977d0ab19f1b31e2627267c6e2a44cbb30e2246cc38b8892c5795dc69226bbd25ff73))) (br 160 (k 7 12 0x9f93260ae48f31c53572478af63c2c8d91b9d95e8fbfc2bd67071318d867a0c98d0ca1a7a8da8d2b262bb8b9352b2db8388bc6e2a35cc719a5ec5457b3d0785a8435d2bb1906519661ecb33044ca72138decf0de6c5ff4d85a3a1ae639470b52c4d8f651b0cdb1af1b2ce2a2bcbd55c3ea72cdab33b52c51a771b19ea39af0b2ce0eab) (k 8 19 0xa7cccc711ed955c6bae653a9e89966b3959a4a730b2aea4a624e6171d14f6391eab9b2526171b1669f8d9224a22b4692054d2547daa9134fd1a4fd5150c44445674e52b2de664fc8f0f695b3e2659c1c5989da5f595e561445674e52babb1a277132cd8f1513b44ca1446b234911a49b217572187355ad59535474ec30ec3171135591e63c44ac945a7a7a88c2cb7c1e962e4b0aa285ab22b48d2851d36469566234bcd949364998ab31e268d94f4f6168ba0f4bc88d9524b90cf89a0e8b95985d2f0e0a12be97595c44753223db3112169aa3e42d435653b11e63cd51fa58a5aac8f88d26fa14288d6469156a298f49364b908f31e228d8a125eacd2463c461636d1b44cc38ba0f4bb9ad459d494e6168ea368895736533898b331e0e1a4d918f492e4559025c94953d3d85ac28893f44e2e83d2d6b5f)))))))
(br 136
(br 131
(br 145 (k 6 9 0x15919e4c8fb6b4c422d3b51a166d9374c4bf59b7cc289bb6439bc992535454cad4a9a16a2a3eb3959988fb33) (br 95 (k 5 8 0x2acc709fa9a8e59854e7264a9c9da6b33559352d59f13) (br 135 (k 2 2 0x264b5) (k 7 19 0x40b6459538b328d32db2bc2275944889bc8d2254899946d9ae8d4c89be95b95f6725ac992673729ed25ad132274baf8a7aaaac8984c51d6d95ea74ccdf9ba8463662536aa13652c9b29946db2ccaf1b64d94699addb24756125f854cad444d0b4cd5607b5390e6792e509465ea745a8fe5e90e67994538a751a3c51aac736d8538c24ca6edb1cd332ad6657828d3a3291e39b6d3344d0b6f96ec9))))
(br 143
(br 135 (k 5 10 0x13b5acbf35cb5aa622b4326f6b2de764c66625c56cc636c328aa9c8c6196e5e942604995a992db) (br 100 (k 6 10 0x41a75454de762d4df8d84ea2e892fe46bb2465a9324c44c6c27b2a715538b52a6834cd3e29c53a3c9959b6c27c9929cca0bf612e637a7f4f10a57a253a5357d1f49d4de36c3) (k 8 16 0x1431f5665795a8d0c3469be8bd545d96e57932568f46fa668baaa274af0ae47ab51a5b046a740946146922ad44a926c9444c8d75696e57994619be6b91e26d765796e6f0af61966265760bb388f62cd32c31611dc9b6197659a9c4db7e6e9714e998224996fa2ebb44e46a122e91899c8cb753cff5993353cdf8d92352c98a4656d4b4eeab451126ca72812936109b4ee9227d1248e726ccdc60e6f1b619232731727d76bf1658eaea9aa8a2858d6754daa93748d6929ab4cc5510db5d4e36114b49db6898b761d54aacd51d6c93146c5530c6197e4da9e569a48d98e478bf298cac2a9e568a42751d6194d8d92e568e6920d99b8bb4d0d99ba751d296af94d52e874915aa6e1450e928ec8d32b5)))
(br 137
(br 150
(br 152
(k 5 13 0x30d3337c09f5592fa328d866fa2f390c3591be8b832b4a248bb645a93942912c9)
(br 194 (k 7 12 0x4fc53e9a2aedaa8a64a7a46468df37b726393668c6f26cc744da42169e13e53a3491214ab5f8b4df512c9146558c25adae599715464e3998ed90ab4095a4289729eab4c855d5cd9308d9ec9922ae639b281327824dd1b31ce339) (br 200 (k 5 8 0xb348ca7da4892d3892a69bad3592d2d908953ed25a453512a7926b24dd3f53db355) (br 206 (k 6 10 0xd9485ad4d464d34488c2285326c861325593642b75238a6436892a1208d95a438a66425a5894e59b6d) (br 212 (k 6 11 0x30ea7a3c730d2649b2ff186a796aab31c6f8d730cab4bb423fcabc98a9aad1bad8df30d66186ab31d9e37e476d) (br 218 (k 6 12 0x26648a9e9c9023496d6c9924c964ac8cf48c97326daa131a37d17469895ea6a2f6a9a6a4d4ad90da4b4b64a1a9e99e2456e769bd66da89) (br 224 (k 4 6 0x14f2b2cf6855b48c365fe9bba355) (br 230 (k 5 7 0x1b29748cc91b29c9935515546d924ca84b6955b4902c499289) (k 8 19 0x4e55909248c29348ad4c9936d15a309b22a91753c925a4d93286fda4d912356dc5267b953db1acb42c0933b49434cd67c49937d1b1ac959dc9b265b6a24665d168589b69514e5326496d685b9264d932512592726491253ed2ada4617e5a8d3696e4d94e5212d2b890465146893126cab54faa9c49cb12ac856d45694c99233d5b48cb2325590bf4fcb331d4e8b9be59aa891afc25cb32845b5519459e5cadaaaad38969364b4989153dead2a8b72d2b6359bedb513d9)))))))))
(br 145 (k 7 16 0x54c525b962446b66a212e6791e60aacb3182a3286737d03d8a244aacb31c4a3619be8baf46196a54e2ead09726cab2ecc733ee656a745a8236f30b54d3204985b5a64ad48bca89f97e67b32b5aac5ad576f1799f967372975361937275bf4d13754d8631e2e4dc9d6f8992de9baa6c337e9b6d05fcde92b1a961866f93a63d267e31cb3cfea217659946389024eb0c4da64df9c8df2d6631d) (br 100 (k 6 11 0x971773f29cab12ec32cccf14e989563d9866794c42cffa7a2e46cab619662f5be67a242aca7619662acb36799445d1b51916598a329d862145d946478ba8910a5d9f442946bd11653a8556bf) (br 155 (k 8 17 0x4744d9b226a994ccc887ec329d57690bd90a63550c34ccdf448a73655a5119e15a7f27c99b3c2b50a9ab5cc755994224adb48ad224a248531aa825dae63aacca6f0892b6d22666fa24ad2886798e6baacb32b4ca5e54f37eaa830ad4c91d2f5126c83fa964fb0cb335c9b0b34c94ec755a3467890a14d9244972728d92ea3618596929c8a2b4d351d998974fd315a455ce4d9539bebf29a8eaa229ab2a6aaaaeaa8d2531348a6a3adeb4a56a43491c834c74ad53531617322d34d6b51d2ca9aaab7d59d51bcab22b44dc75854c9b2b509cc75359faaa2d662a1) (k 7 13 0x1494ed3f266a7cd49ca769fa671d49c9acc4366769994b98a722fb5952539a688da9a8ea734bb2844a726cdf4519a869564893649ab22bca6698d2ed2bf09c9125ecd49994f1d5fa84156a998e7fc848ba9a6fcc4a99532a72136557275fd544f99e7fab26c9024d56549d5156431e668d8ad9a9352653f8ed24d90d22b5bd9a9b2bcaeaaca9b31a58d92b26ccc517486aab5)))))
(br 161 (k 6 12 0x16a44a726ca9b2d43cbcc8c11b5f92ea32f4ad2ed861b29720d0f2854e09b4d2344c9b2ad1326ccb56a49e6737) (k 8 18 0xdf5a95a44ab29c9b32d146134ad2ed456196a6fc8c4fdb30f159bc935372429429adb55a2d2bcdcd122d66f951566f3734d8d92b4899889c9b36d2629b169b6a2776284df186286f2591426096a305369912d4db644c9b2ad186acaf21872d5e5593e84dda5596fa270a05d1f4ad4baf2ac856a5e9a67a7e9913337c7db4ab28923699a1681b66c20a39da6628cb527e36c308536586ab2ed7f3719561b0e6f8d90a32b51224ab22fe7229ca36cb0c5f9b2b0892bcab2b517691b7e6f550831c4a7968bfaa8d98797956487d4cc72a661ac64be76db14636d871b186a9c2ca9aca859870335a37e7f339bd3c30d3387a46aa8992842ac972d4d6c59074f1137314d44a7f610faac88d284b5c29214769eb0a6c5873abe921b69395a69a9aaaaad0ab30e365dafe6f49)))))
(br 138
(br 131 (k 8 15 0x10b26c5c94e2bce614f9daa685b1ccf8996616d571b60628d91077530a9cecbd6dae50b29cb3a0aac36d3b5e9725995e1b73b2f5032ccaf27657b3d56504a737d4337141559662acbd47cb313b40d3a51922a710a8fa06996d9032cd6e206a733c6d8d63da7695a2685a8dbec9039a6eab28e365994e6f84e5599d9929a959aeaad4727ccf89afc4ed21a98556768fd0451a2c996da9ea1898ced732f4bf35d470999db3e270f) (br 137 (k 8 15 0x12d25ac34dd2329e6192eab09f61924b333c7f4849da3e91a5ac7246ac93b4b662909035553729eaca6a85cb5239c9594dd2125aaa88f91a6f39b595d53c6194eb593b5650ba7ce6ae4850317a9da07394b69aa30b99da169a9fe189aca736d2733d4c65a1733b28496a42ffaa8284c99da6b514c5399b84c8971a4a15893d4ad7aa3162c31464e5424eaec8face462773707b2348f5196259d4cc35fb7c43d4e2473b43d326f89a2769943d3137cd28fa06c10aca7ac91a5572851f2fed2af9591329ccf4b6e165a9b8df564c923f353fe631b) (k 8 17 0x186a0a5b1b36d0310f51a0691cac8797e43e634325a60a573d27a9598211a4fb7cc11431b282a89a6f2237795c531485121234ad7290b7c5ca06c12631bcc853a8c6d206959fcc74867218653a8c61c6c48d765193e818bf61b7ed3370c79ca828db22aaa6205b4ded22dd6726cfebd9231b0df2dd5552ed2c68b746c7b26cfe48c0c6f97660a373b4b853a5681976598c32cf0a99176206a76d8af61b7c274b96196695a06b70a6cf591a0a631b6498912eb93242e537ab98f3919220a73710b995eb325dbe2e4b761da44e575328ee4d8df4bcc19eb22aad064619a469be45c6d2b0b76fc8c5ba3629c9b6f9af035091b48c46cc1a09beb326e4e636c35f8b0b0e1f1f)))
(br 150
(k 8 17 0xa1a5f0f42c99a6281a1695c7408f516929891736ec2df089324b9b09452e6932f1733981a1e025d334f5045dad636504b795a66ff45e431f172919921f445a49234d75222e651429b53d3219f4f45f3a1b251aac194bf91b1d37b6a6216b55ea7492a73924664cc4810b5326924ac9b98ae4afa6267a77376f8618f66495b9ad2437d93318d93b1124cdacb5b0d3319240a464dcc79ad0c6b84cc8c919cd6b32535a98ca408bb324b525c832ccc390a5a92e9b7f88f97a9712e4f94ec923eb55c96b4ed1d4d66edf2669e96d566761be6ba6698bfe9a224a6a6eb494da4a62c92056d8ea6b1b90a4f13)
(br 152 (k 8 17 0x5f9929bc7cdf2463253748d4d9da6a30db230ca6cecff8fc4c60a869794d898c355e3f0f157136853664636d4f97c1c8fa1f1718246c8f14653b05ae1b32331616e8b2d63646e7648d4195a7ea3256504b591aac366468dacc91a5616a44d34c14e5b2b28a79be3be14136c27d9d8b53250f8f8289c5614e542db8397648d3726647cd92056a53a6ac1186139429b2c32d5923066b1b1b25a8c74596653c1c4d5239d89a3250a30cb326e3edf898b929389535611447d16e28cb38390789b2429e5ad2e0eab2de4cea637c574f247ad60e1bf1b615af238194143e2f1d) (br 154 (k 7 15 0x2471f23646cb39b97eaf8c926579a084cde561a885064659db4a740d1f53ca0d86730708da76a8a8d2383a928fc3d1709da0779839820cf25cb356c879f532cec6c17eb537e36c1a48b6a932353cb4a674b9cc4c139b496a64a7b3b2f29caf461a369cb662646d332d253d694cd1255569506b224a721048964af4a1aa699a369ed5c26eab91abe0e1b2bf1865ad04c9237371866dc3e3f21) (br 156 (k 8 19 0xc94cc4f6662bdbf23123c2857aacc948eda172d48e36d5557b410df5b54d4f647132aaa4a86a2a7a6486fc8e566b90732543a0c2c1935589c5c4c98226f0b22c5f9569b2cc59d2c6497f3b03790aa325ccf27c732cd922774152d3755942db17f2de5f9323ed6cbe943372776da09572bd734dc57db6ba6fa7b23838b4a96c948e0617f771726f17e6483e97e32d24c9428c141db23257a41ccf0ecbf29d3350cdc9da06508c1ab9b25ad8e99d2c2fcbb0bd6d4f2b4adaa49f6ba6093b5bc5da14d92853233ca3618bd4edbf238982e4bf6193e9d983132c2a4b0a5258530a99d1647038fa2f1d) (br 144 (k 8 14 0x4bd2395a870f24655c2c4dd236f8df56636a19232fd0f4ce9a37d1b2464ee1f4d1be6095b5526e6f95b654286497e9bb7c9bc6ca6b72b2b12acab57a50c9ec6db3130c98d8324bfa0abf1b4ed375d82656f59a668db25b64dd55899553262e2dd57145225871b4acab982db44e1f1f12343cc9308c96f85b68365099db683592caacd345e50b32513b2d550a12f6924685a837913391a83591569b94d5161eb91be998db44d4e4f9565f91b5b966c95e81d66e64a1e2d49991b6c5baccd721ec70b72b4b39193ebf6c84385c8f6df22cb551937234cca096aa7a66ab1565a9930b5785999239a1edb4be3f07) (br 137 (k 7 11 0xa58c754cb99da7ec88d940e7b0711e2d572df2aeb595791891a649baaf9d30481d349197f896f831260df6765d29a33e76c919230cb553cbf9bd1c17e5db599267aa62d263cde8f3d0cf37e6ea5cae3749) (br 131 (br 168 (k 5 8 0x52c5aa1e58e96db2cc504655c8b932499b695b5b4991f6f32309da4f615e55f6496d1464703) (k 8 19 0x14eb6b64c91576255648e1e2cd926e589b6ae453499c28a6e657dec90443cb55c999649c46c992c4a845c9b26e589636dbc1189389b22853260ed4cc8c6d35b12575d21e5a985995c846d4659e1593a916d91a969fa4e8fe4460696b1aae93cf42acb54dc9da3e97c3d7228d0b2cd3221edb1cc5e9431b58d0b2568da8c57acd921934b81d8454cb39b95d5161e61448cb3c2a644ff4ac0966350af4ed57a9b06b995791d349fa8ac6e24aba8b61a0de40a6dba9ac6282db519665f93d305b15b4a2932c6e14bf91a077111f4c855b054d2657223685acc9daae8fb6ce25088fa645d23ec12374dd496f46d579e87325cdf17eb7d36f21b75358c9b15743db6a315eb32a625c73519671b1562cd930b276afa3ea2a569ec0ec369)) (k 6 10 0x2465d8c34cc67c8e3646d46979bf3740ca5a825244ad6e4ad3f6fb24a12da54d45a4c8e063061f1f))))))))))))
  · exact (br 131
(br 101 (k 7 14 0xd70dab1a6b3d2b42f571489ae4f95a13f3b2ccdf190cd27cbd50cdc2f5432313da08bda5a46505236b95a306d5b2ec98d6a34faac8d88dcf6a62968bb3e568d73d15ad9518db3996627a9f27a3f95ab357a4628d232be4ac9) (br 109 (k 8 17 0x1469f35c5b66a88ac2909272233f5ae7a5ad3da29630cd92a2e27e2b3f22e8aa3f4b13d516429da528a93f4ed6392a5c8a99a2989ecad1f39b1c9ea4a9ac9eaab52564f92b6088d274275294a94736a433d06d4851a4ed145b50b355a84ad1754d2ac2cf49d4d543412f4b1ade9fa366f95d554cd4f5252a77f5c49299a9ed8cea19a2551a9ecec9328649a84a299a9eb649ec7d3e575352f44ccf5226bc64285b2638a5a4e9da5cb18b1a329f9db1d1b49892a7a9336449a6ac7c1849b1d4b1ae92c6ee629830a2ac752c94a5e9749e863188cc6c9759afc21632bcada24ea7146bd2fe7a12746c56aa275295b427eaad849d223294a91bc2a433d5a9294651b1424854f3d24294af5be294bd2dab8a429ead64ac9) (k 8 18 0x9aa66951ae95adac71292dcc7a2a66bd33463a565ec942dcaf37cc7a18c613b5fd0666326461925293b4fafc50adc772f4af28235e3291b1ccf5193348c6b95e3b98e67a8cf62c4bf2bcdf17e5b92e579be9f398495469f1194fa54c733cdf49c6c0ba4991eaf2142be6649a8e566493e24b2b5e827b55495455f8909cc6149d35a0cad196391f4ac4f52595b1dae67892a763099a8fb1ccf2f4a352c50a3e5eb5cc92b646ab0a52b5928c96a4e92b46d1948d11518b52ad1b4659a27a12b6f259225e893a4a9bcad3346d5a45592af0c957a5c48d1b57a8c48e6a8b96f58ca346d2795ad421c975691b4fb357e1224f99abf3256e049db57f5fd05252d49d9268fc8c5fa325749d91a442aa8d1b446caccd919d58e1452a32546c8c8dc65beb3)))
(br 143
(br 109 (k 8 18 0x40d5702ecc9c2cb54552ab62762a59a64851324f5051762fc956393a7b5dd4a678bb33566664950c95b70a4aa662a33cb33349ec54e222acd166bb4791533ccd42c6c56cbd4153d45493acd762ab156c99a20b1533d8f1124e3f95b454b32a7275d9058d90511f2d6689933d1163c945294e09f82956a556d1563966554529672b66b2c3a956829215b5555251a28e8da0a8d9284cd5340d3f8d35e2a495193e971484b8a436d24f25524cb968b54145daad3a4b5250a5908b236c159ac1) (br 103 (k 6 10 0x23657915609aa266d541882a36af65c0c818d5444cb46d5e2bd1b4e9254459ab312b4ec9b42daa608ab51e4a88855936a2cae36c7) (br 107 (k 6 13 0x5b95a6a983030c181ccc3053d8dcad2312309292b05370b11163a96162c12de06930ad8192a48cbd63982cb11b48d8e9096a48e56ab15b44aee46cc74b925196c74ae468aa2e4153d4851b81982bb) (br 95 (k 8 15 0x27b2b3242f5494ad264ae8641c2d230e627a2a938ad5548db274732443a8e93cad1557895c6d2715aaf66851e3699a4f2b5a8c12bcb52f5714b8915c420e37472b6b6a0aa2a5a66a7b2b63acc668ce4ad2719d82579113058eab2664994749c48d3343a8e4ad1b4ce4e4bd1b23d2f495986aa5f3346c46d82529cc47a36932364baeea393d93a6eb39092b5c496c854927a8ac6c90c9414b214551ab6a5ad54458ebb266b198e9586aaccb591e4dd671125a88b1d7717) (br 93 (k 7 15 0x17c671bc7f29c8b8a721c7f828f264acc1551b3c8ba43a42bd0b622aadb26964988192705379492f5429f14182a5a6695332c82a8b1b44482a4a66a5f2313a9799b5ba48ab25c334b238c6cb709d82942cb444d51965b93d45636889aa31c292d33482aaa20c8cc6ccb4467a4be5b852283565b5925a8ccbd051749db88a092f8cacd2d20a4be5b6919a38aaa92905659056ad6e424b4979aa65c8d7ac7) (k 8 17 0x15695acc599154f92a4853d59515368f30320a4147959a4a8ac6c44ab62948f2249f81a2e14a9f54d5b9084854b0546c44ab5664f4cd4aabc852068b93e9092a5152114aada2a9f25445d063cacd5e9d27a8d95a9112aada4612fa4c156d4a5454544aa2b3d81a4250d5b4552327b038bb648d92d484ad556062ccaf25a8ac0d564ab04bd24a88a1609593f855267a8aaac52a8eaa92eada2aa1a097d13abe97b453351508327d478d91b5b9973d8c849d474192227b27336564ae66b30b356cc195aac9ea4e5251597a662ab3d5256e6a983030a9a06a52ccc19585b2ad3e2cd1541b2e0a256b715650a0acb166829965589b2ad2ec115581a16312b0982cb50e578515665c565a32cab196a9af6b3a063570aa4d5413b5541dc432e5a4553a4697a32ec69112f2c543a2a5a6692f82cae46c7))))))
(br 140
(br 103
(k 7 13 0x147a4ab6418ee1dc6fa0d5b958a32747737cc165841a8cb56b84acc649b7ccb53c0c5392327a56b2d1b1551e51a56b555e15ad546d3a28e9dc0c56c8c519623cac32b46dbe0af28e5685c951b6690b2b695c6d6ab30b0a8ebfa56a72ccc16f86bb04cd1832743c938ce4199287a5685b7e4a4acb32fe36244c165b6c56d4faaafea38ce2fedf2dcd52de51e4e48e7f252b71b958519072b29e1ec7)
(br 109
(br 146 (k 7 17 0x41d0ca735cbf28e083a3a8c975dc9b4f5be2656a28f3b4bd7685acc27ac7bb976a52fa5965a596ba4ed2d6696532ef2234a4d74cd25ea1cb4cb85b042aa3c92eb36f8df6096a5ed452d5762947b32cc1638a3d152f87d6c5856b5755f958b343ece8d9aeb1aa624c51093c6a35b11f57d5746f98ebd50eb631d6b14ebb334b59ecfc5c57d1b5454f67649d5d29d0b2fcd750e5a32596324ad9aebb31d7b15) (k 8 16 0x515154b44ad49ae99a9689692653d943358324cbd938a796c548b979326062ae4e95d1ca3afe2cd4ea292b3d059a9c8396c2d474324e43a2e6b8cd244d90baba932c730686415454ecb2a2b2d22abdb0b2c53883598a732d3f085aca5891b4353a5cc12ce5a1629b32ca72ce4229c7b277154fcb31679d30487dd66a4fd5b2ccc13353595b7c669969d8855e8d932db513465982a4b347d04bb7d0abd9a8a52cc7b214df23c266865f9aeb3ac2a79154fd0aa722a85b2c2ce16a9a8f49968df23ccb1966fdd4a492a65a6423d063a9926b9767b2f0a4df4bd2355da395d234bdb2a16594bd3650ba289326a9fa4f432ccd719acb8a864d0cbf17ab335c23e862f5ae5fdfc2cec6649aecb0b34fccd4caeb492567b1b))
(br 101 (br 138 (k 7 12 0x91304a19264151b9aae228649cfeba4fea69f1063ca7e6489dae963244bb9aacc554d727771418bb5c55548cd78293535d56c725e85a46b8a769a8a2a7a9f9e46f2a659a0ca14d576244b1284ab63af41222ddaf432ee6a58cd72ee368585753f35244bb35cc926ab0dc50b9b85dcd561555454de4703) (br 158 (k 7 14 0x992b42aec65d589aa9765697a494bd2889f40cbd2f86f95ead369935b1063a93e45cbd568c745cbd27d7648535256aa64a9464aaa27cab32532624752e84f97aa13255a54cc0d0e4b3f0af40c6fa8681d8c93a2ebb2424aa6b5541882ced4342cde40c7513a9a99a5eaec4cb13553c8ad5585eaed92b3) (br 133 (k 7 18 0x174a52b4bd2aea9a8aa4ac2b8a42978c14fc75accb4c1ae2a4ac2a0ab37d12196dd4515215665a97d9428f06aca6e909435d52f4855925f375265b5d146aca76baa4228d5d162badc5655652196d542867e59a062258e90b345eafa6b906baa1eb28adaab5431cbb598c72f6b631cbd9198325) (k 8 16 0x509069f45d5b355f45a66aa0941bea744fd6912f56982bade66a61642a4d749a92156d5456afa82b54bc93abe92156d1490a2f2d13536a8a87887b1cdf1056395e609b64a4149dcd54543c60a1f5d2853a2cc57a7d030b14199255d755a15b055644de0a9dbe8a0d85491768d9431ad1b4c98220ca12ad5b3511b9adf49ba5e27cad2ee6b7529220cab1e66b5d25655e6b552a62947959a4243d2a14a4d2879f63c959a57561274c7354acafa5dc957b5b0b3295aa2ad456090a305452ef25ae92541482a76fa1aab0a4aa505a31ca3489624bcab4eacc95aaa87b065a37d691766facc81a957b65)))) (br 107 (k 7 16 0x5253f49483484bd13d2f66e9093751d174fcbda593745d3f1af164dd15bdad60a3c5506a4cd53f8dc0c25c7b6397aab17a46e06bb2064b52f4ded231d038a8bb60c2c2ed824fc85cdd132b18e5e9258593529d251be63af49fa6eaac0e2b23) (br 111 (k 8 18 0xa752525029254a717a8326f26b4a7f4713f92aaa9ad6c2f56592a6a33f2520d694de5a7922e9d94f09766d5fad906306974315b75182ad8f641a2f7f9a8a3cf54b4b4ad87b5396664cee4251460a96bbd1c514c99dc545d55751e6aacac2a2d6c52efea3cf66e27e59d155d3349fcb53595c0c4ad0624555122cbad63349daa9551ad5a4be575b5996157505554b59071551c8c20e863d8b731d3620e56495491d49f10649eb6ad66c40d49a786394f4ba4db3adacf4726a92cad671b14697afe27ea71ec9f40e9e2f4c740e862ce90af4a740d0625b03182c74d89b28e570b25648c5f1ed4e29d3713591cad7a8b8a34f92125a5ea8d2f14697a424d5213c8a72bc5b4de0b3b12fadadf2324e63c6d66bb) (br 93 (k 7 15 0x4494a51cad212369315b46ca324e578308725d3749e4a2347d2b55b6aa5e5be169193b256af8dacd171499da169588aa7ab2a8d7f14c670ad9469fa2a5b9da16919267b92852acc5997e95a645f99c499255989340cd9959ee360f29922453a4292a928d22b2d25e9d1123caf5aa4ad6ec7) (k 8 16 0x182879674fa8c9b15651cac8dc8495c8c8792a578519576364d2390c2c579462b456b04a326ab515aaf32636524a385892a924a94393abd6324e2ba6e85a8d1b95acc4d9150dc6f14cd5598af2b55648cd951af5171662c6a3a0c51d329b43c2069ad6d653dcac4ca8e26656b38d84fd153dc6c26d330b48c4f52d24d32b392855a0c9127c29e5a90c2c59a7e97cad232175710620d3e8793659859a7f47596571b08aafc9b85a7e5990b0afc9a16b34fe5691c95464bc29e5a2fa8d326ad9275d12eaecb64a51e2b0b1368795d49e571b2572314f0324a9786d2752d2bd03488b2b3608b312f59dbc6112d59c9c59a36a1c0c90a5a9188ad1e3695a0c85a06671369589b81a7c2fe170f6ab1c4acab2f63659a4646d230838da46b3125b2cad8eb7)))))))
(br 146
(br 109
(br 135 (k 7 12 0xa32168f32cbf1be4299a5dd6cb50c723d7e584bb2fdae4da5c28ea4ab77d2d4fa48549133a4df51a51d339692b1bc9732d9ac106b26e566b9963057ecf256176ae97a96904534adae12eb50ab4292ec14d9973f) (br 130 (k 7 15 0x11b26628c9746c7b2656a5dd761773b6f85dced2bd0acc4b4cbbba94a9a56a194f35d6750eca334bb46c9937f064ad6735d6354e8e54d43a88a4aab2b53d4399cfc4b98e29dbe113112849337c8f5d8bb2656b5b02c8cf2b20d9a638a34456acf1565296a2db211be939b495a7e51d3f56e76b0d751a2232b2cccb66846d965ac1) (k 8 17 0x8ae65711324aa352114353d3fab9436d29e95966cd24e8d850a5c89294b34557614a8aa6511638a4a34aad745d93346df425cce5ddcc6d60afc4f9425e90a29cbf4acb35d8bd256bb519714856d4f56ac91965191e6f9765f8a9a7b4326693a86bf14399d3d2e25c6692e93ad429e664392ed0a4ebb14755c9b49d465daee4b89b9eb7d665c44729ebb971a1d944d97e4b96b0b0bf26cd74ae423369250ee333608c71be63cad0b19b331491ae56599965fc9d9e59d634cd4317325ea65aad69dd3c6b9929b2ca4cebe9dcac49cdfcc92bb8a42a4e34958ce649aecf29e65850abb6595937830da90abaa4cf49e89ed955557499d26566b92b58ecf479f8bb20c46993672fccb266d72ba5ed0e2b2d)))
(br 99 (br 145 (k 7 14 0x292b332d2d326519be9995b2ac94946cbb195b556e28313b4b56653a16659052d465cb465af6e20f64da168d32d2daaa4455a16286a7a8cc12dd3638251d74df335970f15552482a5eb3d6cacca4a4aab0bae8ab20acb284559973b2f6de42e5a2a294b2c286a2a342d9a2cdbf2b15651a92508ab454a1659154ce5a5eb5c4da92354939d848a0d056592f42c8d509155bca7cce5a3552f28d7abb) (br 130 (k 7 18 0xa9b26d092d2bd49ae8b1a66b7aa7774fc88e4ce64452d4f64e2d4a52dc7966cac2fe569b09395d6c264a5222b3222cf56c4693296b0656ab0cd25ac10cd59adf3f166509264dd6e573b09326cdf286b69f859afd5b99853936a556c2665a264d588926b395aec5d92b4cca34d90627f492ed3b2bd6656ca33057e6bc6c26495126a9a951bad895294995c5552ed664b582cb) (k 8 17 0x334489764b90bad8684ce5acad1b05aa4d11859369135d822ed714ce2a256a4aaea788393a8699a768d0a3498b32ad6d3b9f4ad9668ab36aabf27e51c3f982d0d6424eeebf2d4294b3bb9336095f51d219faae562ee60a35334fc97a989ecae8608d2ae7e9ecae768a9152fc5997e6ba2b3317e2994e1ec899f846927772d5672b5d8bf2eca12aca1a5c49d7e5a92e539ae25d3655b049597361cbf2d4972aeeeb327a99a86a9c5459b3e16454d727e8aa848365cb42fcbb2ae168d996264d520cbb2aca1b2eb650c9b4b92b54d4324266c6c56e868db2e7e29257a5b0b46ccb6090b46d9f0f))) (br 94 (k 7 14 0x9748d1512d43c97c8d7610656a565dc8d2d59b7c509238792d1432343d76cb1928794232cb34ad0b25c63cbb5d4a525ea22ee2a4ae17230bb4ad2991c3dbea32fc48d468d91b5989b2ac91a36a326e4ae46b34557e5b976af) (br 74 (k 6 14 0xa3095b7d47232763d93648848abe568d9923264628eb1c15236facc87942918ada472b5f8c148d3da493759c2c91a2a5992345546ab15e36922324fa9e8a1a170f25687c8d9a60b2c6093d2356ad7) (br 144 (k 7 14 0x9daed0b46f26bf216df32c26eaaa1ebf5d95637cab2be166b953325975b1973f1335d9ae8daa66fddc5a95625d1b2bc25e6685cb57e6484995eadccd3f54c5fc2eaa12e5195e67a8f3354d3b9b8cf5b857cdcc9112a495f052664f5a19ba5f2d26e96cec4ba4f0b46d761e4c92ad9659c59d3fa3a7ab2cac15abb32e770525dbeb3) (k 8 18 0x10fbba366595e342bf5d96ec106d42d5d46ccb2bd822ba30462bf5de4cd737c659222fd765a95e6b9bf5b17643cc965cfc304999829daed7e6b9052ad0f658bf8dcd44b5455da4e6696a28e9ba87275155158c93ccd462b4cd2255e126bb33448abd1b24e57a36a323745ae899a7a9babd3b15eb1a665196b2d48cda0cdaaaef3350c578afaacad1b2a2b1aaea1cdcabc8e6a2ecaf514a34ed4342cabcccb1a864ceb70568499a5ea193385cb45dc8e922ec5195e60c141f5225195ac9236ab6589ba353d1ac419230511ac92e2369659aad4216a34450628d1ba391e258bf2acb556b359e332aea932b19a978a725b2b1b4abd251b2309fa6aa4aee7616c838d85dd44ad56e470523696a5dbeb3))))))
(br 149
(br 101 (br 130 (k 8 17 0x292aaaf2368fa625114ea5aa509d6352d5a54a7b48cae9414e96d96b044ed7f53d5346ebac6ada19a3a9431b5ad6143e82aaa2213b9d1568dd7445d9aad18f7d5569266d772ed532baa0a96a4c6d2f9ad6c6d849956348f29d1496395e9519ab159949554b0d06b6224a5c455525b21071a0a2296aaa9d255836509ac0d5ecf0ab639b22c288b1c93a8d662ec7f31f421b251a94bb0bb59b1eee575614d45d98e52c6ed22ec938b38da5ec7ad91736d9f3d) (br 106 (k 5 10 0x17d287554d40f68abe8b1486ab0f194146bd87a42a0a6eb0961aa9e428d2187a932d) (br 158 (k 7 14 0x5955f5851130a558892b49a8da3d95aa11569fb496324d53ad99e31d674127ea595e818d988a5e27d17254bd33d433715aa4911508a150d61b4943446ee2875f595115645ea42799f99e59cb413aa51e5be2950b29d463f89f4855e27d215d8af2ecf66795d2b52117a90aed66c9) (br 150 (br 178 (k 6 9 0x31343312dadac5593a449431121455b046790a889826cdb460cdb52ccd30771b98a51b4c16c97b61) (br 108 (k 4 7 0x142cd146b69e54b2232145c2654a3d982db) (k 7 19 0xc12ba145519836728a3cd64a0b34dbb093f4edbe56537bfa2216385334db5168654d455676a2c3414fd434475218db0d045855dd694b434dd45ce93f54d434dd4527ea2df459af6da30aaea8c792c4db08b71185519b71156521aa8db486930b))) (k 8 19 0x10f324a15e432495c2a420db854855a2468d99e56a85419ae747d21e312a11e68a306838d10a56844a36c497448976ad2168abd16736ed62f63646d119adf4caab22b2a12ad7a9a8ad2f75ac6a8223745bed245194b5ed846489552456f12b8a366d2b4ba5242a304ad3a96b6251bbe923224b35e92919f0f48e6b6d2fa3c9b25f569a2942214c12db451f68264d9428cdb16e1e9b90f586820f571236b0acb4155afa174755e49921f613c98512a3895b791b2add859243c9921f695f5419ad744aa42c496b624c1ae89a484b340d5a1b6acc2cd9546c22b456c455d9ad545055555943918ad4451b508f2cd))))) (k 7 14 0x31cdf1b69bd4d0324c4f4d54b62228c82a8b0350e3626f3d948829aaa2c0d2d24cab36cdb3f15abba226a935414e231cdfad92f2749f37d039b93f37d2a8911b28cbb5f85dd152d4690336cbb8291128c9ac0d0b36d6ac125a81a0a6a8a34b5356f9565452942e8626ad92f4d54165f2315b29db629253a8e06cf))
(k 7 17 0x29e2a2c3173652913e589ab1522b6911a4bb046ac8c2c62a9098291ded362ae8aa7b291831718321a584fa865395a4186b5eb7c9d17d88ad459d36c1adc0c4b440d431520d0517b236fa1e2649f255b243d82cb2ac81a1f0b0b724c8d42e22658a325b05485aa27a8a96f33142a2a2b235e97ebb))))))
  · exact (br 130
(br 131
(br 108 (k 8 16 0xbf4cc7350c6395e5b92b5fa42a318e6fa4c45e369381469fa0d2cc949c5b99a64cde421b4955756f296a6a8e15f672de832147d174453d27a8bc6e56cb2424862e2baaad2d4d95c8c9585bcae6631e7e88a2a4ce2f130b1a869fd855116764d3d50e56bf93d5e6c6534c1aa8bf264c148d04c28df5e69aacaab11938a6a7a294a7aa9932747e2a4acb0aa25c96a5fcf4a092264c563616a8dd2d4d2ab3f257272baa893a66cdc2654d4fa562fd0642db) (br 111 (k 8 17 0x89a36ab99650a7ca0a4288a44d72b499a968da42454c133521b8ac628298cceaa6b95b89090a65226b8ea7912146d3eb1a8e3395a6b8cd5744cd1b154cd576cacea23214484fc5459ad465b02aba23212c95133515574306ba8934890d1cd73cde46591559ae246eceae898c4d1b49e7e28d2346ccb2cd8e13eaac9d132631519656c6db646ccb909472c29135cf24845995adb44da44cd139ba46196ad2bca33796555d112bc7a198af238ad2883699a48acc4f922af29cb61665395b3b55c5994f11246af4b86099a46922b311aa719666ab4b24549d50891a268d9b6912434735cf359098c9d13455b64da4a8ba4299a3691891c8596c9) (br 102 (k 7 12 0x16691cd52511736d134f8db48c5492a2a89cfc5989988a2b331474c9334d49ad36b2c4a2a495274cd632b347a8c6c8896e5fa3e6591147ccb1b68896e5fa3e65a65890cb4cde4b232cb7146cf2fd1321) (k 8 18 0x52d2b48c88a3e59a5c1d4b795a3e2bb415866a5753548ea2575515048d2b64a17e9f35cad23f474ae431b16d55db625690a4adb2de373f1215fccc36e4219721ae92156afb2702e64e4ba369fa26b4a7c9da3ec9245b65b888a3edb44dae2457e32cbf011acbaea64b56d96e5fa7c5912e8da26d72445d60c542ac2b64293b2cb70b32ad1b44afc48c5582af15150535ae8aecad3a5756927cab5aa462b2db48d221136bad428d236ba7428dae9127b631825acae362452b27c95aacb1a571b998913046595e8f9ae3a922792f2989ae3a92369126126db58d332cd1b8fa22146d71649f65a6451a369994d29a99d765625daeb9909553046bae2aa9a4b0ab29122644d3346d8d4fa6425cfa408a36bae62ac7))))
(br 137
(br 152 (k 8 14 0xb49326b9929ecfd511696667e3c84c8df5ad33a6d453b03132264c92e56ab4c3c959512249945e061330331e7e2eab495b039989d534ad6fb0452e222d69a2d6860b5b48f236d0364ab3652d240eb23c93236d1764cccb48f24c992ac836ad28932479b8cf440d44326666baa3496f8b2d353f50d5718f515261f2d1920f29fcf44d2349a9029d5f52d4c8691695065aa8e1431cdb9916a63a545d98f71c486fa5f7325a9b2feea274b8862409732d609ab15) (br 136 (k 8 15 0x135675655659117ed2cf44d71a26a9a4689a97da4ccd3a5a848ccd8226b334bdb252492cfd9a26a3369333a5b7cc2ab29e93d4c8b35a51245d9211ac293f9eb1c4d5599fb22b4ada60b6db23652566cb4669b209d226f26ccd6d2332cd366dab2ab247d2f1bf354cd6da886fd94c2ad7514ce5a30a9ad45814b67a2c695b349d5a6931b1a51b4c79eb1a46a9a2376d5f4adcf5551534be7b356c8a4aaa56ccf9eb1a266a9de69b514e8aaab29d234ad17999a5646aa74d608b1d3cb1995992b52b26aa8da4bcad2a4aa2993659a19b795a454ef34d595594f56a5a599324cd0892e6ca664c9a8e14accf65b03) (br 164 (k 8 15 0x31cdf2d6ab9bf3d081a645d9e90f92d445989eb3d512eccb36e068792f1ae95c6c4952f99aa30f2758e0b3cf98eabad230cf46484e2d93b33545bf2d27e18f4724a9ad8d2b8d82b6e216ec695ccc639b71f091abac0d8e4a226e351968c71972b26667cd4812ae6f996db2672d8792f46d5112b99a3ea8cb606cd032ca353c9b126ea4bd32a521f231be97639354a8a72ec52a7f1b32db64bd1b2d29fa5e6acf606d9) (br 160 (k 8 18 0x1855952509dd753a2ccc2ada92b1e5a12edb2cc2cd32c75a85911f254c296a245a9c59d313912e525196aba7779608cc93a9966c6c97a6a5c4952cc55d26c72853599933a5899595595a67e615252d33d33cb8a7b335965adf12d51d550b99eab6aad7496d9d716391b50c99a5adf2366bb2db6565790cb2e4a14cb3b3d9a9559fc544dc5cc95b632d2d9aa560c1c2af369164aea6496ae58e22b79574b94ac3c4c88a9746d5a55b264d51be973225caf2c16384bedaa7b0ac79f863c6c9fcbe561966ab1d3f50e2e2668ba5adf50c6f98e5fc6c95b2db6d9) (br 180 (k 7 12 0x2369191b58d3381a7e95ae33d5342fe6ba575d9e93d36899ced3fccae32d0cb534df3d95d37c894faa73514d97a4629ec3e154d9693f1b54d5c67a4bc969339ec6c13b8dbcb22bedd440d3bbcd366b51) (br 184 (k 6 9 0x13d494979739aa7aaba4b792ea92b249ea6abab64a88aaccd238a88fd35751b2ae9bf431729f9a96b55d755365a4b64b59) (k 8 17 0x103bf9ae87cb4a6cd55518266c94ae99a16a66bb240d1744cb54dc282651796e17222249592840d235d2546d2d67a24abed75993ce248aa1e47d6a164a16455581b2413faea6a991925d9e8c2ada60b1d3536e5ad9206659236c88dd74c0e154da88a9cf54d0a8b1cdb9ec7d3f27a666ab3318f238a854d7764532ce95a454d9b6b0b1b22aaed0c9faa28aada2d55b75266a7abb4d9a84fdfd2b324ad1ae95d742ef1b55ebb3d12b4f6baea9b4ba9326a95b992373596857636b504d234ad8db045358e1af5d6fb332d92d64a6a4625ea5c0cc736c53e065fcdd23a88a193ebbd748da668aaeb8d0fb6d2674d11b66860b365e0b6ea368fa46d2f4e975d684eb04cdc68b9b631bbe865ddcc6913534be9b519a867b0a30c0c5366a91c54d91353651722ac29b3034cd324cd036169b519e8c15d4ab99751236cd43e4b79)))))))
(br 146
(br 102 (br 76 (k 6 14 0x9f051b04a54fe8e4fc87c9eb629e66304a58fb6c4f92b23ca747db6bb2dc6591f52a7e4bb1c4cd1b4ad1731d7628ca530556bf10f4ad8f23) (br 60 (k 5 11 0x8d9b6638ada8f1ba0aaea89be87a67791758daba53ea26f8389135d5c65a4acbb36e6759) (br 172 (k 7 13 0x123baabb1b0c248c84a6a472d08128491b99715569eb08bb37ca132d5a48533133a6a472d1546729aadc6cc195964165661659e918a48da5a908a12ca8239051b2caf46d2b9089f37c90b6e6646d21a8847accdf15acb2ee5a89) (k 8 17 0x6d1665d93b659b7215046dd84599962cc8347ccba792d43ec22cca336ccb3b88d997215d52d5688da5a8d23683244a1958cf45d2317eb30b348d4688b1c4cd0f5faec3b95a50b6c4cd2d59a86df246cb2484902ccacbf469848110230ab4a10df2fd6649976910c848a8e87d3c90aea96ab4ada66aab2ab2cac99a4296afc522465d996c736c5d95ab31c83e8a637accbb166df21e90b2c8da7ea8b6d1245d2333c8d95e51a6646d9eb3166df166a8b2c9fab6db34d2490a66aeaeaa88598af5d9b656d972115b64d7790d0561236a1a9299a43514495749d614cc6d9be99d445363687d24d379)))) (br 96 (k 8 19 0x4ac90a24a8a6613644a06435d5f4a8912aed3498a6690921b6a56b08d2b1b2144b3a6069a0674091321586ba22499d74d28d2caad1222d42ec935593502342b88df25edaa6c858116b1b5686d4a8356bb211791c6439d1a95e471ae95dcec6c95c9caedf4388b290ae21650231cbb48cb465a5a6ad34f209ba8288b52bb5c52b36c844ad358da4e056435d012536bbc86bb9d5f4369ab4d2ca0abaaad16d59642b89336fcb51359199564d59093f4cd51486ba13fa891aa084dacc6c2d49b0f09b21a692196a643a912242bb25d2725432e42b0d751a0cb90ac35d15d2ec97908622ccb47ab9) (br 90 (k 7 13 0xb34ad3f25cd70814cafc5f97636a62a1a669599e91c3c3c9725d44ee3699aa35d11aaec850f161ae8621364240cb53243c2e69b21888995bb1c6d8bb59a42153968f2db1279dab64c666bb0bb35d5b3cc6c96c8eb2484a11234b4cfa9aeeb2a83591c82cd75276046bcb49234896a229db6d232ed92df) (k 8 15 0x2ec4d5bf3311ba48a13c932c718f2718e5dc3c2ccdb5646d9667911748e366ba45762924b97648c974cc6c2ccbb5c53bacc9c9d84ba9a91d663687871262814c9e429ac09771ba491b3c9b58e1b66d1245352358cd73ca34612b4599024fa7e8924699d2452902c96fcb44accb1662cd966b8936dc6d7615d4694aa6a64aed24b914d25d31468566ba5d1264b9f48d5c88dc49311c5322ba3eadb5b5dd31bc9e41324d1e42da68793ea5a5512b26d329d856ccfa49323cd74978d89b2fc46e5b49564795da458e1769994d4b4c3490e5790bb56ccb1771b36cda892924495451976c90bb554126b35daaa89256b257444db6f236c9520592791595d912224f2648aca4cbb2bcc98da45bf21))))
(br 143
(br 141 (br 153 (k 6 12 0x58e6ac736d2b176a9a56242a9aec6dccd90af6a9d8c56d76ac99b2b6399e2b5b76d18e31d7631d662ec2dd764bb1ed26d99f49) (k 8 19 0x21cab2cc81936599534868e486c630656c72dc6692e60966bf083639b681982d712e3094b50db28a890a5a6b8d995b1e062b667d25891e4d92646166921255834f1224eaa28a8891e59a6c84fa0c7324d4318e525215dacc954c84cacda30ad35db77350c6e1b64a9cc1b576831768a9826695eb31826c95f43228c7334d90f28a92e4e99a608ee14a41a2a4f92e5f96260d4d8e49a8631cbb5992a99298836453d18266976304cd274bb20cb92b5b7531b74330d04585ad1b585969871b25ca5b619a85362b59324d99e896d85854f4c3ac335b48c736c7156479364b90c4616b26c964638832e6562b66b991b26d256824d5594f622332acb1c60b6cc8ac335a88609d50c52d6e4814c8f2648c16c9643c8c16c993a90f26c9c45d9ae67ae466b725c9b264e4642b5)) (br 129 (k 8 16 0x16b45c8bad65db04ad354b287b2d69a2b84bccd6145d3e5885da962cc77558794b53695a665e29c27595538795aa668ba6ca6acc9593eab608bb18ca4ccd4f1b3176ab1c5a93307bac992b545d6e4787b52c4b4ac5a95aab60895abcc16ab3c56d2b63af64f5155d5b22b6423665e10655b1c41acc8f17658adcd70a4a872d485239589d176d99e95aa70d9539bc132c74e99a29db27db586d2428a8b19ae79968dac7132539b29d0d73788f1e47553b0495a869ab369e2623055a22ac73667b6b0f2639826cd8466c965c99e98a7b5750e2ecb16a13e4d956b5ad4a1c5c4f99e4895a559764dad6a1ccd8253cb09b266a9c66c5d96db) (k 8 15 0x4458ebb48c4f622a1b6c6599e8b84ae46cb639b6176c715358c53c8d8ecb15348d9717286db6ccb4444c124d8e998d913799a2e53b04a3cac6a9335ba223551195b1cd75d899176c716f6395e5dcac9598ecd33d661269f58cb312b4991753d57a996653ec6c72a659ac6af659571668baeca58e6c717663c4460a3cad126318e655906cb6dc845798e12b2de9a889aac733543598c7305436792b2cc365aa5bb1d761265984eeab4d33666c150cad6d8c74842a649b1c9f2cd762752d6099a9919a6c9f49595a3356649a86a761d97272f693ac654d3545d7631c282c7a982bc834f93d63d4c938bb2caba5a862bcc732459a6a3062e354b763aecab33e662ed5518ea7a67534d455d96a19ab17919732e73362c1b58e5d99b75275512d69db06938b5a996619a98ab35524666c11828f50c29cab63b2db715)))
(br 149 (br 153 (k 0 0 0x0) (br 101 (k 8 17 0x11b43d030aea966da4f414f51145d1229f1b2229aa931757406a4ca4d43a0b069ac3d035294f45cf614f3d43e46d90a5d352746e22576c22ba1d56d309331b14d2751b4996551a870fa0a62c12368b8a745c60a65598891157692112ae932a494d6cc6c52982adc3e82cd0994454a60a4645c6cd04538acb062f615b531b29036794f0d9676831b45d590cf8bd2531a391b222b494b50e46d91328894f039ecb4638b7a970f4ed8231cd90b2449b2cd07146f3a3671246daa59547a6d74fa294b333cc11766a98e6c9bcc2a92aab1b4da08c12b65352d9189d25582d90e260a9a7913a4a95ac9538c148d4d11b40cf216652b1d3a58d1b5d93b43d821129d61c8d46cc166d6c989594b59d4c54924a7666d1d3321) (k 6 9 0x182aea5a6cc3c2ed47a69aa2acbb97c842968ba8db24452d36d82296a3638db31d771b0d9304b6a7b2d8892d918aed34d59084dad56b53c992ee3703))) (br 141 (k 0 0 0x0) (br 158 (k 5 8 0xa89118b91596c0cdb0d92d6068ac8c50d3b36cd58a8a1cb53f888a5976639aaa1cb64731) (br 161 (k 6 13 0x2631722aac95aa6a92888b55f4a896a8aa74ad5348ac46620daccae2a4cc51196c0cab48c1464bad4c18a881cc62edb) (k 8 17 0x1bf2121f172424094b4f92d43e2f3722e9ba235313190890ced5363aec2bb37968ab9964b5bf318a935565112a2ac915b0cb4ad15933d4796a2a37ea3318b8895749d30b2d2b452e5a56aae4e93ba6cc64303065cc5118b898b05118aa42db15181a422074d5f56d1b48d4b537989514fca8c5ca8a7f218ac8c6389aa7f3b31d765592145c37e428bcc64645d59444226daae95b2116a4853a8891a564b548511a695b31818c132c98a1e90c45b75b18529b612b60640d23584bf4a89095b034f917485b609d91a2eb6d446fa2f212824ec56635503e93a569ab2145c6ac54306da4695b11534a8a2aa3cb44865a4695aab92d8892144523a6cc60652d032071148d0f20687c5c8b94d2b6424849f243179692d8acc5965582752d98c5c9bc85b74f10336e429a8b6b3b2188a5e91a5a4845ad57356a2a3cb66349)))))))))
(br 138
(br 131
(br 100 (k 8 14 0x11744cc6a961c525349575bd273b88d1b50a2741fcf531888a99671b8fb6cb70854451f6da4228d338bb5c51a368b9422d41dd6aa326cbd2fdb615344d2e243631329bcfd4627ea314e4edb4cd4e5b9136b82c69da8d1353b6c9f46cb71465bc5d96d90776596aaf11390a3614e9b95f216591b4ce2e2bf0b4dc51aa653a1689b2d1b5e89f226a19434d89b58cfe4392e67ad49f93a42d114ed72a32629b85b9dae616d9688a9c6c97311c9b4dd9645e76a503fd4c694ed0b5192e65af5b6df) (br 107 (k 6 10 0x1174d4a0a26858c725db6bf2364a4591e4b96da164a54b5a4d94dad451a1699a360de5fa24a7a4a4923769282a7a666917f292522cad58eab) (br 72 (k 7 13 0x1464db7c534bd6db64cd4cd0b1be60accaf2dc46cbd26db68b889946675451b6390b2cd5e0afaea35822cd9abf0b74f97e5557163a2e5ea849d91126c9312159a6a6d9e6f22c68db6d211b679b48aad3463a349d33652b5) (br 79 (br 101 (k 5 8 0x31ca9abccd11a24aa346d9a5794b46ca363966ab) (br 111 (k 6 16 0x2428d5344995e6ccf449a749da224c9214cdb35509707c3d0cc4714439d6d432865b16a66994ada866f2428d6da2737216a1) (br 99 (k 6 11 0x7324d434cd1b44c9b14a8987d4f51f3648da0afc4da36a10a12f626ab16a1425ec4d564985f92f0b519513048992694ad4ab28db755) (k 7 19 0x22639936a596350e4e24d134b955275272965317d4651d638dad42656a1b2498ee38892349365cad51ac10a346d6a92b3428cbd8d8a32f51b8593625cc16dafc1fc9d335b6a728428d136daac4a4b92376927649cdd6a25d2746d565f99ab32bcb7)))) (k 5 14 0x668a0a773f58d1b2768fd2d6a4ed4b9b97edb2bc6db3c505b6999428db7c5597acb)))))
(br 137
(br 95
(k 8 18 0x1434bd1b1295a99a60a7c364da2aa60d65314092f46d2a46c8daa260a148d934505478da4c35eb294cb46a8d760b66ba3045fcd796c6cd512d42a3f2f4a70a43c732455535c46d3e6ba8c6aaeef625eaea64a32ead5132498e651956c125e6a96496982d9b893118296d65793648dca66ac725a31c15eaea3a6e2ed1b51d8e5b17663c7c4dd766696a63a4ea631d1f4b66ab3129aba660a742aee5ea18998dabb928aea6abb8d8968bac129c8523653a4d2e4be1e30460a4a971aea3c6c8da4abb43d6a21e96a5e9946c4c532bcb0442a2496ca58e25cc743c5db048f50d1b6cb6cce99aa68894ecc99284499325428555765a99a63c963e3351f5b89ea64796a8d56cc84948d546db2bd)
(br 158
(k 8 16 0x47d315a55d5452111b989315a86cb2cd590d2c28e991648d93a895658e26a991e59a36d216c9315751f23f214d4d95a863cd5710cd3566ab8a7d43410b51e499c49b2ae9894946da04626a66aa4abd10336daeb1d744c9ab3fac86fafe6aa4b59626e22bab8d66d22b35d2c7531be659437118e6dae325a88ae9aeb8b1cc69aeb8b6e832d096b7d1255ef25aa821be5aa9b515c935506d236db26a85ad3e5aaaa6b976df32cd590cdc6f9960a1b8b269aa7e90a458e08ea5b1d212f4815d8bd1466ab1daf2308fad4d91be5da4b716d9662d5519f8df2d465b6642c9)
(br 167 (k 8 18 0x46d37252bd4d464a47212ae8da8e9b992b32b24ea4303242b4a52cd0b340d1a55b04d9090d052948e4a6a941978a9a46b3a7f595a4496bb294849fa4341aa8206ab593646aaab795a521c68ac959536baa9a6b2d12d92a365b982b5bf8b4d044952f5d8a14952323b8896d0496a429ad452524b298786aa870f21e8dd068ec727e4aa6a58cd927e59a426ca075557d6a3650313eaa9463dad641936972866e2b2b4a52a0a7d6317354ca120c5b6397a9aa7ebb96851b269158c5e8832d4a166447639374d4c759aee46574a6a829bc8490d4ca8a533509f54d7665af45466aa6aaaa1a5a99c0e1e2dacea9b21242bd12daca430364b7c14b41b1d3f2cd03aaac6a39032cd92cf) (br 77 (br 103 (k 5 13 0x910c7255216fa86929970f51c63a8cb31b65bb2436cc74861ec1) (k 8 16 0x53c0c9d304bb1429a98281a7c29d76bd24a4c84cc6d2531ab713e48b0427d825b93b555a84c525a0ad241d1c4693e41ad3555585b11a4192e5aaec5356a9f1425a89992a465a2aa5192a9125e53a4a4b9425aaee4629ac10972865ea329acbadca089998d0c4987d19c731b51a50b2c25b51505215caf244a532587b1c878a10c94b6e637a6f3f4f89f32464a06420b7978d24f96246c3ca121eb521e4fcb45b58d4688196a9ac9818265764192220eaab525caa834a5ebb468028b37f6356a2d5064bcb4b9a76ad9354bd25a9931a1a670f638c72dc9759b7c09d4193f551824ca6f475a9332749736433932b54dc83558912d65a0b9364795a8fa4ca66c107f25d828f26eab90e4b88d52962df18e2bb2c65a5a5ec961e2650312d5a97252b7cba90a5eb6592db)) (br 68 (br 194 (k 6 14 0x305ad634d94b4cd135beb1a668ba0db366fa5ea145d306ba3051a6a9f42ad966a9bc2e2aacb523638ab48d9664a646d8bd19cbb20e5a20e4631260ab75126f291b64ad05218792d2f592df) (br 203 (k 7 14 0x96b7d3325b5d1294861e50935505294866e18e59a43412429991903365937928290f0494a43b5246968a1a0ea448d294852d6f92199921a0e4436e1e2ed0f282d7968df9b9891be855046f26593310bb2348332cab51c5dc8c9699b0f63896a1e8db1d7a909b725) (k 8 16 0xdf46d2f2ae8da5e9917abee2455a1ec135431c8335d562654231ac7484bd9194d878bd64de4559219197d5368264ed4193316f9319993548683911766d8991b7416594d4fd0f5452150490c8dbf550c1356ba4bcd546e662ecc12c5bf6d242409765597a0c14ccb52343ccd46d8e1970f325b7250a6aad0f63a5a6686ac0c952ac87a5ac72ecb336e660914b4cd659ab41378a0a6698a430f2425eb242f4b398adb2d18e5e967236f88d274cd4b4ae92a599b6b4a6b6d4c5321966397b0f1716397a9fcb46397a9fc8cc992ea436e6648d2d18e589c485304d56f92d165314d455a553243cc948d2d929791b73327e9bb7c6dd046d8c765c96e7bb))) (br 50 (k 8 16 0xd94b682b4ab298862c736c46cc75a9be6b4d5989b45592631ccfa99314a5b69fa042a2acae34d6357dbca63350cd6fa9a5b5915e5966ac8448d292c8d5368c13551b9a88dad4b4992df26294daeda0b963a74db40d554d49aca521ce830682d09be8dc688d4d45fd71a0a6240a64a89642d2afcd53f36cb31b68298ae4555beb5902599b6a0ca4d99699b851be29ac6de66a40979b88cb356422053548662624d52a2acad2919936d1294ee758d2d26e5695c9b294cb490b370b97) (k 8 16 0x4fa4ca310f326429a84bd9b539bf0f1464f9bec98197acb2ac3253e5e8bd6f92ebb13e32cbb818bb3657ad7133546aaabb1a439ae18db3a7d7f51c8735c29b55635bea75a89f2647b0993394a6ca3d4721cd70596fa9ccb6494721cd732e1e4943990ec132c6bc6d56db10f37ccd6d8cb3551b81b3c6693a51cd718569554cf5592546cdf1268f8e681956c11834b5a95516ab95a4d94a425c6f519966d9065a956270b5556a69f96cbfb1a5a469b8aaa6b8beaed5535d6a419693148497ca61e43e46c7)))))))
(br 143
(br 109 (k 8 17 0x14128347143b5a664ce835518e539b2a0a0c53a6649a06bb24a88b5c60a3629d4145d96156bb304cd928cd364de2ec9b35c913c91b61ca745d2541cb4266ab5d93345e07371726c96b5a4535324e93e9390e59aeca5d1c2e50aa5b5e364b4c3a665de64a9aceafc6e4a2aa9d5451b8882349d4f8f2489af5913e6bae45352d4fb6582b5112b486725a8da14614c92546cf248892a5e8da64595a8992daa6a83594b5824442769f99976c146db2bf09f2ce361664f64a9924a8f2a24ec4492a671b5d91b32e0646db2c9) (k 8 16 0x19b33122af5f82de469163a8e4f992b335c908a6a7a66c866636897a6b335986aa23338b89dccd171b6962d4ab2fc5d57e5596a4e8d52dd1796ccd8e31dae12e354c18bafca58cca64b99292d2749b5b9aac72f646bb2a62f62e1771708ba8353a5b06a1b1cbd5093550d561554186ca0d762451a5594b6bb1c0ab5758d76b34d4bd91859a46bb2bd92cb25aa58a0ad2a5d1d632dc6658e2b6bfc294b4093ebb324cf29664b2ea64cd7a133b0aa32d28e3225cb1ccb5d9af419ac6ca5956609aa8d860a36b535a208915899b2d16e609ab2363992174cd4857625ab5274932ecc10bbaca42d51931b6b92d48cc924626d5664a9c9699291d3c6259f3664664c5d9703))
(br 146
(br 109 (k 8 16 0x35ccd13ec12ec4ba8e419ae112ddb2e974f576106894a5bf371664dabe6b8b326ca74989e936939b8d756453a4d0a14e59dcd3726e9b2373d9d93d26cb94a440ac290d5622b504d906b5337324f5762ecd728e6b8b335d375de64a6afa98d742149eaecc7c4b72812f5722ac28f734f53e5d936b319a60b2c4f6c62ecc199b5eb32d1826397a2520f2b52acbdbc8c15cb2e772225ea24439464b9be4b5829b9b855b34c7304c1a6ea30cd214c1add8d9626daf0f1ae87a5a13294a4c3790a94cec94c44205674c8db2d5d84aa4240a649da2379157429829da23295a8546aaa0a1e4cd4396a64aaa1ea0ca58ebf04191a47a6e44a8c9b0fea73c92d16d112f52e224aa234892549baf49727d0a1e48522442afd3d5d8b329c8895d2065a7710a3ba222341d5765a9b22296cf56ac9) (br 144 (k 6 11 0x64abebf35cc718f410b1d65792f3555f8b32fcbb648b195f3d1734d336822bcbb172c733cd787c2c5154153e1e2f53d6482ee82c99db2c5e55516aaaa657e2ed92192a3b135d5566f33) (br 139 (k 7 14 0x7b2f49b1ae6497b3b26e051b7d07551bed79193f56d4f4b54159ccd16288a8266a9f438782f53da185ea8ca19195edf64b2c28dc3635ab5fd6391992b315b4b5674feae12dacafcc94dd2326f3117e6b98f419d8c94dca798e5ec8d96bb17627e9daec9da9f639185ea532364989196a38fe609636bd64c69926bcc561968bf2ed6327a3e99a9519bc112dac97e66e66831b) (br 94 (k 7 19 0x2772d4fd1b16e53c8d0f0649232343d9699a168d84794f5327d761772d1772359885996599e4659766746ef6177234cd0b12eb3b89432cd0f25b0b46ece26e91b2cbb2cd1b9fb7c659595db5cbf0b8a7f2325cc96fabc5f9331766bc8d552feb22fef248d3f9491b42d2318572c7) (br 99 (k 8 16 0x42d1b48c9da5a88d9ca0a2375095a0aa288b34969964b4cbb0a62a89314ed024a8a8eb48124695054d7e65a465b71449614c4813324b6e289248ccb8361197532825adc48dd45112c9512aa87b2d3baee24a890f4a8b5408a9c3cccaed55183714fd12605514c6ba1029957472236aad44b50895cd61b3aea9ed05112cde496a46a095523699cb46bc8d02112bb1034735cda555234a8a6d5417f0ba99af2d32c489766bc8d33b885cee246efe6bcb44f5ae5457723aed6454e1e6b92343d2a1ad3d25502276599768da476725b5928f322cc50a8cb14bd3d9f8a896b2d48d0faeae4aa95591a1e1aeaaafc32dae5dc8d0fae92357d4743e7f29) (k 7 16 0xa1968cd559924a686cb4cd1b12e5f96a9f8acb7c64afd0233ccb4fcc94a8bb32c5d93e4cafd3f32732197554fc9f3271e48c668815dafcc932ef6091de491d642ae3f5da4e5192d60a657e6799753326e217723324c12ac2bd764c992bf33c8db7ece137326a616d572bd3b5faec5fb044c559968912ecb95652991b7ebab3))))))
(br 158 (k 7 15 0x324649035c481487124916a819748d96e979966fd842e4a52d4a19697e64c445fb544fd35484bcc0cdb5d92f4b9414e8bb25c9d5c85396f03b4992485414bdb219285c452f5a8486762e6b665c0d3315158607232edbf37) (br 161 (k 7 12 0x2cea59291e4b958c0c91c5cbd16a60b6c43d826c9234bdbe891b6652fc9685ec3d374b4c96591b55a661355ad2c518bd58a973743ca5cb60615665b1c58ab2a5c0e1631c96a5e88ad45a97e96b05b731) (br 167 (k 7 15 0x32c9f97a8bc8d330c1a8eee4475a6a97735642a59992d4c158c0d0b0df2ee76558aea5acb51a6645ca34ce364451b11b8bae2a3a6aaca9690ddc4b6eaaca9690a7c90efc6fa3660ac606297034861731) (k 8 18 0x1b6b522e9d9565d921858b5305b642c8dcecc77312d4fdbe8bb06930a737d962d4a745db60775ab6d3531d178da8c5e9569f8c72f576908d54861627649a1e96b045ec45b7331be88888cfcdf4ed578785196e46d36576c2b529ccba5851a1edf2aea5b2d1b445924ec88d1d5152e5b03266b59034ccbb6f9298b844723293245ea5ad9aa9425a44e9b48d4b4bd988adc0ccb2ed0b182db2d48189527cdb4fe529a97acc9032f4db1e6d240d352f5b29bb08df30569364b5129324d9819b685a469bc290342cbb36cb51035193a5a84093f29365825d890963034ecbb6fa6ee6304889b6908de30ccd6b1b260c5c6d977410c1ac5218192f91a665db7d1252c1292e4cb36c0dbe60ac52f0b96097697996db22297b0a268ba4ec84ca36d0b2ed7f37))))))))
(br 146
(br 145
(k 0 0 0x0)
(br 144
(br 100
(k 8 13 0x21477444b733c5596e65abc1ed5e8f90a4f8bf4ad1f5cdb61675f658a6a7adba0913102bf146db87aec2952a2b4af21e9f10a958d9114b481898c3d057357d3715a5297a732168ba368310a53c4d9642c9e91a951dc9daee4b616bd45d460854494746c9152a7d1712242af57617a971cc3d91252aec4695a5c88d21912a31965391e4b8de2e44d4d9e4550752ca9228d125e94d27f2d28d725da1444e5a25a59594b942a761727d2348588ad5b6df)
(br 135
(br 92 (k 6 10 0xadb6d0b4ac95a3685e0c6da168ddcc559966dd8c4d8c735d762ecc12d5b753236b79964b65653d2b85a8c57692ab86fa359619d6669aa4a6351968a31b57b13) (br 164 (k 7 11 0xdb2fcd72ca31cc185dcc42ee69319e9f8a3b7aa32b0bb20db68594d596375b0b2b034d2df414b65656e3609ec730617631632bc96b055b33e162ec96b04cd6d8cf2835b8dd4c5dcc12374d95a8e535659fb222cacd2b4b1982b2d368219e60d4d4d5065b13) (k 8 19 0xaf21689cc53f30485a2651ccf26ea8adf2b54c95c2c54ccfb2a62a8c4e5a2ec9728cc7196af23689b351a2a653636a3a168bcb485a279136d453c94742c89a2ecb2be822a689a1755262334c1aa99da2a34469e428b816b467e7596abacadad06f214d33e56a985d98f4d33ccd8dcb4a6a8a97a576f29a98a9f0b145a6a9e9ba629fe955b2364fd3189a34a8a7ead95f41157595b5a09414456546de79216395a9ea3cb52f4fd312b6a9a16899b74113f4d6aa196ab8b68379d485b6ca9308d66b2caf2f454d1342e5a42f4a33acb2172da0e2732890cd2ed1342eae304ab1828d1e59642c536168dd1c98d465a4ae2255c60a6267b2d11bc8334c144d9642d0460ad52de48aab34ad1975d2a298cb7720cf4c6a2a388925ccf4c6172d14a4499a67b2f1299)))
(br 155
(k 6 11 0x2ec6da5c32e0f5d2b44ad3b45eb32d13b6d97e99a566586da769597665966b21076d96e992eccb2fef244b34226221465dae56a36d5956cb94ed2edf)
(br 95
(br 60 (k 7 15 0x645735e541131a6ada5e88d515125348d4f532355b5bc8bd23eaba644995e5ede6aa0758588ad68fac491b310e2eca634d166208bb35e63592265a0ee27de56d4f5594b682c714d5b46d97659912989032d29b55506b228e356775d5056d2ca3bd56f2c1) (br 36 (k 8 13 0x24cc7334c129a639956092b44d9ab1d246099a9911ba49120bf492250a51cd7988b328c89a57492659a33531578812b4ab115171bc5371abad2428ea325d1263575a499a9960cb429a6d8eec1176c733692236a4b34af29a66b065a4b496b0496b34bb4c8cd2bf33910aea9ac1a4944575276090a49d2224cdb42d2e4ad0b5190b57844d334ae92c15d94966842982338c2c725c89a564b51185a8c42aecacb353355) (br 164 (k 7 17 0x334264851334d4c58e668a6e35595d5832d2a6d1a2631ccd33cc196e94b1e6c33512262c729ac1226cd96e4425699b065a1832d5195e4b59b8711229ac72babaab2c13365b731445da4e5195e5353d4b58e18e5d8ce51984552659a67863c4d2bbbd042c6856052757461638c7398db42d2e42d465794d10244b04851857644d2b66d545052d668a688942a632d1458e39) (k 8 16 0x31ccd3042bd79668cd638cd2b58242d043d0bcd05a56691a51038b34ad0ad4995b9dde682504b52ec638c7a099b1fc4a645699aa08cd15b2ed7766adb4144d641846f1f42aa059a53466954854c58e4cc8113316a8b715b44af43656088526244a9ac705992e529c5d963a441c4414c58eb5089a694a67b34da9454490226b05320b53890a10b1ec1d3a8faa691a8598b1c29a8563a24b8895d34cf4c8a2ae289acb37332d19abc8cd579b65d8bcc4cdb6088d5355d089a1662bbcb453732c16e44af32cd223794cd5431ccf0dec13365a28aaa29a4494a67853d475358e85989832d25ac0aeaacd042579966d55322da9ed04b519b552f6f239))))
(br 90 (k 8 15 0x5053d182b6b3a3c86399b1f2bd11aa8790f355c3d658927a5bc71a698244eaa19b553063e88a644b92baa89746c6f98355a6895d3555c3a7aaeae4265891555c932e4b134d57408cf58e29aaed64b9264b760883a659a2aaa6a6359624a6aaa88ae5bf730af4443cd06b25e5115053212b5e6ab6d4f55d5c899c4d7c6694d638da37cc75986d946755941470bb8d358225c932448d0b4817659e36c36cb12c8822ea752366238b1c38b34c14c86b8bf4d1b463acccf14d2358e66a6565c48c7234c10b98ee46cc58e31d6660a8a23503593c82045f2ce9a4b9875c52f9f94f98b7cd733c428824fd4d4c52f468fac713e5c6566bb05732d) (br 85 (k 7 14 0x871269735ca6ada56842a92aeb6c97968972b56647d2b49d765b92b25aad67b045dabc1688956499214c1176794683ee25a90aa60d269a224991e67a1c45d97a3e8de892625069a46a644b94a5993235e629f9e44448d4fb065ac7199a68951c54a6092b14a9ea7e6795b896e4710c7132cf32cb3591418984fa834d8dd265acd) (br 65 (k 6 10 0x9735c519125d9724291b28d0b36d2edf0976fabc2cd324b99e4485d9b697429132ccdb2a8b336d133cb1c4b99e19e8d44895c4d1ba48cf32d32cd) (br 60 (k 6 11 0x25c4b88d599120ee974c97225d5d2ecd7989139fb1caf14d6e572ac8d74bb7c448246ea09240e86cab6d651a2568ddc932c1) (k 8 16 0x15db9d346d33c579be304cd27e59b9d2423a2460a644295e5d89b214af2ecdab929aa29816251237cbb225815055957463a8b89a48cd305322ec5d9b5735f09b899478da1647d0b149265231327d8e26c892644d94e8fa1459b3576678a32ec9b6b85dacca4c4c608c2d727a56a65b69712e0e2852c89714e5889b4ba145563897578b2a9a2cd3342cdba48529760897669491c86f95e66a5d12510cd4f8cd338c1184ea488912bcbb31cb219ecd1b427c9240b0512292c888233cbb44b05322ec6f87a428415db0426d825788f2bc875d9b57213edf22659936c72ec3bb6c3b936d74b96c6591225c89428aa21497224236b295a6447d3385a568bd25825654930499a26b9214899ae976f8cf32c89267590a0d8d5589d259a6f)))))))))
(k 8 18 0x8d182bf2f4a686de65322f51225c97ad5732d09ba4592aa95149d455544ab256a2aab56082e4d751c2f4a55c924daa8a845669a6667e8d1842055146b04234391b7995c4da262bb2cd02b50872bc9b214da1689f408810b36de651a509a4a6a7e6092e50a2436cbd42b265adf26665a8a11aaccdd499392b51ca533d3f1666099e4acccb6e9a2566dd36e3596246996b346b99e256c745cbd5d8c71513e837f1acea9b492551a3695ac111a2e5293269a56ad4544cf5c992b2cb494a92cd6d851a5ec1515754b4a4a52cd18266b6d9666489624b94a4a2a5a66b6c335b75314d9699a4acac6095a48a9a95d2496af6170f)))
(br 148
(br 144 (br 131 (k 7 14 0x15548c9595e5b9ae5fa4689889ad489afc659b2959af2363a3610b4acafaaa6eb532459c8dbe2b73748d9b3d0644b238ad460aad79a089328d632cc5a9bf2b32eaa2d6ad93655997551bead35c6696a6fcae47452aa8999699a369b97735e4735) (br 149 (k 6 14 0x10f2acbf47cb50b561d6ea089fdacc9658b52fcc9888d719d3f2bdbe1925355d5a57933d3f5ad2d6b19b4137e373d29a8d8a75554b32541282b5b0a64d351b192df658b546e3f45) (br 143 (k 7 14 0x14b14d899b636a65d8d4735e372d3241826c8df8525f6d96aaa364cd1be7aa2d045ad414dcc96596e2fd820cb81cb5459794b2fcc988a9ca0adac8aaa46cb71b67130ac0aeaabea4b92365be448da1681db65a23688e1d4f9a859645116688d9926cab48f103a6adca5a37119ead48196b3259717) (br 162 (k 0 0 0x0) (br 137 (br 154 (k 6 11 0x9195c6b9ec9690687a7c53c6fd554b968c8cb4cd5a99b595571132c43d6a969be99c6c2fd0f29e8daba99cb53e4b4ab236bf48cf74d11b43d232d5beb1) (k 8 18 0xcb449234152d4724630683490d95b90331e221b2ab3259627691dd4c919dbe29a6cad46c9974119681da4c9192df8dcf42ad8e6b96d22f496090f21e81dacc950464a06a745d9612e419924696a6cab45995b9d123bfa144dd41b6ad227685a350f25f0aa4b0453c61e9ea0db5914f6ff8908d2d55a418b54f94f57d5748d3b879936b276aab2ea0a92c2a7b756f8b19934f544324d7b499f3b15a5f97732765306975518e4496667cf46fa0653e7a37ea253e778588863aef4f59cb3e759155d4b29eaba973d30b490c9a7ab2afacea4a7aa5b7ca7ae6b3b22aba969ead454557bf9aeb1a93338d832cc736e1e64ac74f2fed1a82325bf4b1be2f69f1ecdf5dcb5b7765a78b799a47550df91847665633269e334b799d269b2d)) (k 5 8 0x29e40d332ee5adf091c0dbf3d20627e7699c452f)))))) (k 7 12 0x256a3cdcbf43d49089a570349e6e2066ca3713a5898b5e1f350b581a1f5516a4d54953d178fa0f4518145d458d91306bcdd3152d6b750d928626cd516073d2065a9826c9be207992f4609b2a1a77352864d69e53e2f8509156ae644ad636d4b8b88953dbe2f5b35517a0db0353f0a6dcf6272d))
(br 150
(br 144
(br 137
(br 164
(k 7 14 0x22ebb6099b63324aea175543c40ed664a1ecb07f40cd74c90b56982505ad5673a21f6bc4b7c5ad1a5ad7ed522e59d0fa9a46354dfac87559d0fa0dd4a7aa6c1aba33cc737ed69993333eb219b1f36533a0c6ca7aba37caa97c5fadccd999633245b99b335056b8f8c6aaa5f59e174d)
(br 158
(k 7 14 0x40c496744e9c4d504acbb469ae35d2edfc48235beaba36492755a12e2ab7cc788a241e48d2d5be3134154e36282c4a3596234bf6aa229913a37ccf31cbb4ba46559115aae46397a31cdf4b895e25719f97198a46d90d732c816c8972d49f0f26baf5bec9)
(br 152
(k 7 15 0x22963712b4d755666a89b2c110f32503b5b2c648c72e45cb0666566bb4d14bb5969ae8c5d654d99c6c5c840afcb960a1e31c6d6cb54a6a7e2e287b2f574ac9dd4d554fc649734db29651ecd56c9a910aac9925ae24c489baca64c13125c992ac85ea24c9577534da88959667b11b449726496a9f2e6569365aac4d59996b53616df)
(br 182
(k 8 17 0x564d9324639ae365962d733545a918ed91af592677160d5ca8ab2b8aca2b26cb0444a64b8a830b15153d55acb06a9dbd334d565bf85deff33614d92f58d60cbf97b0b17bb5185bfd97124cc4cf8a87b06b2e2499aa2b2d64d9326d6365352d69da6aa0cccaca66a0c2eeadf18237cc71bec133eb2cc8dfb48891c4a8aa685da4669bf994c82ecad35d2f77305b217a4c912df214bb274d964c44a084b893770b5126a29aa66c11aecfac8959af593c858e82a7aaf3347ca0d46d226b1f60ca7aaf332b3514c8c72f5b31b)
(br 200
(k 7 15 0x135088d3d12ae95a444d55f94f224bf3cda5b96a487911d4911a7ae4a5a7e6093f91b649aaaa2775746d4d22e6fd946facabaae2aedbd0b29a9ba9f1fc4955dc95142d1fd4855d5db2aa285ced3f4d6d215da6ad351372b4d94aac2d7232d0f16ba0aca8da22c72aa9fb6db385)
(br 206 (k 6 11 0x175544a0ad638e25691512c882c91712bb4da8a16b9246d92969a8a7a974d5d5578f8c748db21734d45d359994d4ce164d6a355) (br 212 (k 7 18 0x20c85335be306828b9414d5110db31e82aed3572ccd456914da8b24aea2e64e84a0e3453d17a8e0cb49930b22e64c7ca8aeaaea16d9056c2d339f9aa3648ba6ab4d446f96b0b88aae1ab331be66c2e9b55) (br 218 (k 6 13 0xc9304851e455d1fa0b7250551649b222359206c9366aa5926aa68df6645fda587b2a2eae8c908a36e258da0a166c9572674daaa249aa5643e9a1ada0d45835bd35594ccd370ab9) (br 224 (k 7 13 0x1691ab99216b2964606d2cca245ad575d6d2d8b3259497acae44cd0b6f97688b249fa465eb6452d3fb2a168f8a7d94df42d1fa6a8216a6fd95755551f42d416485698289b4888d950b5c89acfcc73057557589505b385) (br 230 (k 6 11 0x43cacb337329a88d3ca6cac6b51b536a2b2a8258a17850c96f965505358d88fa83892e599a69374ed3f5350b8884ca1edf30485d3511aaa2437d17504b91e559366ca5355585a6671) (br 92 (k 6 10 0xb75450f2b263575606d2ccdccaba9a88a24ccb02a8ad34f29b2b14d222a6e648dda6a26c8aba368514f55f3311536ca37d6b305115361785) (br 56 (k 6 8 0x47d3359491ee4b2a3e85da4b7a3e99abab2b32d91898f8df45eca5049942c49b4885b335527f65575b385) (k 7 19 0x13342d1f54463d65b91e481b24d90ccd0587a8a166663edc8df648c76ce14565be26769a68df45e22ab887b7d4d55f322049d2ed92664bd6c9555754f4fd3513256d0425d6f42dbe545715a5a347d0b4c895a76d8b434d2ce85d2d572caa8d3d37aead62fc8d5762e1ad638da59d4495a3fab35a8fe5cd5c2e838929a26636658976fe645d9bec922246cc14458e36b670a89)))))))))))))
(br 143 (br 101 (k 6 12 0x55b1d034dcb714b638b313d638c30355d3c818a5b1e9f87176579bc639035d9492659a6c8b5b1ccd36556a72a6c995741051d7f636d78956606a5c5c2be0658db2c9) (k 8 18 0x6d8d75dccc64ccd6dd2d0b1766d9b2668bb2cd0b40ca499aa8b6d834d053666c75d9661e5916154981adc5985b96660b1cd72ac35d82668c163b6e6658c83858c10972d70a1d5825bb1e072f1ada4b22b6a7a524cf5fd3d5b569c28bb366ea25da552c26722b69532ce92bb322156c7a4adb0313267b342648d1e49a2f8e2c12c6d929a609b2b9a786baeca7b64af3086bc0c4cb34d91870e1826c99adb126c718e5799ab3176579b261a08b96457f2cab1ab2ab8cd56565a7965a8db46a56b2dccda696b53662b4d24a9acb3d9989917f98b3b59164b2a62b9364c92feb69b2d4ad264e146ccf56b1b13335c98b1d761b29ea64618d88bd253d81863dae16d5)) (br 149 (k 8 17 0xb75245f8b94f56a324b599c44d51463ca1e91976df14a98aca43d725953351ce22fd0f2ae931b10bb58b4dad5f5646095b651be53933892921b2cd59ed70b468428f2df1fc9127415b036fa82af2ecd96487d264b729d562a24fdad7157c5acd7a4a7e9dc2c546d7412d698aab658790f6a89f6b4d5594324d9b28b291aa0b644f91aa0b24b9c2941d4c3c37ca78791a55aba5056b37ca7332c4a64b9c2c2c3653264e74b2a1e29cab85d5429cd785992c196f49a6853d69a6ab2a9a96b6d94a6d446169eacd1d3d2b2a9a9ac38c4e168e9ea645cf0acea929ed0451c7731d6746a1edf8d86c97264e14c2e746c8e2b4ab2a729e9929ea6ae2b4937aadac545655346cd551a1b4d93355941a1edf2d69ba976d1be53a7e67cf622cb) (k 7 16 0x14b36c9da96596226585eb7ea252d11999ab0321642e664ce969d92629e4495a4dced4b51a463250f658b55d93348c6f9970b216bbc3e9a1c53046fe267625cbf2d55da9a9b5133c6c9726f8d9324bfa98b98bd946f96b0b17a559b65dcce360973049d6393e992e5aa2cac38d92ee671b51eaf3111b3653256ada5397265aae6a90336e6f3d))))
(br 137 (br 102 (k 5 9 0x50d45716450b14f54535c2da5894f425d3f638b8a5db6d9) (br 108 (k 7 13 0x2161d5764d8b737cda4e8a51146d2051a13a97418a75f89955b1c5d935569ad5c5994d55915b9130a9aae3559f93512f856756d2e391b49556084cdc5996144598b6c45d354b89b369125594a37cd71aec92ae7ebd) (k 8 17 0x14e59932cf2dc36b5c5a54213e89665692e4d74b85ea8cdb648995a44d912972846db325eb253a13ea8adca7204db09d44af50adf0ad4f5b64fd4f29cc9658acad26d214bd06d9fa568b9b6c92d2a16faec192c8d953d819322a242d322498534b7d02625754c55116542d51c2da559192accf4da2a2b95a66ab508d5b4ab2d6a24d66685b04bf172449326849ada48be156da88a6cc6662d4995667a2244ca5c6b8895a5426d0b956569369328d172349324ba7446b042af6542d4d5470aaaa7a4d481665314f532acad5be5fb1c18e6fe156db28df2d56ba8864e14811bebd4ae7a29e98a7b2b4d6671b))) (k 8 17 0x1174d46f8bb8b94ec91646f8fa8bae4991924ca44c10b28bae29ab646c9222658e234ab60b6c6094255d6428dbe304cf4c551a7a2f4b064942df46cd951cf41b41fcda8d285be265828714a9f982aca7a234ab6cb3451996b69552f6b22e56d1eccf305b65f9670d951915592fcb8b6c53cb54cd46206b9325b66d17e6daf66220663a8cbf05ac0cc198b6e8632d6d29ccf092309921b4bd6c86d5acc67a97825ebb42db26faf45d559544baa57334f547030a381969624b95657660b6e6ed7)))
(br 152 (k 8 18 0x16921e2b6d2b51036b8b52fd1b89a3ed923616b0f37c6dc0c879b31b6b865b64df83d1487b5414b25e7ed96fa368190346e8b3d0a6a361e5ad4d2dcdf919855bd9243eaa5d430616a9cbd5722e62646a5c6c37cbf2d532649b21e4b5ccd35ae53d55325372d5178f85a99655d2c56c8d554de0e43c87a46df5352f0d92e56b1b2ba5e95a43e365669b1321e899563cb2c556a2b2a8f0722646d7e9bc7e6a20e5ba36a6b1cb92ecaf29a8db64266068f95eb4aaa26b1b41d75535725555f6cad4819be5d551169224b98197a6cc6ccb535ae2eadf536263660f2311b6c923133075358ebf05d95e6d2d5be2e28daa2995d4a8b92b8d35656cb267a226839ae35d2f2308d2f50a3695e6088da6b1341db2bf17244d356cc3dab21) (br 154 (k 8 18 0x1272270329e40d1b081de6d240d726c99eb589a0f4b1b2284ab142a2b2cd781850b2d1f93cdc57982938366beb54cd1735e36bf0b5182255b266b2e570f1be43d51aba5e2f62243c5eb0abf09b2b5234b8bb35d551f4ad3356a365655461edf0d9336821326cdb49b574cd2b56a1e4994ecbd3657e5b61f1b17217e9937ed266d65558ad3356b1115b4ceaa5670b4d899032fcab48cdb06cdd5412d5be1555cb526cad4ab2fe22172b49b2b537c5c9b3418da9b1311355b2e7a15a918a0b5c671e58eab4dc3c8b69f5572aeb4ab51160afcaf0c74c8b231cd733d475cad488996ac912cd13259972172db44d1b5a8b346ccb91b7e0e19b1b32c66c4c46d07b699a2e4d99e94d2dd2f44507aaad4505b2ac89ed046099a991e6d22ecdb44eaabf2828bcde3f21) (br 158 (br 144 (br 131 (k 7 14 0x11f48ccb0995a8d727d562f6462bd1148cb3796a45e8995a89935d5632e464f89915f2324da46754d444995fa46891ae91ae4518bf2bcb724cc948e364ac9f46d8e17d5114e2fa26c90a364d7c2fd04bf2a3376d82549f51a369395ec965b646da8e1b265166b95156a36d2b46d0b1dcbd2bc39a26cb2566da16a323733648d942cbd32c65ace46df11f156cb4c89bb6caf2dcc72fd2332db2cd) (k 8 17 0x14b56dbe888ba996df9196b0318e6f9aa2934b1b3418d8cd0a72ded6a6c0c2d7234de062656b88a36ab0df8db25972b06cad3552a233a7cad4fcd76f9411ec5999e81a7ebab2d4d19f11132a7893334bb2e4d9a0849b1d03b4c6c65cdd5640c936a46fa37791034c964b92aa18e6fd5463dcd5f52ef2d4b13111be8d9552dd4b46e7ed95a866c6cc73544c913112f44452ed95f85bd3795aaa5693b2cccb2f6ea2f6fedf18e5bd874feeabf8794fdbed527665a925ed36461461f9964a91b5e93f46cda2f4f2df03f255beb51ae37cb52b49d32d1b6d8cb2652a40a46d964c4c141639aeb718ea09b257b2ca785d8f2c72bccd366831b44537558b744457c6ca0a226ab1c0bba0c6cdba6b657e2369911eb90db5554125cbfa6b656a0bb2dcd732e9a4bb65931f)) (k 6 13 0xdb4aca6afd451566dcdc5f9b74b0a59b26689ba96955ac4e666b94b2845ab265616b3f97a8adf23f1b033626a15166e3656a16a4bcdd2b46daf03)) (br 162 (k 8 18 0x8196a609b26fc5c6d9564ce4e2d6371f0df0ad6cad64e99c1c6fa5e88887992a4c6c449236cab264d3423646aaa6e19a41c8e16133418d86b982678db79093468f2cca258555448ed68da5eaad261e29a46d1385113552deaca374964b2e5630b4b53d17182668ab2b4cd6771231cb2ac8bb36c976c8b32fccd2a6d9b6d04a5959a084bdcd6340db2506dab519681cdc14a4b8b28354db281b2454e8250517acb3264d54a7d263e3355b1ae55c890cd6590a56a64579be3a95ad9468d72563a9b28d3cc8c42cb351a362cd0b46d5e1668da4629c9995a34bd6392346d172cd9abf13e5685e682a5a472b27d8e8d95e2659aab2464990a8fa221712ed746d27456ada66a66f22bc7720456d373a94b2faa229d9adb35ca0a7eafc6d236cad60f21) (k 8 15 0x10f26e5a4993661e46e260ad51ac6a1967274ce0e4cd494de3f4d2ba878655a5519182361e9193299e2499a77692d2aaa7e99a4749898b3132ab0db2bcb712abf6cad5238393313359a1689d54b58ab99d2c556b2b49b2b58f82b606d741ca488597a15abb6cc7d3741c6ca6f13099c4eba26713a6b06aabf10335e564dc9fd362616665d560f2313f44c4cd1eaa44e6f0f6ac84b4a9213349554d92acb58f83051b58eb699a3f496a4c2a93895a6260c73657f13197072aa6c95b1f23e974dc5c8bc93f1335eaa9bc3dab41))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, true), (117, false), (115, false), (114, false), (113, false), (132, false), (140, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1
