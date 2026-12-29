import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2` into 2 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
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
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0x810040060000000000000000000000000000, 0x43ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x1000080060000080000000000000000000000, 0x40800207ff80204000000000000000000000000) ∧
    ClosedState 115 238 (0x10000080060000000000000000000000000000, 0x500007ff80001000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 140
(br 106 (k 6 13 0x166a11ec812249dcc52333cb2a62a4b044bd4a5e94b4bd82c312e43a5e184294a92fd889528d4b4be6630ed6a928a41a6250b7ca2aca32eaaa4a62d1) (br 94 (k 7 15 0x2949b264a195262b0cdf152529365d15e5b44d4df0ad8952b78932a56fa593715261d2f3e5154bc88c337f06871ae528a59d8a5a72a1d749cd24b6acea1afea4d463a574c36453798cbc8ea8a266764d95e52a8c5299e6b95e152d749caf4582c98a91284de48dbe4a4a9134c536586bf) (br 103 (k 6 12 0x11f2927586458d325cc72dcaf4ca95552d66193244902c525e4cd465f95e4cd6ec12963292a51a5e52ca32bcd7878d7266a1a976b0f665b0d7ea90a4accf2578a34b9bad1) (k 7 13 0xa12546553b609bb335e48e93628d5e6bb44689526eb7c9da66a48c526c9d0955baa49dabece304bb2e65baa6961beb32ec41a46af26257aa4d7978d931498aa57ec323a5794b939ae6e96711d4b43c7b48c2a5824e98a8316e2dd3a57b74a59769761a6418a7d8e95e4d9ae5f89d314912649192ea92fd869f0dd32eba9d8d72fca132c953766631cb72524c9222bd526ca545b98e6bcbc4a49d48afd86a5))))
(br 110
(br 103
(k 7 15 0x28cc71ec3494aad314594694bd4a0b39da950963a261fe4b88ea527d8613b3b22d5e31cc32bc43a96b327d4324d5a28d1362a65310a5618734fa16262ad314d214b491e5996252a2665e9122657a6661b324ce1a90822cff30c7655352b687669272a6a52a52470a14713266ff24449e76af338c327caf2468614b34dfe4f9228b4cd7eb11392aa92348b7254fa988af204ad22612d1)
(br 97 (br 76 (k 6 14 0x5b246a5a868b4ed1b0975a5239d8f650d164be568d8ec95a46a1a5e4be524be929ac2c63a8e93982879fe4b93a4f8a5b1cff27d5a5894b5bdcc438ba3c9493fe5f8d) (k 7 15 0x13aaf2cc9dab4a4a94795e40f2b727695abcb34e902469221a4812352a4e5355354ad90fa40881145395689d4ab44364955255e56b045b8a5a63396e50e26aa8a1d65ca85fa86d916d1a4a54ace69a09357ce479244d99dac42944d15d20a546d12a268da6915d4a955315884ba62b16295a84a922558329)) (br 127 (br 82 (k 3 5 0x51962b751c48962bf) (br 79 (k 4 8 0x2c4a369adc912ccc513a4a98a48962bf) (br 76 (k 4 9 0x3145b47d1a5826c9a262a12b7) (br 88 (k 5 15 0x439274b2bd275fa9e519668b34cb7314579a659b4533) (k 3 4 0x284c12969792ad1))))) (k 7 12 0x131919263153eaf1764592f4d62618aaf27e762be62872629110e85a872712727d335f9a6a5272bea96296d19b848d51a7cac6b1b2cb57831e9e6f9a299abe7637c58946af988b11793ea66d90d39da4e35a654a32c81284d12e34b0d1a59e46293968a546294268a8ca68f240ae294c8462afe12b7))))
(br 135
(br 88 (k 6 15 0x91a569ad54aaab424e9bc2d8ba2aeab2ac2616a2a692b626aa50b149baaa95a6ad1185a2a9a15ac329acf6d506a391b4ce6f31) (br 106 (k 3 6 0x3051238cc4a112ad1) (br 94 (k 6 13 0x11d30c98942629674df7659d37cfb5a314a1c8937c18c5baa1c5d19e6f9312a555194c536586bf142a3) (k 7 15 0x2b4c1296a91771ed5256982bf12a21c2ea55522556657aea0e2a92cc9112954a544e95e34922c519ead5fb0c569a28d18254a4c19ea92bece314ada59469915257a3a2ccb6a1c62e449561aea316bbc24ad4742a4916292a56b0d7e9f1a6c8b4ab4986468c36948d568913042448d3895ac398a94a1))))
(br 105
(br 104 (k 6 10 0x13c5d2b4792cc4d9fe1c55e9889737cff2bc9b9b890a6b6948d3153626b132c28c57ac66e28c99a4996b7) (br 132 (k 7 13 0x2fc286aa2e8a15e471468ea262c724cbb2fd5a2477d6444ee47552aaceda4b327694cc58ab119d2b562a515e5981e8f2895693217ead0154c6aa14ad2c5588890d47d2b54acf132519b2142bcab45353b50cc562b7162be8cad5) (k 7 13 0x1556c88950af463ac4cf0895099e7d2f25547fde55a284bcab6929931498a429aa1a1dd3735d12cc844e628698aa19c85e94a5b9aa58cc50d315b2315794c94ba4ccc17a5ba841e942b1989322c4912647daa8295135e9aaa1a48578934d922b162a1adf)))
(br 145
(br 95
(br 134 (k 1 1 0x113) (k 6 15 0x61d15510429e5692370a1a848912209e569306da2f4cf2dcd5304ca33cfa44d3756cc431d7a5b9aaa12546f8c7afa9a6a8af5e96e6798755133266c333ed644cafbd84ba8e63a2e962dc9595976c5))
(br 80
(br 106 (k 1 1 0xaf) (k 6 15 0xcb1974b1e4954bc2770944caf63a664d9335b9666f9764753b44c8ea55a2b1294226992949b639bebd))
(br 70 (k 6 10 0x18745534588ca489125b8fb3126e30eaabcab484a3a98a264f9574cd866ab4499a8a14a95a7a270d) (br 60 (k 5 13 0x5e433cb32dd2e3f98e999bf310ad4b8ad639bf552546fb450d) (br 55 (k 6 10 0x1375791e4f8aa976b144d2f6f0cf30ca52cc3452a2f996b74b85eadd774b068a62aaac5132952edf0b162af286a6333) (br 50 (k 4 6 0xa915256af4d512ab70ad43909344ad4aa2697) (br 40 (k 5 9 0x4c4d15bb06872aa14b4bc8b06952629c95a6794a5e9ab13152cca732f) (br 170 (k 7 14 0x12b916a44258a595e5312f25492ead434d11b3514c1589094a8cf37c6199e9789a5e291761ccbb4baf625cc7a59be3318e338fe39af64597631e966f86fac457a649f1623592ab713160e96579be256aecf3552e3d0835889c9369da0d9132e9619e5eb147d4362652e5e470b3c2cbb4aeae2dcdf31e961a2b2ac4cf356f65b) (k 7 14 0x165544a2aeab8a3ab2aa294b157909552e8aa6b44a8a270d272bc83d364ad988fa2aecf2f5124a94d4e4beb2a5eaca8ea529ce1458cc58a5154d4c5a244e1b6915162af268a1a30c30d62df29458ace97a96b716dbda96abb3ed25b)))))))))
(br 95
(br 155 (k 5 10 0x9f1b2ff33c2f54d7f91b5b91b67ccc6a9fe294ad14b4f94abbaa452d8ab1678a3c6d4b5bc24df) (br 175 (k 7 13 0x7f28cbb2bc285aa49d9e32d6e7d089ac68e31cd79793e7f83e92a62d2d1b67a2c315fe2554b46ccb5ba5e4c5891e5791973967ccc314d9295622956e4c5aa05d1a55553662a9274d5294ad18aaaac59f09) (br 180 (k 5 11 0xc5899064aa9ab12dc58b0ca490665af4cf21220d497fa2625d09365874b) (br 185 (k 6 11 0xc116d62af2cf0fa628761b284a7371285535eeda30ccf89cc429a6099f1362aea29b31304cf4192b55) (br 190 (k 5 8 0x84a7244d352f2cccf21215a6592aa92c59e4269b4b) (br 195 (k 6 11 0x30e5f1b4e4bb5ec9ca9b6b186262c33fe9a30cb35ecac97d0c535fe9798618731528ff30d2e25ec35993360889cc5795849521260d24c5152609639127297d559f4b) (k 7 15 0x1271aa224a92c4f25c5454bd4232d1b3111699b045091b4d0f2bcac24a895225093069262b3c2c69a5e912139b5aba6fa13136d437d5d5ea125b9aa315874932e6221244953492e2a6a55662c4b76089ac6d2744d4367d54509624b8bd44966a698267861acc30e62972245ad1d98a924aa1aa51874d29ac10c32552f5498258b3e9791)))))))
(br 70 (k 5 10 0x5b8ff589aad122c5b9ae9937c37cc732cc15b94a5e8a96a962a1) (br 65 (k 5 10 0x3fc994cc52c24df0b72c4a5354529aa56b3e123e8ff459be97) (br 60 (k 5 8 0x16244b44cb3545b98ec10d5848cf236b7182d52364dac5a216ed14c9be97) (br 55 (k 6 11 0x33cd558c2462a641ed6e4f9fe6a9316443dd5562d10b1294d528d9e5bb7c25c7b2ccc15b94a37d7a2bc7b294b32dcdf2ecbd5893937daaa1) (br 50 (k 5 10 0x121255a2999beb71bebd1bed5085abca3304c72b59e6a8d137d6e97) (br 45 (k 6 12 0x35553536aa314adbe8b1b4c246790ea98b17f9aa46d6ed113b52d9ea3aa65bb7c2653337c6b18ea352d214bd6e37cc7588d11847d37daaa1) (k 7 14 0xff42ccf12ab73542c481224cf848fa315323fc871feb7688cf2ddbf690c735ccb2dccf356123e867ab47d225321ed57296ff6889da96cf355532ddbf551ae12a51b44a6a624c96709167335b94a26309264988f659912d1112309554e53184a664cb15621af6b4cd7a344611f5aa0b135676a9add2f6fa84a58d11f48b4259e529aa344995b9be32a486123e932999beb7294bd3554251)))))))))))))
  · exact (br 182
(br 95
(k 6 8 0x1092d4c312e2d509a5adea327648c5b56d4b4ed2f57276304f623ca72d8c92975565c6096667dad4733)
(br 75
(br 108 (k 5 9 0x23f052aec94754123e82992aaa834d23a64aaaa0ce420cad26cb99fa2e8fc1caaa3e4b61b11) (br 100 (k 6 12 0x19122a47e4a9d905611673d1666fd25311115253a58a2b0d0999d87d428b343622d10d24d8990fcfa1327d26eee2966d4343d1547d274e660a84aba3e4746d1f49d1f86d154952778a47f22b9) (br 97 (k 4 7 0x24a4aa1a80ac4265179ba0ad120ab9) (k 7 15 0x13141d3ba5aaaab0a5c44c155d421f6aa59a633708526d0952e9a83aaf232d44a90a499424ad0141d325369211a991ca125cc143e92a50932504889e482e2482da54926e55a6539425a230572df47c60a022468bac54d0a511476721a6922c501304f22b4a1406120d257a848f11e6d20532cf))))
(br 111 (k 7 14 0x2b5424b51d5aac4889155084ca130542905504fe4555e4e56ad10818e93258942b910568923415622656acf172bd30c2f6aa238bd4b53d4ad421153697aa1494d19887b3e9656858d2d51586b2468a4a8e951869238aa02c1) (br 87 (k 6 13 0x2ac20c955895acf2e46caf44d880ad5b2c108e96337505422b48a90a50a6559365092e60a304b90d62092a995596ad12468296ac3) (br 81 (k 7 13 0xf659a8450a024cad4ab0ab86a02a6a624c5428ab64a0a5a5360ab92f446956c11421cd4b2556a82956cf111539662af0926f170874cd244ecb11ece6a7508a72ce4a4146b14b29a125a9a45513d4c96a53a6d2a16683a652545d0929d72c9) (br 93 (br 100 (k 6 12 0x4c4538c13ec95491b28f8fb0d27a869114f460c7c821831f4472230c42a64a7a490db0a541f6764291588b44359622787b3055b29c9513cfa48c7b30515208964447b454c134936a1) (k 7 13 0x4ca851140455d1150ac42c4b5416764e54d4c5151ed422654d13284c150a535154dca188b448092353542bd14296956c118226ca72b4995356a163375052d5093143501285560da8a8fa80a64bd2c4a182b64968d1404b13660a3656ac3)) (k 7 14 0xad33cbd82a5a5087d64a145395a4c942b516a509929d1429196a64b0441d256dd0a4ad5b4edb7398855dd619ca2a2acb0caf262569d956dba149da9f3911fb5911ada77159992b4ed7348cab19348db72ad0a2156147e72415238accef620c344cf99aad23b78aaa8339454b99619ba133fb196b2ac5ad573310ab0aef5b2c29bceeae7f)))))))
(br 196
(br 165 (k 7 14 0x9730496a670747c4cc99504df50af26bace8fd24839bead17935eb6b39115e6564769e474d759e92414c98fb443554d48d2b4ce3a2ecaf4fcbba9f33838c94b4bf8fa2b3d18fd18a72b4ae21264e8c76344be5f8b1304e2534c9427222b4d1a4897c7545456b731) (br 145 (k 7 15 0x14d54d6b4e5175dd070d64d95641ca6cf484c05315d850aecff6f083aed7b1cedecfa5c36573b7e4d8716fad94d4e67653cd64f53153d495d93b53cbb2d96b4e52f338a14ed2d524fe4c55f3312ba6a925367a40549b5a722932b97cfc1f5815d8a2a670dad8515770d266d1a794d4b50da495b405491fd332e6adabe63571514a5158691d324a12c67a56d9121a8ed2662df) (br 130 (k 7 13 0x91434aba9b3129b1f53cbca92a793f614972ce1a37cbb4fda32f349163019885fcce3f3b05a25d222a8fa2723ca84a4ad23ca443eb25012c6621566fcfd5725cbb1773b23b33868559764bcfd2f21b3383d6c12f01ad8a6c06c2a7a928fd8c16c472acb0a9a979f94d4c4cf579113274d2b3399983daaca6af7af0d96aa22a6a5d772b) (k 7 14 0xa7223255843eb450d10e5888756cb1418b153a844561a9ea4a3e83eaecdf6885893b0d1bf3d50911364abc7c9ea852e14d9da5e9993b426570d41c95a6683cf458993255a84751168992609b25915e609b2432669b4255741282ab92ebf20e4a4999bf7f29d91868c94a4d941e7a646622de5d9bf3358d2ba483ca924697eb12f498a1ac99292929a4bb66032d))))
(br 189
(br 95
(k 6 12 0x3ea5d872c288a9b4b2a6a7a2e45e4625d3748cce2d8929b5759dab655923a5d5c1476f0dcd6177b79cc9c8c28ae1cf6219562849d23c3728cb60f6a5a76359cccf33)
(br 75
(br 97 (k 6 11 0x2a6953e91ebb2a6b5a6c7b1319ba1b4b2022be6f2327e6fa961f53123d763dcac5c899aa91e26f2398a0317) (br 103 (k 5 7 0x21b49246989c4988ad1c51d68cdc5091e8fa1a952469ba5b01) (br 108 (k 6 11 0x43495a4698a0e8bd6c91883a3ed12860a969c456a3a071be9f4ad475a298cdc68a834920a96c048b9a2b9) (br 106 (k 6 9 0x9321486a9a8ece48e8f292d643ca5a92d248b9395266ea596a5265a6911d68a4a98a1a4ec853e9490fa9550b2456a9a8ea5ab9) (br 100 (k 6 11 0x5a9be954c49691f4ed2d92ac256e1a989f44aa9a1e97d3ea1a8eb4496a3eb913a4b49d9b8df4a89937d72a1) (br 150 (k 0 0 0x0) (k 7 15 0x13282cdd2b41d012965aa4682a344dd1f41d013e8f482925469b488a0b9d33a28b374ae22838b12667292ab4aa96650a634d123bfab680a4b0d137578955092688c745993650931405251495e51a56a3b3768972df)))))))
(br 111 (k 7 11 0x354b12b4bd11d9baaaab21a9298741202b52aaa4a629292b86b242f6b6b5a969d9092f51d536624754da48cf6357d536022ad73157335ad4b86c142b4bdaa9a28e91d9888ecdd4da491d95894d2499d6d314ae1b23) (br 87 (k 6 12 0x94972d12f4d933c84a8212a6d145a25c982505aa1848567a846a97a6088567a4a61a3452c7652c952d8c10ac614dad46897624abb6097a6790aab) (br 81 (k 7 14 0x6755d2b2569d8955d8d52573941d259f883aed931764d8f69dc579e4c47314282a771527292cfcce5f4bd4b6af3713347d76399534ee6e4cd6319dcc6486b99f055045eaae9dad494b26721419c96f6f8709ba6541424b5176a71c5423e853942c911553b54d786853a12c935cd52d52a20ec95cd2c1ed2a5c96a5e9826c99eab) (br 93 (br 85 (k 5 10 0x9523ca707b34b444a95a4c93a5f21cbd142c117ad711e5390e46942d9) (k 7 14 0x4c50714d506dea78d5535250cd5759e7e56d4f83a3e4152d9ddcc2c4d982861a129529c869947d13653b4531649491c49529d424ad1f41d6b4b182444bd3660a41d6a0d295345920bd4fcda3d983394448b91d9f8d24dc1d5750cdc364bdb5b2623efe2b6a4c35374c517ab8a1293314ac4694301a685e98268a84c92624aa931d9c94959d5b4de0f23)) (br 165 (k 4 9 0xb7b0e33b3691a6d3b30e1b96d2b) (br 171 (k 4 8 0x12354d875cc5b56d3b2caab) (k 7 15 0x1370a096ad72dd6c6b5ac9bcad3b2726ac8c91ab641f277327242a2aab136b5a56cd9379187f15982e1ccdb272d1933711a64b272320a91edcab428c3c155550450993372ad238a82d8ff05504509925acdc3fa772319267aae733313f504f635a7656e469587b266ab15b99c8cff6f07b9c95641ee60f7375062a5042da3b372ac16e6e55c566763)))))))))
(br 210
(br 168
(br 165 (k 5 11 0x23f6b4c5612b6959958f97798d342ec68abc9728d3ea992d28ece9fc1ca49a298cbd11) (br 153 (br 111 (k 3 6 0x12d26349265292e4c9) (k 6 15 0x56d2b1232fc4b1eed6526b69da5656d3b4acfe55955518ab57a14ad8959567f42984a694d9892f9195b4c60ebb)) (br 111 (k 5 7 0x2ec97a935b5ac436b6b5c8c9ba533b10142ac248e132b) (k 7 15 0x91aaa9ba144364d15165c9a5cada564da767313b39b3e48d37d58b62767316f0eaf13b9fa8caa93b96a0acd956b98bd918acd6d234ad3b9f923e1898cad23db8832ad7348d37d5897a7f23415554df3e48c5ecff26bb2762765b64d2e25c9d96d5e1a59529331565765ac94ced4757))))
(br 95 (k 3 4 0x1ec9716ca3) (br 153 (k 6 11 0x13b14f8290da0aaa96e6c64a5a8291c96a0a4148f8720a5aaaa96a7e9ddcc634bd8296aaaa4a8ea5b372d62f6b69d93b2f5954b5763f9bf23) (br 111 (k 5 8 0x2ecaaa829ba2f5b22f6b176b5c8c4050a4fe132b) (br 171 (k 5 10 0x2833b5ad731375d92e57d6ca990d16cbd4b4852c5769f8ff23) (k 7 15 0x1052deb3aee8488316c979db265dd094ef0641536b992b4e52f26e46a99555053725c4966ea0abeb73f15bd7b36b993b2f6465052d4dda354d734ed239f9235cf865cd3fdb8835cd234df566ed6bcf9732e696cff26bb))))))
(br 217
(br 168 (br 111 (k 5 12 0x11d13d534bda2b2a8ead29911d9ea6292b2480a3ab920a91c2529) (br 153 (k 4 6 0x12b5ac9b2aca312b5592f41e46bb) (k 7 15 0x2579327691a5656d6b48d2bc9891e4c8616d878aa5cc99cc9d9934b8e76f23f6312326cabb7882b44d530e2aaf1294fe76a32aa9194148ed2c6896ced534bc83c8ede8a923e1b6e48d2bd595548f3e4bcab48ca0a473fc9891d159529331ab89ed557324b4123b2d416c6bb))) (br 95 (k 2 3 0x13b25d5b) (br 93 (k 6 11 0x4bcdf2a73345c4adc3aa8a1a092b257c3828c970e5a54c3b41d17cda0c56d634b67e83a3e4b6777327eb1a0e4ee3e4fd936ddc395a5c4ceb66047d42602a495764cabaef3337e6283a5723) (k 7 15 0xb7ccc975cd230af25cbd364d782992b996f25e5a4ce469bcec9b9634b9234de664dd2345d332669b6f850a773757d6cab95e6f83da0c1aea63ba2f3799dac91a6e61ca9ab7ab1029895b936f9934fd2e578534bd9cabec637e672b))))
(br 224
(br 168 (br 165 (k 5 9 0x23b615ac8ea5b2f1599f8c92e4d135d3eb3c1cc890dbf9722f6b74d2aaa4a1b11) (br 111 (k 6 10 0x27eab72dbb2ec9ea9a86d6c167732ae676b156164b145eb723246da8a364d2e6195598cac9ea9a4697b3b) (br 153 (k 5 7 0xab4ac446b6b5a5673256a320e6093b9f9014f5318b8334dd9b25b234fa56bb) (k 7 15 0x4ac09f9fd6d2bc9a5c9fa46c9b571512f6f2767358c5aec6aba768aa8cb19464b891a0b6f3990a8aabc9dad24ef92c6882a8296ced2b25f23b7a2a6ed2bdb93b4af564ed37cf848d2f6ccff264dc8bc8c4a68a98d6eae59c92a03170a14ba7ca6caec6bb)))) (br 93 (k 7 14 0xaaa824adaf82a5acda0c4fa7e97a3e4b677730d928531adb36c1ae64cdab55ed60fe27c5da34fec695a77372c64ee7e8f95b25b6370db764cb5dbe569725a55d2d37cc135d015089cdbd3f55db237d7b23) (br 157 (k 5 7 0x4b5475720ab9a5a91cfc82ac696a6eaf28291a7333) (k 7 15 0x9b9935fccc6faae4bc8c27ea32bcdf4cd874193358cb6cd9413249fcb5054b8df9b8df91cac26e3f9ee6661cb0cdd7322abba733358cb616d23ab97322f055053748d2b6f92b4b93757d6c252df505259fa0e8badeab95e4dc8337caf16facaee8ea2f9b9985195f3325ed6337334fe469b))))
(br 168
(br 165 (k 7 12 0x14f59d1f1aa8ed857f23eb3ac25a51f95895dfd915661a64662add342ec68abc9728d3e595735ad499f857c8d3f28ece4fd3328ea707186578e62d546b58634ae9ea0a672f1318ea6e8293348e1adf0c92657925509aaa924ee1b11) (br 111 (k 6 12 0x15527eab72dbb2ec599569fa2e9793d9bd6c1493d98259dccab99daca0898aed5b9bd4c2036b18cbb96aaa9ba832b0d12ed299ba5aa0cec9ea568ea1a65d4f4aed6c990d4deae9790d4269b23) (br 153 (k 6 11 0x111399375b5ac5ace72b2ac55a8c8b85d4b53f1291983e9fb98c1cd90753d5b9195345d3f2635b9b8b5cfcb1aaf1755a56bb) (br 93 (br 177 (k 5 13 0x929a29eb25795a495a652913d6c93d34592a4a534514268977214fa6956483c251d) (br 171 (k 5 8 0x4dc9bb572327f73096c054991dac9bceca693748cab5dd61a2a635b) (k 7 15 0x54d2b4eca0ad69da0a91f24b2a929dda58d1839d92da9b364ed5653d2559d1f41ee6535074be476f276c1a5691ae7c325eadaa69dc549d9314fe564bd0791edc66d0655ae641e469beac91a76a9a6f9f2a6b9973918a0a6ed95949baf67f93))) (k 7 15 0x16b4ac2db0e95841d6155c9f9fd6d2bc9a5cada76732b69d89d96c734bc5448c562192b4b88325d2339dbc0dd294dd3f9da56a312d50505b5aaa9495b4eeaf6304b957411872d0e723416de344b92f4d530e2aaf)))))
(br 95
(k 4 5 0x56ca0cec9716c215939996f4ce76a3)
(br 93
(br 56
(k 5 10 0xb1474bd4692f231b26ba848ea9ab524650d04a493129d170b4691f511475b32d)
(br 70 (br 75 (k 4 6 0xd257a5491a3c6aab491ab69fade9b) (k 6 15 0x13355cdf15b9fa5e9da3f7322a838f6831153faea13eb9b4707b1b86d589f4af26cf95e41d259f89fab87b6fcdca9850c0497a0c95b7a7e54c9fab9bf23)) (br 0 (br 14 (k 6 12 0x5cd2d4dc64c8c6c9945e992830aeb2a5e8e9623d9ae578d2a117a508f6b5185c0ad25050548edee1907dbb3ec991db193747eae97) (br 75 (br 96 (k 0 0 0x0) (k 5 15 0x13b20f3f4e4619a3b1143bd14dd8a72ded15c3142bbe65696dd9f64c8ed8d5713a59)) (k 5 7 0x5cd2d1a33748c4c95e539468317a34ad448e0e3d982a1))) (br 14 (k 7 14 0x3249593bd7c148ed046ccb4aa96a96a0a20c8f9b11f4cd3b64a5a4cd3b5a92f47d674ee0b731b234592324ad25ad9345422f56b370a127495b7884c050d4de7e1a5454c6ae6fc8cb9ab683a76c7a565bd535ccc1d6c91cee7ee192541f6ecf93fc994d4b51db198f4fca9c7eae97) (k 6 11 0x55d6325a828a111d9373192a68da404a15ea3a2851da08a196a0c8a8c19697a4c63a4ecdc5e9825a9624a87d2f5422853e4ec8c4a942142c930cd12c93748d3fbb98297)))))
(br 157 (k 6 11 0xa325d6321b5714611ad53452f055cc9faaec91259f925b1aaf2d4dc2daded58e7232724162a4e64733) (br 77 (k 6 12 0x3995f335bc97082e6e66df2df174fc9b941153c3b5eb9cfd172fa56cddbe143375792f5b1375255b6ed9b99a7f23) (br 173 (k 6 13 0x4dc7f3dccc82a822d52b9b885b99154e6664cec65b0b691d5c41a6e325055052317b372d8835fc9f1589ba7e5b1d99b61d3725a56df2c66ca7e83a464fd6395a5c1be5b5aae64ba6eaf) (k 7 14 0x58d7326e83a5caf37c1cd936fc8c3fa46b983f9b26b10d5764e6e4dc1f5cc47279014ddbe4dd875cd4657ccc9bae6399be2395e4b26e58c9fcdd461054367292cfd2e3044e6c697578af30f3f11ede162a0b24809632d16280ad49fcddbe29a9fa0d379994f59cdf5be472b)))))))))))))
  · exact (br 136
(br 100
(br 152
(k 7 13 0x22487885236be1748d2a58a49d4506581449a22349f30d67a5d347d0a3292714688d1687a1534930e41ae6aad6ca72e8a75254d68829e96aac9d5f3ed745195237c8b29caaaba7d224c5bb8aaa9ac52dc8b98ad329b434f86fc9d4397af493a922dd27ae8a1a94bd29689a369a82927aa88d3162add1baafad2ae94357e96171aeaeaa6d2cdd57e4f0d)
(br 134
(k 7 14 0x7daaa9b571525bb7cbb14a66b4c51d17548915b939a198a335a65dc66ac6bf331a6beaeaa6869a954d99d2c50d3951d4d6e947536be6f4ada5cada946f99a6cb754da587d6a4b11663fa94ada46ab271524a869e1543292a9528a1a9482d497e22c62a64df4892f4cd3b26668d0d4b3e8dfc08bf2cd9b03302669135292a29c5ba558559965678c32fcb71465fa24c52c5bb2d)
(br 104 (k 6 12 0x52d4544c44e8a47d4550c9544cfb7d45425d4ad4882caaaa84a0a8ab74a5a26a2d34a28b742e575d) (br 110 (br 137 (k 3 4 0x37d174cd39) (br 143 (k 4 5 0x50c85d5c28c8b84d2d27) (br 149 (k 4 7 0x1334e487a96a4d749cd350521250e9755) (br 164 (k 3 4 0x455bd6a4cd) (br 161 (k 5 7 0x2dd571099ba5f4b08d848fa4e54a66ccc99a2f27) (k 7 15 0x29b672d2bea0a7d212c52caa6a0b7935257cbf8494b552f2bea2a8294b37c6fc9eabb7167a6b5218b4b42d27ce9a92c709aaeb4266b7316f64564e49e17a3216534bdbce644ba1e93a678f2f2b08a5aadc42c52f6fa1e99e1517)))))) (k 7 15 0x28abd1b48d1234d1430b45d2369a6a4a55151396aba22acd12266a3e8ad745fa86cc9534da4a5450e5a534a6a56936111faea9a5e9c4a2b5233e5aae9f4a2a2a26e95d556551612c0859a265f95207bcab0d1737c2926a445b95654891369651ecba555169a425515a575514fa33ca291b4d2f2aaa92d4c557a33d4d07d7277a22f79587033750e5ac5)))))
(br 104
(br 110 (br 88 (k 6 10 0x184aee64989a6668e6492caaa9b48bb64a4a0aaea6295a6b0f08b52a62ac88d66ccc25d4a4d46d2a99b39) (k 7 14 0x5dc952645952f5792685856b4d0b4f9be27d4e0da22e66ad55b348d12a33c975284ba95364f8999fd2722d5a26687b352f4154e25f2744c89cd55ec3296ac8a597821666a5a95158287f4cc6d4692f1592966643c15322aeaf1b44ad5f3315e7f25d2ab720a2159a3e899a1ecd2672f15d998d387c154a415394bd32b3)) (br 135 (k 6 10 0x2ed74a7ab459b34a4977a5cac4a935415155697d4694a2c505c69652f232a93154159b370b2a8b5b29ca5a6b37524a4e355a2d2aaac4cf30ebb31) (br 130 (k 7 14 0x34c9da5ebb37c2a73a5171a6fafa26eb32959a53d474ee1b3329ea3a922770147d55a2d746795933d3199d5c98886a94cf4c6674b1526c4a9ce85895a5d9668dc68679f6fa52e1a4aeba2ad9b0328a9ab0a2b44d1746dc68a9224b1be9434dd1f668b0cad85aec245492a56b3ac6853e359d98a9266abb15) (br 105 (k 7 13 0x9a1eaa421d5240b344b8b34fab4569525999a8d24c2359a99056966510f48d66a944dc6b2665e2346d554652650eb708da2939b2a6a11b655d5455545d1b71a2345d1b5692cc89be816ce66ca6644a345dae83d1959a5561ab1) (k 7 14 0x264a527c56a55132fa9aac48aa7293b3486832b358d1f4ad437225d56349d094d428b4d4b91252a634b4694d45430d0ba6a2a9acdefa40c8accd271526c8b74b9155dd2ee64d50b50ca759cb70cd8a9099aa9b37b496566cb12ca33d628596f4baf89ba8abb364df12a58a5caea1aaf1feaaab)))))
(br 108
(br 134 (k 5 8 0x262bf5546296ed32d299c142c5865197e4a93362b752d) (br 110 (k 7 13 0x89a5ea50939f532af29c29cab4ca545395eb107d566aa45e868993395a3e49d3398af45792e25caf588a749c4fa5f3345d7ab72668b95d4c53345d7ad326a5b95649c99a4f312638125a40d657a34cb7235624aafc25d565f87f5b9334252d518c32f55ec5) (k 7 13 0x992c4bf09acdca6cb576878b7698975357e2957a26ec2b4caaafcbb8aab4555615352d4b8d34b4f617d614ad4d54d4683eef5a95665b611099bd562ac505f0d46d5e92254a9a2f4afb2289a9a4d54d9b927aaafcc2acaae9339ba9ad326aaf9ae69c3d5a0afa4e5f0d57abf43cfa1a48d554bd186aad358b31)))
(br 84
(br 134 (k 6 10 0x13325caf49d033154b1862cd765f99a629432ac792aebf67cb41f4a7679be5b881b3d7e5d84bcee53ccd1f61c1493a861dcd749c528de665b8afccd0b4bd274b499947396f93150e2ed3) (br 98 (k 5 8 0x5a5855253122a9a861d3662651864cad230d5a2b6fa213154d59a510fa2b33722a272d) (br 152 (br 166 (k 4 7 0x61ab44d16e2dd3e6199430a9e84916539868d) (br 174 (k 3 4 0x10f34c61a35a5) (k 6 15 0x6146513433c875f9664991a4f96e5d887a6a82cdc71619ae45c8b69ab42049f2dcbb2349b8e2c3569f443cd331ac0c143eb6369a281f666a2c16ea53e6a4bcc38a91abd))) (k 7 13 0x32af54d2349ba1e82a545e9c45f4795a57e468bf2354396884cdd1347da651d4f8788aa96afafc8d26f0f34cadb0a8ac1692ad14e33c97a5852a9ac335c52966cd2d232b3cbd8793326466b7d17699274e459a874d4d66e37cd355d4b089296ce3e91e59c3c448cd5994b33828a28bf3354b691ec972cf4d0dbb391e6bb3cb329a69d0e5b01))))
(br 88
(br 150 (k 7 15 0xbb2fcdf34c56955515438098a30ca786acc568ada18a56658f26bd95ed5d808d32de1a28a8928a6d62862a44acb02a2a244a95aa5266a294c296c29caa2a29b796405432b30d3177a29f01314404892b54b0dc2b3cab94329d461a4da87a665554f44d43de86fa8d3343c349b79622f7b4cd0fd7851a9436a1f811a70add1796456153dba16eadaa8dd556862dd0b50e0259d615554f50d8b69) (br 110 (k 7 14 0xdf34c9a8af5288bd953543702acd5c6f9a6490aa5e9b45ea8c69b34525170d6d1cad31b28695970a3361a17e8ba95594c4cdae8a52ac693366b3306761a2e6f8df45cae9be8bd5c42d166992e39e7cb2abaaba5f8d2d8abb1a8b3349b95dabb1aaf1cc922aec3264df45d552ae8bcd4da435315753599c9c3166e5a551aaa56556624c5872552f4aeba17a9b2fd5134e0a554aea66a8e766b0f) (br 134 (k 5 8 0x33446a96aaafc2877352e668bb4c5b9865d97e6b99a16f3340da705) (br 102 (k 5 10 0xd349ebaa2c0505234a2994698ca2a91b4911369a1ea4a8ac5) (br 94 (k 6 11 0x20a9144d25611c45683aaa9455748d554b23295d1494511b5d2bb8120a4daba9144cc459a6233cb34e531aaa0a9ac0422ed32fd0fa2a6ac5) (br 174 (k 6 11 0x12e5155559913014c487a5447d13699766b9b6618871a7454cc5b91a69a457e187314ae1ead080a570f6797e4c51f405a65d) (k 7 15 0xc0a8a84b14a2a6aaac049521e99a72ceac2a48d343d5931549a29ad43f0a2d2790a452f3a8db28b1c3d572134b2eca59774549c6997f39aa884b4c53b5c5db0e0a4c549256a4d55852d2aad94699ae61c177a425351a649c049aa67610da44905deb0b4915752e6e95a8a33cb39cd56faad0b329499e1569808b735e6210f52d1abead3650bf4c64ea5a1f551096997e87d1469c155b8d)))))))
(br 76
(br 110 (br 94 (k 6 14 0x555355744e66ed4c548aabbd122a82a9a5554d9ba9243e568987d6660240d64578f251ab22d15d55527456b24122a1692720e04a5a1e939136188a97a16a5) (br 98 (k 5 10 0x455093fa966992e51aac4a86b5cd464badc5cd475192eb3) (br 102 (k 5 11 0x7d20c9521ea727ca1a169aa944555d4d55f49c8d3e92a5651eaf09743cfe27d2f69abe93a16ad) (br 105 (k 1 1 0xb7) (k 5 15 0x14b43d5e11f50cfe389365b9739ac149aa0a794bc4da17132554ac31863c92edb))))) (k 7 14 0x2f42934344da6585159b88ad860a20b3787ab44149ba26d343d5a17a67986ad5290543cfb5515a46a1e66a54958a353427d498a99ecd2b484a4e8a8baa69276695a979b8b32f4ad3354919b4347da60adb0961a68bdaacdd4987b1434d9e34c8d4157a52c046b99a6299f0d))
(br 72 (br 98 (k 6 13 0x40d274248a98637a2e84a0640d1516e4a8b751d2d5f998b39395ebf22e9994b4ce9e4cd4f25e8686cb4978db33caaaf66e4dd55a494d09b46af6630f1be8ba12d3) (br 102 (k 5 11 0x11a4dd2d85a8619455ab5a62bb2d93c0434d435460ad2afa2b4753291b4925457e0a6997f0d) (k 7 12 0x7941430ac335e5b012245f92d49d870d10b2cd9e5b91722c9396e69b3d7e2ddae6d913047938e25bafc3f916ab2964dc1452d3393a564ae170f61ab443d0561838a0ac32cd4a6b96e2b57e9525a46a0a5a4c6a5e4f987051a6618fa8d9883ea7cc32342fd8646ab6aa2aa46a0aad145454f26951582a269234d4b08d69a5e6d9873349e02bd))) (br 128 (br 94 (br 56 (k 2 2 0xa514a89) (k 6 15 0x3346694b3352d2d49c6186493a5b994e44c4a54b6d24d5274b70229672892b21f4414499a4925a938929c9125901f5121cab403ab87ea1a5e224a624842a24ba224cf3396e61)) (k 6 14 0x9792d2ae26828f2c32dc96a1acf2fc6796e5d8398da9cad2891fc792ed8633cb769ab4a685fa255a9518634d1a15e469be4bb0cbf34d124ab743751a2fd4a574a68e55acd)) (k 6 11 0x5342fc932ada61ed0b6797641586ad15a9520a235275f9b66990b4ad4f6792add26e8f9350545d1148d568a307b9ba56ab26ea7c55bac5)))))))))
(br 111
(br 128
(br 139 (k 5 6 0x5ad5b43c879566e93f59d559ba14a194320d56ada2693) (br 132 (k 6 12 0x18d2de4ea7a8ea18a0d5e6e27a66acd434c676d314b34d814dd5e498bb3449fb3676ab0ad564af679662cda22acad2059a61b742e4b3ab9862cd270f) (br 135 (k 7 15 0x97a56b317234ccd33cee56d675730c5996a619ae69a4c9584aceecf34cd724c5855269a4ecd5881ecab24eb6c5af7274dd2f19b334ad662447322c971e499374a92c4cd24c5996d87490a6aaec64d89b57ed64de6629aa4cbe172d) (br 137 (k 6 14 0x13b2bd5f2aed9a76cba6a979359cc145899e669574e4af61b749c99ea7b4d3721434d5fab8d79da933310b4d5865d99a2ecb9a689ab0dba28a4bac4dd535a630e9bd2d4f4ed9f2d) (br 130 (k 5 12 0x2af5b5ac16a66b4d5fabccd394b54b19a5a96e679a261d0d472872f) (br 133 (k 7 15 0x2bc2bd9a6b96e93214a2d25550b79fa722169e4fe764fe4ed31ae0da46932b14bca33bb1e52d5fc08a3b28d34995eb516e5a99a6189db3cb530ccda2b74524cd5895e5a96e5c92f19f27618a4cfd4b4eda6535af2d) (k 5 12 0x6899a6ecfd4152cb54e52d2b64b64ea1a972f0d3aba9296ccd2b)))))))
(br 132
(br 129
(k 6 11 0x2dca5344588b1335725ba8267aac3466eaa93750d8a53591988b73161ac91722faaad194342eb64193d2c5419b98d21d4d4f66286b4c56cb095b3768aaa162d14d4d333e7a33c7d3266305)
(br 157
(k 7 15 0xad2aab0b34b3ae2c2a8add0d10c5bf08c4d1dd3e374d2544d1468c515ad161562374cd41683371359ba462e4cd649591b4a3515bb2b2be9a9562c4ad344b969965604b150592344bb32541828d118545604a3193416ecf455eeab3ac22ad05568c934d4b414a79e93d2829e8d34b415bb31)
(br 87 (k 6 13 0x2d8cd4f4dac693f50d3da28cd51aae4f58d93b7485b4c5890e98a57232865da4705105bda7ab49462f74b56eaf37) (br 73 (k 6 13 0x4f53129a2ae7aa789fcf55d5366286d6c2ad0b9e882d6d4b98e8c48e6283282409a2166d11e4995067a98b74a7162314cf2ccb7388c56e94f8f0c52c6624c4b19e94114a619c4612061b81) (br 52 (k 5 7 0x4f5313745b9865893d27a6ea9b3119a9ec350b57) (br 66 (br 192 (k 4 5 0x4c53d43498a862c5319ea1b57) (br 199 (k 5 9 0x296afa4682d0d351a2b0cf491a0b3119a415156e871344b19e94398a1b57) (br 206 (k 6 11 0x3c99a6896282d0ca5a1f2b4d4b0cf482a9a6ecc4bd9564dc9bd0d0dad8d3b5931435599193d50d0d5ed67a5a1757) (k 7 15 0x518f2669a258a0b434ad3520a3250568962b0cf49fa8691a0b3107daa88bd6d6b42d4b9e8a6d6c3e9534b989611a2cd4c4aab74a5cf6862de1b572869a8b19e90f48d059884de7a86d6d6b52d2327b0babf1c6890258aa2536620fb5550c56cab58cf4aea9b31436afb914b416869a9619ea629586ed0c50eb642cfe2c5573d436afab)))) (k 5 8 0x14b5647d4c434eb6b5a973d1525996f0d21b432870b)))))))
(br 134
(br 100 (k 7 15 0xb71449fad8fe97aa4a3146b513ea51462a50b50d4e216afa0c7d29ca193e9b5b821d6e85a9c85a0d5628cb762c0c1fd2f5496e28ca72948914ebfaac54b160661d9413f5b1fd2f54986234a95b8832a446936b731607492ec33cdd2b266a06c22e85da947d654e2a38b5b8a832d) (br 76 (k 6 11 0x141544619dc629869312240a14af18b0316e5299a5995a5d956374971bcab5788299b3f52d3949d262ad0f31606d1) (br 72 (k 6 11 0xb32b5a6b72d42b6924147d2ad0a57b0ccd16ac5053cfd15498b7428ab57826e0a4badccd20a52a9a89ad50f0ad53906ab31606d1) (br 104 (k 6 11 0x2dc42d4a5b9334f9565aabc2ec82adccfaba14156cd234b72ccc5ab96a930c52350a678b352956156a52b4c55782d8da24cfd2749d9434c975995e13d2f5a98a2d56e29d5703) (br 152 (k 5 10 0x5055ecf27c2b5a6b72d4d72ec57a92819263ab14a496ac3) (k 7 15 0x30a94695647d33495a866eb4229abfe05434af22ec92d2b4c5376f22ecc3684ad44a049c8619765aa94691f6a27119a0c52d87e5389b2d24c8518b032bd0215ea5234753085d99e61a947d0fa7538d84408ba5851a3a85a5fd49374d21a6b72cccf2ecc33754a0ea539bb615259b41))))))
(br 138
(br 104 (k 6 15 0x16623b435b9925dc14414c9376872f206ab83ea44a5134c91b5ad634dd47457a6a5dab60b3714e57912629724c8999ba9e15743a4855d0cb352b3427d72629766799313) (k 7 15 0x14d05294ebd38cc4dd16e5d97ac52f64d976b5a7699aea2f4c96689dd45979786bac2a8a8248a8c61567559926ea7f2f0dd408d25e992cda1891564cd21e921ba52885aaa935114a5ed8464a462650c7d1ba9da0643d9c6eac256d644feb69da872f1a664c4e62b918a6e88b8facd19b2f1554d585526a248ac313122b0a8253e5f435c92699))
(br 142
(br 104 (k 6 12 0x10553d134c49ea62899064ba0a698b512e35a62dd416ca374ab4173aaf0dda5a166354d4be7e44d2ba293187d248ba8e9794b29cafdfca0ae6862969fa82a6d0d0fa48a7282b9526624be265065703) (br 100 (k 6 11 0x1fd45151a4b1e2ad2f9fa4e49e66c0a144f672998c52e52231549a88dd315024fd3398af429c9b1fca5adca3b4d43988b9534a6cc6924ad4362c0c6e961a198aa48a1d85a1524c52c66f2d) (br 76 (k 6 11 0x11369a1e5ab145ecf46696e6985b22d0b4adab5eb1e4994549d0fa4b7449d4b4fcc2ae922a8889b4d0f2d606578dd5a53743d7ab9) (br 72 (k 5 11 0x11ab0b145d5d440d4969a1e5a9564f99a6197ab9) (br 68 (k 6 11 0x5e9c49ca0495a93514c4988ab2d49893c93e1c35416c24dd2b4c4ba2ad054281c6864da9e89b7672b1) (k 7 12 0x9743cb50790343525a49b08cf2e94353d3d44e72dd09724d434bce212e71e285e9e4591d48db0849b4d0f25d0ac52626b862a5c8b0976998a85588cd4f89f25cd335d6e40d4909a3ecb4dd2ed4a28689cb5496189f0a351dba699c495d443c84230cc4989314590ab15eae49885e95e6bae70a1a65e9aeb93349a17a96ae4ca3e8b16292d2f49389fd0d4f2e3379688b30cb12aca75eae5ba81))))))
(br 135 (k 6 12 0x2f4ad89d247d5545ea92dd35a2a73ac68fa0b697af4c36ecc430d5269a6b3d1529ea649b8fa2f6629eb242ccc9428a7334b32d4ee1626696a77216ae4de06d1) (br 160 (k 0 0 0x0) (br 137 (k 6 15 0x1456eaf5492b4c316a5d9863ea7a6ecc55108d5689b4cdbab11ba8125e1a90ab0939585ba569492b55298a245693d54a4417add58a649e93d549a6c92f2a7a7aa4a626b8af334cf326064c666d1) (k 5 9 0x12da1d247d37450d123e906c914956cdd4de86d11624893f68cf46e93d374d13268b31)))))))))
(br 91
(br 151
(br 128 (k 5 10 0x4e52742da2dd0dd85b0c55a16d74dcbf0d19fa8705) (br 138 (k 7 12 0x26ed11335a55150559a1b74a5a06186629a3854fd67a1d84574c35c9a2648d934599a1d54b194e345a65d9334ee874f127538d93e8ad1a6dd475a261cc4374c35493269898a9cc32659229cd35fcdd325a30d) (br 130 (br 143 (k 2 3 0xdd2cd2d) (k 6 15 0xd130e92b0d0d3d4dd310d1364c928c739f95e5d99799a5a36606a594b2fe862765da9681b444aad5a70d)) (br 133 (k 5 8 0x1271cd4b0b36498a6cc0ca325aaf1ba375a234682a7a92d3) (k 7 15 0x34cbf37450e7f4b4dd394b43754da5ccc324d93f8bf518ab5555e5d85db444ee7e5dad5a6374429773327f3bab8d130cd9374c92fc99b4e724ccaf2ecd350e5a1474316a68b4e970d296969761874b04fd5f4b4eda262b74a5976c92fca5a8699b4d2d86c9c50d492969669a5a296cbb24bb2fc96b14d90ab52f224aa92d386a4e9bc0c37531a5aae69a771f)))))
(br 166
(br 128 (k 5 12 0x9527e8bd5c4fe7b230959fc348714ea32fc4de16a19599197f0917aa4ccc5fd152d) (br 138 (k 6 12 0x1410bf53c875655a2e52b61314316c259e83552864dec21929528cbfa0d2431455a466489f4bd0d2a3581a70324caf4ad0e96a7b444c98a6c941649a30d) (br 132 (br 95 (k 4 6 0x364c91265b0b9a592c99937bd9ec25606ab) (br 81 (k 5 8 0xd34196653c346ba54649064b9566c9aeb91336991f6499edd) (br 74 (k 6 11 0x2ac2ac832366e91b448693d505559bbb25cb4c5ab0c4dd1f68b02a8a8225d024c986dd2ae8fa06c9) (k 6 15 0xbe5cd0d314dc49caf6e9a69b9922ff552e5375049726ed329685b74c92e85cb4cdd3248234cb529685b74c927cf42d4992b461584919ed6485885a3b374c696c191f436ea34cdd3267a436b287)))) (k 7 14 0x1511bb611053d525311844ccc2b4a724aea298ae42d58a9ea62314c35ca44a49ba54541525729913d524b9a092247ea21bb3398b648f8c9ba9034e67a1272b4dd3da5832aacd3234c93750e2969cb74c935b442fd6a12ab516a5fb0ca7548d9374b54c82467e9cb654914e50532505315ac0d1f6489ca6687296aca7a6b68c3535))))
(br 156
(br 128 (k 6 12 0x91d94b5d5c6ecec428872c55ec0a765ea5a34d470b1419db3a4ed5ec090b96c349989930d3391a8b051656050a4ad2627d7b17) (br 134 (k 7 15 0x14aacd44348c320d0457589414975aa2e5391f4cd86b117e699868102554a5999eb1699866ec2461a6413e85a3b6181962a0884a8303c08dd8f9419d995564b196b244c992204a3374bf5a95a1bb1d1a55958b6469992baab25a94b555413246ca7eac94add5886cb4cb53267ad1) (br 138 (k 6 10 0x5045ea3a699866752d568b92a52b610d92a6c220b43a08c9a894b50d3ba7b74a88b9409b264a835523a25686d1) (br 130 (k 5 8 0xdd555511baa78506caa2b7686584b19ec242c5515054f6eac24de7b1d) (k 7 15 0xb1aaa6aad1412c6aa6894556d74345815c541b2af24aeba596c2506aaa78a8a8268d9545a1a6edd1452d4c96895740d4530902c08d16c5812e4ad58cf4a7a3e2a2a0d0d792976756c96a6e5ed3c616971f6e89695e81ae54f47ec252c2d6974356d4f1b3376881a671104615cdc56111f6e92ab114b4dd6a14ad947dba64b467b1d)))))
(br 176
(br 161 (br 128 (k 4 8 0x5a53749d334b4619af0942d05) (br 132 (k 6 12 0x31aaaab42bd5b155948ba0627f6527d7228cbf53864cfd2b3d24e5994a2e4c58ac745397e193914ac3451a666749fac7711fcab42db252d0b2965bab94b28cd3499279d85a95ad1264b92a55edd) (k 7 13 0x4b4a70c533ca5264c9c8a544295e93a6696b74bba83492835b0acded5b93a96a88bd40e6612758b7449dba59ae65b1d0fa539862bcd335cc530d72488b94c8d31328b94ea35642d856d6cf635956bf6c89768c5440cc93667ebaad2a8a96969038f9514b63a25caf28cd340c993662b05))) (k 7 13 0x4ed174fcb397ea5cdcb494b98aef5553c98c7d6526242eceaea2e42d039fcf4a594bc8885cfccf217774a94b4eefe4ed3f45d336e94152d71ad899a4c34505274b616998b4a7f3b5cd634ce128bc0456e7e96a962973784867c0d2d58e3f052b6829414ccc3172992664c986a909785c246e94b6c60ad19b8d1a48a9265093461b15))
(br 181
(br 161 (br 129 (k 6 13 0x51c553133e96ad9664b17f2b0d135ccf82a82969922389556cb9525a62c6bcc155533cc534d2d12a5c8fac94b9ec59a7e988a78aa1a8b8b984aac25e970b) (k 7 15 0x1094b51509ec0a2a4dd155188acdec6414afa8ce73f1375197f7b22aa2a5a28c9bb64695cd494b67e970e29ba165191f42ec64fef6af22ab1aa2a2a5a435172d55b16a7b9fb4c678b54247729cd79f9099ba3e4fd154252347d0b5785d4856cad21b946a29ac514d63b27e9b2ad2e10d9fa6e6b10d9f92da74b15a86a2e8e959db8579a6afc1498a8d598a8cf0e3775e4c92133757e9733)) (k 7 14 0x27f5d5149da7e8bcf42ce635553d1f17552d59aea7b3723e9e8a5d9d1f11f81a97a34199d21597268326cea7cfd2a4b54b4cdbaada930d15a6e97a9b9379e9334fe1a40d2d8fc149da9ea5a7e8b8bab22a34156721698d2d2d9b8d9324d186c541dd3b215a65ea5aa2917998a7c2d175190b5797701))
(br 186
(br 161 (br 94 (k 3 4 0x23a80ccd17) (k 7 15 0x48cb3aaa624c66a17eaccc5813462a264a915e6997e619af0948d1f8290580ab48aa0246df41c464a54a74061252d3f6194b5dd279995534cc98b864ac50568c345dca097253da4b34c61248e033d1052c495615a9151c8e74a0de5a25067a57d3756d034555152e6245c99345093261b1d)) (k 7 13 0x33e06b1a471f177aa9695de7a26f4b4cd8b4ec5557252e6f5d1738d29655a2e9dcf66309141546aa688bf5748d137644b956e34bd9898d1b48d2f6931527aa593dc8afe545815c555ad93d4aa930d21ab1a66a284ddee121a64bc9ca09a33f5161701))
(br 191
(br 171 (k 7 13 0x14baaa6b3753c515bb431174b95e6796645dbabbcf452d3b4f549938b145e5a52e66324bf81c3486a92a7a7a436769b97b19f4b2ee3e514bc992d2d0d374352d4ccbb91c145c9715055150dba3754368ab6504d150eaa4dd332ee9e505815c55134559a48d9324d186c549392728e2ea293b84a1701) (k 7 13 0x2132b1176eaeead8bf8a89b22b4b56ce62837b63d174bc9c56d4b2ae4ecfd8c8aa8a454ab849234050d426f611568a54b130e4eaf04f2769784a5a8a909a595ea310d4553d688afa5b1d52d2742d15bc9375dc9bacc5fc544dda25fa96128bc0c9b92b5f8bf2acafcad8b56d158291d33d1530e9733))
(br 196
(br 161 (br 128 (k 4 7 0x93a5ab124f3d28d3327eb1a6705) (br 88 (k 5 7 0x40d2d2f3234cc4cd4a5572ac08adccd2798c342b48d437225397309) (k 7 13 0x11f262a8c5469c341c4618e88ed060ab911d4f572810b98aa3a62a448aa0a86a646997e6b98a474c331572538c510a57ae457aa5bb0921a5042ca05baa4897215725274a282dd55549416c623a476a25c60ac0b753d43549388a4a8e16d905ac748ec269652f06868ab23ea4df46d6b48d6349fa562be468fb744a9724b96a25d1a454974cc7453c360a4254b5a54549e7ad1))) (br 138 (k 3 5 0xbf0c354972435a331) (br 128 (k 5 11 0x1319dc245064f0b53c84b3ec897f2345caea6a9ecfc30e172d27eb1c1533) (k 6 15 0x2d90f4b26cbba2ac6c5a071f4cd3b4fc42e8a29e9fc2d4b12a6ecee7a2773d634a5b76630910bc88a94a893ced7342dba262b1255054f555ada930d))))
(br 201
(br 161 (br 86 (k 5 7 0x69cf54b22a80a1a952f6ad8f6959570509b4ba66819a6b1) (br 76 (k 6 13 0x4dc9734c2fa2a678c5324d1214b9554b653ca71dd2c19e4e8195e51a6c4ba472b21aa0901469038eaac57884a5e964de7e4de070b) (k 7 14 0x1ba80c2533257171ba5ca02d129693a9c9ea9656c5192e1dd2d2b42ca2206b1c2c4b56d4b26d3e25ca5ab695c157256c4b52da6711054f50d476124ae2e2ae9e57d2b52cab9985195928d673ddedab0fa53aac9ed6c91cac9ea0268c2f624b4bd95695ab70552c68a029507b4b91a39a06579a699ac453a8fb219331404a593685b0c8092a267056eb449ba5a55a9f3a85))) (k 7 13 0x86ac48690b84cf50509356501186121a47b5dd0b3e88aaed7b56c9ec2d4b68a2e455868510d4f51f68a9e9998b12c7b2ac809a30b8495b8b8bb2ad5b1764921268c2ca647d014f5879d155345792a62a26f558484fe16a59570956d179e8adcf5338689fa8b0b26cbb80a648f97b1ecab2aa8fc2e1221d052554f5662a20b5b20c958684b95f0b2ee02ad))
(br 206
(br 171 (br 76 (k 5 9 0x4f4afa9655a7a64c34a2a7a86c0486a3e84c14a590bb3a0b15) (br 97 (k 4 9 0x31abeaba9ec25014545d9245d97ead) (br 104 (k 5 10 0x4c53d087c88b16eab69ec344692e6ec0427e964ac542b264cfd4b2633386a122ee3e50e2b05) (k 6 15 0x435150d21ad3e52dbb58b162c6f625d8b3d956376161a8dd2495a4c44ac34a8a62dd4046f0919280a2a84c5caa91547dba9e86cc2467c5662a8a027d)))) (br 153 (k 5 10 0x152dd131a59a281c752740434cc3a59275fc3493a07171499895f255a315) (br 147 (k 4 8 0xa5a76bdc24a717b5e696adb0c9eb44adaab17) (br 129 (k 5 9 0xa892a555515ca6f0929c5160a565555ed515152a9eb4517) (k 7 15 0x386d5e9581212a95ec4b52e734541eef69dab6d30a726f0945e7ea308ea173f54545455a261abc61956688a8a62dd2ae125c531264531b723e7e4fa564db0cd10dd2e5b242ed2a2c24bbde5374b8dd122a8a62ca9f447e125320a84a2a99216a75e5465e5094dda74b)))))
(br 86
(br 211 (k 6 11 0xf65f93326cd77b22b5b09b3887635a6eb1d2c56e4f3b2672b2070b26240d7e688992c4d186868c553d4351f828c7a6e43d2c316822553f58cec9ec2e1227b094b5332ee0357) (br 216 (k 6 9 0x9ea8b09247051670d13f82ab22ad7f152070b2169197e49d334b61a2173d434b3a7a81d5545848dd564bf8a8699af3b26cab2ee0b57) (br 221 (k 6 10 0x55c9c5a9565fc0c8696aa089957e128ba66d320693a667f2564d83fb753334cd685abc4fe46555454d45a93f3d849590d730e0a6ecc4bf8a8833035b255498693328a96c9d812ee0357) (br 226 (k 6 10 0x9b4ec86a036520a9e963a5d0462cf625a964da56b10b5938fe57b0c57c2c49e164c55d5f53d16b358488bb4cab2fcb54b61a52c95564bf8a89ea5b41176b130e0b57) (br 231 (k 5 10 0x297314d54547c4fcba62cf4a4c3445e7a5fc0442d37a5c5438a7ec7ac64fe6e19f0318d0f05) (br 236 (k 5 9 0xa5c7c4ee7aaaa3e2d2bccee630910598aaaa4c544aab6a4c3496a6645d0d9389eced33db97701) (br 171 (k 6 13 0x4d97681a5b1f2aa8f855da5774fe7a10ec7a6f4b1ecab62c9b9bb3b98c2450da250eaa3469217a6b98705564bf98c549e90b4192a344b1604a9ada930d16549e76ad859c9caf25e164d97701) (k 7 13 0x212a5ab2954f4549224c97280a130512ebf0da6ca6648ac4539ba455036892b5493158cd1505b258a02492668b9356150d4f61261a146896248a0252d3340c5e425019b8b4d2d8b29f3b4ad5b3899c57a070b))))))))
(br 76
(br 211 (k 6 11 0x13d9fa969993d93c34aaa1b0930293a6684c0486c54565518697a59d595463a9a9239e94b2030926a9ec0c69ccc9ec9ca0c57b34321242d418690580a3e375059e95b1ad3b2070b4ae87b1) (br 216 (k 6 9 0x42d234cc9fa7a93a670d1528193dc0c249d957050a3b3a0aacc544fd2740d33869594f63a8a891cacab4ee0b43) (br 221 (k 6 11 0x4248ba4682c049faeeb4b4aadb2aaaa7b0d15586c54a5a6e5064630d924056a698afc75011a55640e164cc99d2c5999f0321a9e8d358c9ca0c57b343) (k 7 11 0xb8a82a8c7493a670d10d476a258a830928a84c04a0c544fd4b4cca8c9e1a2833d436124f49ea1b274cd454260250c68c362b5711f828aac3537a59695cd779ef3c4f61691a668290184885cfd5b4f61a4362a0d18ab753d282a4aa30d2f4346b2a0b02a8c7687c5))))
(br 66
(br 211 (br 161 (br 236 (k 4 7 0x27ad129c9ea3b092b695c5ca5a3b4f1a733) (br 216 (k 5 15 0x48c0fa53a1261c14a359cbf3d93335dec99d6c48e7e81a672b4ed0b) (k 5 13 0x68a0298a1acaa0a9aa7a8ec24a5ac669d3c95c5c5891d829a733))) (k 6 10 0x2c77b56c58cec51a7b0b2b685a3c2ed3e21299d94f6425628593d61f14455a230a9e998469633b26d0b52e1256d3d8b9314f587d9)) (br 216 (br 161 (br 153 (k 4 8 0x11d5945f956319877b26d5b17f2b) (k 6 15 0xaaa7a98a02dd2350d47486a7ad11928093d68b2a7d184a711dbd95657eb695c5c9fa2a96ac63995e93b0c4ad0b9f92db19a74f)) (k 4 9 0x22ad11858753c86ccd172fa42e7a86c24c3)) (k 6 11 0x4250134499a1268d9484ac484c2c9eb0ca794e68a064351d9995b0ec4b1ac9b2ad2b8b8d140531435954153530a616d33d4761343)))
(br 171 (k 5 8 0x28a96c2d232ce688a558a7b0d13b86a8a9a9694c53f9ec245192a4c5495fc5440ef64567705) (k 6 15 0x954f5059fa5caf12b56e7e96e94a898457aa4414a99fa137b454afa2ea0a5a9b97f0308e9ed4953ef635ab6d32a2c5ab72725733)))))))))))))))
(br 86
(br 151
(k 7 12 0x18b3750c69cc4dd28669a4eb91b29926e6e8d398a86a914a4dd56879bad11568796a3147150d0b1ae93b4d6243cb54c848a34db264b16c8b52345f96ac3265530d12d87a1a334dd2e4b514ec3346161a25ec2d0d9390b4de870111547e862ae5995d431a2d719da705)
(br 166
(br 128 (br 150 (k 4 5 0x1673326ea1c2d2311f13) (br 94 (k 5 8 0x1b7334fc2451e989670f48c28cb387a730b0dd99a7313) (k 7 14 0xf77315e46a8a9cee42bee79d0a557e045f48d5a73a1ba811445d237722670357102c89ba1a30b34ca22e90f4fcd146d94674a5a7ea2ee6e6c08a5236ca296ae3f282b49ba468a22e8c32fcb9529346694a50d3f52ca313685abee65da722654f30f0245cc3346ca24c99294c32eeae690dd0f591679b6102cd2fd3e33cdb42c9f328db288a1da4dd2fd4a2fcb32ecd146a14574cd87a6749))) (br 132 (k 7 12 0xd911f689b25ca7c34a1617e814fa4c364ab5f95e5a9a25da34a0ac2468ada6e53cc5614893142d1268b3c5794117e9ecc6ae2ee3e0c654afccd228af2551ac30ab5a457b748d688914c51247d726ca948185aa0526308d21a6826c92299) (k 6 15 0x5855550410a579b25ee4469a1943aa94124692b9143a485c99b37b0aa469a6e919063352e43a96d11615c98aaa932c08d368c4c2d59e23ebf2d5864c8b568931244d111a5d264db6cc3545)))
(br 171
(br 161 (br 128 (k 4 8 0x25d0948d2716b0d141bd916ad9b65ec5d05) (br 134 (k 4 6 0x10b0be85d6c679a2bf9c45f99a6d9b2951b349) (k 7 15 0x10b2b66eb06d8e3c4cacc668cdc1a977b40cadc5cada2eb3a7f3d31eb39235a55baadd4c89a29e9ad26f694f4b956e63352469fab6989bb4512e469ba14abf25d724c89930ca5848bf6c8cd2552325da3150b933e82999864c8cf30da22fc58b342c60655b5cc38489fb44b14c6465ed0336e3f05))) (k 6 14 0xdd8fd55450a5689372fd633d4d433d5b4fd696995da0a5a5a8a95fc34bd0a986a6b0526e85a1a9ac5444d5bc591e41517bc9234dd2745d13b385ac2d23598b52fe1b01))
(br 176
(k 6 14 0x1630d0a5264d93466e86c544094b0916269a6b050388d9528c35e932b911aa93462a4fd2d23468b761622ed35052d2d4bf86a3e13e992349da3e6ca94c3848b92069dc25012c50d47e0b43)
(br 181
(k 7 13 0x504c3086ded89a5a7e99b2e9b282214bd80b2e506be68aa486a0289a6ed312f0b2968f931173411878126498a82d90c38292a2bd3b40d9ad18a8a2975951b2a5234a090248a64aaa7aa2ac4ab30e12292ada5d4745ca78690d51d0945e0343)
(br 186
(k 7 14 0x5c4b1554d15042c469216ca5ec0414b415c8a0ae662c09326c8a0aaa32b349525da250468ae2c8a83555153535ac6cc4528ba55a6a5acf6121266793e61b44991a2c5aa4344cd8195e9dc24a5a8b1f48e0a266b1264c0aa4d93461a1a65aa0ac0a4c69abd492f60343)
(br 191
(k 6 10 0x47c4ce0268aa454e5c8f901345535f226aaa3f3549c5aa470b11f4b9093031522aa5ded465149bd2d5e23e86c2468c554593868c551742666204b113d84e042c4ab82a6e5ab460743)
(br 196 (br 161 (k 7 15 0x35d7745d6749c364d186a9650481296d16062a644dd4061235d6782a3f6329e406c6192ca9ea0a2c499344d986886d8d01849142beaac0d3b2bd1f8486ea0ad14c4198aa037920a6c98a364d18686ed14bccf535436125049960509364d18a9c436e7ebda0658cdb93ace4351fa39096baccbb903cb903b39af0b) (k 5 9 0x11f4f46996a5fa5a6cc34b297a42e5b0124684c1515)) (br 201 (k 7 11 0x424d923e849b34121a6cac4d10b3b28b35e91396c04ac91f5cd03aa9039a8c3a286cd04914c466b462a344992a5230cd81c249bc7e0a20b5b19ead97c6ca546ca9e1a28aa5a1293a4d33216af13386a172d2f60343) (br 161 (br 128 (k 5 8 0x27ea3a4e99c349aa8b0927e5195e4b97759ec70b145b2a4e9997b17) (br 134 (k 5 9 0xa3b2eb3ab6712b65f1526ca54689b6619b25fa9c999b349) (br 130 (k 5 10 0x14124499a7ed12649bb16a90d7162d1336066195e9dc24a2a971f13125e9652c7f6ba6f23) (k 7 15 0x2069fda5591373491a5c9623090248b224cc4ee6f69b8a83552aa2c58a9e9a240d3f98cd40e303364afc88af4eeb6539bb4517232a52ae499424d9a08c2d0549244d9427022f4c514b9b8e2b92a50998855a466e92ecd12e6ea55a315)))) (k 6 12 0x4dd795547f2f29bb4c8fcd5271b30b20650501344fe2027fb4909404d15aa8a999b27b0bd4b602689b258a3c4368245c9b4d50b809b22f6d357d0b4d562a3)))))))))))
(br 151
(br 81
(k 7 14 0xa798b611419bb74a89a7552aa6e89e34d0c50d16a0a9e50d4f310de5a9326c9522c4d9c4853b24af2ccb536443b161615258d5c8735da651ca7a1c344c6a24368635da7051624ad4918b31262d923ea7856d9ae4989b27fa88b9314551fc8dc492d3746b94f4b4de862ccab4fda71d0cd87a0a868a7b34db85a8701)
(br 66
(k 6 11 0x1865d98a42d626c9530d0a754992325a31507f2354334d2764927315631d24ea1a17011a6a189141448b2462ac4d98e89bd85851a35553cc0d0e2a3750586a0299)
(br 61
(k 7 12 0x14ad918ab13444e47747d922d4c329db249d4342cc5588c93750f68c3466881c4d1fa89a647e87051922fe8640e6289c545da4ea1a170111f699ba87a6e325413750f869512268fb4c8fd0e0a37487c35434de2a2ee0299)
(br 56
(k 6 13 0xd114ec92ecd316a45976649a64890f68931375b31d2a2469032fd1fa19a70514a3759268c5486a1646a4ea1c041f592879ba166d343d3729695b763a34c8d50c6ed460a3750d8a9272ee0299)
(br 51
(k 7 14 0x59a685e61a16b5244bd053cc62a1a4872349386aa46297661b449ca9a454dd6c8b63b97a8fb241bb2711b4342e1a50e0ab121e989ba89a4e85a870121a8090d4069a43c85d0501286a8c167e2d4af0d655a571d28669c15016e93b5345c8bb21d8b3753c828d268d0c375a26ca1e64c362a99)
(br 46 (k 7 14 0xa919a61262690c2790dd54a044594e8917a6696a912929e9ba6c88b1ccdb2fc9f3b97a8fb24858d61dcd729d5637502438bb468b5498934f992d112750c8d42cc586ac43461e5da2693a8685c04699276ea1e9b862d2ca198b413750f8694323ed38296126e89b74a1a275517664c362a2ee0299) (br 41 (k 7 14 0x82ad4912f4a518627cc3248c31a88d296ea43515a6a72d118a3f9a6a1a1693a0a8aaea49e72c912742cc586aea9ca0ab11754e64e85a270123e49dbab4a1e9b881a3ec9364b1869372cf434362a0ff4310ed382a0299) (br 36 (k 7 11 0x1ba87992d12c4314bb588dd688d12c4db6c92d47d930d2624899268c54625523f9a6a1c143461e868adc3e4e85a87010c5589b2374c9688c937462c3e1a544d31ae9bd0e0a3746ed0d0d8a8d12ee0299) (br 31 (k 7 15 0x344b14041630d475010d8b522cc3278b130cc968a0a8f8d92c51d4151540486a2a82d5c54a028add46a324d92c42961a46aa489a170106d84448a5c751568852c355280d3454a166991d5064f3921ea19a662a4e163271bb0b1925ad0cc5869512c286a3f4310ed382862cdd4f0e6a7d0c64c362a434bb50d1349e0299) (br 26 (br 76 (k 5 10 0x314d326f4349ca5aaaa096a6e8c587c34b0b0aaaa9e3768686c54a18d721da7050bd9397701) (k 7 15 0x32485ac4d13651d4550512d9397a82a2685c04314d186a02a8a0b5706d2ce1a5463a44e2a1532744d0b80dd45494968962808c93651d45505406c3b11b2589a28ea2a8290b80901416eb9d15247d03205a26c962364b1406eb89192324bb54a2a50e034d11f54a16224d1699015064f39)) (br 76 (k 7 12 0x6eb149bb4c9bd0d2714331696324d92c6aa316825a8af6e861c9cc587c342a6a247da64f5612cea3c351fa1c146998a3748d314d32a66ea793729d27a18dd234d943c819b2c986c5452d394fe165da862f64f01) (k 6 12 0x364a918ac3ac51f34468c74a1c14549a31524ea1a170105a9ba98c35b21bb1d6888d324a5548d144e2a42d4380d3486a0a8aa0219254c34a545501a6dd44551f54a16345a64351d5064f39))))))))))))
(br 81
(br 166
(k 7 15 0xbf34c8199d0b21a84a033f212207094550d4090345d0b4350948885b7585436a24cd494b503a094b516622f6023513f5c96a81a2e85a1a548d92ccd335c54b34db8490d8093c5c95286a02849a469a971f21a15264c368255c6ed9485af52d80aa339)
(br 171
(k 7 13 0x98ccc4c9b264d04999174f20240d935dd3f9e91a4fd4725d376ec248494b36c98b268a9dc649a65f95e669da7f0d11540682364c98484f1a69f0b025f27094b5ba6790d4d6d2bbc7c8aaaa38afe5ca031722a82a268f8649b315425412c6aa1c5052aaaec7d132c5ba1665daa4992164b55557481a0b245fb646ea7eb18688590309434b19e9374cd054d50b2ee4da171345e0339)
(br 176
(br 156 (k 7 13 0xa9264d90b9a8952649453d0da5e8bd36cd9268fa475094ed134adba4a8a93667a20696b24af2ecd9869c41138aa3f2d574bd2265a63ea8c75724767a324d986a044753f5c91d2a5ba1baa9152d342da50d752a3a7186ac425da64da6a34e1a84a2e2eed336e1701) (br 143 (k 4 8 0x109173bbb0ab4a6f634b54b) (k 7 15 0x1634cd4b262c9aef9f20699a966721a8bcfc51e1a8b93d3350d8492d8e8db33ccd31448af49918a5eb65098a8d44cd412a62a5aa3a849034cd3f53cce2fcee4fd4f4b909405aea393358d3f26cdb4ae2e4f0c935cbf334d384a5a2e4d98aa0251e1b05)))
(br 181
(br 135 (k 0 0 0x0) (br 156 (k 6 13 0x58e14b88a9264d9a88a9322c9a086eaa54326d0b34d630d11f40e1b7930a5897150485ac6f2a8ae43250b28963552e2216b9375633d2264da0aa19436061a8ba1701) (k 7 15 0x3653b40cbbe7c4752d455099b94e8b9af3f2662f52da5a06671498ea5aa2a0640e2e8595118b312eb418a8774ed038490b808d49e97226f316c8b93662a868715fd3784a026919a4f549293318e8b98a9492561a45e024f19a4f4dd4c63a21331505518aa0251e1b052a281a971f)))
(br 186
(k 6 12 0xb94c42cd319e99b090c90d799af2a0ae4a798c74a4c1445ce24a90553a930d16a5ea0b0121aaaaa255562a08a5a7f656060339)
(br 191
(k 7 15 0x23e27c252d454426ce8292e539ae9ba3f4b2bd7b13d84915bca2f031ba82a928094786a2e8accc9ea1a8090d2e499c053d54886a7aa9af858e159d4cc2ed52589b30d2e555a89019a8dd4f5014d8ab85ce50f)
(br 196 (k 6 13 0x4fe7a8ea2a35e0ab9434549b25ca544360a5fa9d490b5505312c52e53a8edd22f011622ecb1424d9868b1aa8d915eb2c258150486ac5ba15371424b19e9652eea3c4d05276c0c350b45e0339) (br 156 (br 128 (k 5 12 0x89a7699a7ed32269fa6c96cd54341469a870d45c5a9725e94f699b70b) (br 158 (k 4 5 0x28685953712be34d0b5c9bab1) (br 170 (k 4 6 0x192436169a9448aa1286a04b1) (k 7 15 0x22a25765849c5a129f81165a9644410c93670b412e227d1d42cd9a88a90c2d9ce2c8b26830d109475ba2bf0da0de48ea3e9599129d131a666b761ab10b4aca718eb52c2a8258882dc48ea9e8fa57410d342e3a84ac6f2b9)))) (br 76 (k 6 12 0x7729cd710da890248b025553da08dd5890d808d4405564697a405a65a9a484a2a86a030528a81a971f) (br 66 (k 6 15 0x435155dc8f93d37501bb8972b963a3ace475359b937e2c244bb2a7d0ee8b29c58c7d5dd474bace2f52d2fd4f4f17a469a65f99317) (k 7 15 0x6ea628a8dd325059fa8a80c244b51fa5af669d3c66a128195282a0286a2b3326eaaa03171052fcd3848d3a791d404a943515998d38b8dd26ea4cfd515152d27e84decaf2f696a7ed327f1522b3318a98a7a86a9303d88a8c254f22b331a7173069e9634cd03279093490d829038fec78a71)))))))))))
(br 128 (k 5 9 0x89b0dba828dd698af4355d5ad5c44dba699236060a858a55aaf417ad389a4e84a162d61b3b) (br 104 (k 5 7 0x534aaa6ecd2062c5baa093b47d930d51457a8acea66162dd505b31d) (br 134 (k 6 9 0xb16e86dd05555ab3c42d0558a3ecd30c2c60a6e871254dd5ab6447d03ce8626c89f9d8668c682c9) (k 7 13 0x11d2f4652c2a09f43249bc16c39d11f2d63aa6e4457a76c0e142e62a6c8aed4591848c2a0884ae563552128e8a6abb094551da88ced46e2584476c3432774f17aab9b3374ad1f23a6daba9aa2b713894353d2b4ec8ec7cd9a0866c4d2b50c2f686a7a26499b249e3f1d58b746e9726c99219255dbb612d4b15161258469e060b3d))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, true), (143, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, false), (105, false), (133, false), (154, false), (91, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 155 = 1 := hmem (155, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, false), (148, true), (96, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 149 = 0 := hmem (149, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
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
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0xc0060000000000000000000000000000, 0x1043ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x2040060000000000000000000000000000, 0x104bff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x1002080060000000000000000000000000000, 0x800007ff80204000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 144
(br 80
(br 94
(k 7 13 0x8edc44c56d47512be9315b4a796e242d4a7449bf690c1224b8a6a6fda6622b6b6da6aa690551a6aab0a3a2db1d3554d556633912da6aca1465da2d7949db98e94f490551a4a75b6aa8e94da498a9929649ade968d33697e354bf91966b9)
(br 106
(k 7 15 0x29a9dad47d22d875e4d116a5bb7c3050e24469474ea9d9e52713798a464351f1e52e4c51f4dd668ece45395e609414cca75fd24475660419ee051d5a9829914b4b67a8e9378994d8f93d2c662919712c4a5a6e8729299838a4a7a994b4b125b715989949d82b9)
(br 88
(br 109 (k 4 8 0x4b8de6923caf2fc9b146c5) (br 95 (k 3 4 0x21c752aca7) (br 98 (k 5 9 0x1d4512ad3b6549905a84e244cdc42ad3b84af21c8b24ca3b41) (br 111 (k 4 9 0x262426caa0b45712ccb72ecb9) (br 92 (k 3 5 0x4ca5a559b49d) (br 93 (k 4 5 0x1351331d5044d95e5b92ed3) (k 6 15 0x510ed2d132b716e4d95eb521228a72426cad6afac4b72ca9374d6762bd564ca82156a0ce4994263ad1)))))))
(br 142 (k 6 13 0x5053942489060aada2690d239144811a28d18a578b3c083ab44b9544613156e990b523cb32dc59a3499689ae5f8812fd8a5ca7c60a92a098adb) (br 154 (k 5 10 0x2acd29c872a0b44c1172569b6609a29916e6d97e60a345c9be81) (k 6 15 0x6dad4c50b72cd416897e6d9828d2e4434ea1496298255292411a44fae509a691a3450d21b41ca8b6b0234a134d237122a3415e6fa4355536c86d06e299))))))
(br 104
(br 105 (k 6 9 0xb72245ba828d1359e8af2de0e89a3e990d22acb74c55e2ac9f49c744c90e14541554b557899498b32625b25c759d93b4c63eb1) (br 145 (k 7 12 0x22d3f49c4ba7f731166f90d44c558fd2e505352689737cb625c5b4fd3322cdf34d5cbb0b11628dab88db2a1464498ad5418e84ab3c872eeab58841d644912b094e4b9212ac92a5ca72976a95a44d0d21a89a5c6f4cabcc2ada9e8a091a991e489869374ae133b) (k 7 14 0x9716563d2ec0aae459be931bf3b03c9a63a46aca9dd244d50747d32468af47d622c48db291f41daa8ecdc58ab22c54db2a9255d4947e6f5512b4f457a93070af4ca730d2571d55d04144cf2c66aac91f1dccf4edaa127353545599eb11aa58a6b3b1631fa5855cde3a1a559534ab0af55ac6aa1e53947682b5)))
(br 132
(br 92 (k 6 10 0x35cdf30c6aa526b98a8ead44edaa8ea525598b371796a987232528e93b265aa1aa795f4af55562d31aabf) (k 7 15 0x951a630cbb35d330d495311254c59e5d9ae6da3a8911a186af24c46d251f4c92944ab44f51d3aa822af412833b12669d24856257147c5067b29475325fb144c93ab0a9298b5447d8a9292a568a0b146996a5faca9acf491ada6996da0a7b0d494e212657b14aaa54adbc9594dd6d1a70d2b5554d49da3f254494b554a5c34ad0e256cd486e2438b5662b1))
(br 96
(br 95 (k 5 7 0xb129cd51aa5ca93131332be62a49731d129589ab1f) (br 85 (k 6 15 0x4796e8392d519234aef65edc310cc322eae24f2628cafb7a5d3302658a972dccf5aad6a094e61a6630c8729ccf2e5174b0934ecbda5a469b8ada0c9c4494e5c98abb) (br 90 (k 7 13 0x94ccef72d594bd47d63096dcd414fc5bc8ce61bc4f505461edbc4ae5a91a82264e62bd654ec8392939cb4a35ec919476f12996acb939f91f2825074b7b21644db64dedc85a3e49e4c89a6e91aaaa0941d296c9ba3e89a2eae971b61e8b92786fb78894a4b923e55338c54c4952e4ad4b92d5953b47ce61294bcb5654ee7e0e72d47d579992d24d6547d165ed2c47d3b2f69643646aaa8327) (k 6 14 0x5bc3e98645d2cbb14ea7a4a172c31f46a976a704d1a57657a2cacc965a4b6aa47c2c5353569e2996e3e94e61cb6964ad1d41d37a0a5c9889930d2f23))))
(br 76 (k 7 14 0x488ee8fa3a24cbdbcb1434a3a9512655ab4628bcd06da49495434b5caa3a469c456a4a8692962a3a890d51aadf4b9ae619373155548cdf30caf558c8a5cdf2ed3923e3497a448db4b48c2ea47b90b335e0e89a3e92df49da3e5e8a31c44132985564d524c2b692265363f55699132553b1aa69c7c6a9a6932bd6ab9) (br 88 (br 92 (k 5 13 0x12d4a4bd53d164e64a1e55599b4c5790a9da525e92d2bd3b55b7c6992ed529c55b0c619aabf) (br 148 (k 5 9 0xc547c30cbf36cd34895b1c45a56d7f34c34255223487947f533d) (br 156 (k 5 9 0x16492ac2710d24de4a892553d13ba0c34436b26acc406b9d1357b1d) (br 68 (k 6 14 0x4ed9e5e9765f9252d58a6d8abb3cbd2ec55b14db8395534d4b2fcbb36cc5868b3314db85d64838b516a6f9558a18b55488d28f93329e1b652626dcd4679b637cb56292b1d) (k 7 14 0x1265eb150d164ad10d17a2ae5a9dcc4aaa83a925a5e8a57962834e0ebd4ed5a435254c4628ea929414fc9186a62af1dc9315b5ad4129e1a9ba4a98cec9d9a6ad2cd644c55abc88f2fcad2c85aaaba925a49de52a389a44b5b561525654d54d662b6ac29e85947d5a12e5a9a66f9e58b69))))) (k 7 13 0x34c919a634e3f2912634c69a065a57a9201fa52ab96a925b926d729249b4cd31d033a2dae2966b96f4f2973349444922df698d730d7ebd14e43b2ab8a9a9d8bd4ee461664db7c37d3659d3c5192333698bd5f8b35c54d4ed6ad5)))))))
(br 104
(br 88
(br 160
(k 7 15 0x91cf53953d4327f2b27657c942bca9365599e859a9f5b17ca74de622a4acd5e4b0f27a9fa5650cb39293128659a632587c0cbb127516ceb8a6e9fa662b2aac8e6a246b1a77674fd359796d4dca751e624d6162bd8155d3b92c1c2a49915f5991a6648e629c93b2bca12649da8b399589da0e91a8685aa2a3d64accbe4b0d0c51e6f2a58bce0503ac937494a1a7f039c883a636d0d5b31d)
(br 132
(br 105 (k 6 12 0x50d4f4d537107628d6a188559c94495655467699a729ec350f26e5d48d92a7b3112351d0fa1a7299a6e92c745c94559555545394c6e29b8bc9d63b1f) (br 135 (k 5 9 0x9887793d5d1d0872aeaa4952b436fa4952b2aed2156975aabc8eb64a1) (br 145 (br 179 (k 4 5 0x8b55c4790ebb4fc86a625a942af) (br 172 (k 4 6 0x4dd4f277431512bab645c950d) (br 200 (br 80 (k 1 1 0x165) (k 5 15 0x4e535b8b72d3945695542dcbb28d7cb8abe6f23ecf21c49a3e6c9e44995e6caac24e6a8d)) (k 7 13 0x62d5d7b2aa3c91a50b7cbd9bebb12e57cfc9ac9ca1aa286a6250e6a8ed2c4b916285be4de7e939314d697c912b4ddbe4de7e5da4e4352b47d43a5eecab8a16f976939314d697ad1162dd762da6acc50d47d2b50e979f)))) (k 5 10 0x98c9d1d26a9893b9295595a3e8ead48fa8493a4a4e63a24f3b21493abd333651dac92b20dab37))))
(br 152
(br 142
(k 5 6 0x36487c0d1f0d381a3eb50f29c875275b2a104d6c912bca4a8d)
(br 106
(k 4 6 0x21a8fad56912b578de5ac3ca1)
(br 154
(k 5 10 0x9b24f7b5cd4b4ac2d55e2254269caf19d2f6ca77131b5674ad89a5eaa93b92a4f071a6aba4f1f)
(br 149
(k 0 0 0x0)
(br 196
(k 5 8 0xb52a4852d2bca7254e543c9ba50eb45aaaa5d16a49523b485d204ad275ba46aab59)
(br 202
(k 6 15 0x2d443d4b545371a65a9bb6dacb1ac2a8b1341c1bb5989c3454555aca73250a5d661e83c9caa9ba5096b1f)
(br 208
(k 5 9 0x6c8ddac95275075acad4564a96eeb4a155440cf254975555b28d)
(br 214 (k 5 10 0x48d3749d0343d1f0ce17526a18811a6b227552dd13734cdd89a0e48e1e8fda492a34a1) (br 220 (k 5 10 0x18d49555374b52d230b0224b329c9b22730d2476d21f3d496b27521a92aaa8d) (br 70 (k 4 6 0x1032f2c2c357520649a7642c9555) (br 46 (k 4 7 0xd32d444e7a8faea92b7555) (br 58 (br 172 (k 4 6 0xd991a1f6927657ad49c9b2dd) (br 84 (k 2 2 0x43cb5) (k 5 15 0xce128a2516dea1da4c68a5c92d3a9604616642d51fb4924aeaeaa2adad909339))) (k 3 6 0x2b485b4dc4dd2eab5)))))))))))))
(br 156 (br 142 (k 6 10 0x23eac8a150d1fa5b4c47e9657ad456cb55794350a266c8b58fa4b232cebc8bce1542b2a3ea79b337) (k 7 14 0x4f50d13d91a1a99a4a93db5952d23c9062555647e962faaec7c56c945d6eae437a469397d3764b4510b4de4a819275554b86a669795142ca1a6eb3d5cd94ee4648d4b16d91a6f67436275915b5553b8390b6464a9790793a565a54b2853b89889c8c93ae2dd514b98fcd42ceabaef234dd354bd338982d6daaac8d2f8386eabe9bc1e4e154be9bb452e63f6516a4b85cc7e46d5)) (k 7 13 0x49e1f3d44d4541c6ea2697a7b0d30a1aadb1d06eae6e2b68dd2d6b22d26c9aa551a46eae489d666a10f4693b35a28aad161a2e440c8524d1a275ba5ad644289a4eaaa0bab9515596e96b719290347cd91b28d112a12d63b51)))))
(br 106
(k 7 11 0x10341d2b474579865d96e44d1a3c8792553d4bc8ca09364f94e89a4612b2344d5e5052359a848fa62a09395c569565515065e47d1d2732f565093c9391772389ad4678972d55e428b55092f33d2751513476070f)
(br 142
(br 97
(k 3 5 0x4ba4f235045c95f0f)
(br 103
(k 5 8 0x43ca495f4112a84dd4879ac2de9281a3e35d2c871569190f5791f4e56b13)
(br 91
(br 151 (k 4 6 0x13155d2cb52629cc8d37) (br 172 (k 4 7 0x283311b257acb23494364f24aaca57cdcb5) (br 179 (k 3 5 0x14157c50b0b3748cb5) (br 165 (k 6 15 0x992848d1393a91a4c90b47cb949907b79393e9e45c96a2516a468cc1d81e524ce3e90410ea1236929c9724f1a65a9745ca729529298a3e6b) (k 2 2 0x4dd41)))))
(br 76 (k 5 11 0x50aecb32e44bc56d765cd2c4ab4d0fa4889882652548d286a22ccb99c94b25682ab) (br 73 (k 5 8 0x34c93a261725aa5cdfa59a61b27921d7525682ab) (br 70 (k 4 10 0x4dc9b2851f40cd9292509b2c129c97accb5) (br 67 (k 5 8 0xd31b2818d940f22ab0d940d577d103559e460d0460902a1) (br 64 (k 4 7 0x142479447534a3ca82849911e5416c942ab) (br 61 (k 3 5 0x171534506066c942ab) (br 58 (k 5 9 0x2ecb529cb30acc0cd9284f226f494e65e525398992aab) (k 6 15 0xb51725a9a54d1121f4955c4693283657262a12489a4f25a9422d4a1256820d92e994b5504a11087d274a1168911e444982489a4448fa3d2d54122869305032744eabc5c982d9284a2ab)))))))))))
(br 76
(br 160 (k 6 12 0x6e94291cf53950d2b494958af92c3c8799e5dc0cb392a97a4b071574f52650ae681a7699a7295a4b0d) (br 166 (k 6 15 0x2dadd12b40d1f44da96548242d1f4ed733922745049c4d3952cd9bcaaa9ecd4a29459cc348f93989da49ca7a6ca064e61686883b655f52d3793d644e63e4f64e83a2749) (k 7 15 0x32389555254f489a969ede44bd1f44d07c0b7a2a9135c913a2d249791f5447d9e85da7cb743da4a2a7a791495c569c08d2a2b6427f2389a973910b435034ea7a5e443a264ac9481afb391136ecf50da89130a2b764e2b68791c353d4d50f6c90f44c44d3a4498b251ba87a4a89cf69359)))
(br 70 (k 7 15 0x9b9bb131bb2f548ab27d13311595b90d5598261b6549254ac92a5ac240c36ca77132770747e6221f2b4944de4f0747c5d98713a48ab2dcb32849d2d6a22574b21e133524612327d565a99e61c3e624c52f42e0e2f34b1e4a5e44b2ad22c93a3cb132f24681d661a0b3558b2549766798643a75a15458d9292b41) (br 154 (br 52 (k 5 11 0xacd253144b04852d4438d92e4b52b4a155a0444d6a5ca4c92a5684a3eb70eac3) (br 46 (k 5 9 0x212b51f4d92145591f5aaa4893042e56a429122d53a2e4893658281) (br 40 (k 5 8 0x304790d63c982811825ca1c55a4c60b3c85a4a83a3eb7) (br 34 (k 5 9 0x9ba8287aa48522444b0484ad45c93a6096a498ad2d56e15aab1d5864259e81) (br 28 (k 4 9 0x48d074250b5042d4ea9f24c60902cf102c3) (k 7 15 0x11fb4af2a49b3314e5451f5090795490a449825ad64609425a92583d0426f0947e7a42d0f4ae964ad2543d1f9792f5049315c9f33d0e186b91123cd653936626810ea47d2f5b8b567986211494e4d9426e22d4c1ac8a141e822bd0f4245c8f29792f92c1d1f0f2aca726cc4d022d)))))) (k 5 11 0x1e61ab3a7b23216879872b49481a1a0d2b52b4af27cc3878c32cd6430d3aa8923b2ce4d9)))))))
(br 132
(br 143
(br 106
(k 6 10 0x48d075342d4d35188936491ae57e2e56243cc448cb341d71536aa9517e91c34698cf2cd4d4c57f49)
(br 142
(k 5 9 0xb4afc629ae67cdc14b615c9294cd8aa48a2a936941ccf2fe4ad318a30d832fe4b23)
(br 88
(br 178 (k 4 8 0x5e5515b5395553d284b9) (br 80 (k 0 0 0x0) (br 190 (k 5 10 0x173395a55554492af2aa95b4507192b222091256af28697329) (br 196 (k 4 8 0x5fe454b172644b928b4b235a45fd548d) (br 202 (k 4 7 0x2739155492da4a5ad3292d537) (br 208 (k 2 2 0x2d569) (br 148 (k 5 9 0x4f41d5a6144a55fda44c5a693a969b8d352e467924a86a344f58a4492ab5) (k 6 15 0x15e9997723a2a629ce444cd434e722b3d7c3cd2c1e66292e94c2aa292da55516955662a8a8aa1a72a3afc4956d5566286aa29c92ab5))))))))
(br 148 (k 6 9 0x186b50b9a5ace9e92ad3087a592a544814c54630d316467add12a22cbba5c8c6e98a569126c9721874b1ed2b2ed4abf) (br 76 (k 5 10 0x34cd90dd5a4a19ea1a5cd449127aa9abaa4e044aaaa5ca9371) (k 6 15 0x1516e912912842e742508a1c48d930c25471224b9699866ca94a24c551585892e931544a134d342846996b61a69d416ab2b133d4e53152a04374b55a69b71))))))
(br 146
(br 142 (k 5 11 0x991a61448d57ac42c499584912055e5dad4b91695896962e0549) (br 164 (k 1 1 0x135) (br 154 (k 6 13 0x2c4b91865b972559ae919a65fa4c589a41c48958898d5d522c4a34f5728513240952225625cabc699725d9b73b) (br 148 (br 157 (k 5 10 0x2cd624ab4c314bb58c8c2c5122cac3594f49ea7ecf374db) (br 87 (k 5 10 0x91264b92b271475b486458a5c91e51be8d3468974e56ab11b681) (br 93 (k 0 0 0x0) (k 7 15 0xb12669bd653d36c99afc30c8d5892a266b15f9b69ea1491a7aa3a869ba669f88c87a66699be311334fd62408fc5a4b558885469024d2babda7e6d96cbda7e4f50a691238796e4b9466985fc8c9ec3d474feae93)))) (k 7 15 0x16457e448917e6d96aacafa644b55a55516b9d155234b5675128690748d2b595789c90dacabd7dc083150dc8944792d5690ba25cab34c853a8771a4853c8629747534d6a5e591aa875b4dc41e569ace54677220a2aa95b4553cb94fd334e6e37dab969145552acbb33cb536c2d4bb314db44d6676b1)))))
(br 142
(k 7 14 0xd32fcd7165364a0c9d334a686a78b1365792866e5e6561074ad6957907b2ac461244a1c2848abca1b0b145b459ee25096294de68650ec25869e36656585399bae4c2a9a9fa72698a5a847160431542acd85419ba0e27f4b5a5375065749)
(br 145
(br 95 (br 149 (k 3 3 0xbb2bc439ab0f) (br 134 (k 3 4 0xb6cc449d04a1) (br 155 (k 4 7 0x17b26693b64ab2ec6aabc6c98aa1) (k 6 15 0x67cd5413554d388216ae6cd6cbe22d6727d060a29a942b1534d55ccc446a8252b7458a8298b142826a9433158db44d541536626ad544c53335916ad9774f)))) (br 172 (k 5 8 0x26f5526e83b744ed65588ea5b68294b14a194d554599da8a166830d) (br 88 (k 7 15 0x2e256913550d3aaa84554d530e6a94ae45968695a6e5b6822d3854dd2b94b145a48daeb1ac2a8a34cdf30ccf9a8b9d0b126447937cb52ecd3364bab0ab6aaa5d9be61ae42eb5a3a90a57a76c513b3caaaadb8862abc934ecd92b4a1a08b96acc4b88a1a679112b5157652aa8d9624792e2b5234a1989aa12aaf4ed3107126495579279128461d2e830d) (k 6 12 0x3546aaecc333cc516e5c9656199e629aa790c530eae9d8d56c9424119e5d98a4f1ba86899629742e49f2acaf699665d8ad52d9e264755958a8714a949b25c96d5552b618756294b2e5aa95))))
(br 148
(br 108
(k 6 15 0x2953f568fb3d322b0ae415a368ba46afcb730c4d5894a1e42f6a793e790a45158da4655ccc44cb145b97e69c346195a628a1a7a815c97edd)
(br 157
(k 6 11 0x2d4a0aacb09859e89f504b956e6286b4c4c572162d362b7c629125cb745054b3766215da0a64b19e8dd86b3c679badb)
(br 87 (k 5 9 0x29aabcccadcdc9ba7f3d26693a7f0d1375f97269a73430c59ba870b18a5d9be6d9872b) (br 73 (k 6 13 0x86d6d4f2973f283270b930cbf2ef73a594ba79735064e16f4b9fcc5431a70b4ac629726e8b995869ac61b65) (br 171 (br 52 (k 4 6 0xada6f31374d0a633d2fa85) (br 45 (k 5 7 0x27f3d4c45f9a74317f371625c98a6d9862c57e85) (br 38 (k 4 6 0x234892b4b92045c98a2fe1ab1) (br 31 (k 5 8 0x9fcf458cdca5a8e9ba7e99cc45fa6e69d0ca18b19e95d4353d5366285) (k 7 15 0x4353126286a869ee749e9975ae6286a878126634e876527e645693767a3166e186a6d2d4f51d6b4dd3f4ce62a1a149ea1a9893734e861233d50caea9b314350a152b633cc59ba624dcd3a18c32fd0a2329685ac6264b92c4912d4ce9fa6650c854ccfe6f93342da631))))) (k 4 9 0x21e5fc354334d610b1c8ad33d2e438902dd))))))
(br 135 (k 6 10 0x1812853d4dca1d04b2942a0ab233d1b490cf9ea9335162a497e314bfa08c39a9ab2b15728549a586ad2d5fb994da194dad8d9524d595cc49f) (k 7 14 0x2fcc5578a1b2a77413545b9726f99e6d8952c531628d53166e254db2e4bb355370995868298b156a162bb28255a96db37cc5508815649950436c95529323c902c30a5564999e92a3cb64b91494ecd9a0942c56e8508a152d35712ca6c9422854b41564619726c99f35131af8b35590e67ac452e6295a864d5599ba82d55fc9ca0a722e4a13167a504a11ab37a4837d8a6bd04b14d4d5959a70b)))))))
(br 108
(br 160
(br 142 (k 5 8 0xc526258db42675b20ca74de62a1062a174b36d4349) (br 131 (k 5 8 0x4baecc1374c51a61433d4c5766098b2324e9c9164c9af0b) (br 93 (k 0 0 0x0) (br 129 (k 4 10 0x14e4a97e58c3cd7354d34e4b7) (br 145 (k 3 3 0x1374ac56e630f) (br 135 (br 98 (k 2 2 0x20499) (k 5 15 0x13156d4d0ab6555f4a55a268b2328fa4ab04d70a12557ed534c12e959ea62c3)) (k 3 5 0x619ae62cad43)))))))
(br 97
(br 135 (k 7 14 0x13d96d4561524a8a5aa4c344f6b2a4cd4a4c7452e56a790da4aae2aeaed2d2b48e7b2908f2888f3a9562baaacbd235e94a51da15c5aa2c4bdac89735ca70f2d2ad296ae459172651f46b92ec58e8a7524aaae42c49f294c13a8c6dd9a92b296b5a46999c4a5a6695eec5b948469baa7a6abf4f52f36e9b31) (br 142 (k 5 12 0x14b55ae47d314061ce2d71dc971f6968b2be62bf139bc8af4ce6323) (k 7 14 0xaca529ca669894b97a56dd1626aafc4fe522c6b26acb44f52e07798a2caf49c971ed7e0954bd4a46d357d29693ca5356ec7c4b8fe57976998a6d45715a53117f2986c8c1629aa5e5a12a4c94a9aa5caf91857a6b3148c1d562975f84bac4994d45b19c95cfd3312e4c91a52a6aaf1fdbb1314913f4b916b91f50d3165a15e93c34b93164621a9aa268fa569719c7349c48e96b1a2dbb0b)))
(br 153
(br 142 (k 7 15 0x33a3e9715654d9684d5e5751739d564891f4f2304bf30ace9c47d46844af4d52449d32cc42e52d1f465988c8b4a96cc5124b6a234c98cdd7d9cdb4bcb0a2948d144a8ac5b11e662a12644aea209d559b65be445e96e794b4a198a52c5) (br 148 (k 5 8 0x1370ddaea9b3127e6e8d23e90f34cdd98c34a592b4361f03262a7a6f23) (br 134 (k 5 8 0xb6a62a4a7254b546aa729927217e5db3aa7dc662b1) (br 135 (k 4 6 0x13d5242f692a8cb46aa461bab1356b253e9b31) (br 145 (k 5 7 0x13d4d52d0b75894aa69ab310b92f672294d55366307) (k 6 15 0x3766b13227390bdb8a762fe9a0ddaca8e9dac4a526ed589cc4b9a972f30aa69ba98935525af614b8a77314fcdd89cb49ca628fcac98a5e95c0c34e629c92d469ba9bc1c5f9ba8395727))))))
(br 83
(br 142 (k 6 14 0x2fc9d388a596885274c1294bd3c91a17a71244d5234ca3e85e91b5944cc421e5fad296af4a52c6636d06096ed5234b198a8462499448bd294d55c853d825796e5da948d2654349) (k 7 15 0xb1294bb354c12f418daa559625eafc1ec8d1aa9acbd4d988a6cc6561cc97968b12667b0f1314f61e95c0c27c1e4dd98ac5725f83291b315eca44af0ebcc9cb70b1608c16a8b14a443b557e4b5770d1422dd1a869bb07))
(br 76
(k 6 13 0x8fa528eb4d0d0d58fa5693959919499aa522863a86aec0caaad24dd5766aac949948a143e3ac111dac95124f599e8710e281244c194b14bd)
(br 62
(k 7 15 0xa5aeca41ba56adca594a34aed642e2ac9835d98a1a48cb72fca19cb543566216e43d4b3120421d5f5cd448923491306ba5089f62c74ae91a52de4375234fc9342d0f294db9493d2b3314e5aa17156455438ea2eca294cc56d1294b53e5bb163b4f)
(br 147
(k 0 0 0x0)
(br 174
(k 7 15 0x94a3a62b4c44a26bf17e9fc8cdd43c254839189f6995609f256528d4d4554824882455a428bb7156662b13557e159568ba3a92ab1204db354a560828a949f26a948f24894a4292ab13557213789a5691a0e8fcc54d14d98d1549131556473906548e62b0973295e85119479234913045e9828916d5257d6150a32ae63a8b)
(br 69
(br 188
(k 6 13 0x2969bad296c4d4343c53662a2a869b9315154d86a7a9cc8d2b1624697b1f0915c91250c744c5624c4d2ac8d5476e25669a2c4c13a95523465224acab57b4f)
(br 195
(k 7 13 0x2ac21d7657946b136c8793ed73546a8bb475624fb4c5dac628d0735e9687a06c104bac48d89881a1f318e91d12e33ac63ebf10f47e629194a6085735c6744a0ebd051b5572549b65685d9468757c7523d62142bb35ca36091d44d1f5f889b4c89afd0f48d7b4f)
(br 202
(k 6 12 0x1bb5125691a0e8fcc5452268fa473943498a1b291855c56d98a531d1292b45fa0c91a3a94ae55b9892a4a6c2476da2c4c186894afdbb4f)
(br 209
(k 7 12 0x2acaf11f94a3abf35cd51626a91d5fb4c5195e2acaf4b8e681b0444d0341e628faf48fa0e8ea06bb051b549f5c9526d95a13ebb36ca323d6224650aecd728d8244d2347d1d5f844b4cbf43d231a683a4687cc57b4f)
(br 216 (k 7 14 0x272976044bda55167c309fc17e55a466e99ca39c99f9685c957512ed394bdecaf25a33e5ece4a951850956bb28ca93f95f631a6beaaa6ea6f03262a1ac64c6d62536b26294c0c4f1cca9cc9312636bc0b1a129b5da6f6252278e6d2da6ea2c44aae65a40c81a9ec12f6a30f) (br 223 (k 7 12 0x8d2954d3545cc74aa91abd1aa8ea525c9295893758d7614a5cca5496084a54d38cc4b92b57a2915e47d0d272b9588af55d631cd0360896a9b31555615e90d5d9144b9ae2fcd7258ca2ecfe6118247d1d4391f4750fb888eafcd728cbb304a536e5211a3790e49afcc1a68bf2530f48d7b4f) (br 230 (br 167 (k 6 11 0xa32a4a52be438ea23abf94ac4ad17d4755f4a4a35892943d3e6aae435cbb28d4a589aac10896991d44d7e46a46bd) (br 142 (k 4 8 0x62513494a467c97a595e5259f5eda687a0731) (k 6 15 0xa2aead0b12b1095625625d205ad252752537d1624fa34a52ee85d3443d4d98b5448d1f536624c652bd))) (br 48 (k 6 15 0x2ac33afc60b5c8186d97a6aafcbb26d0e4f8ae2ecbf47d2e6be0c21d7a6a9945d9827f142549aa6d95a24c9b27c8f36d6224650aecd760894abeb124cdb3557e2e489afd7b4f) (br 167 (k 6 12 0x3044d662b0a7aaa8cab90ca4c51a2354aad0a23aa9a8915a5dc34106afac475234935f982dd1aa528a536ebe1ba4aac48d294db948bf3069a2c4a53a92d2b4892e57a29) (k 7 13 0xd52ac4ec75292e43747b13a975fac42ac654b8e681b048ea3e86aec534a6a5271988b15c95abd065226624c5395c931569312e6c22e6aa47e7a2c4d3354bb8685cac47553481234ab294c16e9142c4752354d4757e6b9aa1aa9713d032fda61ae57aae1ba5c4d946578d726d818793d036090d21a295d8295857d15a5ccb48d5557a0d))))))))))
(k 5 11 0xd30fe8792e4fae4d736c519aec10a348d7ac5226508b1c752940e6e91aec9589f5d9b6bf))))))))))
(br 96
(br 148
(br 143 (k 6 9 0x1729bad461a9e2e56a30d2f2d2925ca4abf05fdd58359cbbaba972316eab92e2de962de4e4bd86dd) (br 142 (k 6 13 0x2fd25296792356926292ad4a4d042e60653b029295eb2a92a7c3ca0931524b957acb372f462a932d) (br 133 (k 6 13 0x2d4995066ecea9e50686c518aa7a87610651e5412f48d2ae6e96941a1d2440cbd9b956b193753e1e55cbd91c9452d6a5265a91c345652f52d2652d5721b3f1a5279d93724d492aeb1d0e5add) (br 129 (k 5 10 0x539729acc5494ac4b541283b54a8e243d414b499a48cf53941adc34a095152497b6cd733e1f25) (br 145 (k 5 8 0x4c49515e5ec944a88126498ac5ba528bf679870d) (br 135 (br 165 (k 5 11 0x265370d2d29ba46a5ea098749293652caa48d729e9e5de5693053cc712bd) (k 7 15 0x578eeb297b335a52d26e494c54c68ea786195e0425f3355d53b725ea79265ea5a868a0ab7374bd4f5250d5493f5d6622a4bd95e942f4a32bd539325ea7a6ec99492f6b69593c99a6e98c9c5d583abacaa4a6e11e869a55e5265697)) (k 6 11 0x36c2dca755d2c9712657afc5452a5392f25f3f245816f6932d0db30f2a237522093258893ea4d255caf2baa8ced49989274af02dd)))))))
(br 164 (k 7 15 0x24e87a1a62d34b59866283a8c34f3152534c753523a1c4a13a89a629bb7120e5e9aa2e63a62d6493a4a8384df1a955b531494718ea1a0eb25474528d24ca4b0dd084c92b0f49433e4f07436f224a83a628ea1a8d1748e9d4d526aca1331d4358b41) (br 168 (k 7 14 0x4d4ba9252d54f8e9a44d626539bb890a7c4b5453d349ab122369b79091a0e8eb3cdb35512194b24748d354fa4758a6ed6447d2341d0f6a9355354ab921a27699c34206db5d6f2b4c951d4c840ef22d4b325376b341) (br 172 (k 7 15 0x55e169da1e5e607250c551d7992cb51d2829a97a83a4625a3aa067d2f63a2f496c7493a0e2bd375ce3adb25a83a3ad7276d54482bd2d2362691b55414d489a4e92a462c95abd1ab0717aa0c0ef220e8e96120f3721eab96c87678bd4edaa890754ec87898349d453a1e1edd58899c4d4d1132e65a81c758b31) (br 160 (k 7 15 0x11a6ac3d0742c91c3496a07251794c4c58693791a3a2f3754be4a2c5793146ed945224b792c4c51bb651c9790f2752c56524923475252cda44aad389058cc4952b4c58786ec8e0e85846ac49528c4694abf18687a7699a6291ad34b0c25898b2f868c6af28d31462a0434ac64aa918a30af24ee465d48195e40eeb7912657a06cce464a375259aa3a99) (br 92 (k 4 5 0x474c31521c8874ed12d52f2a5) (br 84 (k 5 10 0xc5071284ea4496335294c4af48691262d341d54230d1ad5) (k 7 15 0x474d51ba56ac492b141375aa4a53ac43916a92ee4698e86dc94a79a84cca747f92d52f4b114e99a9a9fa9f1d4d712890b19a969349234d7120e45aa9e69a6ae37907518b692b48fad3355881758a8689a56ac4d22b535408b1c491a52871285895e989448a5a5a878c581da63a79))))))))
(br 148
(br 92
(br 133 (k 6 15 0x264b5127286a4cb4952652e4b5565a92b87b0c4b586df12d58828d85514bc47d2eb161b74bd1322c4ab295be5aa9ea485897ab35e4c59294f2d52d8fb4c43d2db08e2494b5a88bd4b522d7) (br 145 (k 5 7 0x4c55b2ae5ea5b4f4f52b0b76997a5f9ba2ed871f) (br 143 (k 6 11 0xbf29e5b9322d2b12dd3192b4d2d09ea94996bad469a5a5ab145a9275fb0c22e969393b52cb769986dd) (br 129 (k 5 9 0x58c3c5aa4a5bb4cbb2f443da69297adf098a7aa587b5cbf) (k 7 15 0x932bcbd30c1e5695e95eb2a92d318693afcb50b1bcae2a893749d69b0a932d0c53756bb1a961574986b98a54947695ed2e62263572bc98af6b6262bd24d2da785d5353cab632b4a6ecc6924fc44af6a796b5b15f33928ab56caba934b9e8651e4619bb492be570f)))))
(br 76
(k 7 15 0x6548cab234b5149879bb711565a9492bdba2bd3b918772be1e2ee07410828694a568fa315412d5ba1f4e28114318648d4162c9489254ad859234948925492ab5798f825d8a2cd9e2cda661c952b8789d9692d60691a3ec5322a0ab4a0a567a4ec69a4c51a4e629a60a5de68a92a7acf30cc534c7c498c34ad5f0f6e8dd1ba692b2a0904db30cbb654918684dd4162c958518a952263ab1)
(br 72
(br 88 (k 7 12 0x11f16a9195a81a3f3d08f5a97e6190347d5b2523f3108e9e4b59892a16ad333e4a8926e95a624dd3d4ae1e2f53b9285ac3d2d819374b444ad6161bf0f918b52472530e3ec5092a5d0f4b58a5a9255b869c8cb3295315f94e2bc53cb51f619b70d) (k 6 11 0x18a4495a2e92ab51494f59e2b531618692058a5ec3c12ac32f61f2513d4c52587c8c235255fa6e3165a91c7c156956196a0a23494ac35f8b524c872058b0d))
(br 68
(br 88 (k 7 15 0x8b29e624a88b29d338682e95acf9448d92b3c92a1a435a6b510f4764a98b7c16a92c7d0f0b5ac94a34c359e95b742d64a6ea1adb15a9290f435a643c878db25254ad435b64ac528d30d24a5a94b1f6eafc4ba665a57d1e4dd1149194e4a47d0b65486d651d4c45797e695a895c2d1d6fb1467859acea7a6f0f47d0b699b6b095a37d8abd10d699bebb) (k 5 9 0xbb2f420b2a3e94a811447151418b2f27c7b17a4fa361e91a3f31))
(br 64
(br 88 (br 142 (k 3 4 0x26ec549495) (k 7 15 0x55c6998aaf0df629a6934b462af415e95ad58a61a4b1f18a5ea3f0305d4d4bd34b7a2a896b14df374db27aa7a4ac334eb23749534d4b0b04aad5254cca72b234a624b0c453a4b9d1b74f6784aad4a75b83492ab56284bcb4af47c85618d336d770d)) (k 6 13 0xc5146b54b4dd07d37d8a528935a9ae24caf4b586314a55ec3c314d7294bd87c0c5a96e5d97a61c8c30ec2388ddc086ee04d235c86b0c6298761ac94b0b0fa529bb1f))
(br 88 (br 142 (k 6 15 0x1359d2d246e14679b661c94c294192d84145310d43d2f4b53c89221c9326cb21e4ba4c4d22cc973a93337cc34b50ac52c2c28a0c0c36abc9bc7e4a95) (br 134 (br 152 (k 5 12 0x24aa0b3cb52dcbb2821a56ac52fc5db6ca715ec315d636ae5c5413495d6355e31676dd) (br 52 (k 6 8 0x4f541544ac9413775241764c09674f6837915250575594a0ab29ede702a8964604a96e96a6998a71) (k 6 15 0x12d0d4dd1ba291ba62aa46792e919665b8cf5a8af30dba2d5b615edd36ccf5f9762dda6a506e95e8d2d4952b48567875184b50b28d214952b5a6255b60f24aad46f629762f32d2bd862a4dd0d48359))) (br 133 (k 7 12 0xad0af91a6f2537cdb276a19434de5a8f84bcb51f61b7430dba4aad46eadc4a9666e8b356b4cae82a9646d214a9c0b522bd2d206969e495216b24954112e57b0c25ce23ab7e8a5652d5a5451bb81504d2c50b39298abd) (k 7 15 0x254c534c98a4a9e98a4aa141bcb537d8a1174b49563619a6934ac6e9b6619a656d8a4a8c59b95b48e7a30e56af26ea78af2167a1a53756d9419edb2ac9b5ce7b2d0b5236620f2c891b315692d62af464537988a1a76b1b4e4a494b54a95725c5a93e5b9474b49c9da96d36e8988d2b54958a12f4b58caf49cbb61c7c6d925678b34dd2b5e8cf4ad2a08b2537cb56284c5a7253163f03)))) (k 7 14 0x7d0b48724cdb1ba37702a29a4bd292a501c58645a54dd52838ef43892a6ea946ea34fa17e61a34bdacd845f8bf315ba30c29d7e6198b4917e6f96a27d8a61d5caf19e4696a1a94abd87849d5caf2f53b91861d2caf0c32ee975749e3e17a62c3d2518b3747e0731262568989a58a17e46cc4468ba7d262691766797e6ea961a93a4a49462c36462fc52b3cbb81852b0cdb3744354a46a8acf3161741)))))))
(br 92
(br 164
(k 7 15 0x2977d2fd375552d374265a67111d9ba5a5f8995ad33699276f9baa117a2ea6ab29aab89bb6113e2fcba29b134b52b49d2547d071a65fa5a1c6d250c740a35589a5a92a4e52c914b63a83d657a1a62fd86bd9a8bcabaa794e5097e61c7450cd450d34dd52869a244d23a83d45ab31)
(br 168
(br 152 (k 7 13 0x5acd5a621ed36e9694b5ae47d86a525696a468f8df30e6abd0a1699ba61ac4125428aa4eda52d37562a6896c3d135ed64439565b962294b76993322d2529d7a25ad32d5be43cab2d52d6b8a98eeaea06d35f92d17ebd47d871d069942bd8ea5a29b2d2f65616e9bafd3d2c6469d94f4cc5fa5e4d676b530e3e48e0ed5) (k 7 12 0x13730aa6cb4264a5898b18f9618ea4ad311f495a6bd0b12f5a6bf12d554bd91925475564756a5fb0c4dd4b5363e9693717ea58c3c8af29ec7e4647d2d53d5b5863ad520696a3e928992c58648c55ac57edd))
(br 172 (k 7 14 0x355815953d5c49d14359c99a4b556997e6186197f1341dbab1021eae852bc6195a62cb53b58a9a26f231a64bdaf0f5e89d92d2d5131321f2349daa1625eae6969a54b53592b4cd73560e18ab12dcbd49e0615f7314bc8b3ab4b1ebd09a4498a246f22144d5e45d675632d0b12f4b76997e6bc0e3b31) (br 176 (k 7 14 0x27f2a228baa9a769aac487a0ea524a93a0e9aaf45a8d3284b589a5696a0e93828b42cad7c874d61ed512d49d0747d4a6a97b4d29687967127133134b9682ad624498b4b43d2db48a7b4cd731542224c55ac74b2850af51d5944d11f30a62d5d085e98489a3f65b882d52d3544aaad95a1134614091347c53e5a858af8f9554b64ad323e53a4abf17ec337562216b120489b567b39) (br 152 (br 142 (k 7 15 0xb119489c88a5a46ada4ab163579b49422d30f4dcbf2871ebd14dae95f43e7e2866630cb4af4a1a5dcc6988b2d4c3a594b99c7c8797e18a5b4ae9703147c4b62cc94753ed257c58da67250d4fbc94318b4bb89796344d3169b2d) (br 106 (br 131 (k 3 4 0x69c4ca6c8d27) (k 7 15 0x13330c5e5465fad45d95e295a69b8a524d4229a9a9273d5e49d926895ac4cb4a6e9fa972f2665c55389a9b2d27644d4d96cac4bd7e5e53d89963231632750c4aebe5e4894b69a4b50e24e54a2d4b4ad7b0f)) (br 166 (k 5 11 0x23ec30c38fa5696a469392d87a0ea506fd54a18995396a5693a46314c38fa0ebd) (k 7 14 0xc325a0ba9ac4d2343c9dc7da640c9dc7d7626645a5b1343d1f122c56e85d13a69a1c8fa6b5f2ad7e1451f4d487a6aab61ac491887a265acd5a643dbe44c632ad8647daea51256991f6b858c3d2308b87afd1f61889cccb4a5b2511343a2ca724689a4edf21ed721e43da6bf042a2c9b87a3ec3b889ac4c89cb52b495271a6629871f41f12bd)))) (k 7 14 0x2655b53d070c24ede52512341d4add2cb3d2da556cab8a4a594c3246d59ea042fd4a5e9aa2f44aa965fde56d374c2554dd2692324e8faaf4d342b886d288d2354d740d967a4ea848ea5a2f53b9184ceaa9ec4d0342c4ba6657c7c8fa86a592dbc96d61722d0c74b8a26aaa5ad6a7b256992323b5f2f4ab5f84ca5cab12ebf61837c7d132ac52d3b8facad330dbab1))))))
(br 156
(br 106 (k 5 9 0x4b4a10b550a5b1d4ad2349ca7c7c2f2b553e5b0d) (br 149 (k 0 0 0x0) (br 142 (k 6 15 0x23e81a5a790e4690cb8bf6d679b6890f234913b5092349122265b850495756a3c8d42265a410bd47d2d4fd03ceb0a5919e5b9765e9b64d2469b8f3250b54cda6a1) (k 7 13 0x10d6199e6991f40d7e7129696a4622879d6ab44ee3e9292d8986995f1f9185d1c8929471f44d52dd17ea10aeb74892b62692a4e919132ed239d90d49e0683d64296bf30e3e81a261a8db2694244d2740eb2bd))))
(br 84
(br 106 (k 4 6 0x2d50f41d1f0935ac3497) (br 134 (k 5 9 0x5a86ecb525a0b3cb725a8196ac515924d791c65a57b0cbb) (br 68 (k 3 6 0x6f9b71341c6dc3d35) (br 110 (k 6 11 0x96b3c898b592dc523135494a3458c29989724c8327ca34ed6b1f2dc44d0f47c8a47d592e9252d559cab1541) (k 7 15 0x17e4b8a723d6acf2ecdf17e3c97a9696a25e3ec316940d7e9ba5bad32296b53a125a95a4e4b64a83e5483d042d6d2d4af20bf3ac4d07ac8c337c5a5e5592d4ba33242cb569d68df2b2b5d093741f2a1466f9159516a5dc48ab5a57a15f0fa0b145fa82d6b2a59)))))
(br 68
(br 142 (k 7 13 0xb50f29692541ed2cf2ec87a96db17a5db7c508922852db4922d525a496d2628bd6f97614248af52d47daa52db7c918a6f9b633cc536f6a1a52f6aee4a894b4dd3518a6ad453fb4ea4a8a5a468df40d5d43ed39912d6797a5f9766d92d615ab59) (k 7 12 0x918c1d5579516268fa1a332c1c4d274351f606db890b529c8b6b62687da436e4aad92f276aba5a4b2b6a3da453ab78389896c4c33e1f2549e0629d274960e29c8d18a699aa22ad61b590adc954f6788fb3d6a5e9765f94e43d076d9ab35))
(br 172
(k 7 15 0x3cb3cd52ec5552242896c75030bdcc903132825ac34f24b45a8bd3cc4d0349d071419296a61c34324750341c60e268ea0e2d1670d148910874b95648946791c8912155511e42926559e492c51ad4d4d248c3cc4d7aad06fcb4934ecaf89a4a918af93867c4d2f49527818870b59695e56b3cd315ec387b745792696a762fe060c23c9d45115ecf19e5b976699aa871766a94f3b868931a4bd56a3a59)
(br 44
(k 5 9 0x6199e41e8369283952d3892f413435b4b0a92c74d5)
(br 196 (k 5 11 0x25acf0b48720696b14ad2842b4dd22b2a226dd5290f41e83692d2bd12347ed250cd4d5) (br 60 (br 142 (k 5 10 0x1694b59917a2d6d2c525a8fed4bc96b9d0d48fc9481a3e96934a1) (br 160 (k 4 5 0x14281c3c509a70715b0d) (br 94 (k 4 8 0x2b48fdb55526a41ed22b43b250a44d314a1) (br 188 (br 154 (k 2 2 0x2b4a1) (k 5 15 0x2be89cb52524d0347d5348c6790e71206352465b8e269c34498ea818819d65ac52b4a1)) (k 6 14 0x4b59d2ba42a5a92a6a710d44d0c39aab4a120e89a3ec516a92ee48feb42d4c38fa0696a5692a1f95))))) (k 6 15 0xad2d48517e6296a269ba509d48fa265aa945f91f61cd42b64aada6abd17a5aa4bb929e9aeb4d513787a0f412dac298a3164a26862ad5431d)))))))))))))))
  · exact (br 144
(br 110
(k 7 15 0x11313a68b0c9e93e55912b912244942608c12866a8d0489a4594690250850a04cf84d044498a47d822dc61a7cab5cca49fa8e689822533b3051f2864e49cc0ada48c7caca52df29d86069449234d1866098b7119ea3a4f598984889721cb72aca1245a6df22ca749c36b44256972b49b245be53b0d72b1)
(br 105
(br 107 (k 5 8 0x2528eae4c52cc3d85cc760e59adc9f13937e0e95a264b57253e02bd) (br 142 (k 5 10 0xb9bcadab0a92264ab25ab168c1c1f5726898b2b31ccf) (br 132 (k 4 9 0x89534b748cab354a6a526ac7c8fb3cc7) (k 7 15 0x5855552525132949be8f9625e821d624f8aacfd235b97a67b7c41c894fdbe4f0aaac4992f60e449aa5999f391725995a6293e58a3e67a5d5f4f03da84591f4c56fa3e6385999ea0ce49f91267b7c2adbe67a5d5f3b1575dd6753d625e825d5eb115e65b54bd83a3e49457ac58e14e48cfc9fd9d0747d9f13))))
(br 145
(br 151 (k 5 8 0xb931ca7a1a95b0cca9a2b3b0ea7941838b2aaf596261b27) (br 131 (k 6 12 0x17a61d6f57d3c68aaa566829e868d6caad4d3d9cc9c5e94f52cdf2b4d116256d566a4d65a5367aa3c4c2e4a1bc9824b5392e6da24e63a377961465db5a31d) (br 147 (k 7 14 0x2b75554caaa734752c5ecfca9a8f735b44feaa94a97671579ca9aa58cb2f5679f857d555b25d395368f1306199f355654b80a52a3d3d411865cd6e639474fdb92e5794e5295799e65cf4ac9aaa5a9a94a7b0d) (k 6 13 0x2f4c33467f1329a95a829fc24a3aceada571d0bda1996314c732cd5848c551d4f6195732eb218b4753e3a1625cb0cbd356261866596f4f51e7a86b7c5b8af2f4b7a788ea133fb38a1d3d0d426aecf))))
(br 150
(k 7 11 0x27e5c956acb0cacdb4a119ea6b56a59439790d4ae7e5a559a3cec4ed596aa82276a1304b95e95994b5c1ec8925dbe2c49130cc13459e6b8b1594bd355358f8a4af4d51be68cfd5783c4c1a33f46ca4d2e0e6794b6b8d11b568cfdbe50c9f98e6fd268f1d)
(br 160
(k 7 13 0x2ccc34c8c346865c1d2b8eaac579265ea76276939225eb3d075aa3ab1149564990f6de26529938bda589ea56a4c9c939474b55b0458c2456929264ab6083150d5790d9d926b558a5c6d862a56bd2ad6d6b89c933555b483d244c90258cf64e50d3d4367617da4c1d438e8c532e12a1)
(br 90 (br 180 (k 6 10 0x172aca645ca12d5234b8a6aaca1261ac461af4898fa2854947dae292c14058629250b5e12166c33557235cc35ea3b4b) (br 185 (k 6 9 0x4bd4d17a6da248fa9ec2a4e49d1bada5c6d9565eaccb6ac63e92293a270712e8f91f4be9a53c5ccbd1f6091f31d6649d1d2e60f4b) (br 190 (k 5 10 0x5c5591aa44d3468a34aca1268986b1202bd15942513ab929a49259d8b72c5422c63e4057b4b) (br 195 (k 6 10 0x10917284b54d0ae2812f28d0d12cc9957996a6d64a6b42bcae2acac492af433d2fab9255b54d9d8b124d6b63d478f8d52c5428e97b4b) (br 200 (k 6 15 0x605bd2e5099aa649aee5a15948d2045ca13711aa355726891b4d2f424d1319f09aba92535298f8b7509014957b4b) (br 205 (k 6 13 0x2c4bd0d7aba3693927d0927c98b15c559c2ab697159589a284b3c93a72a4c1c55acc4a69225ec1534b39d9274bcdf49859b551d2c542354b14a63e4957b4b) (k 7 14 0x1715654d59458a84cb1012c4d1678bd2c51235d1383a0c30d325b8809128f95b351a54d678a124eb91723ec25aa4697135493d6562971326a8892cd72688d784883abc935897aab10737d4f27d2f212cfab9652351d4a69219ea698259cf50d185acc96761bed527cb72c54216667b54b12925cca63e59529555014957b4b))))))) (k 5 11 0x495aec3cbccf25e5bb1e67c9c67cfc679ae83a5c4eca15c95a589a2679862857adf19ea3)))))))
(br 132
(br 106
(br 104 (k 5 7 0xa5ad43c9073716a8d11ea599e8f9bf2308733e6b0f) (br 128 (k 6 12 0x129162a5946b534c9b8aaa9f3551c9593a870f26e9cc4c2de6e515514d61f2b27652487254b193c6c2bc954a64ea5aa232d9e29eb3cd52b56d4351e1f23) (k 6 15 0x8fd4561565715341e4a32c66e46eaa555561fcaf43cdf6993791a96145551944a61e7920c5994aa6b4c555623cc8e3e43cab0b157c8e865a92389ae4b892b36ea24a8e349)))
(br 109
(k 6 12 0x20292c8c95a3694a4add2e2a08c513d50b1dbaa5a472715e4053d16254c94dd618d92bd660af95a4ac75a929202a4a951d659412c51d62c3c6e8dd9294f2c4dd80a26cf16a5098ad7)
(br 103
(br 137 (k 5 10 0xd1514c591abc48e6acb5253b29ab89a258c7c58a6b25) (br 158 (br 143 (k 4 6 0x715855115ab1344689af4d) (k 7 15 0x283270a49634193ad53f29b550cb52a9aa09015848194b7539276d310164491586524a5621972734e82a6cdc344b152e4ea09a735102588af14acb93aa6a59295366e49e6b0f14fa093587929505ba2147743da71b2029496252d6934e6b25)) (br 143 (k 6 15 0x48c584c594a3aa6d2c949e494a3a52a8c9c81c4a246d14b54dd3992aaa449a256991104895e4ad94a9ab1) (br 146 (k 6 10 0x48d0f374d326a8ea934b08d98f3737d5f9da9265a8c9b89aa8aaeae3553155e4dd4b4e50a2e3552e2c52ce76b1) (br 164 (k 4 8 0x29b374d4528a0a6b3743d0ea5c9d1d) (br 128 (k 6 15 0x505390996ea82559a65a95251aeaa58af58ca465c3c4dd3942ae62c55e65c8c9ba7e4a676429971b) (k 5 8 0x9ca52a0b156126a5898b552468ea72d115194a82dd)))))))
(br 97
(br 110 (k 6 13 0x2f2a593a3e95cf4a6d257d5c5252c240a26a69a291a4b59143a592aaca7a80ca423d6f57ca79392b4a5236fa7f41) (br 135 (k 6 11 0x1351636961494a573f0971b67aaaa92a1a034d26a8e9323651f58acc2546cac46cd2e8610f3551d4b928b1535294fd4b59e3e95c8c2667a25295808953897256962a5) (k 6 15 0x58a96a0a5ca5226b3a7e4752b50d3f4a4b7dd51359c27d2f4b8f957294b717244d8a2c5294d64a970ad92a35be44e4f2329c52d236f93e5392b49cdf2cdaeab)))
(br 88 (br 108 (k 5 11 0x94c3ca3146af0a12554daaada92b1c6395e87b4cb694292adc46a6a92b446396f41) (br 105 (k 6 11 0x2bc9592b48d8a35ace50b7c4f95e2beaec723a37eaeb99232955f0f171b489ca8ea5dc52991912555294f69a2dc6f1dc9743cc7598a6cf54b1f) (br 104 (k 5 8 0x8ea7a9aa84830a2448f6b526eab15e50a3e8ea7b0f) (k 7 15 0x23aaaa829e92393abca32cc9f0aa96b71579235547959c7c13f355051d50856c7c9323a9aa864647d3b27a6909344abca55a9254689aa9a8ea8492c7c2948daea4eaf87b1c9191a5a88fc8d41246b52829ea858ab71465095643d5e9396e24c8ea8449c798f94257c3d8eb9094a8250b14aa98f252b463ae463a7cb713e792364631cb926ca727d5787956df)))) (br 82 (k 6 12 0xa123e1e53b2cb3374d310f49d1d48d96df1462b2dd1e5412344a9baa12d5236386ec9d231433716a91c7d960a13f8be4f95f37246df122174a3a6a3a94c7da6b7) (k 7 13 0xc51665790e23a51b2cb33152f0f0c594a4a91a7c4a51d659665c9a6a713515f294757262966d70814a51d65b7ca4a0293a4646d2312a6ea4e91a034d4c8dd4fc31e7b4d13d6e9669fcac2858e6ba345666e9ec6c4a93753eb2a5c8e824fc59a9b271672b494aca4a95a97239a8dd2b4b91726fb4c5a972c71724cb64d70b548972c5949372d52329292d2d755663ab7)))))))
(br 108
(br 97
(br 135 (k 6 14 0x4b4a191d49d4f59b0a4bd47bb86f2bc9b2f4b12e4ab6099751cc75dd1d919292c5bb251b6b38ceb19ae93caca392a92a9658c7c4bd4f9aa5653d774ad2791a36504bd92a5b01) (k 7 13 0x608aca530d34501919011654a8d091c7d3f6391f5b880add2393858a4727579136b93f35e829710e58a9621c9544d476388f31431d274ca6ab324ea52e4b1978c74f894adc4be529aa7d498fb749189523cc597895d5d2f16d6319d276b9baab))
(br 106
(k 5 11 0x11d29e2f532af4b483a2c8ec3c4a4a148e9eaaa9280a1a55a5ab7)
(br 109 (k 6 14 0x2ae81d3d3f31c9f2bc31e568ea262647d93a855f18a8997b5514293d2c41e26939252be3b230a4c9d1da089792cb4949665e9414a52d2832593a3b0f) (br 94 (k 6 9 0x46957134746995e87d3caaa922c8ca80d042e4af35d136995687c942b47131489405a64692f2c61e99) (br 85 (k 6 13 0xb1255131bc99068a4a8728cfe4795e52ca39fadc49d5e8994a5ccbc9f24a17295cd52d162a0c95299394b21cb18ec3c4ca5221e3a529414a58a579722bd6ed7) (br 82 (k 5 7 0x304dd20ea7ae491a026ea5a276dd2b529a0850d252340480b7532b7) (br 91 (br 88 (k 5 11 0x3ca724298e9498327244285a2af08d68c7494929929a2b9) (br 151 (k 4 5 0x375250ad46abc535a650b5cb9) (k 7 15 0x34cd721a91a368edbc8f1af4f2471f0af53c8e9e57d5a52e4688daa9236553ba09259689921a8ea74ad2e5a60ad26c9d1fd4f23d0e94c9cb96ed648e91f23f271051d13d3634ca16b97209783aae9bdbc46cd359acf4f1234b652a6c7d0f4b23e142d1315258e91d4a5722855ea3))) (k 6 9 0x23a2850f57887abe4e142af89b4434525838d128d3e174a357ae48395ec11414964e4b535496268e8aaa5b251e50f2843cb4572c7))))))))
(br 128
(br 97
(br 145 (k 6 15 0xaf1298796e67a5eb3d5ccb09cd565e96a52a5a8ea0adab392d2aa59abcb3b1ecb9e93d52e1b2704fa566dabccb2f61e978b532caf6796f4f15797a9e25a9cabe4e2732753d9f13) (br 110 (k 6 11 0x9ec9d0d46d294ac638c79793e5b99e253354bd134adbe770cf939274ad296fcec95a8e8d96e9da2652cb7979be9324e8da52cb0f22c4c194a932d) (br 135 (br 150 (k 5 9 0x1434ad472df6312e59e2ca497294e04a1b5c51d825993d5554967c9d6d) (k 7 15 0x294c134467ab460ad2525414d5254bd1b4ad435985991f291d4995292f4d52ba6a4c25e56a384babb4f94a5e12e8f5e5552ce4eaf10e505252e9626daf449d4750d1b4952b3c92535895a5c6751db6cb)) (k 7 14 0xb751caf083548d2a49455050d526532716236b7c55d3b27cee4997a9691b4ad27a0865c9cb5ca51346c5ea774b16254cb59e1bc7f23c9f31caf598b911e67d2d82b51622bd2a899294d42bcb794aca9aa832712a5a9294d57258b7c93d1e5a97033a7665b3c5b21ca7939413f865c9d2e49ccf579254ac67ab6bbc9dbeab))))
(br 137
(k 7 15 0x2c4bd5454913993cdd0d17a19f279b92e49ca34fd6355cd42ae6aa2a1b4b21add34c17ac79b9bb2b067c9cd3a7867c9ea69fa9619eb51f48b0cf5ae1cb6ab35d5acd19c832d9e6dcd42d58e67af6a2272995acd153e9a19e68c9cd331d4b9e8cf5461b230810bcaa4592254946902cf9a853a9acf5285c4796fb1cdd29ab8b3c86b44c12d5626d8af156a70a1195559caf2a49529aad57b2d)
(br 107
(k 7 14 0x2ccaf25287a4a96ae494b4c505555a9355093521d3d9692969adc5288d549563455e5b894cf457c9481c6d2d25a9d95f2f0ee81a5a792556a4dd0f4b582cf09bac23c8b5aca933d93a72868afa5e57ad457c3e522d50f43636d50ab14f5a9572943c9bc6d2d15727a585054ab6922b523492aaca197af425292a36c131cbd8796d96942db)
(br 147
(br 94 (k 4 9 0x91a1e23cb329caf2c56acf09b5ab1ccb) (br 106 (k 6 11 0x27b596250d4e5490b341ccf5a9434b16aa496794a7250cdc4f6b2c49125ca1a9495d9cc8c163895c532348f24494f37d72a294f32e530f) (br 101 (k 5 7 0x141294cf0b5a094a2e56f5925252dd4a099e11e50d054b3d) (k 7 15 0x29cb724a6096a4b4968aa398fab5087b3a1a2465ab12d84394aa9304b134941594a0a1e6e98359149a08d2a7a94295ba87818a52b448ac50a2ac2ae5eac9ac52a5295166870590d447bc935aaa1ab157b3cb9172265420895a942af1beb9589412d4a0b7c43cb5a09beb1528529372d214af67b1c0f24aaad324d51a2728116e5aa368210a57a642d6828d25a57cd59e5656d1546925a8796aaf2e562d1))))
(br 157 (k 6 12 0xaf4bc6ea9655a6e9a87f28d4b4dcab97941969374fd2d4bd5e2533753d36cf1aa26ccb2bcb72e4d534e5234e4adf0d59eaceac97292a5f07) (br 92 (k 6 10 0x6a98e6594b69ca4b59964f5a25ac8c9ec6c4c90737cc758c946f9076a94a4f9375b97b4f13252883b4c50aae4a5a6df5883cca5ab45) (br 87 (br 172 (k 4 6 0x6090f4de9f2525ea1a6f2921eb7a7f23) (k 7 15 0x4dc879b729045d5d3f2850f6da7b2314252557879bf2b2472f0d35065686a5a32cab2dd4131cd39492992d1496a5292836e1e67a866fca46d9bf2b2529ec8d2fa7e0494a5e24b0fa2aaa4ada628f0f41d2f91ddc87a4a91a5b6d14257503879a643d072852b4be9f63)) (k 5 9 0x21b2d14228562c719eb32ac9b98eb735496b0486a7295a36cb))))))))
(br 104
(br 160
(br 97 (k 5 11 0x24f230ababd4b9792b9394e6baac32caf50c6dc9ad24ae4659a7f0f15d1cd8e459494ae4edd) (br 88 (k 6 8 0x26e5b8a9274c743c9c93897c9d3b9c93b49d39266b22ad3b54abc9cab218b395e4695d4a1d655f1d) (k 7 12 0x49cd72b21a5565d55949c7435e5e24e8e91d3c9aeabacad28108da56b76b8b2cb52b4dd259394968439275515e4598ea34538a76098a474d72368ea8483a0c3b9428d23ad348cdd5ba642b2b78e9072cdae9f049539aca04994d64e4ed032a32d6b8aca4696a1e558929ca0499578348f3590b734893494e491a663acf)))
(br 156 (k 7 13 0x12f24e8e99633d1d4fd2723adf32d57230409628eabd4932d0355cdc49d626aa3a14654a9a9aac44098a58c745891254b55572d23a6a820c4d4f4ec55474839121551d91abc6fa6d62a11591ec9f24c818e96e3a857b3cb32267b173236a95b2aa47646474921551d44abc3da6d62b50995ca263a84cc1cdf2de3a44c2b31d8395991912af0b78faaa59ae562d3) (br 172 (br 168 (k 5 9 0x4f50f0c35b4b189a7b2d434374b55891a2bd332526a41e5b1d) (br 106 (k 4 6 0x4dd355553d0b59ecb48d) (k 6 15 0x1134b4d0c945acf49684b4ba10a2445144750a46912ab9558d32e56e61c74819be4953f87a3a9ba7a6989ec9c9ec95ba99))) (br 164 (k 7 14 0xdd284d31132d0c316e991d4821324dc9caf44cc3349733514b5aa6a8785d62571234692e489cd49351d564b469a5b4b5b9871d23e51e6e237372274b2e66a24f372d63a2dc93aac8308993a3aa12365ad5) (k 7 10 0x35525434b126a86a4a6456d8ea642c58943e3a8693543487c7533791251559aa4b95348a6ac4d544889cd50d4f4fab6da4a69aa0a45599455962dd2d66a2269dadab13565a22696ac64a43ca3a3e87cb44fad63ab9)))))
(br 96
(br 137
(k 0 0 0x0)
(br 164
(br 160 (k 7 13 0x99164314a16b8ab2b525186dd3164e2dccf30cbd9d9a45b8ea558ba468dd4c97a910dd314954ca5a134953756546d644aaca8697b6d1438792e5590f2352a0ab93a36959273d4b5424b61aa50b54a84a98475508db2ad8b1d) (br 110 (k 3 4 0x1572721e53b0cb9) (br 150 (k 4 7 0x9ea8686b0c5c94aacad51d23aaca8b6b) (k 7 15 0x264a72aea88cf2dcc729cbda5b72254b91868e94a5cd2f4a54447a5e8f98e53d2f3616e5e94b372e6fa29f5754497a9f4bb9853d2ebeb525e61a4aab04517475294bd5a8b5288b9328b92546197265d288ea9e5ec952bbe8ad194952251b0f))))
(br 168 (k 6 12 0x52ca19af25164a128a92c349292ac8ada50a1a6ea646ee24a2a9e91a5b790991b1bab8a96a8aca9664a495239e9bb5925a43d3748c5cad48ebb341928d786838ac2c316e55ae5bb29) (br 172 (k 7 15 0x995cde4dd186b5aba6e93f57d2325b3737ba526fa3376f248d0f375733d087ad73d5f4dd53887cb4dd61d842d5699eac26ed3c87a764766e979af25296919bb4315a629ba2949913246963250d492a5a95162ad31493b76f212787a473d09558a7a53d7b48d8b25374b216246c9496ab4ab23ac5376c341) (br 148 (br 110 (k 5 7 0x6394e97a1ec310d969962c63f271862dd0f29c934c956b9) (br 145 (k 5 8 0x514b9314a79729bc950d05aa82af32cada832d9ea1b27) (br 135 (k 6 11 0x23eb911d9ba9e8fb1434252d064e5caee505776b9b315edb16a3ccd69ea2cf42be8a2d5ae8e97325) (k 7 15 0x10d47d3709dcf493c35864f50d538c514fb4a5b3d2e46ba3b259b89e98abca4b37a0a5c4b430cfa719e92a0e33d56941868348fa48a3a7192835c65b0e7a7d0fa351944ca54c511aad496f24351d4951230d72b528a97a3a9b8b0882268ca56cf4b94364eab)))) (br 84 (k 6 13 0x62c95353750d050b5cc32bd69134754692537493d844964ea79af91276679ba714093d1d4c54c9f41af252b50d316f26e8c5434dd389426913d3e8e24f52aa5) (k 7 14 0xb19ea4a62c9c5eb5c294b19eb0c529860719eada7d5e4b2a7abcc34c5374a1348d75153b2c9612863b691032bd910a5939ae9d956a19ea3a28523868c59287d474955b4c5434dd21a8e97a559baa1b487d0fa59254a137450a8ac5436f299)))))))
(br 92
(br 164 (k 6 10 0x5f4b5554c2cb53713d5445a935aa4dd2d5e956a1135309422f4d5b8d845e9c42ad4a5e8b54dd2d376a22f4e216ad526e8796a992f52329) (br 168 (k 7 13 0x2269ea5e95a4ad32be95a8444d2569d546faf2536d661a4b2d4dc555252f4cb2acc389ada496b3231ae6591d6192f29cd76aad48fa1ea595696a869b8c31c4b12f4b59291f11f43962c308761b1dbb29) (br 172 (k 7 14 0x44d4f50ca6cf4c54957114a6ad844bd272ad234b58a2ad664deaaa1ac430d6b9e92f49cab1866fc3d2337537588b11864fd23535aa58cf5222d66fcb4dd0d53754f37b08b13744896337a789130d610f2256d26eac64a48c63b768729) (br 176 (k 6 12 0x81b7c7d22e3e9ea562f64ad31629296b899255ae969ecb46163a29ecb3714f9b94b29f3f24f3d87887a969eb7ca71625ec95a64753b50d379694f49dbb29) (br 148 (k 7 12 0x994749ea86d52f453ca7246c32ae7a30d4f49dba25c8948cdd92a04c88d58fa6e4de862acd31be62986512ae81a76b89e429cc3a2a4e9dcb67a13e5b9be639865126e91b827992897a4d2d26e92a3e62ced2716e53b0dbab125ab8aca2ac2d52d4ba7ea6a46d51aa6196a9925ab19e85897b452d64a91) (br 88 (k 6 11 0x4954f1252de3e4955e53b4c4f94ebd2463c879142aa8944d6268ecb45169b7c15ed348cab6f96e49d4ed50976f9554f54e928df26a8e95a9949646265259b92569b1c4b4a74b956c3) (k 7 12 0x2264a98b79274510bdaa861bce846a9562ad4dd0cf4096ca4e98a186b5d95a1494c540913113aa98a814bcc254c91af695aa74d103659ee0450c9db682ad2d34e2651af4d5bca4a24ed59edc4918495a77109928c69bca857a71)))))))
(br 76 (k 6 12 0x2d4919564685d5aa44679b6255492b525435864ed8a5ed0430cc59e95a1f49192a1a38a04b8b7418e3bd5c8516ea2ac648c7cbd4ed8612a3895b3d47cdd4364e24a952250d5784996f256163ab1) (br 72 (k 7 11 0xc50db6194f2d21a92c8c28a5a354cb0f0ca0a90da087d2265aab17a4094a43525978c56d87d2e92ab50fa4be4a51a3426e969a761629412ac61ad4d33543aa9ac532296ab67a26f1d4ecbd2468eb4c67b0e4a14e6ac9e1ab1) (br 68 (k 5 12 0x5eab252a0411a5aa6f254ed614355e5289bb14dd14f0d93843b163ab1) (br 88 (br 142 (k 4 9 0xc3161879a65aa4aa18879ba56c5) (k 7 13 0x4fd1f354bd0b59eac2a7a3e6e8a71a4c786c9c93a769685e90b4f49d3b2a70231c5ed3d2726b3b3486f91f87957252b455cf453d2edda290d4ec5392a56a1b2dacb0c1a52e419a64ed2736c34b1cc35684dad4c349e1a11f67a0c4123f5f24cdb34dbaa518653a825a8aca8b3d2ff1f4ad37628acb16c237cdb34caca8acf11a6d1454aab3239292318653af32d5061aaf)) (k 7 12 0x20c93c8cb5374254ad96956878e26ed84295866b85b9f6760cf144713754b3d5264e3768b41087939236192f36d5e21a41584710b54d6b8928e256a1a629bb810e262a4a6ed04d20833d32325434dd25a879bb61ac825d2d2348238ac27d3754a81))))))))))))
  · exact (br 135
(br 128 (k 7 13 0xc32e4d93349a899a6b044c86bb0e9a9acbc25aab35d82669a24f98667b7c2668e9ea9a9aaa6a7a5657a5b250b363c4ce052655d0a4f58f5cd42247811cccd52c4f6ae47a5d5e1e509b28af6cb546096b61cb54ad5b978b9365aa2e64abd) (br 158 (k 6 10 0xa12f4b90a12f4ce55d652870a2f4fa49a5adf0a7af2a14cad2689572bcbd4b57255d92d530ab1ab6a6949a7a5725) (k 7 14 0x35ca75ac36c8b608b0aa23ddcd7b68d662ce9b47034702b1d1d7735e5ea2d6c59a2aa6ab6b98c9acc47b04aad359756e8ebfd5cc9b5ebbae6add4c648c19a8bda3ad2a48a6c4549a0d3cb09a2604a4b6ec9a14cd0cf2aa9acf90256b7d4e1aa5e97268e1c68d9d0e2825ca8b673b8a49deee2aab796fada8aa7a9a9fe5c58581536929fddd2e222a6a4b414bd452a74953daf2b)))
(br 111
(br 145
(k 7 14 0xc32ae439576ba7c216aeaf33c3551d4a5824a53f6889f2acb564c345ad5356d7f4bd4f71ca7ab7a75b8bd2bcc325f0e6bcac61d2b69d6ec79b79f8ee61d2e27eb71deee54d4f4adaf3d1aa5e8cd2d4b92f4c94f8d5b2239a7c936b86ac8da5b269f68c68a2ca4a1b7b558a4a7aaf23d9f07)
(br 150
(k 7 13 0x9520e5b97a66a34b50b12d59e4f56e5e8b76b88966a851120e234ab2869223cd7277795264a2f311235493561a94b045a53f94acaa6a6b011866096e6a8974fcc13029fc1d5635cb130cc1354de41cf21aa9741883b54bd3054230c9f5aae42e5555252b44e7e2530d0fa47a1b256093f55d4b4ed9e59c9ea92aacfd1355c5ed1e0ec9)
(br 100
(br 160 (k 4 11 0xee12aab264cf88c34b94ad254ed3d) (br 165 (k 5 7 0x1454fd3b25e94a7f0d0a14ed2e2859f3d2aa8ea1a524bd9fa8e2f47d3567b07) (br 185 (k 1 1 0x13b) (k 7 15 0x4bd2b1495567ea9a56a3a76971bc2867a92a1a2f6aa2aa86cfd2f4ad3bd2aac8897a9debc95aaea3a5e9de6c3b95662542888435ee441f56722aa19e9a292a1a28557444bdaae1c9db3e4acd64ed2e6190da393f4bcc351eab7d))))
(br 160 (k 7 14 0x41d4b5cc669826197224d3b2855aab172589ae22aab6699e6196c284ad2c5825c8a1669266519a20eab6099e619bc284b12b51d60972619e45c98683056942ab6099e669868d14213656aad825c96e27aa1678b1305ae61a5c344b9578812c54230d2649676b5) (br 165 (br 80 (k 5 9 0xd7149515164fa7f0719f3d4344996e4f9024c9625ea1ab5) (br 75 (k 4 5 0x1af0743433d5e49a76b5) (k 7 15 0x4d53d4050d26a41ccf9ea92808c13361b6927a8694449a225ed5467a5e30ccf3055e21ac149a765ead44997a5253d1ae66c3556650b9514cf4d53d8390e6b96a6f27a8088eb04d78693b2f56a791725e844972af24cbd5aa0c5396a2dcb527e4fb44d586a2615b352f5495160e8d))) (k 3 5 0x68abc4c962a124cbd))))))
(br 87
(br 145 (br 159 (k 3 6 0x979dcd7add8744d57) (br 171 (k 5 11 0x84b2b354a52f4b57328296c1d491a30d1559ca5b13) (k 6 15 0x436ffa36dc7727e963456bbdc1c2fed7d2dab5ee0e4bb3f5363ca5ddc27b075fcb75ae97874ac3456b5060e43a565bb0f2f))) (br 150 (k 7 14 0x2c7732834b149224b992925354b76190753a5c61844a5cb99296c538892e64a6519e5398641d2e6f0d558a026c97283186ab19a9e8d9304ab33d163e8c153a84838b716e83a5ede5bcc21b36f39883dbf924353da58d530f02b5) (br 160 (k 6 12 0xb1ade47d2b4f543870c266a2b7321aa4a7b4b28e839bc2dcad67a2a5c9b2669868323447d9e5c9b26199a971824b98667a4a95a7a3460eab) (k 7 12 0x20e97907888876091e5ba7ad1222aba5ec342416c83d8cc24fce620f871bd9b2ae722dc4cb54abb3cb94b897d5433eab072aaadc4c61b2abcadb0d12e55d9e83cf4305aab291a58a525ec7e9634a97d5d6f18244ad697a0f4bb996f187391aa6da5c56daa519825ba0e97d2ed2b5))))
(br 159
(br 81 (k 6 15 0x5e9826d99e354c133ed2b514b5569e4ed49554772f54e5aa12c905bd4b54d639d927395361a366aaaba923260f410a10e6a387a66b2483a5d4e3e89760497d2ca69cd6b2d) (br 57 (k 5 8 0xc3b25414b44ec85539bc53d6f230c93058f508c948e922936b504c396a7697) (br 51 (k 6 10 0x21aa4a0f41193552d52d20c6796717d4f5bc8c2d4c1649aa4e496b559e435551f53d3558653d6e97) (k 7 13 0x1414b4abc8c4ae8237a479319296a8225b0737a477b16a5055629cdf6319255e4641cdba0841d6b5516a61cb45356b95c8c4fa8eabd06f61aaaab24b59872d506c62728f3546aadd4d29f6b07724d4e4f96e55c1e96970de1a30755891a5ad50c32161a80a5ab719b074b90c48d6ec3a0e33cb1a96d528291a96c141d2e4f06ad55924ae82968a7ade461eca6a3c6099e61adc61a12d5182559aa6dc1d2e5b))))
(br 165
(br 81 (k 6 9 0xcd17a6a8569a50167ad4304375392e4f68233d6b2d1825b89767aac4c91621ab3e1d4e20f0d4f4b95a88ac34a12e53da0a12c9) (br 57 (k 4 8 0x14e67ad4a13252311f9cac2a6a228396e97) (br 51 (k 6 13 0x107444ad5e98660888ac4c167aad2d18630d9f231826ab245393e6789eb515636d82202cf5a8a733c9f09986a924aaad9221b116189f54c5f47d6e97) (br 45 (k 5 10 0x2d4b147b3cdb30c8386e0fa9c0c6c1aba9a6aa22304b5478ab35cdb8397b54d6e97) (br 39 (k 4 9 0x5a9ae9b24c9f0b960a22c322283b3cab20eb7) (br 33 (k 5 9 0x2deab0cfabade15ad4c90db33cabab8c1444ad2ad1eb5a0e27d6e97) (br 27 (k 5 12 0x839324799eab15a6aa0e9199eb532411faba64712167215b39479aa888ab838d933cc327d6e97) (k 7 14 0xab48cc91563b8ab438c3304b56b8c1324c32d4ab67d5c5393e2d5232accf29e0e30e5f871ae619076793f6f23ec78b53048544467ab467986d514eae14ed63055763d771b74f47d1e16ad727cc92ac64a9ea783883d4c9f5ba5c51d5637986679ae30ccfabade2c2c7a9e8fa3cc3a8e8fdac30c712148f9c8c36aa235714e6b957072a64fadd2e2b))))))))
(br 81 (k 7 15 0x13259b54bd0e6cf2aa4ef36d89aaac8ab22cb55ad09ab92529d6b426fa3555955f5655cabc995935497ad26aab357c391f54d4551d3b55ef615757b7b2447d9e559722859a6c9590cd33ab35764d04c990a55883e1c7f2ad9a47d2b4ed2e44d3b1f492a829ab3492a16ae33d0712e55d5edf2d) (k 6 13 0x4a4a6a929ea6a4d53d3268e5ee9f5544cab4ec66a1aa4a7a27cb316c8b5ee3ea9a9e4953d9dd042e5595364aa4a7a166c593f9358ca0a5267dec8b8faa6899419dcb45267296a0e86a2723)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, false), (105, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        have hmir : c 123 = c 116 := hsym 116 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        have hmir : c 122 = c 117 := hsym 117 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        have hmir : c 121 = c 118 := hsym 118 (by decide) (by decide)
        simp [hmir, hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        have hmir : c 120 = c 119 := hsym 119 (by decide) (by decide)
        simp [hmir, hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
