import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x42000000000000000000000000000, 0x8aefffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x800040000000000000000000000000000, 0x26fffba000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 137
(br 145
(br 132
(br 101 (k 6 12 0x8fd5c4bcfcab9aec1a3e2fc9726c8632ed5a9eab9fc5747cb60873f15d1fc9b1c0862bcbd8e67d8c8fac68b) (br 106 (k 4 6 0x6991b1f2aea3a7ebf15eb1aaed728669936c7) (br 151 (br 66 (k 3 4 0x2ecaf55d0d) (br 61 (k 3 5 0xaf35cbb58d3f) (k 7 15 0x1350c75fb0aa7d34314b14d54d638bd1534dabce43ba3e4643ea9a86a848cb74c5639576ba64525315e86ba666a2da62af5590c75e93b359c87f4d69a3f08cce5495e96286943a68d79a9242659363b2e2bb0e5be8e6b8c7ab8a6b1cbf55c5735e7e5330e4bade31cd9b1aae9f97458a1a47e9a9a99cb2a1a5bd53434c7a69493666a71))) (k 5 6 0x2ed8f3f173638bd8cd1c3146763af6cf18e5c93aa6a531f))))
(br 167
(k 6 12 0x63d354332ca1996cf0bb33d635358e434a9abcbc5f9112a7432ded3aa68fb2c6a9967d638991f50e5366e356af3f0cb13fc0a5b4355d8e9b943304cb4dd9f21)
(br 97
(k 6 13 0x2ae0d546d5e3e69abc971575793a265113067226a17b1f69ce5195693625e8334d72c704e9aa94d5d5e2be6ebd93969afc8f98e5fcb451d8e65c841739c8ef574b5215d91f4bd354658ed7)
(br 151
(k 0 0 0x0)
(br 69
(k 5 10 0x55d43ae8b6a868caa35da3a4296b1c2fcb28ae4f962c734e72574cb2af3950e5a31ca1cb70f1f)
(br 76 (br 195 (k 6 12 0x589aa7f0b6ab339aea7f471773715d4567294a6aa89114d67e96c7c97050d8e48d767eb1aae9691990b5c5b45b58ebd9b35d9c8c55d58265a22cf) (br 107 (k 5 8 0x328eecb9135748435537b9a3231cd54dc6aa4557ae919222aba272b3f) (br 103 (k 5 10 0x1434b4c115da3831cd9aecfece15950d8e6cd766e31cd98fce4cb27e58a5b11) (br 99 (br 155 (k 4 8 0x566726aa2aa1d7447e72a8a7e5dd5d21) (br 143 (k 4 9 0x13552434882cab025c94b392aed3a8665cb515) (k 6 15 0x9cac6abaa35d19332c50eba658bc1bb78cbe9b56cbb7e222bd1bd676ad9755cfe53557a386f6fd76594a6d4c3fa8e5da7c9ca2a8cb572b3f))) (k 4 7 0x142304ad32dbaaf14757b4cbb))))) (k 3 5 0xd555d115452d)))))))
(br 136
(br 150
(br 111 (k 7 13 0xa72fcb312b26d665797ec101e6daca9a47d5153160a8459863c64692347950902cd2da69a6a17ec54d48db4cd2235353c9394c8d31e4bf94ac4b19a65d85999f3719e59a9c87249872e637da5934fc43f0c9b94f9f10f8d2d8975353f28b31304b316649ab89bcfd4d4c49bb04b399894d5d2f53cfea9) (br 103 (k 6 12 0x25c874de3621d3757a7e2ed1b2bd4332cde2c49f50ca194d1b4bd8f4f14f8d9a61624fa652f63dac4fd2e3389b638868b697579634fda6a72365d98e584c79f9af5d) (k 7 12 0x4cc97156a70432ed16252b15de6615c434cd8653cdc339565f93ebb8af9b861afd2e2bcb353cbc30c996e8a730d2e4cd8228653dad3330e624654332d57176991335d15ea729b339f8c337499b053f97b1cb0ae62a719153612df739b933574c35f96b2bab5a6757af859b0ca728b33979791f56118f5d2fc63a6ea2cce7ed7)))
(br 110
(k 7 12 0xd74dd2b4bd194c447d42588c735d16ae8c71831f2fcd72c5862af816f497aaf6d56533392ae53d190c78fa3297db4822aab266d446196735ca696d336730d46e3e47d8e31e9e4d559979310915f99a6b97763d366f33119a79194c94d465314d6673f)
(br 105 (br 111 (br 159 (k 5 10 0x11f4c68abaa75355945892eab9ab5d28b4d119a2aca4e69acd) (k 6 15 0x28a9aaee5dc87a6ccd1f4ac4c519a2cdc9da6ea2d5c99d445b56553573516ae2af1faaa324c4cf5de6f390589865fdad5f4ee6ec390e2333726e95e5d8753937b7aee334b130ece4ce3f1b)) (k 7 12 0x4e498a9c8b29a4c4b3a2ccc4de66c38afae84fab58626f3326ec35f85c47fa6aee892aaaba72a2cc4b0912b353c7c1874d5de6e266bbcde624bb1c538c3a9d63545459bb3c0d9aeb3cc72fc3e99b9529a66a33795395d47d322fd370b1a6a8aaeb1e673f)) (br 140 (k 7 15 0x514a2aa29995d9cb7cd705698f6933c66e168a30e6a5ecdc23692a7a722db69aaac637e6aa8a672f27218eb0aa735524cd544afcad39aeb0a576ea15aaed7c586bb354ed53a292f35d355e45654e4e69ebd0d99ad76ab3f) (br 170 (k 6 12 0x775456126d4f145b79456f98eae92f4ed2925f39ab9392f535a886fdecabdb453b14c3aaf5f8d89aaa2a72baa6aa2df9fafc29eaeaa253e8a8b0b14e91a86b7c8697aa75fa8450d355466eab) (br 85 (k 5 10 0x29c7722d4f33cd70c52a5438da72a894f4c67e17ec526ca9545432a2c799a6b37) (br 95 (k 7 14 0xa6ccc62a633f29abeaeaacacb3923e5ecd962d149fa7229b7ba2aeab2aa4a299e5967f514d44a5be1af454354f26e8f90e6baef4d99aba4a51f4ceae29b33a8899a5f571533717c67a6e690a99b92e738d9652f2a4d34a28a153d745668ab2abaa6b7e7f5f2669f8a6a36f6d98c5cb952a88df28aaea9b3319e9792eaba6e2a8be55cd239c6caecfebf69) (k 7 14 0x98d145699a1329f2c553a6a842c6664ba36a2df4be9455443d93ea9a869b75139545452858aa18334c799a85370d10d2b6d2c893f46d3950d94b08974dabe549e462952a193147e8aa895f50e3653e7e834d44cd7929e3e2c4d5334c56f9ae13653b7cd74ba6a8d))))))))
(br 148
(br 140
(k 7 14 0x6997e6fd55754dc6b8c31baadac653986c717e539af33979962a4cd2e4c16fcb55d19e4f94e439be524c34cc3369ecf37d8e4cdae4bcd7b38b4982df33ebe4f467d768f1b04b986ad9826ad3dbe6ba8f45)
(br 105 (br 111 (k 7 15 0x4ed2b12d5a5665a52e3d93d50c5fd552dada9a5554598d5c516ae42a9296e5c272a1da6ae46edf8713b59549af83498658ab585585399696155eab672ae4394528b57a689f4bab61624fa9c8767d3ca792d50d4e56d69abc7c12f6933e424b5499994d33e7337) (k 7 14 0x2b51b35429f5751e9a4b58e53a422ae9961d471bac729e7230aa71ecb34c4c73763629cad14eb36ac7c46cc729cd58fafc9ca864c4b347d216acdc50d6b5869e9084f91f4f9c8a731e3613657ac48f28a9ca668e46e12133395366ecf)) (br 110 (k 7 14 0x266a926f4357cbcabad2978cb4bebe23697d853da197346cbb2fd8a4de6ad70a1b5d674dede15f57aa543316ae35d438dc7c5694735d438d976cf05e956994bccb304ad1549b9099798c9ba184bd56991e4c162865aab4730f1f4de6ac7) (br 95 (br 154 (k 4 8 0x14e63b7d1f23e6bcb53133d37) (br 98 (k 5 8 0x23d2d236854e537122438d261ab434a6eaaa5adf075459bec1) (br 84 (k 6 9 0xcf4b93b1171fab884c7d33a39af5f1be99a733732247cd7968998922fd7ed29be5c534bdaa8aea9b554ccadb495725ca735e5b89) (k 6 15 0x33c12f871dc4b88e3bd5c98936a72569998c999c5be65e9e262a2d5cbb8f8c5b371ba399e6bd7c6f9ab37)))) (k 6 12 0x1353155750d390c72a69cb2cabacca729e4d95ac56f853d3ccd54d3b59d37678df2cccb1fc2b4b36faa4639be61b165e18b574bdaf2d18e6b8af575394ce6eab)))))
(br 151
(br 110
(br 132 (k 6 10 0x234c52cd1927a989599c939bea8a86ae2a517d479962a54357d334d2a2baada284a99c97d9e95f9895f11aafdf69abd) (k 7 14 0x4b51511e6a38a862f58ac718f5746c8d852ab3395155746d322d32d51535564fb4f0ad2e6589666697b4719d57578bd174712145897a99304672ed1b6b9471857e17b592874d1559c973aca333563ccc57d574dd5e5f9ae4b8d72b57646636272a5334bb2728a92e5daf51b2b45795a4bb058ec3))
(br 140
(br 106 (k 6 11 0xc737c60ad2ad8c156e6a31e7b331696b8dfbb98e528bf60c6ca386bced352665e98f47acaa69e9474f5539cc542f56daca922e4a59ac24a4a6a31eb24c869667552672a6f939526133f) (br 154 (k 6 11 0x539af3321299cfc99a7f6154c2edae2cd5eb91326789933cd9304e25e9394b53f2d8cb30499a66c6c70b96391adf2ee5856354d755c53d51e2b37) (br 94 (br 178 (k 5 12 0x2854ac733c5f2e4bb2bc4e63616d8f58ccb6395f0909763b0c8ddad4f) (br 172 (k 5 9 0x2f71b5bd1554484b1acacfc3dccc84aa36d26755) (br 196 (k 5 9 0x2a73d2de9ca67495855b4555514f9eac2a493faaa1371) (k 7 14 0x1614e4c12b5090971bca16395e99a649c8e22bd322fccf6595a692722e8e24c99656a049f867e1d335ae5a4f52d5862a0a763e1d6b53c63cccd9aadc496a724f636998c18a9022d699cb6e3c509fa2aa7c38c72fe662fccfb5a13b90993065a84a369cac254eda8aaaa1c5c56749eab5614dee3ad2a24ccd9aa8c14e499d56fa1329ccb571b6a2b95)))) (k 6 11 0x19ea725a792fd8f875ad4f0c79e91b09024532a53067a14b3dceb1a2ea8aaa29fa9481b6852c548131565568b4c55556351b59))))
(br 155
(br 85 (k 3 3 0x16b53caf9531b) (k 7 15 0xbb0b3579aec353c7322d1b18a9ab7c5d8a9314c1aba366388aad24d58e18ac767a36a7c38c73343299a8da1a4093a63a9cb3315be5550d1b2c5a7a5c2f4d996a628a93d2754d294bd548bd53ea21a4a94e559364bd628c353d8758d514566abf062953456f9314b6c60a9a2b7d4f5d94d5a54550d8eab94fa8898b14a98d9512a672a1))
(br 150 (br 154 (k 6 10 0x47e95631c4b314d56d7b19f8763d3cc316333d5b4558f6b1565f81faaca12fdae4558f331496668a15aa120cbf63972df) (br 166 (k 6 10 0xaf31c569524b9065f96955d4546b7cab0a9c4b2e172a2b16f65ed63af97ba1d3c2a4c55457e46d454695733) (k 7 14 0x1b2b4aa27f12e55d0c6ca344b9aea9286b88b216914dc55225ca14c8c08a462ec4468ba99a4943315729c8c52a4468ba99595994e7420d24c9525cb32b6a87714e72a17e4b956a9264b9272629529ea869fa9f65c48a1da5610c5348f24cb33712e539beac4364b91b3655388d25d325dc57d6c63b3cc1a78af31d86524992e666172a712e9917e5798f3330ee2bd))) (br 180 (k 5 9 0x15a53c52c269ab8d7cc513d4c545afaa262d64b693d45531afac4142a735ebed5) (br 185 (k 6 12 0x1154c54517ab2aa4c52669fcd48aa3646f2e9fa664fc509528f98b0930d6b4ceae4ceee3556b30daf5f) (br 190 (k 5 8 0x9cb328aa8b6d1394557b510df99cd499933266df2eeae535771ab1533d4e46d2e4ccc3305af5f) (br 195 (k 5 8 0x22b6d315514d4cf0bb4cc67ab8aac55774fccf5388aac5652f4a2cd52f5f) (k 7 15 0x1314554529ab8aa44c69a5eb14534d729d4799a7f3526b512c64366637cd908649a3f091bf4546d332ec84986545719997667ab8bb454a2c6d3f4cc429768a8df318e2a895262d5c5d935294b96fa9e61e9c998a55dddd4e26adf22c4ea9c8d82f47b0d4f4b957355333056b30daf5f)))))))))
(br 163
(br 154 (k 7 13 0x84cfcbb92e2fd399f8bd574c132c9cb548aab743638cb5ad4331d9f190bf90aba998a6a6684afe7f5508cc54a7aba61ce58e31ec63044f986c7999339fb7423e9f99f734667231d5f47d55a188caaac72e6aab3e9fc7daad328aa696fa19456a9615ad43b194d50da737) (k 6 13 0xa6a8b33575091328d93325d1b4fe3222c8cb54c35fb5c46cad53b4c5f9a73719628b193753214557636a1a7299215a64e54d5767e2f4fa2331b2be12cf1ba2b4992f44e54e4fb55a657a7f1f))
(br 166
(br 154 (k 7 14 0x13f14ebba9ea499e8fd7cd72eeb39ae4857b4fc91a9ac21e4bf4e58e18779a28c735c539aebf5ccb4639aeab13b59d3f5ddbe5159e5cd5f1726a94f772be9fa9f678f86ac7d8ed318ebba66679ae265339fb74a297952559b7aeaae8dfa8a2a5e5154b549bd9a91826ade54f5667f37) (k 7 14 0x1a74f5549fd9c9094596aab571779f953514aab7eae4b509cbafc1214cdde9e8494eb39becf25a9fb5c35c7759dba31e67d3f46eef7355437eee56b6f6913f46ee6aa91bb4d9d9769c7c8a86f9ae678da5cc6ef6456ba46d3d4aed2abaa22fccf132df968df3568b37))
(br 169
(k 7 14 0x4652d53aba84cfd4f0c3d3ca75dcd78d976a1b3d1f4dcab9576aab29b8b3aae9bd965adf14329cbf9f8272a16a632286aa2bac0acb395865b3f59d8e32cd5272a19aaa7425ae58c60cfc9fb566e1bb3f8f8a4d7ca4ac2b58c79ccb45cab29fa2a96cddbf35)
(br 172
(br 154 (k 6 13 0x18e57c64d33655f596869ccfc6a97e9cb5c17e79234a2a5ca1afaaa354b95843555aaed14c78cb7c6fa86aeaa25854f37e7f37) (br 155 (k 5 8 0x1a6afa871b4ac3768ab4c655130a6e8a5264bd584d5b2a1b21) (k 6 15 0x145b3d7d4f25d192428ce1c98a42a2d5cc3884a9f1b4e4354bd625652c6369ce1c979f898b7d4f376ae61f2ebf08dcff0eb39becf2369caaed7)))
(br 154 (br 155 (k 6 13 0x574c30c74c91661a9ec128669daca4a7a53d5590ac6aeaa231d215865a4c68a2a45fae457a5b199fb7c58cab8aa62a4a769eaaaa7aba4c68a2867ed5) (br 143 (k 6 9 0x1334fc5ad8ea28df5ad7e584832fd4546cb4354bb5fd7c6a92d6f97357f0e19edfb38d563b4c26661b1c9dd167215ac75de86dd) (br 167 (k 6 11 0x25ca70c1c6702b2ae613339514c1584cb96b1c272c1272c9ac35b4fe5a4b6aa136b3b3e63b04978c89769b7c699beb5abebe8cb29d5625bad594b15ae8a4e4c137d8ecf) (k 7 13 0x285aa65a9c974244b67e959434feee2fca50d58c93996cfd315392d15c95a3c9d4b9191458c949beac35f5549fcb6cedf09eb06d527d778c8c132cdf5865a4e5a62ca4fa65336eb1ca185852e43a64a7424df2c2ba919a1d1460a126fb1e7e95b3c374ab4ca665392da195d4267226684c65aad7)))) (br 106 (k 7 14 0x334c12eec3945b390e9fa9e4f545556aed31e42cda65c982a114ebb955464aaa738765d779f82b53d98b7d5553eaebf22aa1a3234d192fe36a2cdc55ebe51632a1a6ed7262a2abe4d8bbd557d57c53e1d9723657ac2bf9bf67699215166f1f) (br 94 (k 5 12 0x17e57cfd4f47c2429724cbf21d1f29cd78da7ecf0bf35caea1636ab98337) (k 7 15 0xa297e376373f35d1f0998daae57cdc8d91baa8bf5c8b0d45439bb7c4fd1f35d3919e6ba6636272d337462a72bf14e4ca72cf569692d36522a9ca34b2e94a2a84b2e1c5dd6769dcc98a72b0a8b551732d292ab9435555798a7a4f5439095f5854396a8b376f8bf1332d1ae5fb74ab6088f9af1b2b4c10a12fe36594bf5cb7f1223e5f9af1b4e4b2aaa53e5a4b53d4566edf2d2a4b06fab1))))))))))))
(br 145
(br 107
(br 155
(k 6 11 0x4fc4ca4a61a66a92e68d18612e6b02d8b20e9eb98c35fb14a793f33c92d3d7a4cd5d49542564a7d8e9258e7688c645763298ae743)
(br 151
(k 7 14 0x1635ed5731c9e9471acbb12eabb3e9e7d0b72a5766f2e6cb97663aae51c5db14b72a490a7b19a7a64b997eb3a9e193b6dccbbe8d675b85f9155354146db577cb95919a9cd26f60bfaadb4b1cf57753d522b35552488d3cbf6286aab2bd5051544633330a35a49131e9290a72506620abb174946ace98db454acf7b29e5254f5fade9a2dccb3161a8ac242a52e2f73e63aae99976c3)
(br 159
(br 146 (k 5 9 0x94aa4b72d2c49aa55e8294d3c94a83190972cd7a5094b9dafd3d) (br 132 (k 6 11 0x14fa0a2a9c94f46db45f9537b17e329412f69e94b14cbaaaae899d254f5fadc3f977195762ba9f431ab19) (k 7 15 0x1572329e9f6b2bba775d1555263290a529e88174c9eefc94a7a40e5c39b3c6b4c92933e3599e991484b919ae9fc571ac6e4a5110bbe98813587367a648a27ccf1ac572992117b3d30d3c32863aef55575598c9655369e5f91953cc3412ba29341486da2e2b998f5557632b39539e888d35554f69ebb97759eb333)))
(br 171
(br 161 (k 5 7 0x3bb3e9d99f975cc4a59f5d886177714872e5556d4955d4859f4f) (k 7 15 0x32e67a665dd3d732628926661a12bf1122457e2b33b52d4917e4faef33222b2cb499a5b4746db416730cfe4bafc895cd537b185bf99e4f8478eecf14294a7c549fc970b16788c830b16149f2752e6b2ee9e146cf27ee625c9d27cc7284bb5fb143b865b986f1dc7f30c33cb65db745da84b9a8c54b02ae8de3591e83a794f4f83d907975cc61d3d7eb7))
(br 179
(k 7 14 0x8cb0a9ee3c464fe4652e9edfc4cc999873b3f92e63afc28c6e63894933894ecbd46543175c694663ad24c543cf903973f9194ecd630acf9fd6931c2656d3fa8d765d56318496aeb9f31d69a38c52f5970fea9223191a39ddb6674f)
(br 187
(k 6 12 0x50c5763244b0a9edfcbfa869ea7c5a6e286a42ae91199a962f559355115049a1065193c9731c5ea3c9f0c9714ec9917699af4662dcc7242c52a70b4f)
(br 191 (br 167 (k 6 10 0xb4a97414cc5b6d251b3e99aa4cca824897ad9933b685332f2ec504d204cf9ea4a446669da83192d2cfa4343) (k 5 15 0x17b50c272a15f4cda4b1e65acb6d26692e7c428b26ee558b24b81232dd87f25d7f0918692a673b)) (br 195 (k 7 15 0x27aa1b3c8caa78f14996a66449691bb33548dd1995c55d486da650cb9cf26db891694a3c08a35daba7724a9ea429da66410bb574ee33cdd32e256e2829db3c94d1d332ec52ecab4aeb972829d8a9336665d95d32db58a0d5565292690267cf525576324b53b146cf25ab6ababb2d2bae5e874f) (br 167 (br 185 (br 219 (k 4 7 0x2425198e5faec8cccccf) (k 6 15 0xb763cfe4392ecfaecbf27c67d77a719f25d764f8bbd38bc4667a98eaccf96967f4e6b312cf9894674f3333e8ca861fc870fe4399635a44ab28f4e5a4a36352ecf)) (br 197 (k 6 10 0x12d49486d053b2e290abb1925a8d0cfb492dcfaa425aaee34fe51b6e525116ad814b73e302615539733ed2b719f43) (k 7 13 0x1433fe9c5a6cb976dcb4a429731c20cfe63b2c52c86a8e92aa7755756d6293d4953b506324857152d5da18a3297692d2a5e7d538f2829ea8e88a5ac0911408cb902cf9fd471525bb3d33658a3b27654b581e984bb14b7282a3a676d464d66fdaf67c5de9db736e4b73e6392e4f531504a0a4a98a5b9f3fe5d0763))) (k 6 12 0x23244a7b8b425a313b58cc7a778b54cfe0f92e63afcc1a7c56682ae9414a61292b3cc7b2e65d9f43))))))))))
(br 103 (k 7 15 0xaba7f411968b0a322e9edfa829ba6455cbd12e63a6e658fa91a793731c48d5e821f65f31494a3aae299572dd7e55cb70abd05254c69e8f4bf4655ca7aaedb96ebf358dd097a396ebfc5957b99472af7359854a5c5069eb755cabcbd97092c6928a92acbb31cb10a9118d620a3229b1496a228cb744096252ab69e08b2b4471bc7d4b96f4f12e861bd2542566cd) (br 99 (k 7 15 0x33563425574c408c698ec53a3a665d94765d3c1fd9653ca6119a7d1d6715f172f01857265a3e9e979dc9f87f15d968327e99b2ec1dcc495092e4a55d8fe577066586992d66d3d09172c30c3479de8f43186978c358d834c45caed1e2862e586bb41cdc464d3848d35c94abf) (br 151 (br 95 (k 6 11 0x14f2fe9ba9ec307f4cd86a529e5298d3754153d8731050ac432d6ebda94509b28d196a9a687e30d1958ca3d3d155e95709) (k 6 15 0x998c32ec76c59336598b238be358cb3b8cb15c431acbb41d3c99933ab8c34cd0965d9c99dcc33531426ce33509b9acc52972459322ed8737)) (br 155 (k 7 14 0x2cd33172598d63b9bc4f19a529861767798a3c5c99a618379dd732b6629f08f284762f972b9b16359974655f41d3c9ea9f3f0c2af92e54897629a658d3b3646286e8c9a64b95c431b3474cd860f62f4cc6b55c434fc9899cd3464a95c9331525eb0d4abf) (k 6 11 0x8ca833b0b15bd3c54a3232d3b1cc39d3d6e59d0e122371b5214b93b53eae4eddb08627e7c29e2e8f0913b99a9e2cec5adc429965eaa4274dd2f56f4f46612a5))))))
(br 141
(br 136
(br 107
(br 140 (k 6 10 0x4cd3b2ca4b99f5ad826e8a0a8d9f4f2cb6728253d41aa95596cbc604bba28c14699a6e97a96cdc304a1669594a539ae8bd576ab3f) (br 155 (k 6 13 0x2654f4ccc32aaac8bda8c8358cc34ce9eb08b9a5cdd2acacad3612097ec52c6aaab2d48b1a677ba7ac2208b330d335fadc3c9616a4a62b361328c34cd1343) (br 150 (k 7 12 0x5cc1dd2ecf2fca1e7c2a7394a58a4e5695dd4d4c45fb3d6e29ab2b3c4d67d2954e862fc5fb3c519225fa5d534f2de5f894b1426d0cbbad2a6a62b705e5f92ea9a7d9c55467d3d6e265396295516367d3d532f) (k 7 12 0xcf55c650cb3f4bcc2a5e7719f4f0834596661854d4d574bc67d3d3fa0afc28aaca625bcfd4312e67d3e82ab17ea7ace4c54197931ab84c946775844c9944c904bf5b8a114f9ca8298aaf6d3f8b1284c11a45897e60ce45b6729929a4e6ab296293f2529c94d98a834f58686dd))))
(br 97 (k 7 15 0x53cb327c98a8a29d33d293b53cb7cb96f10c21e0d33bda32bf29e95a6e131b3afea7a6f3b2aa8aaf46eca57f2f1378ca8669b1c1133b4c498d154e3f98e5b91e4547b628b30bd6294b4dda6c4cc4aaa96a08b79ddb43d91259d154f5f87f34d4329eb709169a76bf29e989a6c76e8ad364bd19ab3304dd8cc7c26eb38c99626ea91379d87e94ac4d55f9a6df) (br 76 (k 0 0 0x0) (br 102 (br 111 (k 6 13 0x2acb716e62cdc4a68b2d14e41a3e479422ce8f9dd6695b4c23e50acccb31cab2dc59aa48fb068ab6a5b19) (k 7 14 0x1ba27e663ecdc8b1568c9baa75749ba326e93760d3c4cd4f9bcfc2a54e0a6a2a9c8f698794e5296e8aeacc6d304dd8c840982dd1826ec656f1f08cacc8f47d434ae824dca61bab59428cc7d373794328c5311e8f9be9e16e69ac44baa4a12f54e53c23ce73747d16cf09129c614cc34d058a4b4dd1e549388ab3756e28b3f37632c7)) (k 7 13 0x29ca1b1c4cd4f29d7eb70faa194e4b4ab374bfa7b3c9996620d4f22b332ccd35f8a2b4cb72cd4e504a753d9e52d8f370f214e63d05695f8a794ebfaa85fa36969b8a74cda634cc56ec7c284ab374c9afe823754e3769f2f17e5b8c6388b1285a625d8a1f552df)))))
(br 148
(br 105
(br 103 (k 6 15 0x2b4a7a7adcbd06f14c8f22495374a7a7b3412ecd5397f3b19a9d97c5f9cc9919a8711f629122a4b127d7e5396709) (k 7 14 0xbd09353ae42ce12619312fc9299b3f37499276b35b861a124c966b7478cd2646299a59c2498b0d3e13fa7a7698966b90da599bb0906d4269a515096ea62c3131cf93b33b354f1f0c3335091ed3f2cc5bcc63e47d264c47747c5fb16b3263439d8cd21cc3266922ce5adf18629ac31ed090a761cc42f586dd8f94f4c54521e7ec7))
(br 140
(br 107 (k 7 13 0x2fccf27d432a6ae8992a5ba245535758228b5318ca350d9f4f0dd64ccf5a69f7f15da7dbc96a929d8d0b75935a69f6716933d7a5a5ba66867d3e5aba9419ecbc515596594f50533615255ea773f2aaaea7e304b2a65753568a516771f) (k 7 11 0xbf51d450dd2fe8b1f4fc5045bd3e5e32d2d6f93f638a515da297abacfcb34ee3eb923e2f52f47d3b9f982224a52cca72f59e2a475305bacd0cb4acc7978b33757e12ea3acdbe304b30ad314c12ce8add1bacd0dd3368aaacee3ec3))
(br 95
(br 98
(k 5 8 0x5749d2f448952244a98f8ad2752d6fb0c305169284bac49d27ca961b5c488bd1b56309)
(br 91
(br 175
(k 5 11 0x257630c11ee3e678a79fac7731721994a21d4d332cca7a562cd313763ea39bec3)
(br 189
(k 5 8 0x9f9bf4128a999be53a949e93a5e88b274bd6ec248faaa21a6647e5ab925ec3)
(br 210
(k 5 9 0x60cb34ccc32e290aba6ea7a5ed542cd3a9997b411732d)
(br 217
(k 5 9 0x35cdf2e71f4fd8325f630de929beb31313763e96b0d33)
(br 224 (k 5 13 0x1574859728eabd8dd370c331ba19e8cc7aae9790c55d06b1e0c6bcccb313a2695a6ea5ac3) (br 231 (k 4 9 0x54d8358d33a0a5a731ba96b0cb3) (br 150 (k 4 5 0x2662f516d7182b91bac3) (br 110 (k 4 9 0x99c241a5523a97a52b5cc32c4c1) (br 180 (k 4 7 0x32f2f5d5349d2f455e7a5e95b41) (br 185 (k 4 6 0x1574fcaaaae90e2533282b3) (br 190 (k 2 2 0x33cc1) (k 6 15 0x14d0f465cf44b9669d2f44bd6353d474fd22cf95358d4faba8a99d046ba66619944e95a792aae68f2dce1d91))))))))))))
(br 56 (k 4 6 0xa52626fb0c245530935c849877b) (k 7 15 0x574aea7b415f4489943d0ca1eda451cb62ceae48d2c61933304676bcb484b746786ecfd4f33cdf988b930cb230d1e182298f639dcd538f9661096fa9e8fa7f6755d4716697186a75491f2ccb3aaea394e4baa472266a92cc99c2454a8e6fb0c8f5f14aa29734ccab94ea98494747cab94ea95c8a91cc54ae48e37d877b))))
(br 110 (br 107 (br 161 (k 6 12 0x2e2a9a774f242cf2caa9a777f09dd4e9f6f52466d8f4ee9ebfd9c96a9b4718752e9e5a54db9c7c5ceca98a7a32e8b3f) (k 7 14 0x2c4bb55cb33049914fb4a7ea3aae599fca3065b9b860e773cb88e17a4c994411467770d0653ccf5bd474ff0e2a499558a39dd8528e9fcf78227eab93fcbdcdc361cabd9855f137328e9fe1c4caaf4ab728e97a429fb0a2aca72f44c8e247946a9132b13072e162a34cc4c962c3e788f9dd85197820fec5ae74f25b2f47d3fd997329e84a62532138558460962770999699712c5)) (k 7 14 0x1fd7b33440b1466aa45159a9da6253c549333d535458492b32d8615a958a355e9ecd157afb5ec315fa7a564ad53098fa8eb733e9d866a12d7ade3f3f1963591e59a5c6198253d6321c3e90e9930cc15b82cb4f8fb0ccd515634c53fa183490e4bc25313058ac7143a294e16653aa4c5668a59883faf6afaa451966b7165515554c90a5eb1612cf)) (k 7 15 0xbd6b98ec5169514b4e25432f5ae6faa44eccb67c4c6c641aa651d3d3f5b9be3158e29eb716f3f17ac56b8c735e865268f4118e6f9722dd43315ae166df29cc70cd53996cf27a264bd705b36958a53d57a1b5d2f2d)))))
(br 160
(br 151
(br 140
(k 7 11 0x9dab385277492e65f93b6bab33f0a3276b358e12a79853758638abaa446ea8cc76b835d66bd2b5736515953d551eeee5cd37599ba5d59f3d14b51d5f8495552e76b1ab258d3bc790914a3cb5ccdb8a7f15)
(br 98
(br 92 (k 4 6 0x1ecbd2653f0d9a6cc4ab) (br 102 (k 4 9 0x4fe724ccf2a4a12b1244a91339c922c495281) (k 7 15 0x17abf285b137589534710cf29d22a298e1ba48a64a91445d1a4b15186794e9131f260ee5ce9eb2a8f7b63cbfb189ca92dd45666d71b214e4798edd4fc9d92642a5d1521aa14c96d435624c4b1d957b0906fcec3f1526cd34bd5f94953e5a17e91205bac3)))
(br 91
(br 97 (k 4 8 0x13958932dd25c2671f55c4bd24cb364a2bf) (br 153 (k 6 10 0x5facccb156509ba2aca14fcdd6b8d75383facd3f284dd0cd962ae45b5c3358d7f7315f2b5ba57cad195424ed7f1f) (br 81 (k 4 7 0x14a4c962dd1ae48972a125c5cdae41a56ab) (br 177 (k 5 9 0x2f6aadccb9afcbdb5cab947bdd3c51ef73729f8f2eab6b132b) (br 65 (k 5 13 0x55c39ab29d9fc8bb792e5d97b4dcd731e72294b96f99b731732d91f2ce8a5cca7488b93f98f93) (k 7 15 0x4ad4f1bb1f2de678cf37f2e9bafccb99acb176d72f647d7aaf9322e7092e4cdc58bdcdd8b2b73e19b73bb8b796fcbdcd3747e76366411dcbf6bacc6bf0cb793747cbf17ed759e8c5f8bb6ba5607325f2e6270f732128fafca6cac5fb5d67931618f97e9b9ae4313b2e695aacd74b5661fcc76e92e63))))))
(br 84 (br 175 (k 3 5 0x5c986a74dc97) (br 182 (k 5 10 0xbf19a61972a72c699d1c15650a5a53b9832aac5eb7497b08a34ce7a30e9e2157ed7) (br 203 (k 5 9 0xcb1cc398534f4bf6bacc930b12e4bb6ba3ed9a8c6b97e6fcccc3) (br 210 (k 4 5 0x23f2d1ae84afca7a569baac98a12a1) (k 7 15 0xa7b5cdf47ca39aebf23e6fe3d492e6bfcfd2b26e59899d8499dcd494c450cf54f6b9932ccc34cd7e6f9154b63f7b1378f8a364d6330d336bf3caaa9e9ea929f9315cd492c7375fc96c7c5cd9367926dfb56a3a3f4fbda57c10a1168a51f8a125cdf318d75e933b3))))) (k 7 15 0x5dc5f99e972c699986c755c4b949564d94253130ccd53933a3829dccb9a3e7758461d3c99a8abf6b853b3cdf2fc676dc9755cb199a61cdebe26266a7650d24490ba429a4a4e64286db09212cca64d9cb9975dc6725d570c3336724ca126cdb71253d1f5cd571873732ea7a3edbaee2c499af4b330c4bafdae53d1fa3db6f68d)))))
(br 111 (k 7 11 0xb362c5fa9ccb50c29d9314f5330d4332f0f4f1336985f2e4a533c87c3c7cb9afe5fe7eb7a8652e9e1bc555454ff76c1b4e3f770e2a69aa4546acc46aacd720e659ded5d58caca32b19b5456691f2ed8657ca950d4b37) (br 143 (br 165 (k 5 11 0x698b8db51957d5da2946cf9b3870bf4671aa2ad2d7) (br 207 (k 7 14 0x53e32a19bcb4efcb997b34e337771cb9a32a2edc6e9425dd19b996f4fd335a54571c8cddda6b72925a69ab0aab37232e394f195195b9fc29f878cb125cdc75ba6e872e6cb97360d1950f0e19aa769b3cbd830c8b366de9f88b99a8ab7cba6ebf) (br 214 (k 7 12 0x1ba529425154f8ca9c5290e69b3c65afc8c90e5f99f3717252a6e4dd9fb7232a28a34ccd9285195176e3fadc2b4a114abf464dd5b8b79b8aea7eb74dd9f970ddb985e208eea7a6eb0955594dd456322157ed7) (br 228 (k 5 9 0x1ba9b937dddcccbb4cb4abe69d3c59d84618a7adc5be0f2e187836ba6ebf31abeada6ea2b19) (k 7 14 0x18770ca19878cdcc8c8cc50d7d371192955f5390ecba6e6b95f4dd6edd1973bb0e9b8a61667929a5ba6f554fd4e67b4c629a68cabe258b7b16afadd4fcb9ae9bafc2b5ba5dd4365ee6287736a597c3a6e32eb7a7e831bdaf61d378c8772629fa9c9f33da61a7872669fadc61b5d375fe0c65d3f1fd6e43b0e097775fd871a7bb53899a8a9fb06b75f8a1b75196ecbf6b86cdbd456de6fd7))))) (br 107 (k 7 13 0x17b4c45cd8b65eaa929ba652929c831b2f6d5ec99b1556376ab62d595bd842f4cdaaa4a58559a2c6492afc9f861a876f4fd3952d46665854352d4fd4b488a54fc2d9469737451b3d59bd8a36cd9354cc32f743b4d3cbd8bf628bf5ba9ea1d5c60c678c73dbd9458c9614668737) (k 7 13 0x364bb30c8ca7c5aca56acb31acbb4fe3c464dd539775f2debdaae5292e6ed3c5c9662a54a5756f29cd561afc314bd2c6122dcad2f59a528b755d9629cb755d7e166a1946a51a6598a63890a51b366ecf173519a62953165873358b9a9c19ee6bb95b7f2e6b755d6612669a9c712bed532c570835399c53a5c0a7c992eb7abac1e5ee634e9eb755d7f3f)))))
(br 163
(br 157 (br 106 (k 6 12 0x1092ccaf94ea78a7a1b7c2aca7a7e42a5cbf8c962d7286afc7c47e32cbb0651ac6afa873723e6fabf4b0b36fa7e8f8ee2cd7ed3) (br 94 (k 5 7 0x27ea597ed74dc8c9ba5b97e69c7c42712424cd35eca424d746962cf) (br 88 (br 172 (k 4 9 0x27eb4afccf53d4335ca1cdd4b) (br 166 (k 5 7 0xd33752d143b4a933717e6b84caa9ae6ea5a50e6f6523e9b9af4b) (k 7 15 0x1791a489264b9242a2da5494245a577455be3763e4259e53cc32fdae9fd94494c15f95ab0a7a2f2a7264c325a9eb7d09b2ee4455725494f1ae5cdc6d2bca724f613ad0d34b5be67a9e34ca13763e1bec32e66e2dcc56be844decab4aaa59569555a62fd9753e5a525215a5bb9509eacabfaa8b2afebe6ea9637e5b8911f37d8647d9a25cab2fc7f6b8ab2fe137d))) (k 7 13 0x56c64d34dc33e32a5a6e2fd8629d0937cbf26e6f92e25d7e6eb0c37ca9c9a4c65966a30df9b997631be8fa6f43b2a945c9ba69a126191f37c96a6ea5b5c9ba5acd4251a5556952d2d4dc96a6f7b2aaa5db49bd0d4b4d)))) (br 140 (k 6 11 0x30cb94241af4f424b889737532c3b2a94669632cdae2fcd731d8653d5999853eb2a4a72b1d956d17e59ac6accf612bd2922e4cdaaa2a334d730e7ad5) (k 7 15 0x514a93142fd8666850adca95285597ea730c99588c35e945aab745599e4c85f92ed72e4cd5e963516e2061dee72908cdb3aeeb2ad34f55549a6cb4bf96d5163e9591f5fd554ad534b2c66694f18b63bdb2f37)))
(br 166
(br 151 (br 155 (k 5 11 0x32f4f37c5b9beb30b765ef6c314f66972308e64c9be5993b29d9747cbb61b14a79875f) (br 165 (k 4 5 0xa94b454e1c54b7c548bf8fabf09) (br 150 (k 6 11 0x13353cdf0a94cdae266a94e59a1ae58afd73893125259ba530e36539a7acea4dec48a8a66972c50c9aa6bda66c35cccd182b9a794f5cec75f) (k 7 12 0x266a50d95bb0c53a6661ae4d722a98aa42f5866bb14585594cc4bd3cb7d8d8629ed8b0c73294df988b99cdb34ccc9acebda66c358e1255cc718699adca95cd7c14e8d654816686f6b87f2dd4a14ad75149133666514914c91f35cc73141356240932b76186b97e8d1325e942b717e5e8914c94a47f0eafaa612dd)))) (br 159 (k 5 10 0x272a50b34cd6f0935cc519a90a8a84b746eda45f9ba62d2c8f90617eabac572d3) (br 171 (k 4 6 0xd312196a96d72f6629a66b99f37) (br 143 (k 6 11 0x6249cb02b4acf6d1aec51555a6da5cccf2fd8a4cd455a5555ba86dd0d75fb2e2fd8b4b287371b2aaa9684a6e132a71fc9bafcdf2dd8615a6aa9cdf33cb74dcbd66828569555626aa9cbf2dd72d3) (k 7 11 0x30c509a64ba7c61d3c29d6f618a95c94abf1864b890e144d5ae5a4ccc323543314bf6e8a7ded439bb5c28d4ea18a36b97e6986ba8cb3099566ba92d0cd39bb3c5397e0f4bf6985fae459a86cd12da1952a530e6edf)))))
(br 169
(br 151 (br 106 (k 5 9 0x5b44cd4a619735f1662b6d233582b6a7e3053f9e8c747e2b192334b) (br 172 (k 4 7 0x2dcc514fb29675cd2b8a8e2c267b192334b) (br 94 (k 7 12 0x4c53b2da8cd3ca7e1cb4a9709276b1a9e98a13711394c6ca9e94f96f149896584ee4aaa1298a729e94f58e5bad21298a72baa2a53e5b9522ab0a92baa1290a7a9689897266d3cb5e1c6b98ec32d290a9709b2e249d93d4e69e35d1f31d862ccc133d1552d9a4e55f5a5155b52116635e333d52e137d) (k 6 9 0xb75b4a929e9e96e56cb44edbe61afd4b1635d4dd5a69eb5a131914a619ae5c8b4d9d7347d4f9697157e9629c6bb0d33265bab1)))) (k 7 15 0x5bae4a7a94b29625f8334a5539a6bd17ab12fe9e53eb2cf59d571aab9acaac835559aaa7ab2c64b2b74b2cb69e4b6ce2cb2dabb5caf8b2a43195ea962cebd5f9a65dcb72854b35c6bb756259cd72aab2a42a2c654b13f5397e4556ed36ac7c2ccb2d0d3f53cbbacf1f698a72dd1f15f52ab3675f8b3d965adf))
(br 172
(br 151 (k 7 13 0x35c61adc7f0c32cc59ac61a0fea52c53a5697a30d094c51b5f3146b8d71ae61b157eafd2c619be5ce66a785b9aeb3cecd1946b9b1eb3d3c6099ec2d26ca172b88912e57a4fd02852b42ccfa6fb0453d726b98684a6452ad2d59e8bd32cb39af3b5546b97ab9ccc95d2cbfa5665cfe2b1916b5ccc353ebe9e8d727a53d7ab9334c35d63337) (k 7 13 0x27d5f53c6194abf0a55390eb78a74676e50d6e1875f0a1ac66259932d3466ce30ccd24aaacc4992966edf29e11999afcd3b3aae0d3b3a9ebf5bcfc8c9a65fa7eab866ac4992966ecf16933cbfa2aa2cfe32a5aae19f1950e6ed7))
(br 106
(br 151 (k 6 10 0x5b5b36944cd4a6e58d47d864e5454fd15849455cd7c5c57f4b186b18c353ebf37109a4a9e182c313fb6a94b916652a7e60b36aa5955558c529834f9ea2b19) (k 7 14 0x29498ccd25133afa968cc242e53e29e9e294b330d7f370932cc599dd4baf830d33b3b0f5f464b75f899986bfa794fa18509a65fae491294c39bb7c59ebe538c357c59dcd7d5b94f27f5561c9897e5ba2b5f22a61df5a60b3539bed3a58d32fe6e19ab6e14c2d14aaa8aa7ddc5c97ec10cd5c6ab3f0cda4a97158cc7c55543525151834f1335c6aa8aa8b3f58e3229f1950e6e2d290acaa2c6696d7))
(br 94
(br 190 (k 7 15 0xa1d3c7f2fc28cd3a7b3c2959e5fcdc69a6e2d349556328a94b90a4b1f1ae538b6d54aaa5b499992d1af3d5544cdaf39a789722abf31d864e54926661a9f194dd4b6688cad33d0dd33d852acbf2c6cab4d25574554b84cbcb291f31d8633cc766a135f) (br 151 (br 196 (k 5 8 0x29f19585494852d4f4b199a988b933531a789735cc76195f4653952e1365) (br 202 (k 5 10 0x27e6ea6f552cb490dd5a519a4aaf0926eaacc49fce4aaa669ca9ea4cb515) (k 7 14 0xb18c258cdf4f2c4a71ae5ca649d99b8717e4b9196b98ec3031d334957c816ead2a594953e330919a5de66618c35dd336bac65ae621bb3d5855548531a79494553184dc4212909634929f2d4e531b2a2a292b8c65374fd6155e7bc50c358d336ba62292b1a96abd953d84ee46165ab8aeab694f4cd37aa8b2af74f98a7229e84c655f2a4c5a5a7e5553f5867bad))) (br 196 (k 5 8 0xa7b3c50d33a79339fb5c42539485baa59658c9a71f) (br 202 (k 5 11 0x424d90bf35e9e4c8455392d4e6ba84d949f9576ba3f7717284ac48f97ec3) (br 208 (k 5 15 0x1094b429d9759cb72fcd38faae142b99ba7e6bd949fa3e58d336bddc5f9aeb117e4b91f2fdaec3) (k 7 13 0x464d9424a7a13651446ba6e8f86142434e9e4e6ba84d956e5f9a445943a7a122e4d74c914132a7d95ae6685fd9515496128d143315ae5fac48f93735d7ec317e335096794f6b8bf35e7e233554555d424b4ce5214963fad))))))
(br 178
(br 76 (k 6 10 0x25cdf31c558b74dcc397b5cb9424678fe6ba7e464dd8f9be198df6184b939515ba53cdd30c9796adca48914ae9e84c646eaa65ea5) (br 70 (k 7 12 0xab539166fb3453b5d0929e539be84a3258c832cebe37d1935cc6a530c548a725ca7adca7b7d9a2dc972fcdf6194f10abf2ae1229e44a9cc36b85f99a6586ca0cb35b8b7b5a9c538c6498b751a874f23e6b8c6c3061afd195b947090b35fa6e96b7d4b3b) (br 64 (k 6 13 0x4b5192d6849ae73232af98a230cc66a126b90c5311952a0c8ca8c930dd25cbf52b0c2dca347cdf6193f22572668bf849ae2874f106a7424b194ebf0e29c95ac337d4b3b) (br 58 (k 6 12 0x2fc8fc64dd1374b4dd5b8bf5493d8ccbcb493996956509ba34c869e4429823c9729ccb496da453b746ba8676272d34be12b1) (br 52 (k 6 10 0x11984916a537c212b7558fe62a336b2325fb0c23ecd6f97237c9761a126b8a1922abd3cbf17ec323f0937d4b3b) (br 46 (k 6 11 0x18cab1bab7187191522fcdd5b88ae8632a188fc64ddc4854866a1aac84c64ddb8cec5597d52c454f337296245094f5a7691a69bac2a797e2e5099ed543f8df305525ca732d1225298645b7676b1) (br 34 (k 6 10 0x2a4598b7558841fd19558e48a926b18dd37d095986eadc711fc6ba3f191bf431c90d4f4cd377133b1ba848b33759e5589c952cd2946fb0c5bae4d717e55c2676b1) (k 7 13 0x4648c90937cc610b122fcdd425635f0a31ba635b9098c962ab0bf5496e8c8a737d0958884ac45acf1064b97e4b5371fca7c649bd0cae37c661bea914ea7a131913eb71be84a9f719789727256afcdd618ad19e5b8d32852d2adbecd17e5bae42fdbea514ed71a62fcde49b0c42a7255c25633b))))))))
(k 7 14 0xa4972b7292dd27a6eaa49e9bb692ac54d2d2d0c335ccd2e56e10aa946cdc4366e96d0c29cbf8f9be2fd729f99e53d3f20d9a84b4c6ead2968c6db6969b896aa6f61524cb7455676a296da4cb42e746b9ac7375bcbc17e50acc8f6f916538df1155f9ba96cbd86524a92dc834bd9a2fd1f4fd2f5c8abafcb92ac5fcbe135f)))))))))))
(br 105
(br 136 (k 6 10 0x1371626a8d5a5a76af29a368fa57cc429c9b285624ec9b285522855e54d2926f3b4c56628ca929c835bb345498a2fd36c3) (br 154 (k 6 12 0xb32fc4ed5a5087b54962af15e9108f2ed29ad8635c6ee4ce7e54d2d35537a689cacd154fe76b907ba2b0ca3a7e67d3c5ca9254a5331) (br 160 (k 6 12 0x56d2b54d0912b54e8acd30c67d3cad94da9a8f31166678999e5554fcbb19cbde7eee1dc4763c9488ecf13fbb84e67a9ece17248a12b34c45fc5439b3d6e495455466f3b) (br 148 (k 6 13 0x589ab4529a9fab695a32a193f2de9eb91122c46967966cd145448f6c30cf9ca429fcec8697da694d436d309169a293baaa6f31) (br 106 (k 6 13 0x2ed1a50a9cbbb1f672dd47272a2d54bba8eaaacf8710926d664e51251e2b7d27e545498ac6459a7e98acea3d2c92a9698a4337) (br 76 (k 3 6 0xf246942aaa6f4d) (k 6 15 0x26f25625435843b9452844ea354eb3a8e2dd77d79615bf4a5170e13a790dc632ec5da06fa6258759cc354e9654d61aaa6f4d28aaaaa69b890a62b92fab4d14b3d4ca2cdd6365)))))))
(br 140 (k 7 14 0x182678cf354bf1aa5fae68a2cd1561cd433e8a97d042974561c4456d43444bfa295f291aa0a32649b3c942d54a55a2e8d5445293e8c35954122281186d52829aa2b3746cec284799da820a19dd16225153b94b3446ada66abb09) (br 95 (k 7 14 0x29b4524454ae446952af058982b930c34a934596953aaa6f3528a5151561c441fca94d4635c9265995e5158729141a68ea535555052b9a98d5b54d8894b30e5296cc4a98c35a672a88b98aa66a2a521674759e9659ca89dca7012ce661ddd4a8a8468eea530c9b59adc53e1e825454b08926d66a9987219bceca5ad6958a896ed516636d04a8d36762de5309) (br 148 (k 0 0 0x0) (br 150 (k 5 13 0x52a92348e7451459a9f4873149b149a2b0c5352fa294f09ca94c1a7cd572a133531) (br 165 (k 4 6 0x1512a49b9dd049da6f11) (br 170 (k 4 8 0x13ab721d67b9945c3ced37) (k 6 15 0x8893397d14adaa6a1d3d314241bcad2756e1988e2b90e53b8eb39454fc87c3ceca1a66989355c99a2f74528b5157677371435c5330b721ee6b3b0e9bcee82166cd2bd314de2369)))))))))))
  · exact (br 103
(br 136
(br 137
(br 147
(br 104 (k 4 7 0x599972d57455a6ead374bc9aea1966bb) (br 90 (k 6 15 0xb3b1ebda572d6758d5f55d3749b95666e8a7b0a75597a499769f28a639572f28ab10912c4c1a48f26ca32d5) (br 83 (k 4 7 0x4653716b4bd8e33aaca58b65593695b4cbf) (br 167 (k 4 7 0x314a120c9332c244b6a2a6eab156bd9366f) (br 181 (br 76 (k 5 15 0x52d635758eb7ab6aacb5595452b4bca5cd5371a745) (k 1 1 0x145)) (k 5 7 0x31d37204d915627d8eb095fa29aa2acbba64df5d))))))
(br 150 (k 6 11 0x2aca2d8cc4ad6d3b36bba46afd2c2d54f3466e3991e53e8a55aec91966b59235ad4b55a56294d1335762d66927ca74db1ca2866348f64e56231d61ae8a2a6e7b2c56a4dd2b2c54ed3) (br 165 (k 6 14 0xa1da559314a9364b5ab3195254715f57632a6cd53b16aa3a9b3109aa3269b1cab169366caaacdc5666ea6ac7458b86997e55c5d314ad49539455a9454dcc76886987d2b94f652c48ba9269c3a9f39) (k 7 11 0x95aecd32869a94f4da56c714769adeab11734543aca8e246aca5ebd376aa1a2a7dec45ef653b4e9b370ab9b93721e321314bcf6b6ded7626abd96b374658e1365dcdec6464a3ce42ec7b3562e5396b3756da7451a622ec3d954d9b95626c45eca9796a6ecad8e4bd3b4d68b51))))
(br 105 (k 7 15 0x4e491cdcab31cd51426a8d9a597e5886acad2343c9ca593735523439467d069162ab464374d36356ca5a929bc8c2eadaaa96343938ab5853796a4449d39a5b3ec1aeab3ab23550e51abc96a4e2ad61356ba53a4a24aa6ab337354918bb345751766aceac92729cb5a6443ad45664e8ca8e8fa9a9ad74aea6b4128258c9466c5e9626296d2d7559d5923e96a4acdb18cd49eb745) (br 101 (k 6 12 0x2c7272bcd74ac5be624d9ae2ce4e4bd5eab25e43891c9cbb5f856ada2d6ba5ec9e962fe2ad514b438a8b1f2743c22cbb43a9b4bb982bca5a5ad4a143cab598439674b51ab652ec745) (br 145 (k 6 12 0x5654f2ed2717d3361e9c9762aabeacd8f17da585d6652d9799a5b9394db7aac2b4bd4b6622bc2daacbb12a9b9389ca2d174959ac719a2ec9b0cd59b1eab93b54668bf17b753364ea6a4b37) (k 7 14 0x5796ad515e4199a5ab1c8f10fc5936578c1b26d9b4ec7ad6b30bfa09aa9331f439388b14c8324caf9daac55a8c2d4bf1ba87938dd4d95e575174959a344d717e5096b4524eb1a8616a8314ca3408922d4e73717e5ab54669ae57a4ea5aae76bb)))))
(br 139
(br 141
(br 105
(k 6 12 0x1222ee69354960d2a1314dd29e9f090b1356125f0a5a7b412f4d58492a7d1096c9267314d4857aab86aa8493604244bb4aca950af662a2a6c2e68151d2312d426a89b2fcbb2dd7acd)
(br 102
(k 6 14 0x28c212c4a6cc52a5423c8e62a4c545c8c5baec2aa9baf4a551854af4a535646234d522ce65dafc0f258a350a268b63b88d26ca95089b2a4a1529aaab14a5d962dd)
(br 132
(k 6 12 0x1765a8eb41264bd2c44dd7e90a7a58895afd3d2c521c4923d9921354b124258e274ab70a35f85fcc5219196a6e92b26ca9559977b1566e9414853191db44ca422fd314857a2f562c5)
(br 107 (k 6 14 0x2728aa8a9ea422d54198d9491e3c77263732a648c0d6a32ec6791aacbfac89196a5fa8cdd2ef0628c9b31553a5cec2fd46d9046aee46bd13153cbb19e4639ae618aab2d546cb) (br 82 (k 5 8 0x16d50d7b5345fa6ea5c54bda973d1432a696aaa6ea0d145096a5f8bfb996d564a9aaa6f31) (br 62 (k 4 6 0xf2a5a84ab3745e9ab31) (br 77 (br 162 (k 2 3 0x17b50cdd) (br 152 (k 5 9 0x2b2448b19c9523cc8cb2a76485595ecdc6a8a95e8a355f0eb4a829bafcab) (br 85 (k 1 1 0x143) (k 5 15 0x54912bd254b1304d5aaaf2bf1235fb153750c50d7bac8d5c0922a129aa0a72dd)))) (k 2 3 0xb12accb))))))))
(br 101
(k 7 14 0x1ae9dd4c6adcd2304d5214ae96ab1aab5156dd89855a8b4b4ad064853991abc0d740d4c388b690a9b450a2adf3515b4100ef22fa5b5bf4a425353169a424d731642aba5a8c9da9e9892b54e8a9195e6ad5c40a564af064984d696c3a04bf8988c97ea360d13398afab92bb7a4648daabb)
(br 105
(br 132 (k 7 11 0x11f485372ac909813666e4e63f4b1355053947e977306cae737a5daca0a6363156638ab568c72ae8fab536629ba5fc8c4d4a0cdd53585023293d2c58e2c541558ad2aca76acac262ad314dd578b14dd4531d424dcc73557a355b313) (br 138 (k 5 9 0xacd2c2a765604a947d3695cc42b2b150a3e5e9aacd) (br 156 (k 7 15 0x4d69aa0d153731cab28b595cc5068b6310255cad230a91bab157831d5eb14d47d509b217b4853657cdc28c854d95e58b1d7b131594d94d578fa14d54d0263a6caf5ecc4a694d55848cb758d95779b8a2d9557a9953c495747efa2c6b215340a857acd) (k 7 12 0x18116364e26bb125349128cb342eca9575933025d9532b5792247cd566aa62bcd515c691ed9b2349bad28cd94d989d144f46a962a694690cd49ad068a12257a9b354f4d91225797a6cc857389892ac4d52f59b4b))))
(br 137 (br 99 (k 7 14 0x1aa5294e559464ad77651aa58e049c976558aba59ba850486cb4b4be6aa68554c54ac7ac693050a326ece5364646f5192618b372d52353531b1850a326ea6d2bae841a6ca324e9618aa1374b5176adc6612bd14b55927731aad9) (br 93 (br 177 (k 3 6 0x1312a254a873735545) (k 7 15 0x1ed3b9b8a2a733b56cd95fa467f137509ba91abc9199c48cd52ad4f4dd5e4dd452797753ccf4b08cd169652ce65fa462d4bf6a96555e7c9b8ab355454de979314b9b9566a86526f4ba2e1c9ba561359b91e55a8485b28b1357022428f2128c9529acdcd55e9b36f)) (br 165 (k 7 15 0x24337409aaa148cdd2de09ec395f375bd6115e6cd15023284d57b875bcd947a8c47a4cb496a28cb59c9354ac57cde8a2be4211a60932529aaaf2daac5152155939485535bd612325ad148f5199c319524d891abd46595262cea39d937b99b273) (k 5 7 0x1aaa148cdd0e6c9aac9ba3290a46a3123272a2a9b2b56d4763)))) (k 7 13 0xbeaa69ba8e126389babe8b4b5bd3b2c618e6ad8d4a4d99a9895e52d6129737057d2e6f833064da4d4314152e8a50e6e2fd436ad8c19a57a2b166ad5e76bb1761425fda5594659a6b9372bc39b1cb191e506de4d58ebb8484ed2b84b54a331e9642498b1c4c536399af5326284cde7249939212c75bc50612a78b4947399dd2c5798ea5926b2c855723)))))
(br 151
(br 101 (br 169 (k 6 13 0x4695ab52fd19374354bda592713d875bd7d4f63295927919275fa2c5f8ab91a767f14b4094b39956a3) (br 85 (k 5 8 0x1531312b90a8d6f166519cc53626919fc273231ce425345b5194d89abc27e4659a762ce2727) (k 7 13 0x4d420ca3b9b0649cd18ef4bb194bad90f2be562eca32bd0f89857c4d5b1474bb7a0421e8aa68a32cd83a5959506c6ad94528b4117f4d9d9cd2321ebdb062f70fb185693e59c9c13e56c9cb6a535e4629f275a5155bc7358e264565635c8c97e732daa69235e97e8ba589ea649124689a8450a328310e8d5788314a4995ab52fd76d5))) (br 137 (k 7 13 0xa2c3c24641dace62b91eb315358eb63d96727087d6d263149395b1c879a2ad95bbda9ec3ade4ad8ea30c59b895cdede59a9a264d52d9462a2a2adf09109d2a6f6b34454ad61e05b63935355594fe9496a92b393aac4093231cab5296231d7a6a89acdc6aa6b190ab31d69a4aa29b963a6c8ca697add848ab22ad50fa58b1da2142a1a4e6e9a2c725ab09aaa2a9a9bdec91d8e9ebb) (br 157 (k 6 11 0x29aab4e4939634ad7b49e8a24ebf14393ad256697196a84254f346f7155252b4966e29b7b49d56bb) (br 93 (k 6 11 0xb196f58cbf0921caf4c4cd0cd50a5a35d4f243275bd5658c4f6f65a9b32716a6c8d993d2c5aa9e68c85aa0593e94a39967094c4509ba59b358e53e6f23) (k 7 15 0x25c25313345f143509a26eabc212c3d2d6f43c73a994b22d2b63a6e15e3b927655cc1defb494b451a1e6a927a998e5b18e2f0ad3352bb2848a5765a4a5b2119a6ba9e96d353755c8c8f85799a8b0edaa22c7f28d1e2136b1e4b50ed8e19ad51cc8f08f15cc7938e7532da6e3651f17b52e4e579aed54dcd61655cd2db5af72712624ee78b296d75586393d2b497092d6cd1aa5191e8708d6aabe56b3)))))
(br 145
(br 106
(br 144 (k 7 15 0x50c52a12becd5311423889a1b2a496b31aa9199aaf455dadacafa53d79344b54c6ca2d6eaad157606126baaaa7b12a1a92a39494266295d345951629ea39a549aaa3284b342d2a6d24d9a79315a8a558c52d3c9135d333d) (br 135 (k 7 13 0x4f424dae3492a4f5419da56b346c35c692549ea833b12b2b59a0c4a95e8b179536cac788916f35505274f47f9d8953455eab09ad2cb73593d3c8a55f93b53547135aecf626cb15e59a122ccbf8999ad3) (br 132 (br 102 (k 3 4 0xad2c4791ae81) (br 88 (k 3 4 0x2f45d2b54d) (k 7 15 0xbd08959a345da0cb49225aaac2455ad30528db594d6fa5644d1b6daae9414d55aa69e41e55a5a97b7515a1a26baecaf22e96659a767232574bda59742ecd92455a6896a52afc56d4f54c34d6a48d2e6a9ba8e9d8aecd5474eeaaa6865d9c754ee621a73551d3749e3313))) (br 147 (br 140 (k 5 9 0x505852f4acad68997f7d5d4cd16aa0db4a0a9f3d) (k 7 14 0x159544524993654226e3791e45a86b2644f2aad74c4a926cab34f132576926caa2b52ae254b134692254b14c94929448b8663aaf593c93d52c952fdb34109e89e2e9625fe2702a08659f46d234f254d372c4509ae9bd3d412dad1a494134553132aeb0ea09a2b32d6ada76abcdeb33515d50692348aea6a9ea85a51168d5554153eb2069aeaaa9e9f5412d5b331)) (k 6 14 0x504bdc64aeb1f250a1234ab458c22c64a366823996a4f4953ecc498a9439956658b55db5caea9e1128b53e628ca4acd)))))
(br 141
(br 160 (br 132 (k 5 9 0x1b15d53916d62696ba949ac8bd5fd74ac963551895b6ea58a974d) (br 107 (k 6 10 0x14632ca327e3c3b162dbb1e55996771466592755a7c2934b645594693d645594c949588b15eacc55d733f8ce399466595753) (k 7 14 0x5b4b6b2b7163ca5ad3494e49baaf5d1b22352506c455696a2d4ea245535889295b6916599525593657a2b24aa346cab2a5af4fa312b6a6d0f312ae526765b58fb1a9eacaa6a514b2c749598ab2c6b3db95555d3e52d3d2c58e52f5a234bd3753d2929ccb732d1949c78a4a872d5f56d2ca58f333d5d555b88265225ee34a5d5cb531eba564b152ea727))) (br 94 (k 7 13 0xa12fcb51ae5fd3450a123e96a485715654d468609b284dc5955348a2cca31526697659a84a7a4a5361290a34d3ad16a424cd244d74689092266a354d2288499a6ba4e8d34e6caea4aa794a5a96353d9a848cb6ba4f53091335164ca129296ab12629399a5654d5252d1af39466ba4c8a49b33135ccda789135d6a2f6a9b0a674d752e92b9ada8cce4a6cc4a4b1662a9e98cee1365) (br 88 (br 178 (k 4 7 0x1214b490de539264668c79ca4ea3a7709142b5) (k 7 15 0x52a632d4857516b3d494cd42498a9e669ae9294f4c9a208d42cc477262a1495474e54b4ee134d171968374d284dc5499d84ee134d508d7244a54c5093be244e49552e9a90a7a9294f49ccd968a5424ef7d27298a7a54e4b59)) (br 82 (k 6 11 0x17d5b4cd4f448ada6e8acde5214c89eced274c56a0632348b559469155e9e4e6136529e0914085b3151d374e6124c9a34d) (k 6 15 0x2b2c4cc5214e4dd364a94954f24a9cb34d7050afd4b484d93366292a8e9b89ba8c6d1fe730927296a42d111ab8aca4f52116655977596b9374861250d394f64e99)))))
(br 155
(br 144 (k 5 11 0x66a62a7af4a4d6424e992d73abe94f2d57a66d945aa13750af55d5abe9535e9bb35165a7a6b3d) (k 7 14 0x2f4b12d4a52ba9589f5d96a529a2588d1aca9b1324acd5049c8b5988a4d94b2e4452481b2dd682555492b3392645cd6f4e6b26c6eb41ae85a91669966bd564b12caac9b29da93419e89daaedcaa44cde4bda7a9dd2430f656057370ed6ada765ad3babd666b272ae5349dcd75a171aea3555294bdd373626b592f54d3349595651ac713a9939554abd3535588a8aaf351574eeb25fd74a8d368309))
(br 99
(br 88 (k 6 10 0x12b20c244a53350925876b3109509a25996a69a2c314d157a12214af489094959aab0a12b5256694abb) (br 160 (k 4 9 0x5297b314e409f4cab5365292a27c9c2ed4709) (br 94 (k 6 12 0x113028532a7a129b34e26425766691426e26278ba9e9064599a19a84a84ad51866a84dd5d9a442484d3d36519769f) (br 154 (k 6 13 0x314a11d4b5132899163aa6c4c8ea9117934626ac91328e9ea52bd310ba90947091365295e98a123307917556519769f0529027913ca350ae62b531a4aae42a3f53) (k 6 15 0x1392bc4c9e9a454d7334672a5a928ca4e7d2429f2449c93e90abd090bca645f65b4f2d4d10819ca4298a9f09b2a945e4d153e268494f34498c254b4d)))))
(br 85
(br 169 (k 6 11 0xa5142335a6cc94fb6a576524ea0e3c44cd787965939a6a0a4c44cd73361e6993912735296aaacf4193d245071a16ef65adccc993556539504b64d54128e96cb) (br 183 (k 6 11 0x89a128d15c4ad4b652129391a992cb590c4c4e5a578426da48c84a1e3c84aceca24259d94af351366690a3b892b349b5084ca84832249526cdd3455eb129652e12ac94da7a4f41) (br 204 (k 6 10 0xa91463c97eaca428d11a90860d9484b16572428d9aa649e94f49d09be891425334118f5e55eb9a765096d565094b4cd286fab1095df44aefa57b2ab243e82a5) (br 211 (k 5 10 0x3350962e9ab8e24a5212d6b173515eb992d1dcafbeac49cae696a4f41) (br 218 (k 6 12 0x1210852bca1b28b6a4266a1365be9254f6b2b11a6958bf0e66b95ea34685b6fa8dc49651366ba64ae6bc84b13832db654f9094c563350234aecaa51094c61e96a725d8a5c25316997963cb316e4f41) (br 225 (k 6 8 0x66b174d29449e7628d5e96cd45da4e284af312d7df66a9f13649d5e49e7696ac449e7649d9649e5b41) (br 190 (k 7 15 0x4843293e908c695a8c66a2c2c702235433149ba5aba294af2c5095499b0f15e4ed477b2d22956a908c6426f6bb052509b2db45727c90e266a5894a27cb11c8b13297963cb316e832714984a5a2c6262249526cc55799ad3) (k 6 13 0xa14eccb2825ec8b4ae1229f6532e4249abc205892db659a94a5893b63e830f2722b93d2ff124d5622136d2c49aa869ea6244a128ca4448902c1a96ca0e6b35e58f2965ba0c9c6692618d5e2c702d3))))))))
(br 71 (k 7 14 0x8b045967274854f4d99a29ea0af612bb176338e74b0b55dc4c4b66a284b32b4992d43f96a8d5e8abc2682d30b548662aca9e53e26a32f61664399cd744e96b78fe4ac8752cd7ab80fe9b5190e90c254f17acd698a0a6ad344e4f53) (k 7 14 0x2929b0b74b0b6d3149a5af6ada8c2ce928b1a651a4c599477314b5bd7b56d4669b64506131f1573664ea7856ade12668b12952106eaf4b74d8e7093354f09b215625b96aadb5d4643c9352c4dc9e262c689a9e6ba8c7f1579aa969ca832765a04698cd35eae424cd212d7a590935e1e93a26424d726aa5c9d9665)))))))
(br 105 (k 7 14 0x14b2964894b4d9565dd655b0bdaccad89257491624668a4885396a409f49b245421fcbb2d4915e85ec3d0b1305994f134ad324569244d4528632af112bca8aa4cc49093258848af55724c90922af568851cc95abc87484ab90a792c56624d7f09) (br 101 (k 7 14 0x731fc8b2ec43c8b2ecaf51e96b3122579778305fc9d319da8e87a4a17b4b8cdcd5b126c19672b046d2e322d4af22a8ca8b3b59d5f4ac8cd1e1e3f8c7abeb52b284c3cbf939192fd771316aa097e4294b51d6f4ad16ab8ff53) (k 7 13 0x19d24f4531caf21e6395eab2825597e9b1274951f5faaaa0a6e559452f71555e32a1a42bb2325a956b9aaa2f745485155d859c64b524cab1664d95650d1c5aa429bb4ebb9565faee964848cd2d5563852d2657ad45796aa10a4a6d43372fe4e16c6b9ac7b22aa2cec30696d5cac2f4afa59459d8af95acc50a7657aae1f13)))))))
(br 106
(br 105
(br 136
(k 7 15 0x4895ad98b92655d2cbf2c426d7e3e8bf578912244e8faa489244a846cad46caf50e174bd2b563311e4284b529cb14395f52cb15595e21caf19695ab699afcb15b8afafc792c647271422c64ab2a2aa28a1244b12d3453485164b5914240d7565665155e4f2284b111a50a9e9251d1748e32cd15e3f89fa97312d65ac9ebe57533a386cd153555c57557b4b52ccaf26ccc452d7d5c68a9accd2b8ba4713)
(br 139
(br 137 (k 7 15 0x6c9773726e5dcd52b15e5f8bfc9b0f2124695d8c9ad742ee4291a57571354855e1ef3e4853748e9eaf8a15557f4b16f52e6aa294750e6215643abcd99ba570914e638a15f85dd5cfe1ed6b1bc122469eca726d021c8bb9a956334decb0c2aead55f332668ca622f2aac8531a385ca32a117e6b3f) (br 132 (k 7 15 0x5da5c912645db26a2a9655d6266ab4469328312e5598e8929a669572bd5a950795c976162b92ed5e6390e9b5544d702cb8afaa8af5da9c29c99a1e964ce4266b2ca0a8e9ba6a335152466647c9ad0537a58a0a8b314de365151550656bf) (br 102 (k 6 15 0x12350d2b4cd6d5151522a5753d3293151429b484568f315dd8f5154f2052350921beae44c6668da4a5a62acca8a5f572892e28a9719e9e49ea8b19) (k 7 15 0x9aafb4b48c4dd4147ca3a33254d6969584f574bb99d145ad7d47e96a9a46486362427d5355d2ceab8ee578b24947d50a873da2937135a2a7f4b54d1b48f0227a8ca429ad16ee2c53d28a8723e2cafeda23e50aaf45b1ae45f90e4a962215224cc572ec5a922569424cd7abf1744cd7a2e95aa6ac495050d95254d57aa6c8443a9b3d5c93d2547d1694da1ca2ad25aae51225487245b331))))
(br 160
(k 7 14 0x1274c509212a2a9f4724a10e58ae4792654993a8a21eb952662848b157aac8ca3ea2a8e51531426a62ad4595ab6a1adc4cd721493667a489ac79172952c4bf9383f8b15caf54d2ae6215f4b13656ac456a54a6afe1323)
(br 163
(br 145 (k 6 11 0x9ea42b923290b34a7a4aa59552934d99cc45795d5c95d4a8aaabc8f15cab24d3611a3cd355d568bd5fc24aba968797f13) (k 7 15 0x54d5b4cc2ae96a1a668794b2fe328aa570923e95d1417b0922515a5a8695a933121e5156f4cd0fb593f23caf558cb2fd5bc18af32c6615eab1969f9562e8cd831fa9227e7f2fc9632d492b8af116cb524de15e9fa1e8723cbf524f713))
(br 145 (br 91 (k 6 11 0xd921e90a66b91215450f4cd1f5cd3c3c9b24cd73271722b52a58abc4ccf2a4a4292a32cd1212fd726c96309) (br 95 (br 49 (k 5 9 0x43c2bcb99aa4e958b99bc242859a5c8bb57ccc6695f25) (br 73 (k 3 5 0x84a62bd13384d3475) (k 7 15 0x42492a7a99b1ebb86914d1947c7f3793d63d3315a479bc66bd1370df495ee5411e6f5ee0c3d86b149348a68c9bd7a3f24a4c5378486f99933425131fd348ca4a7506b10d971fd1f5e9274af2a2d7063a92c4ce9a1f8ea57))) (br 99 (k 5 7 0x9528498a6c2792a58abc2ac934a96265c2421ab63f865c3caf13) (k 7 15 0xbd2e4852845747c5998c50972930b11426598c8999ab3166b3b1e138a68c93cf618d2b558b949abc24d7a4e96a2e49b5791f1325cabcb15989b659bc5d8572ed1f598bb2265892a259768f89c5892a13897772ac359624a956b7a3e6f579dc558ae2ccc64986f32c2ac6fb389c50acc7757a367f262668b92f4cd0ee3fb2a55acccb84884a446d3664e11e57c24af8c637d3e4297)))) (br 91 (k 5 10 0x48963534cd490b143abea49e4ada66959534ce4ea2ae4a4a87311223c9725f9630910e95962af) (k 7 15 0x539bd0f23caf17a65a9257296ad93f99a568710943e56a184c9625c942a723c7f2ed5b89d7c8ca9eb9a7e2e487878cb5785dab713afe3c3790e5251e57843c4d4bafe0ca791e57a1e4ad4f56d4b50ebf771212c4a72fe4e4847f2c4a72fd72484b152e12645190d24cd56a4c9c56c9b32d734f23345166b3c245164e9ba568acc50f53)))))))
(br 107
(br 141
(br 145 (k 6 15 0x17a4696a5985aa6efe49c9731d562dd276589b464b7d7a7c5f136659566f1964da4e2189e63e3c6392e4196e3995618cb72ad774f09f4da329396e3990631d565dafc998b7559970f) (k 4 6 0x2d4425414d976bf2874b))
(br 137
(br 145 (k 6 8 0x1777b58d571095798f4b1114c6ba4d52f50e1252cbb32cab5a9a3270cb2ae6aa6a622d25ad767b0f) (k 7 14 0x4452f49c22ebe2be934bcbb93afc2bebf54d119395f31aaca1da4af943524b5ac69fd553d97aa64fcb7a7f35a38aca8f3322b3f515579d933888af266ab13a57956bb8bc6417f2746493a335f5dd56a993550c486333d197338b855a7e99cd68e15e4fabe9fcd5319dd2c15ecb23c9321e5e46435aee97a355353556ab84990e55cd6770f))
(br 101
(br 145 (k 6 13 0x57e4e791ac1fcab2bcbb99b34c0ac6b4cbc1773366d45570af93d2c9385d978f266c244693193aa25b86b4be6b0f262566661438d2137d9a8c4a6b4f4cd179e93345e9b21) (k 7 14 0x4cccc3ca8497093cce5e9ea42b557c1262d8ded78c755cbca2a8eb0c5d11999474eec614755ccea7190932ae5e1272f9d827cbd219ac3ca9a8e13a66c64998d62e4bd498af0f2324e91a2ba4eb50af46aae5e1ac8710e55cbe762bd7309b3790e4f9573354e2f4b))
(br 93 (br 145 (br 144 (k 5 8 0xa4aaf7d1325a956bd334bea929899b652673d29e99aaf4d) (k 6 15 0x50499344b526a8c91a5357e259112ba2e5a9175b8a7c65272dd573316a53d1f4bcbf2d4ab99d4499d5c3b9568b8f74b0951e47fbd91f2f58e4c541b4a96524a6dcd1f9996b09)) (k 6 11 0x11f4bd2545c8ba4eb516b4122e889175fccc5babeab04ea1cab9796e26693a7ebdcbc5fa7b359d89ea8a5595e5ea23338bc649996a3d93b5588fccd631ce2f4b1565aa7743)) (br 145 (br 77 (k 5 9 0x11f446667324e7f132af16ac725c938b62549128499578af6392eab) (br 73 (k 5 12 0x5b4b98e57d2d3b09ec845b63c772cc5998e4e4ce324696eab) (k 7 15 0x2bc87a4e7b1274655e87a664663ea38f649caf4b0b7878b799cec998574cc2ce662b93325f2ead91e4e87850c3b53d5b4ee1ec990c90a1e5724e8cccc336666b318879cc6749c2cccd93a8e972bd1a13a35c3c35abd6eab))) (k 6 12 0x2849b14947ca197a8f4b25ea3ad424c728a97aab14b2ae5ea9a3f0f25e8aa1e8faaf4136a5647e43d1f4554d516e6297199acec55a322c68311))))))
(br 101
(br 145
(br 147 (br 158 (k 6 10 0x2d50f2bcbf2aaa0a928c9415f96abd0c763cb399921a78b9a096aab0a1556ba56cbba78bd5ad7c2cca52e5425596a4b8632ad5e99) (k 7 14 0x14f42511545315245599a5eccc525a35fa96b3a233b1532fd4bc6d044ee325568290df4a08bdaaabf751558c9672fc54d7e97d5682204b998db45b4ad8496d5cab22d4ad224d1284b9559493450912250a825c9a2ab3186b2964b9e4aac844fc4d32265092e57a2cebf9dcd4545599a899d24d95562226655afd4b3355998a835d)) (br 141 (k 5 9 0x19a2fccdb6b4ab714a9099a8d19a46e5c66973192322fccd98a8f5f) (br 135 (k 6 9 0x4ec97a427f262a0aa28d09da7cfe4698f5f212a7a7653d3b528c71fc9f8995e1fd73352c6528a0d8e126685cb369e4f4cd9d95eb7) (br 132 (k 6 11 0x4ac8645b276f1414d6de2fd13ae99ac710a66ccc97a3e3f8ca5793e4cd6f5f96abb04da2c674cd7e558de3b84d977354655f4b14b9a89ad2c97a6ac72bc7e2fcaf55d4b4d756336ba97) (k 7 12 0x4f55f4f0b9a6a7a537129acc42ee6aa4a8e98a56afc4c34a925ca328bb342fd722e4b71fca597eaf9d93d27ab72e5892b25cd45490f2a4c449ec842c7555d53d5097319668bb27a92abacaa9b511552bca52ed7e9e99a5cdb66333)))))
(br 139
(k 7 12 0x2830927f3b1195052f8499a16139cfe7773212a2cac9d8b7b9c6ca091b31d7e2dd6a2774b55cc78cd4c2ed7e9e8d927a52d3da2c654a13da2c655e2dd195c94116f4be6a4dd2cab28aaac66121e4b7234a114550973196690950663331314d942559874bcab2aabf9a93f2aebe2aaa2abea3a7f35057c8542a292135cf53b1895c6aa9aa7ab08b8d5561abccc336aaafa9e84cbe3313)
(br 136
(br 137 (k 5 8 0x1f67e5acc48ccbd2b09f2ad7e15eaba59458cc9c8ca5f33) (br 102 (k 5 7 0xd2388f240d2c194a1ac8f30f2a214f3352e8abeaeb19) (br 87 (k 5 6 0x13f2f2ac5a8d252d338c933465568709d4bc6f99956bf) (br 77 (k 5 10 0x11650a1e76a38de4f9574b07f2ec8b9da6652a8a3775368ca5a3298cce4ebf) (br 82 (k 5 11 0x87aaa4ee339d232879331bca73457f6d068c9d3f4cd63a4af26c955ac9593668b8d) (br 147 (br 62 (k 2 2 0x2d50f) (k 6 15 0x15b4ad5358c3cccda96644ed2b54d335fe24d9276b3853976a8b2f3bb9ab62748d298933185f97a55a325a9b34ba994bb18b53656613b2f682bf1b2b529644aad1999a5687)) (k 2 2 0x52d33)))))))
(br 157
(br 154 (k 7 13 0x44d1f099c9d094feb29ea6215d5fb0e55cce268fd5449d7e16793a2692afd4f99aaea2893906bf53caf4c499c4d6b4b28a12e9f4fc46abe9654d7e52d7b2d55725f0664d87604b55ec99af65ad2c5dd16262aa59cce7b1924e95933257835f85cc65274c696233339e8a71fc772ccab0d6558c6af10a2cd318aa7e270f) (k 7 12 0x55431b731573358e4e95a3e5462b41141b6b66d293d586f658d33a8abe4f509455455ee4f0f24abdabe495155564f4b226a98bd43d09455252ef3d59965505492c8755053d57ca0c9565508a52bd1333466a275faaa3f19))
(br 141
(k 0 0 0x0)
(br 160
(k 6 15 0x8ca4a98a928f927466e6c1cbd4717a43d454251955b062da5267a1565b5beab274248fd165ea3a633324e51d3f6669763212a7a8b5b109516668ca4a8fd4c60d6eafaa6a3a5f2b)
(br 163
(k 5 9 0x5554f5154b2633556c9aa97531338c899224b96249f96d2e666a2c65499ac4d2b)
(br 166
(k 4 5 0x15697d2ca5d544cd5644d339796f0f)
(br 169 (k 6 12 0x4253f9a8cd4d667550bd57d835f821c8d49a665398f2724ebf978c72349fc9c9718f2f55d2c516662665cc9d4f3348fc265e2969fcd62719) (br 91 (k 5 8 0x515772be5f0f05ca1266c645597b0f9782f63287cbeb333) (br 175 (k 5 10 0x16360c59916499764fd0f13306599274bcbb2fe269f24e14f0f1fd2f89ae6ab56c4d65f2b) (br 149 (k 3 3 0x11a52e6b2f) (br 153 (k 6 11 0x4650f0a7cf54919b554d6322ab19b49272fd192ae9628b6b6cd831d4932f4ab87cbc8784997a55c3d6917a5f9574b0bd508ab2f566334bdaac665f59) (br 173 (k 2 2 0x5cd63) (br 151 (k 6 15 0x14f2d6a7a8b552aa9ea8b0f24e49c8ca4eabb984e97ab6a9e438aa3891a8cdcd26264bdd98a7a9335467074b11949e9763) (k 4 8 0x14b08d2bc8360e970f29652d6763ee659c9d3f))))))))))))))))
(br 141 (k 5 10 0xbd284d91a25f8bf4da1226d9a1fcbf3457657d6687c8d13) (br 137 (br 139 (k 5 8 0xbf29c5fb12919fd6d1424a97e6895b1909f8ca465a91948cae4cd4b2bd569b17e4f956bb) (br 151 (k 5 8 0x459bc48d19458d1ada4c43e6e9192343e4e1a26b5cc88ab632ab4ac34556bb) (br 145 (k 6 14 0x55a564d9776f0992d6d6d1a9e68c9d6958c989319aa235d55c49d56d397aa6d2c6894d5fc242b95d49cbf499670f) (br 85 (k 6 15 0x46406f2fc5727ed62feef4b15f0f0d737319374d845b265dcdcbf15d773f9454fd4b8ccd4878ff4d) (k 4 7 0x264bf2f54d9aa4c2d4999aa9a9b))))) (k 7 12 0x3349b88aacb715f26d35222b755cac24e66d2c66a2cb724e66a12ab19a57cad672f45c84a4e5799a57c994592733696958a12fcd10a193a94285624652a4657eaf07f49d1950962cd166998b65797b09558bf2842964e57acd262125ae0d4d57c990bf9389598a1266aad3723084cbe66889338b9362fcb72ad196685f9a3271624c926b28bf26e3e12a90a5ead2fdb22ad7b0933646bb))))))
(br 94
(br 145
(br 136 (k 7 14 0x1412c4ab54c99cdc4388f275372457e58a5b27156af2de55a6e4e54d496a6bb96658b349ca5a4b6ee589569bc4c0f64fa8d2f2c6622ecb1938a5a7d4d4b4b14be264b59ac70bf27c7b5052f5593144d2725eabb78b5a63332954f44cc6a6727a989394abf28d133358ecb0b169a26598b11ed4124b2f27d53558b1334bf44d8ed7) (br 107 (k 6 12 0x51d5b31c67d5ebfcccc0ad647cbf2dea626d8e52d6b5c899abd4f55b4c31da713266cb11aa098e55aec438de5b95619cd60ce9b3d89b4197f2ad8f53da621d8f1ecab31e8f5d86394a9f65d971b) (br 105 (k 7 14 0x46d335ac5d85891a9b5644dd9458acaacae67215e489b25cd35599997726e3731131177599c8b9b1aba2e6aea593115f59998bf8db34aba36a5d3ca6a6e63919484a1d355d4d44dc093548519b58a0a96a68dca09356bcb977090695dcb15c95d4266e1fcaf558b152d8f13) (k 7 14 0xcd31eb7c4c4da8c25d1f5c94628d3e29e9356d6f47d8e31e663159757e36cb12ea7a364fa6613f1328cb13358e47aac55abc27e364b8659572128ccd63adc4f8b11094f963131425b8f655b358e57aeca9aae5c95655d534ba361335053662a6b31135a6c248fa323fb34a5c4d8ebf))))
(br 151
(br 107 (br 89 (k 0 0 0x0) (br 101 (k 5 7 0x31d532aca9a26a097224d136393331c9344d7717) (k 6 15 0x9984451f4193a63ccc99d0daf23f4b57e2ebb09cd854b5da22a9cecb906ea329d8d688cce2e2671743e26ab))) (k 7 15 0x1564899a4cd3f8bc4d4b16384a9e294c589a4e1566ea6f133e99abb29652d5b5194f6aea6bd8b6b7a56458b93345b99976638b931cbb2bf091baa6cce2644c93a2666d857d2968c9bb53194999134b8872754687aac93a564b62666b1e22cb))
(br 157
(k 7 14 0xbf53d3f19c7f1ba8d956bb177131414e9724e6a624abf47e968a84ea8c51aacb919a679f84e926a3afc7729c9f998a5a2a126bf20e669d2e5162a48d65c6edecb73163647d3f27d1b5db2c5d8cd16a52ca0cfc66c9d036117e8c96a4fd4b19b3349d035324e10d7b49d2e334a551a1eab65c4537)
(br 154
(br 139 (br 101 (k 6 12 0x5cadf0917649b5c8488d11a6fa593e5fabe2e44fb1e7e1465ccfe8f1356c4fa7e6b93f27e2627e133317e98a3f2b) (br 107 (k 6 10 0x11952d41444a0ab284aee53d6f135552ed3fa585dac686d30c757e969f9334fcc75584995e63d2d334fd761ecc7265a713) (br 110 (k 5 12 0x26d42459765295cab24c4b89e5da7c9cd958f13) (br 95 (k 4 7 0x2aa9b9a713084b1e26c52ad31) (k 7 15 0x558de5c9a5651429f8c850c66aa58a6e5ac4c2ac9931c15cb163ab6269895e5dc8cd9489a627b14b32942b150572d30ab8983f8b931e7eaf95f1329689d3cb798e9bc2495cc5a634d765bb1427c692c626c1))))) (k 6 8 0x139a9c4ca59532beab51e2644d79524c798b2c54912162ab2de4e2d658abeab89b4c21cb1699766594731c9fd4e2654c9f2de86d7))
(br 139
(br 105
(br 137 (k 7 15 0x52d37a6a8f39424b0959aac8519131aac445366684a228ca6e95df4556ee557137529a88b32be9552c58eb0db44de72aa9774de32566635d051264466fa81686ee31f125deb24dd5958cf451d439c9314aeae17f39a593950d2b4c6124de7f65) (br 102 (br 136 (k 3 5 0x50aad254dd19) (br 190 (k 5 9 0x2aa84ad6bf13a57a242af55606729ea32a92d61c47b4ea6e8d956a129695b02d6ad6b9) (k 7 13 0x5b94f5bd3f556b3532d637837554bbacddc1943d1457221c9750ac4b58b1a3846aa6a1224b12e6b25beb4554a12ab59466a60f46b1c48926d55285620dcbb556efa11394de9a2ad3746eaa8a92b92aee8ce54a9ad6b19532aca6ae666a195f2b2bf53e378916e284d78d9562b2a19b898a7a95a87690f49ca857365))) (br 132 (k 6 12 0x4855d4c54d28e2ad37a5ac68da56a99374c4a9a632bc08dc5a54b57d379ea628ca436b2728aa3e8cad698a424f5394c498cde9a2374724d532dc814de824d1434ccfe57a3ebb) (br 107 (k 7 14 0x9f997314951f0ab9cb27211414fe4a27a5da8f5f2fd4f4fe4251d255f54153e3f4b5ac2c577b08b1b791f4fea62c58e5c89e96e90abd57330b710a6596e4f0be7e2dcbb31cfe16f6f379214cc99cc57f1b2668f94d5f64343) (k 7 12 0x1372b44f543a6afaa092b52d2117f1b17f3324a8ca436b26e99a3290cfeb2b92a69b8b5926a18d95628d8e534a1595371424feb369505722e4fa54d372ad2b46c4dd42b4a82b943855a7b5312e54c6c54ccd21488b92fca0cad5f31)))))
(br 107 (k 6 11 0x2de3fa0d632ac98d0c6e8dd13f4155ccca19565bcaf52d1f4445b2ae66bb266499724853d3358e5d86f13c9f4ce36cb2861965dce63215e5da7eacc64a99e9214f45fd351199a6313) (br 95 (br 101 (k 5 7 0x99946bbb345ba3309256afcc44598e9ea66958a957e6313) (k 5 15 0x4cd21aa921316969b829d634d926c59573952d3f565374ce331309ba8331424cd4d98b1b)) (br 93 (k 5 10 0x13f47c9f46c9094646e9ea59625284fb75372acb2c662666b1caf) (br 91 (k 4 6 0x51c6ccd1094c6669599acb) (br 87 (k 2 3 0x5596313) (k 6 15 0x4cd2b6ea622ae6e5a89b53d5b50cab52d115653f4dd338cc4c90ab2a59625197266c6caf842ae49b23489aa55644d414256a33453d4b9ca8e9fc4c84cce324ad3346dbacb)))))))
(k 7 15 0x1f49b294a344ea69317e4192e87a7c98adc4c61e4c65654d339392d49d3328e26ab12655822c6f4392eab2de4e21ca33e9530bf2c47fa9a4c43962ab4d95e2cccb196ab266488ee418fa9291e59add9a11e3795e58dac9cabaaad1e26d3048c9d7e518a4c9d398999a69858a265914a892265291966d4d56334bb50cd3af96ec70872dca9aacc76997665858b4cbba19334b626d7))))))
(br 91
(br 145
(br 136 (k 7 11 0x24e87122cd4bc99a1eab24e5592f530ad4e4579372d9896712aad4b45d95f2f2c64e254752944cc839ca043ca928ca44b166b1c87956bf25a196bf2c47d939272b55e2c4d11569b8b192ccd5143c43ebb274b59ad30af5052f999a6878b39389b1a69ca4eab32ea6d7) (k 7 15 0x266ab62d5309daee9e4d95647c6c4ad1b5188fc249b335762bccd55b1c2368d295355192655afc589320feb7ce4bf1dc935445f8b921ccd53c99afc6d21b29214cd5e234996ca3ed3109b7b0e2be425d89cc84cd638bf2e56f15ebf97eab54cc7999412de6f27cbf57e36cb))
(br 151
(k 7 15 0x88aec95accb908cc24b9234cd13b31eaaa28462e506a51428faaa5fd34a29baaacd6662333331ea6958a29577324cb310fa29159d8dd4664e4b59b3328a21e66d16776311fb0ade22f3360d575b267534ae22cb26647a2223d454194527686d79434c556b9abe4ecab05cdcca08de1accd57aae671754d964cd66d7)
(br 157 (k 7 15 0xbf17ea7aacdd0a5073a093d355fa3e28227afc9f8d92e2375960ccd9f89eccccd57b2c4189d2d92e55aed2b176b38ca4cc496326ea1f5960ca292e8c8974e90f57d1915c6966d566e91957ea6cd24e09d45ccc93cf93327927334fe4b8a9a8a731fe7e58545878a91fd2743d56bf65c4537) (br 154 (k 6 11 0x24e5595e98b4cc72ec5fb2c69d0c2fcb160cc793cac212a2b2e66162d7162a0ae5090b16b8b1a28cb2fe13336982bda66898b09057a3ed3a08c79bd14a298262cc4bf32e5717) (br 136 (br 149 (k 6 12 0x334af11754c8baa6874c56314f776695ed31562c4af335a65dc9cbba6293afc54eb221d539395e4c57e594ab31c6ed4d9acb) (k 7 12 0x26cab156d71ae93a861779998b5c6a6cd266d72bef61235335c92b34af2f635acea9b1f33ad81ccd7a9b342a59a6b2bc3da823355935d31a9ab6871ba50a8d56d315619b176998eafaecac92715669a3296a1e661ba96d348760cab45c98a2a9ca4e466666ed4d9a1775151f99b3499c9c9695369cc57ecb)) (br 101 (k 6 10 0x47d9a6b95ed32b298936bf2664cd5b54d2bac95526cb94257e4ce7b412b221d4d998af958a0ccd2b9ea429917318e365cd1927a5fd0666a5) (br 105 (br 88 (k 6 14 0x23645a56b9424d70938d98ea2a7290a6eb1aa6336576515a1ecbb6b84d0f6a0a752b5ca84bd84e99b335d94195c7c9ba3e1d95947e66a0976284d137656af) (k 6 15 0x8fc24d7334af0b935e3655b36958bb4acb96c86cc2545d58d7c793d4dd632c72bb28a38f8ac91a9ecad5e2bc8d3ad04a991aa0aca364de4cdae48a3e15695a4ca147d725049ecad5e99)) (k 5 8 0x6bb6463c7cb29656b8d7b99266cc6c5088d6cafc4c9632b))))))))
(br 105 (br 139 (k 7 11 0x18a8d634a096a509365fa74a693a56923312b2aaa621465acdcb695ec79c85a66e63ac34d9984e95b374fd39177334d68b1329abcaea2df4d54eb254eda2a6abce559b2851ce55708b1527254d36629293757c79125645426898a692a559a2b34a9851b368a515235d8af5598ed7) (k 7 14 0x9b11a6eb5c256a9cc4688de4594ecd2da6ec4cd743d1c31cd7b594735cde35c5e26ccd35d8f5fc2fa989b3351335c6b8bebe62d4356d2b54d47879133f8226a721cc735ebe3f99c6693689ab4a32f8d14c4d727254b149b2855eab19a44cd1335412d5319c931a58cd35e6657cafd564e35c66a2693aae5b23)) (k 7 12 0x6899aab3045586ed04cd8b8a685e9790eab51676bb16a6693349dba266b5aad3b96c4c96a725da4e4cd27a9c8c5582658a3faac55a8e4635ccd5d831556cd294af0af55c9e562565dc5c9aa9693aaaab4bcbf2d42d36b55b06a6aef2d16f2ee9693c8e26c7))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, false), (135, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3.main
