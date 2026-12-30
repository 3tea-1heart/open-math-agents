import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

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
    ClosedState 115 238 (0xc00042000000000000000000000000000, 0x2fffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0xc00040800000000000000000000000000, 0x2fffba200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 108
(br 92
(br 90
(br 83 (k 5 8 0x1265197d132437d0a2208e289a2c274a3a0cec3d88122ce246546a1) (br 95 (k 6 12 0x90943a0c9d9514348e4f8b14193e0434e4eab91627c5d3557687ddc90a936d0ba6099648d3f50cd324d5b2ee4f63282b4a928ca72485399f9771d2d643c9a9f9773b29313) (br 63 (k 6 12 0x1be4e91acc8b13baf8de91a8c37a469b08dace82a4c3c59b4cbb139526ae0a2b324c3e95240b54aea7239b04a3a092743cbb2789514c9b1371d3da7d2b) (br 59 (k 5 9 0x49caba269393c5f2ec93c7d0f07393a16389369f) (br 55 (k 5 11 0x5b563859268f89ecfe3a9da8c8f92669a6c4db2c4589b3c88b268a343e7e9f) (br 51 (k 4 6 0x11f4fd0f24e388535488b4da7d13) (br 47 (k 5 8 0x1c49332c9b49d231464da1ad324e28d524d8e29f) (k 6 11 0x14645996939664dc7c2eeae28cbb9f9361ccbb93a7d0f1a6aba4e2cca19f97628cbb49e3e26e1e09aa32ec519373f43d274f93c47d63518a34fa7e4597669a1e57))))))))
(br 139
(br 137 (k 4 5 0x31cd323a9bcfc8594e699532d) (br 157 (k 3 4 0x1aab746543) (br 142 (k 5 11 0x25aa1a6eb694b9ed04c1434a189d869829ece4575419fa7a435672cb439cc64a1ab29badb21) (br 167 (k 6 12 0x284a506f268f252a8d3f0a3274a55bb4c1e4a11bd4639a3c5cc8369a4c56d43a08ae6aa9ccb13948e326996ec7) (br 177 (k 5 9 0x6f31c7f2873f11950d465b97631f1e9fa3c5493abf) (k 6 15 0xa2d050b3541225494ab722c93143a2a9cbf2f8bf47d3fc0e7c28b4b4dc9bd6d1b51ae6435a691a1c698d3a2a46a1e2c3798e3fa3e60d73465434797f770425b94ea690a6a8e36d))))))
(br 83
(br 160 (k 6 10 0xbd2744753d4289da688b6ad3c21445b569f9129e9393f2974549d6e53c2fc9f2653e765d0ba3c92224cfa4ea7c5e93ab0a022f63339) (br 144 (k 6 10 0x54d7931643937595b469b16439371d126a59a651559bcc9cacada5b5498ee54439362dca193dac9fa6e93a5b4f) (br 128 (k 4 8 0x9ea9a9cc6d2d4549cadb1925a4ea2b1f) (br 156 (k 5 8 0x5e8ca52dc41a8b259d84204b78ea5a21a81428855293aa1) (k 6 11 0x1490d521a8aa16b3912564ae93810853554238de489a4e3565a4dd1f23aa2a272da4dc45c6936922a49ca6cb515acd844dee2237710ba42a44a19e915a48a1a2ac319)))))
(br 69
(br 181
(k 5 11 0x46d0f44d15142a19829ead29d96d644cb50e831d464a19425b9261fd4a4ec851f)
(br 174 (k 5 9 0xa2a971d25b0f25b1345487a9280a73232028aa5b1f0bd43672a5a2b19) (br 188 (k 5 12 0x19490db463af49eb4c1a7395150f8ea9614a4d1f49d8da2a4ee3e23a5e93b75355399098341) (br 195 (k 5 7 0x2de87c751f26f4521e8fcec24d8e42d6e1e53f4f) (br 202 (k 4 6 0x86ce51f2032d4ec96a7341) (br 209 (k 6 10 0x484399969ca331d21e8fcecb0d1421d424f896d2c855bcf248d2147cc1c08832854a43d2d46d1f47a274f) (br 216 (k 5 11 0x11f22a87a3f3b236b7946639a6b1aae4de424750d9ca5b4f) (br 223 (k 5 11 0x8cc75815b4a9d1487cec5e95348cd326a8654d431b94a1ccbd214f226c7347a274f) (k 6 11 0xbd0e4511aa609a496a3a8697a6127a87a42969f44851f31c9fc08f289914a793746d3bc5921465424ed6f53e86466ce5153b8fd0447e3a9d85b95285dcc85d8c932429ca16d32429694b2344e9fcd)))))))))
(br 160
(br 62 (br 106 (k 3 5 0x1769f27aa134cbd) (k 6 13 0x54db55d2f429f3d464a22944550a02ba8bd4b5b561430cf501d8924ae97a28401404bd24d849eb2aaea8a49f0a4f6322a6f24f4a280861404812f53db095dba974488c29089ea954285)) (br 41 (k 5 6 0x26c952949f09aa11672c88727d661351d2754215d1e6f) (br 34 (k 4 7 0x5e934465498e93a5e99434ab73d) (br 27 (k 5 12 0x26cb716e3ca94a109d26d6e2172758d6f55d3f52cc7b387f2dcc726ccb8791d275426f) (br 20 (k 4 6 0x4f9343d17448af45493a3052a489426f) (br 13 (k 5 8 0x2f4a91e4950872dda6a504d1a52a52a7c1449aa10794d8814a93e4e91d275426f) (k 6 15 0x3297a9b2541e52a41a7c168ba5e8b7175a6a505126a842749fb384dadcbf1069f8f8a92749b28d1e08508797482a90e4c11a50e95274b727d663555d4b4510cb1d275426f)))))))
(br 181
(k 6 15 0x685495850121e1dc936993624e9fa1e3b8a6b734c9332c9b3f8d326d1e2dc9b638b732cc726cc34f)
(br 167
(br 48
(k 3 5 0x27e478e69f13e7d)
(br 41 (k 6 10 0x2163fa8cb332c35696b0adc8f31c529429f21a2e93a5bd0b2695352d0b4ee7e1fcc73ca2642d1e6f) (br 34 (k 5 9 0x811f4509364d276791a634d664993687cfc49936c7122aba7d13) (br 27 (k 6 12 0x248663a8ee3f8be50a8ccb09315d0b519366589b3f9bc8e90b37aca48d432b9aab711e23c335b936c7) (br 20 (k 4 7 0x90a7371084392c290a0359202108822898269) (br 13 (k 6 10 0xa326ca52a44d94ac191e4f16e438e4439945194a4e9265993663af4378be599363f96e63b4c1bc9e9f) (br 6 (k 6 11 0x419c4812443311c48a025116c2da84651466989d2549b27c9a638a326cd3276b731e7e8995344d1b43c5b31d1e6f) (br 62 (k 5 10 0xa31c450acc57354cb1218eaca4fcae6aadc9ba5a8f31c9f98e87a4eab8d5b6851285229f) (k 6 13 0x4349d10b476729d9352d1669da5a791664d9a65b93e63cfd132168fa5a8f09d509668691e48d3b8fd741375a20559c0a2642d1f7910b27cc79fb024b51e31e2795)))))))))
(k 5 9 0x18128b01584939234de3a8aa02a2ac31914556702b0a5b49))))))))
(br 142
(br 134 (br 72 (k 3 4 0x2fcc9304b3) (k 6 16 0xb59763cad46145d4f087224bb5aacc21d6a4293a50a9ca8b025d8f28c8c240a42232acb0ad0b54a319e71508a7c9d1b4850a2d5124691e24285242714e9927d)) (br 140 (k 6 12 0x12e5dcfcc734d3907d26d6b2733ad8b12baaa223ce249c5f44c9b6a8a8a824db568a14244a949b9ca9c509453e87d5268223cd553827f51524e25098289b556ab318e29e4ecb) (br 80 (br 188 (k 4 6 0x1515c5454e46ad0450d515f96621d4f49) (br 194 (k 3 4 0x505391415994f49) (br 200 (k 4 5 0x29cb516ab5a2e49e833d) (k 6 14 0x51712acb4ac6d4565604acdc5392e2c4d04268717148518e45a36d53e8ada835d514ca2d4b8d3d419ed24214d53e8d54e76a14f512a3494e67ba92e22174f0d53ead6939d)))) (k 5 9 0x5248114f45cb39fa1ea2d446ad0426cb3a88e230922608d55145ac85712469289))))
(br 137
(br 101 (k 5 11 0x5085f983595467a8cc9c8b10e538b51a57f1b2928ac3c5f9823494ac7) (br 89 (k 6 16 0x80a8a50ac288a4e8ca46969454452da7901446f22232746ed67d14260a22b5095404a14390b2ec9b47a648d90e3f92e5d9a652922a7) (br 95 (k 6 12 0x524fa509aa6097b5d274bb088aa3274ad2d3e95d2852249d2b4b5390d536a725b17151444faa1a9235542b5) (k 6 14 0x33cd531ca92744799e649425a82b91ac7354d333c93aa288a5ac90febb2364ead4fa16a8d1ed4a31cb54d8aab165091ec722522a7))))
(br 147
(br 82 (k 4 8 0x8d1f54f19224950c753a84284918d93ab3) (br 72 (k 6 11 0x2c288ab2a0941b59f434c8324ca15f99e2a6d52158e5ba9caca228c90b1eed6a089f214872dcd353acc649526097a99) (br 62 (k 6 11 0xbb1fc8ca1ab307159a549ba4246521388b52f4b753a6c6498e5da845456144559aeb0e56486c4521b58aec650d4f56a2a4bd2752d4f4a1a0afc50912b69454861a5067acb) (br 83 (k 5 9 0x14334eaa43a5449a86698d343c641689b2ac3441966a11a6a19425f) (k 6 12 0x4399eb5264c727cb72a45b869b550b438c1348e611254a1c9528b610e260ac33d2856aa08194cb86a1c71284434a143a5532b314226c4dc35612833d2856abf)))))
(br 82 (br 167 (k 4 7 0xb6aae2de76cb2f4499a6a72324a942b3) (br 172 (k 4 5 0x9da9c67a1e44b2c4c94eb3) (br 177 (k 3 4 0x13e87b2c5a932b3) (br 182 (k 3 4 0x22495404b3) (br 187 (k 4 6 0x5b98e87b2c69a9c4c94eb3) (k 6 11 0x4fb2c4cacca714e699669b09f65893538a759cec50a928c9432ce022847d22501525199de7ca49428ca02285199de5427d0f6588f2d5662ccd353e2c3e92a8086d1f54381)))))) (k 5 9 0x16a5b952cb2f454c9348e1e9f8bd63afc4dc9d87a8a9f946b311f519374aea649a86a7))))))
(br 136
(br 128
(br 107 (k 5 9 0x16e55966bd514458c78bb3451aca4c56527d2da2aa663b048ca46d5) (br 137 (k 6 11 0xc4cd53b22f314acbd8cd63ce495863a56cd155599cd7450cd321e735726e9da6a91d442ecc79ba766989f54e6aab9695253998d144c95a5e9372ad532d) (br 102 (k 6 12 0x12d464558cf5698e659ba32cc72994b464c730d3c9c93bb59195151faea2c31d42388ee3e923479366e997170a9a85824e92d4ed1f54d6663b7c3ca3227d19488a793e8f27552a7) (br 152 (br 67 (k 4 5 0x1534dd453544a95a5396691) (k 6 15 0x1bf3b53c54cc75e8df608a9568896aa6c2b4b332d5237d826a891aa479488dc5e90448912569826f9aa4b1826a95453b2abca2e6f97c4e9aa569a435682bca9e8b9be731965e9767d)) (k 4 9 0x1463f94ebd2ccb71bebf28a37d569bb04d5)))))
(br 138
(k 6 10 0x254ad3742fcb337d22608b364cc4569ba98ac23e8ad224992a4c948c9c539966095a2b692b0848a9d176eb34d7)
(br 103
(br 107 (k 4 5 0x8f156246bb47a845da1ec1) (br 137 (k 4 7 0x1ec9cabb652735b2729ad444f8cdb2d152d) (k 6 11 0x56a1e5fdbd1f166918571ec9f505222cc913495b1bb23398c9204a917a4e95a6ea44fb2718334cb358c3fd0c53cac4fc8e4e9b0a13daca2ccad3493e2b50229cb3648b354982cd)))
(br 143 (br 107 (k 6 13 0x143939469fc65692f3490fe99132c4a7e49d3f8ca92611326b182750b52664eb7aae1cd0f9f9468921a639aabb) (br 102 (k 5 8 0xc12dcdd14254ab44ead66facc869ba75292989a6434c7938792a486a668a90a9c539826e966bb) (br 147 (br 67 (k 4 7 0x32cbf29c608a74988643d0639d4ca2a1ab3) (k 6 16 0xdd649328c952912325489144d145e6a6c1af631ed695cc44493a64af2410894892c44a624a8a726d4224d966e954224dd6997c6f8ad639a4265263c93a54912731325496d2b4bd434dd489f4bb)) (k 5 8 0xb32b4b0c3c2f58d9fcc44febaa0a2e6f8a0d4d2398d1521)))) (k 6 10 0x1bb232cca89815667296c4c3135159627451394b57989cec8b84fa847921a99538993055a59b3456a1a4a8dd11e55d6d421a4d5448d560b5d31)))))
(br 128
(br 92
(br 83
(br 157 (k 4 10 0x30e278ce48c6d574fc7f2325489f3faeca3) (br 137 (k 5 8 0x8c936c722c27c8f265423baec27d528cc6c8ca629aa5ad3) (br 152 (k 4 9 0x34d4b4853950d2d272a0caca0c542ee8717) (k 6 13 0x2eecf8be43c7cb617c873b94227243b4cbf31d264b4934dd1419b654288cb353d275422dd435e8bd11687499375914390a6e4de3619aa18c88cabaa2cfd358fa5b4f))))
(br 139
(br 95 (k 4 7 0xc755d1548463cfcd31a71b) (br 91 (k 5 9 0xc74fcd310b5e8ee50a3e9d9fc50a76659d432e82c488a32e169d) (br 107 (k 4 5 0x55d0cbba83352c690c650b) (k 6 13 0x11f23c23d4665d5d3f46c8f889aca9347ca12ad1ebb34c8d9a66f262378be8f855aed1b479dc69976299362ad1e7f26e1fef224cbb26f1626c7f508a12f51e988cd4c63ec7))))
(br 160
(br 140 (k 4 6 0x31aad1f44ee7e9adb49aa729baf53d) (br 138 (k 4 5 0x2873b58d5915aba9ab31) (br 143 (k 6 12 0x14b859525b87326da6af92b54d5d9ad144d68b7709929a96e25699f9796a66b4f29a34e96a9cc457636a29769fa973b) (k 5 8 0x5eab29dcac3f95231c9ca767f2769d5b9654e5574b54569c6c9ba7a9aa5b0b))))
(br 167
(br 55
(k 6 13 0x1a49f3544c521a9921b289b4f9aa932a64f9aa1ae6927cd53fefc90a46570d22b8cb6aaa76f0b72a61e2dda7831235ad3b87aaea593b8d89b2dc7f69c7c8ca26919238f9970b)
(br 76
(k 6 15 0x63c4fa9687a5a830ea5693a1f296b2afe2911e568fa330fe5b8a3859aa3d1125193a3fa16498d527cca4728a9ca5a5113e5b04eb1e934794654d776396ed313eab17aa1)
(br 48 (k 5 10 0x46d5752c54c3cd313ec71223f913bdadeb1aae4e58e6989f34d533561e8b) (br 41 (k 5 9 0x1212432324287cc52d26248531ba8b724b624b6c24852d429aa7d) (br 34 (k 4 5 0xd315ac71564991227d3a8b) (br 27 (k 4 10 0x3f9ae6598e6942cd52969f98e5711e63a4c9d) (br 20 (k 5 9 0x4c521124908a9c49749da6a96d84ad2165ba14d511e13b4b43d3e3549d5b849a7d8e8b) (br 13 (k 6 13 0x87ade51ac6a598e9f99434a166a8e451adebfa62a598e1e6da4f0c73f9264eaf48798f830fe4396e6aa16d3) (br 6 (k 5 12 0x13e3e9fc6ac7d0b146698bc3910c69934459565710b3ea4c5e94a9d) (k 6 10 0x1314852d3133911b44d9a5e95a4ede4beada668a527d3a96e54a9aca4f4cd2753e6ad7491a3e48d3f55d4b9a9374f68a2cb3f51d454d537909454f6621a4852b65a7d))))))))))
(br 76
(br 181 (k 5 13 0x23d1f43c26ccb2cd0e6f1dc7f25b6344d3b12d43d1539ac64d91b89a3ec72368cb5cb7) (br 195 (k 5 8 0x6b9a46bade3fd4cb727cd507f0ff213e97a5693b79) (br 202 (k 5 7 0x2f56d0fe7d176ad16e9d0489f49da289d9ca5b5d) (br 209 (k 5 8 0x2dc8f0fa4ea7d1f3030f33ac28ca1d4529fcfa1fd7a2ed5a2dd3b79) (br 216 (k 4 10 0xa2e044930591665894e5190fa5e85dd155b79) (br 223 (k 6 10 0x28a9dcb58d5b4518febd176ad16e9d28e46515197354b626b683faf41d2ec7d276b247ca1a2a775d) (k 6 14 0x13b2728c83d3f912bd0752d27d4d0d24f9743f8920c9227d16e9d33ac28ca28b81124b6c84fa28c7f5e8bb568b74ede432afa27eba4d5215f45ba335d3e93b184895e93a2755bcd)))))))
(br 55
(br 188 (k 4 7 0x51496ab29aa72a28cd2f4ad276d68b) (br 69 (k 6 12 0x4dd434ed1f153b790f49a3e6ad749ba768f88f47ebbcd1a6a196f21e931fd1faeefc9d9a6a191947ebbb10d5b7891dbcfe49a3e85e8c8fa76a1849ce4d5aee5427d26b794326cfe8fa1787) (k 4 9 0x9b8bab0cf51f2269da969fcd52d514d5)))
(br 188
(k 5 10 0xc4b6242ac32d5649ad1427d656265aac91348d4b4b66a46e72a28a1c851b47ed68b)
(br 195
(k 6 10 0x242bf43d1f2ca47eee35c7da98cd2747d4f9aa5dd533546e48d1f232a29f5392295313a3ea7cd52984ea7cd513e4e9f4c35d)
(br 174 (br 48 (k 4 7 0x1454d5154b51f464b0a2a9aa8aaca327d) (br 41 (k 5 7 0x11b4648da9687c8c27d659dadb2d2368a96196a32a29aa7d) (br 34 (k 5 10 0x48d374fd2b26e95d1515464465453ecd491d3539) (br 27 (k 4 8 0x21e7b287535951f25a8aa329aab2a29f4d5) (br 20 (k 5 9 0x21ea5cd51510ab0cb519514d5156498f634aca232cd1f49d4f9aa8b) (br 13 (k 5 8 0xae3ed4d890af770ba5950aba965459a4a699a4e9753ea7cd5) (k 6 10 0x312d890ab0cf49da964ed1f9fcd4c4892d890ab0cb5452468fa2ad5159515133d91b48d1fa995f2fd1fb291f4b48cb347d0d29d4f9aa8b))))))) (k 3 5 0x8f63c96afca9c3d1f))))))))))
(br 107
(br 139 (k 5 9 0x2ac8fadebb1fc558ce39cfc48d7a5297e5d956c714231d82a313b485235b9734ee864e6171b) (br 160 (k 5 9 0x295391e49523e2dcb35ea6498a748da6a8fa3298a848ca2add22a8ca62d5) (br 167 (k 6 16 0x1316a90247af49d26ccd236cb33c15c935e93ac709155e369fa7c8d93a6097727d8ea5132a308b5e98e67aac4b53b4e636264d5878812667eb7) (br 174 (k 6 13 0x4ed3547c5097aa4a732d07a5e93a559426e9aa9926a8fa5a2469ea5a2e87ac12f4d54c94c9ca5a2f4ab35532611565b8c727cbf2acb7459bc91a6a2665a7d) (k 5 6 0x48487cd489a3690ce455cb48da5a47d3243d1b31cde4b4fb6b)))))
(br 102
(br 83
(br 84 (k 4 8 0x237894dc3da16a9a6ec48fe3926371) (k 6 12 0xa1ce5491896e673192764388d214a1295766585dc848c9165d96c7f5e93123cd356a2431e322f4ad449c42ccb63f942790d553e92c48a2166b2625598c91291))
(br 89
(k 5 10 0x4b5191199ba1e8a91b9c94552d3f43e622848532e424c63e2a65adf)
(br 111
(k 6 15 0x11a85a3256a7c97274d308756a6ca51124ea8c27d5a4daa45495a28536ab11956b1c528e69892d569535598ecb)
(br 139
(k 6 12 0x304a91163f9564b8ab6390ea112e890a32ac97232bb232c750a3c28cc750a6c18f39485428fa76dd29eafa3ecb)
(br 174
(k 6 13 0x7f33d825e98e5d8bd2ecc7464c2a12244f9563098e5da3c31cab50a6c4667295b7450936479126ea327d)
(br 62
(k 4 8 0x48d3b4c52d5692d659bb4f)
(br 167 (br 48 (k 4 9 0xad0692a51956a3c8926c96b2cdd) (br 41 (k 4 7 0x28ccf2accb31cb716edd) (br 34 (k 4 6 0xab31c1a53a67ab4dd262cb) (br 27 (k 4 5 0xc70ae67ab491a769cb74cb) (br 20 (k 4 7 0xc131cb715731d9e45912ad16ecb) (br 13 (k 5 9 0x2acc70d331cd667ab48915a9b25a98b2c9fa7646e72dd) (k 6 12 0x2acc70d322cc73595342d9ead17a891525598e56a6c9ca3e91a5a98a96cb26e9da72dd0c12f4c7508ab31d1e2853622c9d569bb7919e4e98e2048b2a49d569ba4b5960d))))))) (k 3 4 0x4b53147d3b))))))))
(br 137
(br 83 (br 72 (k 2 3 0xd333cb3) (br 77 (k 3 6 0xd54fcbd33c4cb1cd3) (k 6 10 0x2a4ad2f4508cb548c75e9f4548ee205aa1b4c75e9045087d4e57a112638e27d2655a4b142265395e92a549544c9425488731d395e97c638fea48e228632284f21fd1242c7b2ad32a5))) (br 139 (k 5 9 0x9cb1c53d8ea2d8cb1abeada86df34c26ca59cd5c31e73510d5989815cd3b9a9732f66f3f) (br 111 (k 6 14 0x12d2b53e4992e285364ed2d59b04d534c528851cc872955a304a929566bb04da7c995694a5db1c24e628c88c9533b4de3696afc60e76a7aaecb) (br 167 (k 5 9 0x5293e2856756b1cd50c756b4ccf2368798ecb2369a8ad96a46c1) (br 76 (k 6 10 0x304bd2a4b32ec549a631cd35e9665dde45997a6998e5de8c5991b6e8c72ecb3aee545d95a274a52ecad6388f4fda71bd2f8718e659676b) (k 5 12 0x2fcd332cc71361aaa111c8f5f9962cc9f2ec9531ca1274a2b74d53e8cb31c67996639f4df5d))))))
(br 152
(br 72
(k 5 11 0xc111737d5a4a942599a45f97a59a2456982790695693a509aa5ed2437d7e5b97aa9)
(br 67 (k 5 10 0x892a46aa6e58e4296a568789fd4cd52ce3e8ba469b) (br 62 (k 3 3 0x2a42e952a5) (br 57 (k 4 5 0x69d3c8ad0517115486a6df) (br 52 (k 5 8 0xbf4ec6798e6595b4f0d331d37172764556d4853da9a86df1375494a3c94341) (br 47 (k 4 7 0x2b4bd224c12a49ca923c98244952a5) (br 42 (k 3 5 0x18ea518ebd304d5) (br 37 (k 4 6 0x9b32c6a94b1714a6a982df11250a9d41) (k 6 13 0x15a53d3d3b0bd2b4719ca922485b9a6ad284b33c8791bf3960887af51223e8bd153754a6c294ad9c8e2248f21e48ba9f39608a2a6e9b548dc29512294f217a9b5491753d8241)))))))))
(br 82 (br 167 (k 4 6 0x5496ecb13ea9b1cc117a5b9833b) (br 172 (k 5 9 0x4f5394d50f504b5a832b464ab9971713e8b939a0aa73b) (br 177 (k 4 8 0x9da648c8bf9dd051715f2a5438da168aa2edf) (br 182 (k 5 8 0x13ebba831b282ab54ca491254ac22dc59aed32a698345) (br 187 (k 4 7 0x47cdf2fd0f1323092146d396f8c753a2f45) (br 192 (k 4 7 0x16b37ca72575327d1708db7ea64fa2f3b) (k 6 12 0x22e47d2da093e4aea6730df264e63194649966306a68712ba9a8659a6c4f961233454de822d6b3a9aabc6d61c4853afcbcaf4c1a9cec8caae659198f8992a65a2344996651a87411be9f54e778b))))))) (k 5 9 0x2ac518fe53af4b32dc6f9babf117a29175590f9bb0495a46d5)))))))
(br 100
(br 152
(br 111 (k 6 13 0x28ebb17b152471f0912949ba187747da650d1f34ef633d1547ee61374364cd3b5893a4d492f4a126ea64651f9d8a9a773d17b150b6cf89a9c54d2344d9e5389d8a9534ed235be3ecb) (br 139 (k 4 6 0xbb47c355731533c44d2b8e9136aa9ccb) (br 90 (k 6 10 0x26e86956cf47c8ea261c54a1c522a723e53a542f49315251c7d4e9b07343c7f28d9e1672743e3ecb13b5393d5d8a98d595c9e3eb9) (br 83 (k 6 14 0x4345d488fa4f57252c9c49a8669a6c8718e69c4c9fcec436ae67aa28fa962a49d294b98a8ab4646d1fcc793de4a89429d85c8ca86ce44e942d5bce548eaa69d92752d3b8faa267a8f4f) (k 3 5 0x6598f1f51c3e98ecf)))))
(br 144
(br 142 (k 4 9 0xa494286c2c86d1c50b3c85b1add1bb511bb15) (br 147 (k 5 11 0x29c99675912731923f0d08ccfca6d0d358f93f52cb553d2b4e50d85a2ab915353ccb53a46dd) (k 6 11 0xac90eb932c8a9655348ad659a21ed6a719a6ac5cdf22f632d45597a8598259896a8ea1a329ac7c509395393f0b4dd734f)))
(br 140 (br 138 (k 4 7 0x2a240922a709153dad5d0bd53996df) (br 147 (k 5 5 0x32d3b1be5aaec5e996cf286a8a7646cc734e7b1f) (br 141 (k 5 8 0x47e9eb193d9dae4cf2168fb342d67a5e99a6797713) (br 165 (k 4 7 0x53d63565374d49acec37d4f8e94966a7739) (k 6 12 0x10b2aaa4a3b1f26ea495350e3f3d050a9d1737e3a898bb304895247566a773916a85d8c634758fa6e9e91d2e53d9cacb5d23ea7ab289a769b8cd4ee7351))))) (br 168 (k 6 13 0x2aaa124ea7a3aac95744cf4dd0b32d4a71644f67e969f46111e6a9c4a78c253a84dd8e91d4dd231432d898a73759b49) (br 156 (k 6 11 0x1274546e88f5c84ac2c53cf4cf38d8421b0b4f4868aabb455728123a898df29e7a14aa71531737d7609d4359aa709d538a7335138b84ea9c9fa7ae4b385851a9c53946df67a84aaa1a8a9665f9bac1) (k 6 12 0x10b33c9dcf49d0d342e36a5a7e4f65b611134ee7a4b53d596c27122650d0f8ea7f9123a50d5f2773542e36a580c702cc8c254de53d96854a3b1f33e1ea129e8999b7114e6fae315))))))
(br 96
(br 103
(br 95 (k 4 9 0x98a4e4c517415745764e6f44c49e3287ad517) (br 107 (k 6 12 0x52d2755d0f296418b64668250495c3886d06f24e6bab5a2cb1ade32e965fccb486371715a6f1198d8b793a1eb5) (br 86 (k 6 13 0x12731c93a2a8999a8687126ca9988aca7327334a1cc64226d1333632df044d3731334a56fa726110b5291966a271721e439194e54a1be63a6c73294911146193d04b5) (k 5 9 0x9f08b93a6c4f98165d371d10d254a19c8a1ac9528ca9513))))
(br 133
(br 140 (k 6 11 0x11d4d46b9722ecc737ee635cb32e73a4e51d48c6fdcf1ea12724da3a49d9445cb56b95a59af431d4b4853f5c99a46ca1aecc76b8509666fcfd238ec7c35c5aae4cd8d95b48d3763a2e44dbecb) (br 144 (k 6 11 0xb328aac99a8eae45ca242d65a4c89966db4135652ec895c942599795955165c343c9122ed725461aad13fa7a825062edd) (br 168 (k 4 6 0xdd4342cd424f52a569274b61b39) (br 172 (k 6 11 0x27aa135cb32b44f4ad4b4c24cb2ab923a9eada14a32ada9ecb44f65ab68f48a90a9ec75722e56d5685dc9dbb41) (br 156 (k 6 12 0x12d334af93f5a91652d5f8b957a78a5ae9bf3d0cd0cadaaca44a7ad75092a5988ec5d4f505736125a4b465de4c232d2d9e9130d) (k 6 14 0xd749d612842550da28aa4890d52a651d0fe2974558d4f25a56c9ef253d27b29274b67a49d1d8a91b1165bc9d3f12749b1cc258d9f4553f55d27106b19674528d76b924ea2aa4376f2a7a3a4767b69))))))
(br 93
(br 111 (k 4 6 0xb32b45483498c8d56a9444d5a87) (br 76 (k 5 8 0x8691e50876898d54ab5c66a1a3343d49d0d90a32b9) (br 139 (k 6 8 0x464b76b8a9465215ca3c254a56b919485ba7f1159c939a893550e82909658cafc98a762e546a1a471f) (k 6 14 0xbf23d1f48422c7f1dc8f5c87f11e3fa2dae24c83438d70fe8f91eb921c6e519660c2b92283f91eb935ca32cca7410feb493d5467221c452cc5326e43d5c58cc2b2d1569a09475d))))
(br 138
(br 160
(br 53 (k 3 4 0x464dd2366bab499) (br 48 (k 4 8 0x6ea3b1b49cdf1729cd5cc72a70f) (br 43 (k 4 10 0x1fd728e9226b9bc6e972450fe4594ca8c5cdf) (br 38 (k 4 10 0x14a7f17298a4e8e9ae6f1144594c3fc5cdf) (br 33 (k 3 5 0x56ae419455375727f) (br 28 (k 4 6 0xa92649da5a7315a6ea3acb59539) (br 23 (k 4 5 0x14a8e9bab911d3757293) (k 6 16 0x1192e4dd0cb2355d8c92a47572116b946d5a6ea4c50e4e6ba3b6f23b5b23b472328e8d2548dd47517115724cc7c5c9321109b378a62291b459be4c91d35ca523a6e932b93f86c5c95a25))))))))
(k 6 11 0x9937c52921b59274deba21d13335bf190cd4753b8b91d6fce456848accbd20495294bf112ad6f89bcec63cae2f31))
(br 160
(br 53 (k 5 12 0xc722f262da568da4c732f223379268c743ea29ed4c98a3b732cd43) (br 48 (br 161 (k 3 4 0x6ac9c49c6cdf) (br 73 (k 6 13 0x3fa6ab91ba9910ea91be93c649da4e43c6c46e32349193c93254f4c4fd27a9b1654ed6a591dada37c308addb1e2a5193890e6f9278decc5f98fa327e2fe4e879be8de0c5f90f73) (k 4 8 0x52a7e639be939cc330e24d9be83))) (br 38 (k 5 8 0x6ba628e93652c646917e22d3e5296e2283497e93354a55aa2eb9) (br 43 (k 5 9 0x2b50d3745ca333d0b38cb46a18d250d72b4d9454d438c95351) (k 6 10 0x14b126a1c9cdf1318c9810853f5cad2434b92845cab4ddbc8e49da9635e36968a5b46932ccabd0e4e21e375ad5521cf449cadd14438cb12bc8d2b495351)))))
(br 144 (k 6 14 0x11910d1a4ddbcad2295723913151d436858d4fe3245d724d233510fea8a645a9beb49326b07f5c9426e9d45a95a599464c8cd4693e89) (br 168 (k 5 10 0x47a24a9286262a2d4d439398e51a965ad4351cb5d4e7f19) (br 140 (k 6 14 0x11b28cc70b35cd53a2a8691a634b26231e7a264b524513270df449539ecfc4c96a2db454998431c8993a7e6b0cd24e36939be75059d154356d3b2664e6f9464ed3d4d6362d5172667e7f) (k 5 9 0x2a69d889a588930d3c1fef2d4b3244ad2b5054c9c7fa9a7691b7d17)))))))))
(br 144
(br 92
(br 138
(k 6 10 0x4dd43065b36dab19354fd5950d4d93a644d6b224f59c3b4213f274c899ca845a1c8fc9c9bb5a9c50e729ba63171434dc5964f1fbcb0a476923747d2f63341)
(br 133
(br 78
(k 6 14 0x53d2349d3950c9cf345ea3abed240e61ba9674b7926a1e4449aca5099653e93854d45069a4295a38b7445d350ea39296b24d7a21947d6153361)
(br 68 (k 4 7 0x2d45d99a5ea9c8f196d714e9f) (br 58 (k 6 12 0x5652723ea4acb4f2d496a731725a93dac2c36f27d5f28b1f9692d9a8b7d154750e5651535938cd9cde45654e4354d33532a7a2f8d) (br 48 (k 6 13 0xcb2dc91a6cad27cb52ec22d26a711626ac7283273f9a620c96932d350d4e161a2ada669a693c7c8f27d777909f3f9a65d89304e4cb4d4f6527e24c8b45d8e698c734d4e294a127d778d) (br 38 (br 198 (k 3 4 0x11710a66a9cbb) (br 208 (k 4 7 0x5397c4924e9aa2c2f54e8b9165ad94cd) (k 6 10 0x13917aa129a1d0d353976331245f22e5ae4ccd139a7a8231cd38b96a2d5760ca3c97c69a2c6aa84cd53de4354adc28a12ec6a4e54145cb52ec9c90a66a9ef3b5))) (br 198 (k 4 5 0x264a72ec6690a5697765) (k 6 10 0x35c3985642a4e669fc34cfe5714f435165196aa70dd336be49e3ebb11634cfe5a87717c8b35c5a86eb5a7e7f1c87f34c5b8e4ae2f4852da9fb34a094193a72668954e2649f284508e57765)))))))
(br 143 (br 152 (k 4 8 0x171b58d2a796b534ad17) (br 147 (k 6 11 0x171a2a9ea5a7f535aca2aa6a7ad69fd94b59165aa9f4d0bd3758d516f2b293b41179375611bab0d3cb6d06a735) (br 167 (k 6 15 0x119326aba3634d835ccc2b594eb7aa65ad57a593b4151d432f2539793094d3aacb2d07d24d6fa9a8735) (k 6 12 0xa745c4d70e32ed35ed6d54d432c335bc9651a65ba6b792da52e32a99849aa768250e2f4526a2daa29fcbb276822867f4d5195a9435de2ed7)))) (k 6 12 0x5bc6c7f4fca7a8c498eed31a12758d60ed64b62e6349da0823747afada7f4d45fb4d27bc96b4fc50686cb9fd7b5b5352831949ede2c65ad3fadb4cada469ca631949ecabb))))
(br 80 (br 143 (k 6 10 0x4654926a96a56cd1baa49494669e3554fcab1652519c089952519bbb5cbc8ad435322a74550d418cc9c44a32a4a5731) (br 133 (k 6 12 0xc729cdd2cc5a91267b2c2246133c9d569765e966cd17631cbb459438b91b55c8ba79495ab5c9ca5629d4f50692868896ec749c939aab22c295a586f25653952e1a505bb27) (br 93 (k 5 13 0xbf1be14e569be4cd6c8cd1ca4d468a50c8d2de3a5464ea511e466825a8dd8bb5c4c92753a2ecd) (k 6 12 0x4745e94f59b346f88b37c8ca464e8e8a098f272b4dd47536116a38dd1c8eb79116890753c8d244e348cd454a43c23d7a55a2ca313a40ad5176b8ab2b4595be53acd9acf)))) (k 5 7 0x32cbd14e5dc9c49e3e4d97a65b34309123a9265596d52576d7)))
(br 152
(br 92 (br 138 (k 6 12 0xbd1d7126aab22f5027f04240e74ab1766998e0ff6f28ea5ae669c3cbb57d1f45dac4598e4092250cfe54d43309612b53a5d85da7d4f4128e9d9574ee8717) (br 143 (br 157 (k 3 4 0xa4aa73f14153e7f4b) (br 145 (k 4 8 0xb7d3cc755cbb52d2d0bb356af17) (br 169 (k 6 11 0x2f666b4c6bcd34669eb5856e35b527683275a426b274f682caad757069de541a2d2c5a69e46569b5a833f) (k 6 13 0x14b21e93a7e28a96b522ca3b46af95f184bb29d47a58d3c593f2929f94f4bc194bb9d04a493d4b6be8ed3c5ceaf1724e9f9768798353696b994b2ed676b)))) (br 93 (k 6 12 0x4b48ca4f6b27b4127e9da5b170a3a835f27d8f968d39ca962b64f790a5de58d2833d9687b23d42a4dbc3fa7e9c89369a325064f65) (k 6 12 0x34c50517c18a0af4cbb79175068e44c63af4770ef5718ea14ed4e32d3b29cea21ecb4ec31d7aab8ee96a76a73f96532d3b4494f14b50e4e86a3b4145c45a7e22da6639469da9d273d)))) (k 6 11 0x28a515859cd1d6509ca854e142a79fcf45e8df28d5331d4b16a3f98f2750b3c506a654d4252e8a5056b5964f1f283150a149e3e18ea889bd1696a167a2a91))
(br 140
(br 92
(br 138 (k 5 8 0x16b24453e44c0ac35d09dc7c8f35d8e27b3b5654627d2341) (br 133 (k 6 12 0x13526f4550c9bd05230c72eca1a2a833d28ab0a6b6958c9ba3ea0a6a91d2c14e30d3d6545cb5b893d1d565508bd336c2a0ce42a7454763e14f3d2257a5ad95a4a833f) (br 143 (br 147 (k 5 10 0xafcf53b584c0b4250ac345126698fe5d966b5a76a1aa741) (k 6 11 0x51d65a7a773d15359d1d50e7a2b6a3ac38da0cfc9fac29ada4a7a7e66a3b5d2765763a2ec30cfe834b27e63c87489a15093b50cd3b08a15988763d652ce8345)) (k 6 12 0x9dc6d3f34c2fd42c7871284b35057aa1a773d1423b926c7a4e2833d684895eae76f181645419ed955b04fa8541d0949b793bc691248c6ece527b2842932a124ea5d067abb))))
(br 84
(br 138 (k 3 5 0x24f515c55d14b41) (k 6 13 0x2e31326ccd2455b54417b3f48e3a6694b9d87f34ccd6a834d02a0d147319ad593891294cd8dc7c699be66a262f51f938a1244a5335418db3ca5856af67e336370b12743951286262cd4abb))
(br 72
(k 5 10 0xb30c793838cf636cf1d423ca32b59e8924c6b9670b19a5aa9c498ea3fa2a2cd4e99)
(br 68
(br 80 (br 168 (k 3 5 0x66aeccf47ca7) (br 184 (k 4 9 0x66ce59924fb10fe491b58d2d4a3) (br 216 (k 4 10 0x237354dd3b4f5635745d99e9ece48fcfd27) (br 224 (k 5 9 0x1755bd4b5752717a3695a66ce43115a3696a610cdd0ab279) (k 6 16 0x9fa6b4724e9ca6acf24e9fa6b1f0b39ca6a9f9470b272334971cc550c46114e79a291f19e8f94f45cf94524b1a4fd1b16653d158d3f8bd1f51d434992b56a51e84a2856d15596955d3c8d549f33d1))))) (k 5 8 0xcd32c5d9962b4a55a984bd0b0a3652a1b1f5a9c481))
(br 64 (k 6 10 0x1f49b1765e90a9d996a509321576d711f3f8ea1465696b1f498bfa26d75d8a526d1311651b5d9e0792d62644e8631906a51aa4c9f54ea1) (br 60 (k 6 15 0x1845122a7119e5d95a5396f25ca3574df11d85d8c6ba3e9dd2c89c6c50e3f2717abe8da56896f229ccb2b4c224c6baeccf17aa7b28eaa1) (br 56 (k 6 13 0x45422652a9d8e5b9665ad44939af4123613d3eaa31347463a9463b354e2d4a33a8639168ec7ca34991335d1b858d744d1d19a63c9d9ea1) (br 80 (br 83 (k 5 8 0x17a99214fb130853ec745598e4787f31d0a4ca940733935499bc867b1c93aecb3a88c2cd) (k 6 11 0x49cdf28d3f46c2b4b35297f23d4915a5ac4dae23ed72cd9abb176329d46f8d74598e518a511e39b5d769311e638c7476c6519bea5a7e1963ab5ccd8dc2c2cb614e57a31d4a668a32d55acf)) (k 6 9 0xbb354b508f538fe5d92629c95374c229cd72ccdd354b520d44545794545d96a61528a53e93617aa4aec9342daf41)))))))))
(br 138 (k 5 7 0x20559b0966a711db0c5c50d3559ef29b84d96e69c76c341) (br 133 (br 160 (k 5 10 0x5a8bd4b4c253977791790963a96d848eed432d5786a7565) (br 176 (k 5 10 0x27cb32be4cde59505ddbd1e3fb3ebfabe9fc5c49d355eafa524cb8e99b4f) (k 6 11 0x22e5aa9f3d29eb2d2434b424cde457cbdbc9ad4fd134d527a796a5e53d8bdc44e89945d4f9ea921a499bce0423d4e5a9ae29e47de4d7c0845a9e4d09ab2af4cd509574b4cb2861a81))) (br 158 (k 6 9 0x605711a76110d2cee2146bd24ebb31d4224e4c96ea1204939c6c2a70a24cab257ca7b62c0e24aea9f5916a8b9a5429d) (k 6 12 0x5251d4dd354b51744d0d1172e23496a8b933792754214f5b604a11a68b934895850250d5f4d55b49e8250c81504d316aaec9ecabb))))))))))))
  · exact (br 137
(br 139
(br 159 (k 6 10 0x14b1cd5b1fc4e98e2634531c9d5e9355b55150c439fd62465aabb0f6b69222ed622c53ea30d14051ab6a869e9012febb8c8c6ab) (br 150 (k 4 6 0x31c9eb64b917256a7b3919e6cc4531) (br 165 (k 6 10 0x13d217392729ea6b9f23c13cbd28e7228b199ea6acf05299e595615ec6672464b93763a4d67b6f4ad5f) (br 168 (k 4 6 0x19f45274979776f25eadadec724642e7363) (k 6 12 0x57d0c57ced2f57d5b19f69111528e64e9726ad745351d5653585939a3a5662d2f4ad8757d5b5ddbc67adea325e9186cc642ad7b9ca570ba9a76adb1c8ca86af8c74ae1763)))))
(br 104
(br 85 (k 6 11 0x1112c4cf0c746e02a399ea898c46e0248ca8a5b2f5d8bb46d9e8d2a26792d80a2b27127809265d45d354ad8a91b67c644b4bbb78af27d19ab84f99f2da59514bd2b4564f0b) (br 106 (k 5 8 0x93a331524f0122c4999e468aa8ca4ebb18eb1aaea5a028ca4f0b) (br 103 (k 5 8 0x3644ad464648d5d8ae11abb40d1493a1f5326a95a4f1b) (k 6 13 0x12351c43c5463a02a8a8e8aa4c24d8ea99730b1721cd4b2bd2749923638b931d2318e5f43caf0b99d9267f5192f48c5ca1d760af2ed8f2d49e168dac4519264ed5b52d272cd1b588c749e169f))))
(br 90
(br 133 (k 6 10 0x25a9d85ccb66aa29794e64e58d514e52797c049cad2a8b04968b1a4972d909f33cab9ca7615f6f31d4b9aa5f19) (br 85 (k 4 11 0x2442b8c83eada4aa24792649146c0480ac4b9) (br 79 (k 3 4 0x404cf2c48b) (br 55 (k 4 8 0x48d5151d3d274d51668890e5f91e41b3cb1) (k 6 10 0xd91470113a43aec2f5b22960251899235772f1465dc8c5db5412a80a1c43de5875dac43d887d4c9e95827a56a1222b13657629457a7487256a365922236d944566cf)))))
(br 76
(br 181
(k 5 11 0x32c5e95e599274ed2346daa5892750c8d55c0432cb380aa2c120293a37191b311)
(br 86
(k 0 0 0x0)
(br 195
(k 5 8 0x80976589aa932025d8b3589ab232decfb1e1bd5eafc2c80a22ab)
(br 202 (k 6 12 0x10b246a4a5e8da5a48d1b4b55d9caa3011015e9aa58b04a88c758d5152e17191631107d509ba5e962d9) (br 209 (k 6 14 0xa38b32ecc791a5e4f9566ac042ae02b2a75511b96160260a22a8ac45760217339588dd6082be6a97dbcc752d638cc2c809ba5e962d9) (br 216 (br 108 (k 4 7 0x85b1c9d23c5d966bd46cb1) (k 6 16 0x2ae488a52ad730b23240aec5dd442e491a5ea3e7d1b18ebbe15b92057a6e9aa57d4b012162e602a8ac485ab2a8962c116311)) (br 223 (k 6 14 0x9ca769ea3a95abf5727255d4428f199ca6a95dbc57afeafadf2d0d985abf2746d0f1825ca22404d92ec4bd3d8ca926ca0296a4f0b5e93e2e511559ab5d) (br 174 (k 5 10 0x2cccd2ecc12e5110b3809b248c875d897a971985af485a7c8ca0288aac91a9ad5) (br 136 (k 3 4 0x2bf273652d) (k 6 16 0x42c9d24649e6a87a9aa2a3696c056956480b23492162f4b980ac551272404892e65a9eab2a8b0423d6f27cab9c93d645518e94b9aa3693c64609015e962d9))))))))))
(br 88
(k 0 0 0x0)
(br 174
(br 55 (k 5 11 0xab614815e99e49dab012029122a2acd580a92404a59cae5111725e99ed9) (br 48 (k 5 11 0x2350b558cd4f99e455236ac048099f191aac14442e48f5297ad9) (br 41 (k 6 11 0x2fccb33cbd3344e9aa1a4591c4815ec042f4cd80a442acd580a922ee72b914a6ab0467c44859760fe8b528bf2f59ed9) (br 34 (k 5 7 0x913649d18e8d8d95c93abd17a48901525395caac49d4948e02d5) (br 27 (k 5 8 0x2bf3b4bd232025993b0b1225ca22ab2224a9b25e93acf12748e02d5) (br 20 (k 5 13 0x525395e97266826af53e6792748dab0109f5c99e52c646ab048099f1107d5299ed9) (br 13 (k 6 11 0x1716045e9ab010d5809a5511c48cad2296728122a354ab808e2b919f1114a6ab04444c152893294b32757ad9) (k 6 11 0x2f4284815e93a49dab0114a5e840af603390d580a9227672b94444e85da0511528a15c8a52cd7ad910b142bb8c885c64bb3558242cab13b51d1b5ea7c93b560288849abc9d12685a95b28b))))))))
(k 5 7 0x871b28aa8e932028cc2c4ea1688b544bd0f5c92726a97c648d8093aab)))))))
(br 133
(br 104
(br 141
(k 6 16 0x31a7ccf354568ad39adc1fccd31cb52248d5292253d3253d421fd3e53cc791acc5c89f5b9aa1326f0fc15d4a6a96e7f27d668311e9192367aec2866a484a1a0a4e27c91a3ca1966cf96a76ab)
(br 147
(k 6 11 0x19b354ac5e4b1595994c890adcab156b12ed7215667d94ae9d44dacd044bcaaadb414d5a94c93b506f25054f4d6b3510fa468da669414d55b55d514ee5a90c04172a52dd263993b418b733d76d9)
(br 138
(br 99 (k 3 5 0x1568ea4d83156b3) (br 93 (k 3 3 0xab156b911ed5) (br 63 (k 2 2 0x354b3) (k 6 16 0x16f126418d924e96c1966af67c57e4c6796e5993c5b29667256731354ee97875ec958e76313b4ad5f57))))
(br 165 (br 99 (k 5 13 0x27d5f499672d45d1d4651f1265d9572309390a46bbcbc96cd53b) (br 93 (k 5 7 0x17b505572d4d9246a3a5ea0a6a2876f584d54356f21) (k 6 13 0x20d5348c932cc50edac0aeea78ab50e8254e6a19eab3548f1670d47e5a8b0af194cf2c4d55993c1ab43459265b12648c932cd5e6729a24d6396a861172d8ea2e8ca3e9192d5266a73))) (br 99 (k 5 9 0x16655c8d171561574996cacb7ac72f14a55aaf410b396cd53b) (br 171 (k 5 9 0x21a408b3cb52b4edaa67aec66895abccf5daac2ee862992641aa68b) (br 177 (k 6 12 0x5bc7357408e86a4c815896e6794791aba48ea2bb21aada9ea992197a762be568fa32ae92f4eea28b) (k 6 11 0x1474d52b4eca98a55986f4992d26a969cc3d3355626a8cd0d2f4184711da1a5eab12197a2e835daba28686a2eafab72d47d35242afcbea36f))))))))
(br 96
(br 90
(k 6 13 0x9b23ca12e4356028ca1a4ac8c458ce3f92e57a47431014d9124a91f9ea32509727315e2dce66a96f2e61eac75713f1b1732725d16832b426d1b5298e578e667b2c6a93eb3)
(br 139
(k 6 13 0x2d936cdd8c4b6c6bda0c58d069332c2e4d5a1aa629926338e64dd2c3993b47d064ed2bc1895d148f354b9a1aec678c6a98e627c3fa6d06659771b047a94b1498e64d8bd26c931cd96c7)
(br 76
(k 6 13 0x12a90c351928432cc7a090d4767290ae49ea5b010af24d1627a5646d66b727c89065226325096f46cc7809babd020a561a448b6de545809bab1232969194349540642d5)
(br 69
(br 181
(k 5 9 0x3654a5e99f4113d93a5aa3a8697a3f0115746e6a8ea5f19)
(br 174 (k 5 10 0x2f42050d67abc5ea7c932cc5792a49966b721a8ca94d5) (br 188 (k 5 12 0x1b234d050108695b41585393657280a944f9365292659adca0b3cd5) (br 195 (k 5 11 0xafa798c0eab94054a9f33cb70a795ab9529025ba4c732ccd5) (br 202 (k 4 7 0x1674b23f6355d1b49c5e99f41) (br 209 (k 5 8 0x28659d2d7b22a8fd8d1b273270b9464ad4354a3657a4359f41) (br 216 (k 4 7 0x12724e2b4954354a5e99f41) (br 223 (k 5 12 0x2775749c8d84bc83b9a36a19676f5d98e10d5c92aada94cfaba4f41) (k 6 12 0x49d1b0af49e5ea3d8c451cc93135a5aaeb7a374324f532cc3fa4e579264a936598b92b5194f49ec354a464695a4d95e9194359f41)))))))))
(br 55 (k 5 10 0x1cd431b3230a54b98e11ea531d3eae9aa9311b4da0c9ea026a93eae84f9fd4b5bacc31d4acb) (k 6 12 0xaf12e2c7455da367f236371245b2c6a8a2a8da978d106294bd49977571ba5cb6423e9795e47a9526588e6c7))))))
(br 108
(br 88
(k 5 8 0x26ccf292aa9ba2152b4118e5d94153d2a5e9ba9918e4a9426e8dd435771721a50aa6b5)
(br 103 (k 6 11 0x1cd151076f12d41aa69189d598e74b15f57166a1a3e96a471b04ea1aaf6590d5997a5ac9c40a3647a465a97a20d2346d4abb) (br 94 (k 6 12 0xb393a2e9791b45d2f48e72a48a7ce56d4bc9ca97279091b31e5b0114b25cafa7ad64e6822056a2ee2f1909b24d4a5b93edd05b90a8ba088ba784f9268b31caf8b966b9) (br 79 (k 5 9 0xf665ae4b32d4850b5106b324ce6282b324cfe1cc8324d1624d5eb708b5ca46c7) (br 76 (k 5 10 0x63acc890a12549763a36bb2d4dd0fe4595e5d84f22cbb2bd2380901a487f2ecaf509bab7) (br 73 (k 4 7 0x2bd272eca119610a7f17d765791ea5) (br 70 (k 4 7 0x13a45adc972d445c7d5088348d1b52aecc7) (br 67 (k 4 7 0xb726d231374b55c48d4a47aec97) (k 6 14 0xaf2965aa369b1423facc0df4b2cd3a57a2c2048546c8f5093645aec0fe57adccb26cbb4188b2ee860f62e90a8daec8f31c9b32caf3194f918c8d054f5745cad566a5)))))))))
(br 128
(br 150 (k 6 12 0xb71626596e31d7a5c83290a3691ab10e22e4fac2a945c98ebdbca644c8ba3891b4ed279cad45fec6c5b0a9da8a2e6318e659ae5634e4b1cf64e31d458fd042457a5598e31cab5099b5d) (br 147 (br 90 (k 3 5 0x1215044cde49ece4b9) (br 160 (k 5 8 0x1995e999528bdbca6452d6455d639e8fa1f6da5eae539) (k 6 11 0x276bd37413ab95666a3357d55e729ea8b4f246b1ab213234ae2bd5e5599aa8a31ca7b36735d19354e8a56545a7a96a88b9978a7ae4a2d667b6b))) (br 144 (k 6 10 0xb0d2d4750e73172aea5aa652d572f6734f17ab6ad44d56d5aa9f232da52c24d5f632c6c9926a1aec514ab49b1e2e5ee9f2f) (br 141 (k 6 10 0x14f6054254d6351d4f658a1ae74f2cd7aa4ce45a9662d54d575418fafe1725ad4c6598c66a7343a7cec5ac65d3e7aa6a7323) (k 6 11 0x9331d435145d98e50d5719b4b2ecc79c8a59765b957399dc64a18aaa7b175054f9ccbca4a6a01f5dd8d4b9dc7c18ebd5f53d5a8b5aeab323)))))
(br 140
(br 92 (k 6 12 0x9a976b4a5f6f58c5eb1ca7ad757040cd51f4ef02a0ac24d5232d42755b4190d2c44a7a45d415e9572ed561fd6f390a52f682659565d96ab5c6c292af46e9e4d6d715) (br 72 (k 4 5 0x18e5ad257f19a5b8b32ae3699) (br 68 (k 5 7 0x40aed4b46c2d57a4f957211aa2d55da4afe5fd4945cbe45d96a1) (br 64 (k 5 7 0x2f42955acb1c44b9168316edd1a335499418e215a3aa64b545d96a1) (br 60 (k 5 8 0x71196a4ada3ac8425cc722a7117e9231efe5056b53cb545d96a1) (k 6 12 0x273410512ee7a9da829ca97510ab104656586541a93211aa16f4f22a97dad5d504c7a48be2ec9331c5fbf8498ea9918eb545d96a116e4f9aa3357a23b4918e8bb2c49dfd4271))))))
(br 88
(br 90 (k 3 3 0x2ec95176a1) (br 139 (k 5 10 0x286bb2ac2f5354e52d5d95e2ed8f2118e554dd90d0551) (br 181 (k 0 0 0x0) (br 167 (k 5 10 0x49ce649cfe24d5e8dc845ca72615454911b2dc9b2cccf2f64341) (br 55 (k 4 8 0x8911eb92c28685c99e5bc3463a7caace64341) (k 6 13 0x435352845b99aad28e11e939c9694e6469a96e2f50d2b456ce692b912d30a1a085bc89fdcae58923b49292aaa1a4fa8e9aa6486aab390735c9ba86a72371729ca92a191486a92aa9426e94e4341))))))
(br 144
(br 76 (br 92 (k 6 14 0x16e3194a47a4c570632948f499845996e09350edea5abd2746c8f5594a750c65591e5a94a890975296e5aa745a9424bcb545c8f5597945daabb) (k 5 10 0x25aa56354d1b4a7af4cd0612257aa6d54ad11d2f6f2a7a8349)) (br 72 (k 4 9 0x52423c895593e23d6e6a8c78b96ab9) (br 68 (k 5 9 0x15e52ae4cd12745ace66942bd33c57855a2c7f2bcbb5cc5c2ad72b5) (br 64 (k 5 7 0x1411e56113aa0ce4b51162acd53a88b12e7d31c578fe63c5d2635576b9) (br 60 (k 5 9 0x9cc9d1b08a93aa524eb713abd5cd040ea4ea834950ad44e52db092ab695aaa9bb17) (br 92 (k 6 12 0xcb1429315c752743186e2691e2accb52984498a53a93a6f17663996598bb558ab2843fa4e714984b98e45a953e23ca55b8a150d912757b411562bd264e8fe8d97663c5c6854a4f9aab5) (k 4 7 0x56439a0d54dd2d4a0a9f49)))))))
(k 6 12 0x28493a6a97a2a8dd3d170c22693b410932ed4253ec218e9332cbb50c5d9349d45682a51425d96a44aac49af6505172bcfeb7))))))))
(br 101
(br 108
(br 103 (k 6 10 0x9395a04730b5a58b745a2eada750d08c91ab52cd27a5d4c49d6a37a9e8bc8c2747348d6e5d9275aa2f1b) (br 79 (k 4 10 0x6392e93a84952049393aaf24eb92cc4595eb7) (k 6 12 0x2d51b2749ca4690a2a8dc64a293b5126c4ed233d92727060ce773a592643c731fd27598b359c4ea8b3bb194bad8a2973631763fa4c3fa4eb39583fc9c95d2d0f2ee462cd8351d1748e36b7)))
(br 96
(k 6 10 0x45e370124c4c97246cb980a94439162bd1b8baec2e52b528e68dc5445e02449264054a2e62a9f21a3293d24f53117a9ad649d1696918a98e68b53c6f48cb545e36cf)
(br 128
(br 141 (k 5 12 0x16328c9ea5aa08f2408e23f9736d0e6a3a4659adc596724e64653e76a0c6453e4727) (br 145 (k 6 12 0x10f4b4448e23c9022dd72272b9bc9f496dac15d4a40972a993e5596e24f3d5352151d496aa64a99562ad8e5cad517) (br 169 (k 5 8 0x5a95697c9d5713b8ca5e98a3e9089f2accf4be4f4b) (br 173 (k 3 4 0x13549cab92fb19473b) (br 177 (k 4 7 0x29ea0a432f33c1036152972a293149dab3b) (k 6 10 0x45c5593e67a8c5d9790f25cd055da5acc22b1917a712349ba5e0c55a7633d46398b72d493d75677b24e51a1e4bd2d45d2143d27a5dcc17693a58679574b59b076b))))))
(br 136 (k 5 10 0x2267687a4291c7c48c8935577512df47156cf18f15) (br 92 (k 6 10 0x2845868a938b545e62a4919a09272dd351fd1b90c7c46e82c3af252d2b5047db5aba8bc5423290c7d6f13d2f49d4abb) (br 76 (k 5 9 0x17c4f2bc7f1432346d77190fe8d953146a9ac74528293c852313e5bc6e331f) (k 6 10 0x14145ca0916225495aa2ecf236a4c7d151aa2dcab4e8ea2dcfe498578b324d174b28c5ac6d9e16acf2dd1748d1b5d88b46e2b19)))))))
(br 141
(br 85
(br 128 (k 6 11 0x4b5230bd526729094753d459694f2ee77432b62ccd6a38bd3368667a6c9f9662852d398cf5192d2f53b4588f33d76b727229f3d4e6462fd4f9dc642835327323508ee54d235e89cc8e5a2ee7727) (k 6 9 0x14117e9241a845d912b92c449e2a448bf5d8b74d52767947ac8cf8cb442fd764d519232d12c59f21))
(br 93
(br 103 (k 6 11 0xa31ccb30b31ed17a1ad6ad92b49d5b5aee647117465465ad4759d2c39935465462c50159afc28cb3688b72cd6a4d62f23) (k 6 12 0x17751c878fb5ec788760ca39f97f3b1064ed46a18c5cfcb9dad7751e3e27e8361cfe47adc2873fa58d55fc5c4ca2e5fb1e4796f23))
(br 81
(br 103 (k 6 14 0x9c93e86d054f0aea968acad2d48e8612b2d48d6e8c9199ab446e94a16e91b653a668d95f95a7d142968ada02b75b4b16cc5ca28f234a3a52a923645b4d55d47c7a26ad123ce6b5) (br 88 (k 5 9 0xd927691b4468a734f16e52a6aa9a8f4114cb508f27e9641a4717) (br 79 (k 5 8 0x13a25c853fd0c5a9a291c653508580827a7f4b4e5b21fe2a1fe3eb7) (br 76 (k 4 6 0xa15bc042f8fed913b3354b51d6f1f) (k 6 15 0x15d2d48b1195c99a8748c6cc5c096b44b56cd1c9d4052328f3b5f890a0317574d12d67e13b51d2327b65014549da7b3fa7845c061e5dd830febbb44b527ea5d1e3eb7)))))
(br 69 (k 6 13 0x13b0a193e50d6ecf47f0e4ba1e6319e7322e830c62fd3e6aa2e47c7343cbf52d9f5308d2663e5f90e6a89d3650121e49e3f3b2974713b775b9191475094b013459eb3) (br 65 (k 6 10 0xc72cc9711f4da1c3faee16c5a9627f4da7c2d4b62ee7f344431cc9959adc404d9adb2e3f90165d6668c8c56c7f80a4317) (br 89 (br 103 (k 5 8 0x365194045b4716ca027d2035d12750ad45894a4f942d1) (br 145 (k 4 6 0x809ac809b2a79627f09e4b8ff47) (k 6 11 0x5ca024c962971cc5a9a24690e4c9626aceca992e295591bd353faee1fc58a5e8e9f1b28fa021bcbf52e8e5067620214a4db654537d06d612301306ba294ad2848aa0291235a21cd32b7))) (br 145 (k 5 12 0x45d7a6698e13ebd5a9aa5f8bf43d6f01202a4a72b110f5aad6a7b641fc7da7a2ecf) (k 6 14 0xbf52c5f9826a9633b27d1717e87b3c07d6793e9da2e8f96c67c38cf8792e6316e5055d14c7d67a2e7313e51d6e29687d054f67a2f43))))))))
(br 145
(br 93
(br 139
(k 6 15 0x2d24cab25c9a26c8b937632466ba809915b55b406a37b1312e4d956519a295b406a36328a559721635f23d3b63ce451d4356e8a558ab5c9aa51d43c998f2116e4d9453559e47abe4063f4b)
(br 104
(br 147 (k 5 8 0x2fcaf202d523c499064795c47aacb728a47a1acf) (k 6 13 0x2accf96a7697d455f156ab8d523e0eeaf4531d0cab951a299f3519e9ac6406ec395f45434d5bdadc5150d469455ba334b156679aaa2a329a97b58d6f21))
(br 90 (k 5 9 0x18f011aa9ea024aa1ab1119a298ea10cf86a02d9156b9) (br 181 (k 5 9 0x445450c72e65a88a926ca322a2adc44b94668a99) (br 48 (k 6 11 0x404d92e457a5e8f963274319565bde46e4845cce54517327d891f14a5596e37ca9395149d11f2131c57c9f7e57d8f13c8f2bd1fd1831a56af28b5f23d1f2770e99) (br 76 (br 195 (k 4 11 0x63a4e5c9aaa2d7d8f13c8f1565babd1f) (br 202 (k 4 8 0x1012949d2e50d3544eadcab) (br 209 (k 4 9 0xaba4eaf63c2427f6393a6aa8b5f18e93a3d1f) (k 6 11 0x1aaa291f5f2bd2f47c5b9566a8d52dc7f13c8f172af47ef2371434d6422e672a29012e64fb1232808c76ae7223e422f3454873e18d2b31d21c98639726aa8b5f63caf4be4fbf)))) (k 3 5 0x22280a1ad91aab9)))))))
(br 85 (k 6 13 0x1352349b133274e6a2b129e68a425a8b625e6b24d2e60c2f24d5e5189923459adc9b8783ca732717e9b296d59271963c045fca380a5e58aaf47272344b5938b1346ae2dd57518d12d61ecf) (br 77 (k 5 10 0x53ca7d2c9743c52ad49931c19a4ea1b172ccb5588bf43d0d5b8d9445012a686c5d9ea3) (br 73 (k 6 9 0x21e639f46393b93b448781c50f379ed2b6395e9909f5b89a91ab133c57adda2304c72dd322034b4ed5b31e2ea3) (br 81 (br 103 (k 4 9 0x43c2cd2b5754f1f517a286b45ea74b) (br 91 (k 5 9 0x272b9545212ba9c99b450add150d2e5b253d17588d1465514c63f4b2030f) (k 6 12 0x45c5c982b51b2d106e2992b5ef7e1ec6bc38ae4386b52e2e1ae9e21ad15aac42c47f438b931cc6958b931ccd2d4f635a646893518d431fd629f))) (k 6 12 0xb121c6a94b4ad9eaf1fc9e96e4e9b20e7796fda361d4f589012d54f2c4fe2d59f0f07354c578094f58b2e1b2b553cfe52d9f271b247d4f588fec7))))))
(br 93
(br 161
(br 157 (k 6 12 0x5bc7c5c8931eda715d2ba2d8c47d2fa2d448ecb45f8feafce42c30154519504d99797e3fa3f270bf558f63fabf57) (k 6 12 0xd91a2ac932a08d1506429c847b3c99514a56ca5449e825aaba5f2228f868a8321a3a2a6cd24a09564eb74979aa55a2e938feb9))
(br 165
(br 157 (k 6 10 0x31cb726c31e7ebf8872de3e97dcc5367ebfa5f8325ebfa3eaf8579f98f6318246a6a4d84f45d6e55a8c4d49e579199790eb3) (k 6 14 0x3043d9564bd1749ac630e93198a6b716d524dd5b88e7312f5dd1760d477b16e51d7cb322e9b4d46795727))
(br 173
(br 157 (k 6 12 0x3f9b263b4a4ecfd5717ec789d9fa5f83093aacc7282639fb26c3dcc22b1f4bea24da4e5bd8c16e8b956870bc5b6949d9f8b7b1aaea3) (k 6 11 0xa2cfd875ed6e9aa4f730ab61d6ebd937931934fe82c3aba2beb74d5a22ad6a60e2ea325e5ba4f63))
(br 177
(br 157 (br 91 (k 4 7 0x13903e23b4e2bd14d50b69d) (k 6 10 0x28c4af4e63a4c498fc9f8a3af9195f95c2b95f5dd8e355471a2b12f5266324ea8a332f282ae8b3232a35a9a247d575445ccb515b5916872a28c932545196a88361d7b17)) (k 4 5 0x15f2beb9adcafc5c5b9732f))
(br 181 (br 157 (k 6 14 0x6c98f3f55c9797d62e7ec3aae8ae0c202b2cfd15559693647f49b4e63b861fc55b173f31f6e2ad8b31f260fcb7c3dcc3548b499325897a49d196dd935ee5e11f9fa5ad52e50d4550eb3) (k 4 7 0x2be5ba6a93dcc93a2b8319eb3)) (br 185 (br 157 (k 6 12 0x11f0b9364c73e8b757d514d5194cb0e126c5a1cb3689352dd2f13a5ca8c7b2acc72cd6b3f1063f8835b90e344c62f4b14bd677b06cb1a63a4cabc78b72aef22c4b92dd3a4bd6727) (k 5 12 0x46a1c5e68e9333cab27ea492a6eb6e254ddd597751f26c38a32aef6b74d527)) (br 189 (k 5 11 0x4fc8bb0655b262c45fc5cb72ad839da8c7308b344992f4b160c5ca1e769799eb3) (br 89 (k 5 13 0x8f88ad7d7f51c639fb06c995f59d8393cec9dcbc0b56a9735f59e76b7a1ccf) (k 6 11 0x51c67915a3a2f8355c3175f9fa8e21eae28f3f18d2d6ce31c9c8ca6a8aa4f57c1cec60ede2dd2f2ae7eabb260b12dcabbfb0eafcfd7710e55d5e76a3)))))))))
(br 89 (k 6 11 0xc12c4d90b1b69124c921285b29c9c468932888d1265620b150871265129d344c76cd2414ad9a08fa4caba5aa549da8e24c8751cb13fa6a2733b9386ca73410e66f22d6b344995b956b9) (k 5 12 0x1352af43057a1e632dd2768a2eaec549d2225a8a345527688a358b3d3d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3.main
