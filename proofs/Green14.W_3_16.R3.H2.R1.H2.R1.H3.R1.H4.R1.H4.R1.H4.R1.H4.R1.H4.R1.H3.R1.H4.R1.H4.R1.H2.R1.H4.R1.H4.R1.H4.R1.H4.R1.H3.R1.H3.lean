import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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
    ClosedState 115 238 (0x2400040800000000000000000000000000, 0xafffba000000000000000000000000000) ∧
    ClosedState 115 238 (0x48000000000000000000000000000, 0x26fffb2000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 140
(br 141
(k 7 12 0x55d4726f6f0a14b96625e4660a2a25cb312f23454c1272731f8c1183153028ac8cff4f0aad1d6b174b7598b942481284d191a2a60cbc48d574bd42849a260b3c2934727b6b174b7598d1678b6cf545485831f)
(br 99
(k 5 10 0x16699246a116649b0426d824bd66a7182c345cd11a315090c8d692cd3309)
(br 93 (k 6 11 0x2054514b40646b4a6459ae416ef6b4aae16689132592e68ac1344306f268a2f210cf408c248ccf909a3092120f2ad20485305a315) (br 165 (br 69 (k 6 11 0x2048488330eee9712e7b14f9ca6e9da5297a42c115e97acc4beaeb48da52643151825ac8156542cf) (br 57 (k 4 8 0x2cd5350d6714f51d2f59a2e55926af) (br 51 (k 4 7 0x41accab24c598f65592661a1297) (br 45 (k 2 3 0x17b59d17) (k 6 15 0x469064293ab32ac59a2a9314e6193b4be422cc7b26cab1856a264da9719e20466ae52e372a63b96661a2e43037a5c872dd66298d611f48d4759aae21abd6745cf6898b323d06559864f))))) (br 177 (k 5 7 0x60a4c9b13ac32ac5c923509a260a2aaf22a53c959072f0c149abd2e8b) (k 7 15 0x5a449ab294b0460b3cd1129a29a3511666099f2119f094548a8c34b8cf2428094297159134ac771235a9862d52184a569754c8496a6898793218cb186a7a5ef613655ad56b30c4ad2f09344b633d1518250a428aa12973383b26c771063192661a5cfe4e5211215c91a6094315286cf16b95a6e53d8742547a192654c84d0d0661a5d1757))))))
(br 128
(br 156 (br 167 (k 5 7 0xca5397b1b0cf90a5e94abc90d5c618c367ab727) (br 139 (k 5 8 0x4d96e4193b5d986c10cb379022e9435bb3c9da8b4d) (k 7 15 0xacd5d3713d60b5e166af23f0a2af5d2d4c36789930c26fa95cd59aecf461d564657c5f33eb72728e679232cd5b33e4f132fea59575799ebb957b7893a770d576be2be6f2916a61a4f210a9b3e4ebbade5bd97a3c6c172bd535869e8b9334b0ded0d526d72f))) (br 144 (k 5 8 0x5345eb055b16ea3acca78b35c93253e932f29e2934f97c8c869555d57a66ca49daeaa2a8f27) (br 134 (k 5 9 0x13b48ca4cbcaba7665cf432caf55e7a53d4b97a76a3aa327) (k 7 14 0x48d2f0b79dca54d286aea7629eb926e53e7759277895c45ea76aba5f2914fc592f41da67a53d2f25ea7cf69253e9b1b54416ebd2be6e9d85992356ccfc0dac304cfc0a474f253b145c948f244b22b8aaeb091bacd7455d61aeb0e8be667a2656d566a32713753e368996945d4f2654997859982ada9b3b4be3e16b59982b49bcaba4c59add59948c315f6b252c1161664cd5ca52a8ab35b33e4f45))))
(br 144
(br 134 (k 6 9 0x994a5391395365630cee2d52330d4d568aba5c53a56b33069eb9182918932cc531869e2cd4e5aac449e8e4a65e969515654d56e76d1) (br 161 (k 6 12 0x1494b5554bd2923ea7ac632cb92ac9316cd130c67a2eae58466adf553461e4bd471155c98268d5d772b) (k 7 14 0xf32b182a68abd15934e4beab247a1e3ca524254d5dd8656b925258923455395851f5c942ad212bca52273792ae93a1f4f30c28ea7ab6eb0995d54968a6aab47322a6ac2b7cb4b0cee56d12eead99ea6979968b794825d154e64661d5c96ade8fd8c5352d5c8a6b4532475452d56284aec48d0930eaeb1b1e5749)))
(br 132
(br 149 (k 6 12 0x2b4b92642bc7322cc7a4a2a2e652911125ca2a8ea927123a81149568c72dd2a25c732ccbb49d0f5c8b6d15694551d5745798f49d0ac458d57a49498aa52d1) (k 7 13 0x1370b9534c320cb39bd84a2a3b6d1964de8aa6a72a3d54177232cd5e8fb4453ccf8d8b330e2a16eb320e3e536a62ae5797663c7e5e176604d18dcde4615ab15867349246978bb28b4b55d1b43e6f4312258939aa859d85795c8588e2c0c8e92292abac72f49d594a5a313))
(br 104
(br 164 (br 141 (k 4 8 0xc72d56641a8691cdd69) (br 170 (k 0 0 0x0) (br 165 (k 3 4 0x4dd4f4bd1f) (br 168 (k 1 1 0x11f) (br 99 (k 3 5 0x97a7a94acd15) (br 171 (k 4 15 0xb7a2a57cad5353d474a52f50d3d4dc8b1fd1f) (k 4 8 0x8fa2697dee5abb5a48fa9f63))))))) (k 6 11 0x11d0bca1b2d4f50f4cb131f4dd1522a50e5a50d53aba4656d159d8b5accc32dc9348e3e2475747d2f49c9dc562615793cf496cdd3b5442dd82ada46b4d2e1a2869dc565729))
(br 96 (k 7 13 0x11f4ad1d614aba5663a8a1749596b2d47573390bd4489a3292752d5d5858923bc10ca1d4a8b9284475454a94207573370b55c8b530eb32b9ccf49b95754d3796a7655cb512a5cabc604d25b97266cb4ab98e5acee730d055e3a9699ac0ce61a475599ed456d) (k 7 12 0x8aa84bb2c481053955a54096a5094553d1758cdc16d025096b2b11758c348a887d84af2dcb538a461269717c7b48d154885a52699172a2b02a7c8c56c9b2cd3230dad5d2dc558912bcc74996ea72d56329)))))))
(br 91
(br 135
(br 128 (br 89 (k 6 12 0x94d054d11b27855c6c9d2e50a66ced2748ca0a8a9aa5a93a533715ba09a32f2ba32d655656d429593999b43) (br 145 (k 3 4 0x25b1b4a57b) (k 7 15 0x5344f22c6cad31703b92642a64d94e89924ca75e92a5096266b741268b45e4ec9ade13d4b636479728b24d0a6689ec12dec999a4dc9b2ac8f2e727335060c22da4e8b5ed1761a945592745d3760d060e74962d5951686cf))) (br 143 (k 7 15 0x3650917334d5b60d63aba37291b268982504c352636a1edc276ae9b8b9a2e3665dec46d4345997a32878f0dd48da648d36499dc909a26c8733455d51692848b7d5d61304cd1ce532b16146e124accfc85722948d932a1236dd6c98246d65688a5a771b32e52b3) (br 155 (k 7 14 0x4189959a8430cb3a4aa2ac8b2454c32cdb22cd32d12c4455b22b6a6a2ad9a0ae43455510a66e044da5668b644cb2cbd5992b5454322c50ae2a8accc36e85e996b320d9f0923a9694330e82a8b0441a5622ccb6192f32d6729) (k 7 14 0x425495c551284b13044996650481166a11bad9293211bb75658d9484a2abab1a4294a6a9ec2434d4a30b6f56d666099f419791530460dcc24d1621527b18b9196f6c329ea2c8c3654a2c5216eb4eae1a3493044299a8a94faca4697c845998267d044bd59c98a4d85216ea4709a18b4c85595245c8e26eb669b2b))))
(br 87
(br 145 (k 6 12 0x1434f50d2872f29e86c9d1f1264259669a7c26c83abcdca2a1a9b93c93a6fa35ecb1a862ac9b2ec93ab8a2a1b2f534cb4e5a72b) (br 105 (k 5 7 0x68c353d4052b127689626ca946c9a234632a4a7b15) (br 73 (k 4 8 0x304172b6994ab1ad162ae5715) (br 65 (k 7 14 0x45c27e4e97a528bcdc93c0465c7c608d15292f678cfa591f4ef6e4dd1fbd94b5bf1e18252a2ccb4f94b17284dee2e1168bb04cf93dcc5ca1aa4a028fa33a308ca2ede52e3e22a67a2e6e5d845cdd4fc78ee4562e1828a99e8b05ca2e3280e3c8aa7eaf43067a9a52a2c7745e02305855dca7c563363) (k 7 14 0x80dbd4b4ad6317c4d976c113acf2569ec54a7996455090e78f68c9f32e6e22c774ad5623e8ba5e0fdcc8af0c8ba568fa5e6f23295aaec65bf0e08b2ed8267dcc455164fcdc8caaeae53d170732ac9bc7876d1a2e4fcdd3d47e9619e8b15639e3d1723e9baae9b32c6743)))))
(br 105
(br 128 (k 5 9 0x11f23f5b127a7a3f2314f5bd1f8daa2264bd2c4a2ad68d97ad9938952f642dd13951d3e3fa3eb3) (br 140 (k 6 13 0x5a44590ab911e65a3e42a64910853651f8db44ab9969c8ee4e6568fc8c53e3623f1ba3ad612266c6d6f5754b5446c99a65c865e4be72b32c22ce36a8a4225e99848b9275b2dd12159d2f5c9a315) (k 7 13 0xa0aa3092c44a494b64a2d34a2a4f57065ae4993654a3656739a78295bad924f3955cd1b786e91e91c243389f210d952967390ceb7c565f2b1322cd3d24e8db76524ac49a5a8bc8572172b348c54532dd8487b17240a36a51098da5246d294865eb348da24bcabb0b2946cd10c345d3ab96cc7c4a497996a6ae642484b39c81f69e459868ba748bac4b56c897c845a46d48eaf2d28296ab26cc6da30d)))
(br 141
(br 145
(br 103 (k 3 4 0x26e97acd7b) (br 167 (br 89 (k 4 7 0xcfad6364cf1930aa4cdd0d2cad992a7f) (k 6 15 0xcb3b8e66f23c4d84d9bc7d4240304cb6358e61dd866593c7f07f8ca1a9be8c404e6ab98626d063f9969f)) (k 6 11 0x344b55ad5d425a31877b0ceae9a284a4eb32124dd863d996344b549cc34bce6d7a7c61a125a9fc8f)))
(br 89
(br 63
(br 65 (k 5 8 0x2e7371a35ce6f6f2871f53c6091a4592247d4f650ca95) (k 7 15 0x7d508a19e88d286323295a143991eda337014ad9b7b1ecf9b35969e0ed3e15e8468d93d095d759be1c0ec1224fc248bcc85ab2dbe6e678d9acb378f87c9da86b985ed8d428a12748b295b265cdede1a256cdd014f64e12b376788ca8486b64cba78a4a152726ea7a86b99ce3e6f))
(br 69 (k 6 15 0xd9404ab19d270d951cab8c8559dd4786a0219a4e364919b8472ad4340453db337b793c2ac656c87c2e4ee4293a21b4f6c9bc6c877364de17c7c6c9a2cf) (br 39 (k 7 13 0x3794e4dd3dd99872f0cb37632364915166e86d3ccf04eb666e938489b2a2cdc5ce6e80c9d3e18521db248a8b371396cc34c350e9e4dca78fa4854e5bd27a0aba4f613732321b67b9330e5e1a3374bd9e73) (br 33 (k 5 9 0x6693a30d236f06f50e9eb7acea38dc20cde61b27271373463e9799e274cd3798667) (br 27 (k 5 11 0x2529ca874f03320c6f8f99e6761c1ce3f6f59c8f8adc7d0d404e72723f47) (br 21 (k 5 10 0x20d3f6f33c67e1c1786c9a33752e3ec7adea799e67) (br 15 (k 5 10 0x4dc418664d8a29b3372e6b7d2d4339c7c398ee558ae199060ec2f58cbc364e6cf25e9f) (k 6 15 0x15a4e8ec4c9561289a5691a4e91c57379935cd3e67dbc07b6ca8a6f20c772723e02f6c8da85334de29d6f61cc32f8831bc3663f3717d671f843c650d4052747d9e67))))))))
(br 97
(k 7 14 0x364429396c93a1729f326bb9bc5f2d837a2c8625e5b2788ba0cfe4bcce36576a525e55d2125f19429012e5196c89b9684d9328b09c4dc5b458ee3ec126e26e9eac639e0427d2d5d49e9e1046532c772b6de4dd4b97860a2e3edd04fd24d9197094e66e4dc6ccbe3315)
(br 65
(br 177 (k 5 8 0x25e3069f0127c29e9ea949b4593f1f13e68d6797a3e55d6f1fe9f19) (br 161 (k 5 9 0x9f1828aa034f5bc1fe9eb7b744556f55c7f4f88aa7f1f3705287c7f4587f4fc7d17) (br 209 (k 5 7 0x2e6c7a6c5cede47c6e93a2c4e527455168b9fc4dd27b7a3ebb) (br 225 (k 6 10 0xdd8fa9e478fe8b1177b08b8f87e478febd8ed17182658c167c6d4589ba3e36a2eb629757b48fe3da2a9f) (br 233 (k 5 15 0x55c45af6ada968aacec78e63fa2e93a7cada96caad69da131f0b72f08f8ce27459574f) (k 7 11 0x8b1161da2e8f1fca5aced793726f8f2b79f6bd1665a7c276a4942d19b9378cb176f09e936cbb04a53751665c7c11e3fa9416cfe134de4db048fa9e3f91edd4596b53c3f4bc6f17c7b3b94f0fc8f1fe2e0b6214d92f516c10d9458fea532c5f1ed3f73))))))
(br 177 (k 5 8 0x50d492de1834f33ce7012ae3fadea788aad260d3ce71906f1dc5b39b361ccbba58732ec671f) (br 57 (br 193 (k 5 9 0x9ba7d776dd6719f2745d1f084e3e6e4dd6f4f8eeb3a2f43) (br 201 (k 5 14 0xcf278ce3fa5eb790d93a3f8f5ed6715665c5c4da7cb78fe4f99e8ba3f43) (br 217 (k 5 11 0x13f3745d1f1375bd274bf1e53d2f3baf6242dd33cc18ba3e29c6b26e3da3e9b17d3f73) (br 185 (br 79 (k 3 6 0x11747d36c11ec5f) (k 5 15 0x19a4593c3fa7ade378fe23cbb97b74479765f25e7b1b268a0258b3c33d3629d76c10cf45af71f)) (k 4 9 0x458ef6f1fc9bade9f33d1753d1f))))) (k 6 11 0x278df8f1dd1733c51e3219eab808d99ba2c458f64f93665c7c8f91f0faae3d91f659565b19c1bd162d8f67f)))))))
(br 93
(br 143 (k 6 14 0x10930c930b1d5d274ed2f50d17b768c93a5e3be3c49decb19634de8717050b74a7256e72b2f64a50d4b65723) (br 103 (k 6 14 0x2f48545a973768d2b4bd17086d9c8b93a328ba960af6f0ec8b45e6ed1845d5d2f45e8622f01b1a0c5593a730a15a9a284a6e59e4f23) (k 7 15 0x12b2ae95cdd171bb2726e93c541fd3751eced18771ff1e4def64dc9e8bdfc142d92c5ba2029925420d439ba858222e2fa0cc352dbc5176ecf841986a5186aeaa284b7441b06de4dc2fa0cb995641a4c48656b3c8eae4dd3b1bc6cd5db767c07292848dc4198649dbc4dcbecf86edb8c1b787c919862fbd9495cd4328737a590d1ba91c064f2f)))
(br 63 (k 7 15 0x3646c90ac322c9312b47d6322cde435062e499068d056641b646c933511668fc248b9ba474d21a195af61c5b1deb656a9e918a7c067a4b4d930c8b9b96f53ccf95ce4b99011b242917370834f8ef1f4ad8647d2bb1a463d927571062cc8330e6e4f5372ce46cb) (br 57 (br 147 (br 151 (k 4 6 0x6e98267a47011b24f54f948b532e430d) (br 156 (k 5 12 0x679456657b9ba9f01554b92b53d07b6c99649c352b) (k 6 15 0x915996240536d92f4a124c9ba5649a1a51c24453614cf2834f599864dcdd2b6c8772cd2b8fa5b4d11e0f87e2fa3e6796acb))) (k 5 10 0x9d8c9a26e9395352f86b648c95a9e99e6eaf46e9dc2ccdd25ec10f99e4fc7c93)) (br 147 (k 7 12 0x2029baaccb11fa68cf17e726593d52e5eb325e5363e9319e9bc8c37b0c1de5a27e76106599363e23e37124c31b4b342901424b92cd7a29b1f27cab49a2cc987721986a58b314d16b18cf4de464f11f33d166586ea2a8b61ac649a465b) (br 73 (k 4 6 0x60c354950c6e9831f182305ba9f) (k 7 15 0x2d2bba2a67c654926f3d1178c99ea6b746ec3460ab6a69ba67c7c8f86fa329221467a5ed92f66e4ddba9e9454263e10c264dcdd4f51f1986ca5a9f45d6f53d2f47ca74304e46fa7a5e838c96f07c538fd8c978d1968618f8b9428dd3b8dd464b9435b21b5154eb0c26f3950e9ea392910a6cc35430d95149f379790d53c2f8f99eb3))))))))))
(br 101
(br 97
(br 135 (k 6 11 0x84d85510b92b4cf84d0413a5a9572b5c9ba256b92b533211725692b4f65290b0429495aae9213b2b47d726eb6425d4a2656a275175c84ba94b52e5b2173275bc1daf659a5d8301) (br 141 (k 7 13 0x4e96ad913eb91351bc5f4f90e47d3617d06c117d64c750df3b4face4d46f48d663b9fc295821fd724c93c2ce23ceea54c86523d8284852a469aa749aa248f8be7f5ca5c53eb22b4de4666a730a5809b267) (br 177 (k 6 13 0x4050d47d2b09799ebad9e0286a568f86ca952927cbd224c1194a793b8c93b95a3eb92aeae9715a5592673) (k 7 15 0x2b2ae5bda31123295693a7cb3c9a5c1565c93e3b93b95acf572af9307759d2b64eaf6f4b90c0beb92ac4dd3e67c9d2f7b04e912b9172d93052e5b12325e4e1726cc9cb6247271bc5bcf82bc9c8fd58504bab58969196749c9f260b7276af0e172484cf86a6f27bd8b9304b50adac896b58ad9a8ad49c9ede7f16a405294850916ad9259721b341425214057d2e8b9ad7014dd1f4ae6a47d2673))))
(br 103
(br 108 (k 6 13 0x812825361250e2ebb282a792743e2e94a3647a948b8de8492eab0878d94a5593eb30af1e54a5d9669515e3e94a46d669d0af80a565092a8696d43450b26bdd5cbb46e32b508f27e2e5a91925682c1) (k 7 13 0x29cb545c378bdd5caf46d6a5396f8bc642055e59976103391245d112711e56a2ecaf2ac8f2d5426e83e94a891a47111b9c8e2a15ec0454d630de831cc1ccde40a6a4513e53a0839dbd2746d0f8b8a52851b21c8f5a839a272750d1b43d4ec1121509665393e5584e9560febb40a855a48456b12b0a857a0874ea3647a849ea056b09))
(br 94
(br 96 (k 6 14 0xdd063ce521508b6a7a32d152146cc78c91b4a46906441296026ea644bd576392f23e97d5c8f5d8ad404dd9385b25e3687a9c5095a6ea4243d1b80a33170995a5292260246e32b5) (br 92 (k 7 13 0x202a545490a02202611fd15a08b328501b59f418e819c8e2a4a3243d6b53e0253d0103da5ef232cad199084052e288bf5b294b3a0849a5c7f50a64454a224d1530a4612e44a46992b50248d151849d50941525432cd3548d1990c2452a2b17) (br 128 (br 80 (k 4 6 0xad96691ce48c9c43f97687923294dd63a3699) (k 7 15 0x1714a6ba34e9eb59f4cd29487c5c24882b52465989f29cb33e85aa4287e045d9f48211e9720cdd52a643e99a528b5904893756d295326112743e2e13e5993b2351d352425d29532691a65a89d29532710c713244c9d1b43d4a34919b699a81)) (k 7 11 0x14111750d03451c51b16b24d122332324d35a8935a08dd1ba9e95a8940c2426a9196719292dd84c845296618e8da664631c718a8c743c5da4e87a4d351ba81149375194ca73238489caaaa4d6d433749cc8d1546642a1))))
(br 79
(k 6 13 0x9942441a12083014dc63b7532d9254cd212ad0796395ea11234555e4bae4a08a6418ad4ba4e2b58e578af46cc73e88cabc86b06ba226c716d2746e2e31c89539a6a5)
(br 76
(br 82 (br 140 (k 6 11 0x1695ec5a8da54d1318cab57d5cb496a2af1f2be8abb26e27a3e4795e8b93d275019cb1c9e99a5689da05515068ad315a4be1b210b35d92e6385998f1f4dc9e2fa5ea791f1b) (k 7 14 0x4ac5086110a892750d90ae42ec814b96a21b414853b2913a29c8724c8f11f3d11e499dc9b6394161ca72d4a0cf54f4b841d853d2249b5d848e7aa6a5a869047d2848957c04c286ab6aaa368fa09bb683adaaaa6d21e4b84f25d5e7d508a15552a6eb64434b24a86d3354231c972ed72c1)) (br 87 (k 4 8 0x2828697290a034d2436924250a0323) (br 71 (k 3 3 0x236b517297) (k 7 15 0x46c29add1ed8e25ec727dbc1ba36b1e5f630b52b6c68d8ad46ede27a6e9715d5065e27a37572822e5021f8464b940a6a91cbc9e90a02d3123809a689a1b2709e9195731cdf7f25e5f06f15f3eb1b0e46d63278d3b7aae202d346d2e12e4f93d3c4a5726c9422d60224701a19019ea6f0f))))
(br 73 (k 6 13 0x1126c90280b4d27202c71726c94280a7b0f23c0c2b946501364a109737a1e5313d5c8b949e02509f68210f5c93a9734e9e0de47a3e55b1d0f0de97aec5cb4e2e11ec743c9734d4ea5) (br 70 (k 6 9 0x2057657966a50922ead418ea545e32a122e9785e25444a85194055e5a8a12549d2d556d92822ecd98b96ac1) (br 67 (k 6 11 0xd31cc6731c80a5c465014de36275a74f0b9255a63390a50a3c50427672aead489a37176391f23c8fc6cce2828b96ad92242056a8bae453b057653d2316b1320d2e5052948445cb58cb65a6a5) (br 82 (br 96 (k 5 8 0x286a990741097a090653106a1a27171194792e4dad4a78c6a189723e26a7) (br 92 (k 6 13 0xa112e4e88343cab2cca625d6a454c34123e5995687e1c25cde278972151e8fde44792e59dac4e9a620c532d46f4b9674f06f1dd766391f17) (k 7 12 0x12b14e4851546d764b98f1918e21e57a14835591e2bc611f44b95f4f226a70a19c8e2b5408af2cc9c8e2b50b65a93abb44c04a19a6419662988325c9b23caf3e85791e4b88caada64d9bc7d2ce9e46cd3375190f647b1c41a4e9b98e8daee2e12d9c8bb0128490c656ad9))) (k 6 11 0x12e811e45d5a99b0129e57a1e848b6c04954356ad9282908af48c854551e364b550440c252eb911e1bc5f23cce1b236a149d20469398b94053d173378790f26d8e4548948d5ea1))))))))))
(br 96
(br 97
(br 171
(br 99 (k 6 15 0x5ec9d1b4bd15a0aa227cb548e524f673371a2b0a6e9ec044ca3a46efe52ebe97c6463d7f4fade478a6dcdaf4dd2397c4c466729da5e4e57bb7cac5885ac85b35752b529015452bb59279aa471f) (k 7 14 0x1393648ca726ccdca0a329ce65a728a9ca2a87e2c8c9b37d5bc514d19aafaacd8468a028c92b18c8b27ccb291764ba1e44d19278bb1d8c62ee562d4ad4593e8f0d624d161345d2c29ea3e95cb4b6a331d13e4cb752e27c8fa5e47a2d27a5829a944591ead2657647c94cae1eb915d4b4991a4bd29aa2b66024044ca3b419b9590b94297a6ca0c5e9b38b2663230aaea6a8b5ae3f1b))
(br 141 (k 7 13 0x13b1bad92f6824b4bd36673372ba9c90f27a87a869b9365a50d3b594d25154d564a7c85396c890a73230e2a55ec045065a485396c97d4e5411329ca96770d17a2b2a1d3e76295b22165f19242a094d13f85243b768d0d575b321a5caee97e3cc75298f2ccc7b58a2ca5414666b1f) (br 161 (k 6 12 0x2e48f0395c46d6ca7a2957a4993757d3d96a3e8b296b394b8b91fc3a6eb7aec47d015c9599ba8b0f) (br 156 (k 6 14 0x14b4ac25ec658c45aa29db266f2569748d8e44d01b7919a5cbc5aa8a202d911eb5a3aaccb4bd6388eded455dcdc5e94dbe8bd4590d2d4d9a8a77272774f) (br 151 (k 6 13 0x56d4f2d71f4dd192028ca5c2b52da0a02a8901516968c96f52e428ab1c5c86f23c4f25ec6486de45e96bb13b364b9809214a61a5454d89c9c4a66e9e941516570f) (br 181 (k 6 12 0x26e9ea1b41564a2c04a588f282505b35f2836f33ca0a1456af64e1b24297b27a79455454b53d0187880aa2c70fd2b43e3f61) (br 191 (k 5 12 0x5ee6eb1a3f2d23eafa9f4b28224c8517280ab6a7a2686b654147ec32714d80a3f0f) (br 71 (k 5 7 0x202d959489cb4b292b43d4f498a55ed844990f6c97b75) (k 6 15 0x18ea524d230499fc6f33d1f13c739391f4dd8e47d762c30147d378787f13c6f33c9bc3cce19f2747d6323ec72ec8fc3c7f9314a91880a33374a48cd072775)))))))))
(br 103
(br 93 (k 6 10 0x86a6c8f2544aa94b588f41a8451569436726ca42486331708350a7a568ad8692b410834d92a5793746d42d1) (k 7 15 0x13d11f2b0a125d6f58d1622e1e8d84ad0d9395e8b43d1b3188b12e28516533dd4c23c710ea95458204af45d5d6343d1b3186f205b310a6cd656b3d90f29d0c5a94e5788fa9ea9c6c9758c909b32724eaf4d9cc2bda32344c344a7578fe4b88123250d2d0d2e77b23286dbd6316f58e52398a1ad697c64d140a1aaf0af809424a5639e8af86a3f27459292061e83))
(br 88
(k 7 13 0x29e971fd1b15e202afb1a366313e25c6743caf3194b29d0c134bd9391b8f9b243501579cc4caa26ca4230a7209287c056b230a72645911a89868639bd2a1fcaf2350f25cc78095a6ea4c299120ca8d8e7010e657a370d375368312a5689dce5213662e434419269509236a425ac93a2c0532bb24e8da1e246499130d2364ba1e63c0493a1e8da02dd4c84cb74712370d2b682134bd24d4eb3)
(br 79
(br 89 (k 2 2 0x2d4a7) (br 73 (k 5 10 0x4a4c723c2348c936796388fb1e4e22d433f838ada809bcc72548357845ae55d31d2ea5) (k 7 15 0x5685344c634490126c893d889375065d2265aa8231d4e270494490a5a9434f51f44e6a4b26e39ac6a191989d1c80a5aa1c8c0fe53a0d2318e366382848d25ca6158f647a37530d91d4ad29e96098464b91d25cc657d0c538348f23b15c8f808d9688a723d421a50d20572830d1576aed3a8645c8d978f647c4d16a5)))
(br 76
(br 94 (br 110 (k 3 4 0x21e49acca1) (br 128 (k 5 15 0x87994b520d364596650927810656d0969aa8e2e9a431d1b50a9491) (k 6 14 0x51441475515b4308ca1967a44c654f67290a849e8639433d5b68a90a361486a20a525152146d121764d8d655104cb19))) (k 6 11 0xdaa1254af25c1a2952858e578f20c6b931ca14ba4c4ba0c808695c92a25a57334b950aec80a3268823e029b9b4cd5092a9b))
(br 73 (br 82 (k 6 15 0x9389529c83579365d8834bc3418415a2c634b8fe47c9521a8b23f175dae42326fb78a13455b26d3d40453ac28bc641faf93d44d2b4641f978978f86f5793d47e1ec71176394e435232d8fe57a1e8f) (k 5 8 0x8b11673204c723c3995e47a4e8798ea714e5795b17)) (br 82 (br 93 (k 6 12 0x7f2bd2f23e530a1a09366f575172be8f95ea712f1366f15d165cd4e4349b4651f58e2e8332257d6f2be734304b21e2e53c4d23) (k 7 12 0x26e8686b5798c18cd66c8ea9706d5097a428a11186657a9c6c8ea43d1b5392929c8f2055f4311f4bd8e31d0d47893cbc8f47d2e2841a5425757c4c879b221f4b58c2ba2d1b21e379b25398c138ae3190ea61fca715c6f18e8612980a1ab510f6c8d6d191a6c43c8f2b90f31831a3c8157823caf31c64534b90f1bc37a1a22c952b9fd3683)) (k 7 12 0x8b0791fc8945ab51709b44889808c738ad44653663a844653945a3649d2f46c9b3988152d1b43e864652940626a70851ba8153922508852d4a157d0f1fd36117194055e831415088b5788b44d5a28480906af2b62e51d351742c9125155a8153a46bb10eb591b25e8e3d896224792154e4d682918a14656ab3))))))))
(br 141
(br 86
(br 134 (k 5 9 0x559025294130ca75893248c844c99f190cf48e32d1) (br 140 (k 6 12 0x2e40ff4f4bd1f5c9a2c314a50a64344ee344999d90a5096f2f8852851eab282a3937bfade29e9e2eca7979778faf46194a59a7c8f97a408b3509a2cf) (br 155 (k 6 15 0x2fa9aa8e52a9e91b029dd244ed4fa48b361246b92644f523a4d64176b131ed5aae6917631a4949269432d8cf266e62ac9f33d4230d432cd235e8c350e3f0917a2f57339) (k 5 7 0x424a49a2346821a629587215c8a793eb11bab9948679bc8119e599876b51e131f))))
(br 76
(br 88 (k 6 14 0x86a02d7b42b33748fda4375865d9a61764e97263acc97374d3378d94e5091cdaccda862cc9b808b354e1a29eb39b9ba26c9747096c84a4ca539809019ba1b231213463e849099ba7335) (br 94 (k 7 14 0x9188150d236ec2440c7c47d732909b4093d15c3959561275222254237683190b4a4666a258d27633213645984b96ac310f61a0c6b1ec5a98e47a6cbb2cd4a116a5d4c7350cb334e8e3750252591554b9364a1ca4249231929f214e64701) (br 97 (k 7 14 0xb31a33513ab596a6e8b5258c1aaf0113690a3341244d145d4a29e87a6f4959557919a42e4ea6e88b31cb92ef1f17c3a9168f529a237509344ae2d4a5449172ee8bae4d126c9f246b53f9dc90a1229489689236ea1448da24484ea9523809ba0d1374aebba5ea54d63e48e1ad9) (br 79 (k 3 4 0xd133448ae4b5) (k 7 15 0x116488d943d1f639a6b30c72756669ae4639a66cad4cd2020f301428624651d33542225b2bb0b32d66e6e877286321474d56691b1cd311650ae4cd1a645d06bb2d65e077458d2b9284d914e5cb44cd2d69e22cd3284912ecb547880ae4d30d180b1cb53361eab)))))
(br 61
(br 103 (k 6 13 0x9f25ccd29cc392ea1897318e6bb06f4d4815a99a58aac3994e55a6c26f1947e6a0bb5090ab2a5b3754cd926a9ba871f1b327378bab3) (br 94 (k 6 12 0x87c24b10d35c9431f08ba24d92e4ba25c4ba39214e5025056b45d4a91c042cd238494980cdc52447a0d8b9788fb78b3455234f96f15cfe5dcb33763f19) (br 85 (k 7 13 0x2ecd32028c8d35a4b331efe4dd17d7a7c5054780a7a8c8e6295474d5a3598d1575099190d42519698bb41cbc5f65ea395751e322334755e92466861629155cb59bdbc564a19a66f16aa520468c8e030f) (br 79 (k 3 5 0xb10d352acc9b18e8b) (br 70 (k 4 8 0x50accb536450aec5d91e4b94e6389769936b1) (k 7 15 0x7f47d0f5991e53b449714e6cb1c5047d2d4d15991e142b35392e419a6b93345c8be8f8693f8f248481125121fd2f47d422d5176caec668a16888fa845aa541ca3e9d5d9224798e1fcc75392e274c724497698cd4dac443d1f23d72488b56c8b523c9726d422cca726d6287))))))
(br 56
(k 6 15 0xbd31c202b124509344b9464ee5e90f1bdb2c320c678bd61a2c5eb4c08968a949f598a561816c971e58669a94815c901374b95e84aacc5091268cdc50a0c6c9a30d40480b4d6285)
(br 51
(k 7 14 0x284972ec5db3c45c775d8631ac7367ac4c7162272a5434bb2d49d2c5b2b28d196880ac4eec30449748134d23808a14066e2849a943894e632bd17610ebb1ac7320d620c7275626f0fc875983787e47aecc75587322c8f25ca72acb1678891e481245092c57a119529665593a86b645293659976d12c58685)
(br 46
(k 7 14 0x245865ca945b2d5650469a6a5618b9235565a8a563976d91866c9763656a2949f5ccb4488a512e93a445520602375b234d72bd0919a6bd1235e99eab2cd123c9021418ca02a5274956c848af495336122eaa4906cfa3aab1d4488c280a1c90a02a52d6bd205720a720cd32354ac309f34d4a4d91ab333452b3c952ec2cc8334d4a479764892a40ae5a285)
(br 41
(br 66 (br 88 (k 5 11 0x22444a463991e4f9065db446c99e91c346ca12678d1b4c7c5299e59a4701) (br 97 (k 5 7 0x908c286b649110da086290922b910d13d4a5c8f2d1) (br 103 (k 4 6 0x3650126e9ec24d1334bd) (br 94 (k 5 6 0x1192053d2449ba4220632b92d620d4a598b93664701) (br 79 (k 3 5 0x69acc8322cab) (k 6 15 0x6caec1126f1d439144fe4d916b31594d52310639077378c61ca94695c93a6697663aac5d58b475728101f692baa3aab5c99a4d8b963a1c8d)))))) (k 7 11 0x5097aa7c6491c050d093c34eeb294f0e641cdd01435b24057b751596c8c3848b9274a18ca7a19e77364bd80a1a30cd114a50c653d4050d24d84a4a8255d41525a29692d80a7a3661b4d1b2186a5534cf34d23809094dd4522b4f8ca1b39))
(br 36 (k 7 15 0x4257a968c320db24b484d85415d5a3372922e65a509b251c6d33d235e9030109d6c94262c5cce425e257b191866794b0d1426693a3651934ccd2443f99ed1528a54f8cd558ab27d8e14243accbb23280aad72404b95e85093a52aeca78cf27ca1688d14f612b32ad622e4651f4950fa36b44dd4346c8ab5c92268c658685) (br 31 (k 6 13 0x2f45893a5c9b22da5a508332857b6112380a6e86d34198be2ad433913559828572669634f23d0f5593e2ccab2c4a7678b9274b5a6ab161880d9d0f3357a85) (br 26 (br 66 (k 7 15 0x2ec1a4d9224deb3089195195c99a5d98eab17268a04639768727c66b3c6e8a7195a2448f243a1248491345724ab0c29602489022cc9b27db22cc912aca75caf4a193e448893466e50d174e67a45e1a34602b1) (k 6 11 0x448caa7c042c60284cf45c9b3194342c5b22c4ee12c812957a0e7374654361232869014667389142688da96a026ea7a86d34294b16c8a52c4ee0c669c057b75)) (br 66 (br 140 (k 6 13 0x2e4cd26cbb0d931cdeb315db783eae49d3369e212b947aac5da1c5ca048d27c66a829d8814594ebd17a4693a485415c9214492211a86a94b91e5a2c3) (k 7 14 0x2445da85578484a9ba17d841956691d3c9b225b231cbb2e45391e30d064f976b168cdd210791648968942103215c84e91a5e9bb414d5b2286b127c37b0ccf84c7c16261c85722e4b16c941365a30d0ba906b9559366898e1bcab21d664693e0cd449225cd1c48a948148d7a2f59e53cd116641956a745d6301)) (k 6 10 0xb12944ea1ad95949bcb45b28e9a8d34094abd2842aec320db29692d809019e893b661b4d08953d722f61245c409637d17a40a2c39a4641a843297e02156a1366323661b39))))))))))))
(br 86
(br 166
(k 7 13 0x1324569e8bac54110d21b796a589585328a9724ed2dac8b11234f52b6395e69c5692d116250a8268851d6252a6452ae63e3448fd069243cbb52e8616d8fae42c68349285596e8a7ac4d186c842bc9ed5cab95f278998554d7318757524af9b9231a327d175caa69b98e9196da2ac48bb3e3f09)
(br 156
(br 92 (br 145 (k 4 7 0x2be97a269bac45e49f4bd276196b21) (k 6 15 0x13551da6b1162ab2f6506ae2c54163a4205e9874296af294a7b611c4a4a868cc84b1bba94979578693ba7a929ea864bc9f89a6f5b1023893d4dd62a0a4315)) (k 7 12 0x56d4f45d152ae50a6e57d5543069ac56195a2b490b195a4e8bcf4508a1b0957aa8589439d16250df53da4c4c9e895a2686a7b5726e96a2686a7ac72569ed1563291578694fa4a2e50a87210bd24c9f2ac4bb3d4226cab2d4c314290acc66c8d3319))
(br 171
(br 161 (k 6 15 0x12d4851f09f5c93a13eb9558f6668908a238ae4cd285164d96a67a5c212b9275267f162172679632b3754190a3233da2bb19eaf0a7cae42a0a130f) (br 140 (k 3 5 0x14f5ac6ea466199f09) (br 144 (k 4 8 0x6797d514cd91c24dd5050d) (br 132 (k 5 15 0x48c579564f94ed31411c4a14ba96939a65793e6899a930ce669a29398e48da6b122a93b0ccf) (k 4 6 0xa7927454cf68ca43454f94a82b9)))))
(br 151 (br 140 (k 5 8 0x58c50adebd30d4b166918bb6ec84cf2f6578b9286424898f15) (br 144 (k 5 9 0x1614ad5529693d3c51d2b84a82a7d248b94284a9ea4b748fd0c49cafa796a33e82505a30d) (k 7 15 0xc3059a4da36186f4cac4a2a4f4153cb50b543e524a6a243cbb52e92d12262c3454d54150d4f2c32b302a8a8b3d5e86d43d0a515354f54214589b4d2b1baa8a7b0f52e925793d504a2a7ab118ec333e3f09))) (k 6 8 0xb7af4cf2268aa8eb3921b7aec5a9614668a10994a2ea0c7e434b1174d523849414d4336468acae430f)))))
(br 151
(br 66
(br 76 (k 7 14 0x459a6b90dd2858e5c9a6b31a6af33480a4e909b2bb12143d722846d36576364dd638b93759aab27c5758e43da2344a122487255762ed0651da11733548d562e50d3349d498d169ac49b9026384b91252a46932cc8334d726eaf4122b93761249d0d68a3231cab1e642c3) (k 6 15 0x2e50f2c6278c7a588631cce39a4e4ad3787b0caf20c5797a4f8a56199e8b21e579424696243c8b6199eab10d589566797a16cd931caa3451abb1b2274b924632848af2eda2d3))
(br 61
(br 76 (br 94 (k 6 10 0x15b2ccdd1bb351ba1a75b374b349dac4b9a6a5a6f472d2ad9ba810a137602275214a6326c972a528a5ca6f23) (br 85 (k 6 11 0x2bca1364dd142810e6419a6172ae9a34d2ccdd9a9bc538d98baba68a94398d1899666992da1d1c68aba3761323) (br 79 (k 0 0 0x0) (br 82 (k 4 8 0x2ccaf2d4a134c3ba5a3e9426eae4cd172d1) (k 5 15 0x14b5ac9718f2313a4a8ee35eb9a7623a1f4d56d355ae2e6ea4c8318e5c9a293a1eb313b8fa26d3))))) (k 6 14 0xb524420cd32e8de40a46b92845d9060c646a040e97547559a691af49327c68906639a62bd26a51a221227d9d2b31d175d9231bd56b102b5d956cf))
(br 56
(br 103 (k 2 3 0x939868b) (k 7 15 0x2950f2bc3758e4e54b338e6938d94bb0c830b52e4915293e5eb4c4f8da5ea2c639a25c95e21ac72e468972a55993e2cc1b5e8d618e932f49f398b3418dd1a2346266eac49f29463ade94a13196986523d4b06c3194a479263b896c70dd0ed8e67151639cc4994a5149f91b4c6e9a25ca9e86c9c80972689ba1bb352f4a59bc3d862f51699))
(br 51
(br 76 (k 7 13 0x5ac8c5f1a6b325c48d4b4d58e6692e93b7449a465756645901112d9465765a9196999a226c768a9445d8f5ad3548d762cda2213232ac8693ab363889375a6b1242848893450d6c886b665a9d8dd3452611647d2c7314a559165ac9ca5b1ceec30dd49969375021bb01484a12426ec654a25c6ca94a2acdbd5a4dd9a9454de46bd) (k 7 14 0x31c5590e5eaec732c45897ac315e931626889350d13b08d94269a45c8b2bd2752cc79c8ac4ad9345d762ed1657815b0c8b63861a2cc7a587745c8b9383c6c9426887444a328496d2944ac2562509a28d106399168795e10f5294ec348d8e4998c3454a3757ad3))
(br 46
(br 76 (k 7 13 0xb311259ae49d18ed90dacd2d4dd1013658e578912bda26697625c775c96aa51b23ba7c21349348b596a764d4bb12ea55acb56c830922b9374d9345261265c9b2b5a5c791cc8b2d4eec30a59483ea5e1232955909b24863248481448c2a82a7a5c652d602464812aea5a4f41405babd) (k 7 13 0x172971cc5ec3c61b1caf24c5289729572448c72ecaf68954879a25798e345864997601068912a52e4bb29c9d6199e0f0c2348f2448af24da21d2529ca42505152463213ebd254b58490d465a2d30d95296a409a28d))
(br 41
(br 76 (k 7 14 0xbb2c689b1c909432734cd118e698932864e25d6f31cd343c86c9f26b3116878cd2f4d92c52e186a5a5c7322d0f2f8d136890c64d13654a2ecc734d0f59da4335269a8b9a38d93454a4f89aaec5d9064b34c5da4e63a4d623443ba94879769361d34558b92943bb0c632ad4b639663993d5150d93a1e2e51969c8c5c98e598e636469698d934e4e4061edd) (br 105 (k 3 6 0x16a5d956d92f52d) (br 49 (k 3 5 0x9722c27d1691b1c93) (br 70 (k 3 6 0x8a9ba67aec5da5d0f) (br 14 (k 4 7 0xb92f4b5172a52849e8ca869bab116ad1) (k 6 15 0x18e17ac7c9ac631e9631ce693a1ec320c559024f97a6399e8b156409862059e5eaec2c5764e8bb93a1e93053b1c97618cf2f4c35d8bb1b49d49d0f499160108b45d769398e0f))))))
(br 36
(br 76 (br 82 (k 4 9 0x50b64dd4a50d4f450ae44899ad12823364319) (br 110 (k 2 3 0xd331d0f) (k 7 15 0x3691a66ac4c32f469a1f5b06d499a64186d20547559874d06c9bce62f8ee43877a3a6a4984e9bc68cd4935593e49d3524d7a43c9361acc639095d8d64192743d66698c762d4f27b454dd5618eab34c834f849b1cbb34d0f61901514b94dd7b23))) (br 105 (k 5 9 0x485515acb5504812445792a5ac24456569ea9a86a5ad1) (k 7 15 0x15ebb18f1515e731864196f5d88b938b6398932ec8b63893878a5578ac33d76358b549d0f5582b13d2743d8644d16011861276f55d76938b6638935783c868d9284932f576398a563894c4cd153d0d93a1e578746395e630a15da1e5798e8d)))
(br 31
(br 76 (k 7 15 0x12e33512931ac8314b639a25da1eb334cdd1ba25c8918e5cb74b3498dd1126e966931c85c96a6ca5c8910163b75022869756c5f224dd2ce8e224b33766a1bac753d454353791aac9f1729493a21c576386e962c71ace687a4e5395e69893419764a4bb34d0f59af4598418eea6a5c63a1edd224b34985dd84ab29a369bac71bb454de6a0eec72ad451a30d4de46c3) (k 6 10 0x2ac9334c588c669853b0c9f34c34d02ab1099f61126639a64f8969a33548c936199f4d1765798e25d23425a739))
(br 26
(br 76 (k 7 15 0x3e95e5db4450ae4b53346399a5cb74809a6688d1868688f65a25c559e4fa668b9335baa51ba9aa4640a769f0d32ecd1368b98699a6eac447e461c85f3654a1cc8f17d26344b12d4633bb0c12e2f17c8f4980e57263a564790249a5e6a4f519b48891f4a12e54a2e52959849a8f0949dba126589b269976c74de46bd) (br 105 (k 4 5 0xd94851917a4a96b09232d1) (br 49 (k 4 9 0x17a972bd0f31c7320c878e663b0c93) (k 7 15 0x29f0124ed14245d98e436964053d4364e878c324d13abd8463893aba4e878b9424d1a6ec4849ba1f4b12f48cb750db0e746c9a2848c721b2725a8cd2d0f22757b0e2421291aaccf5d9263645f619633916a3754a2e57a4356268dd4898bd50d7691852a6ad91dcbd618af498045bd575d88b938c320d2e24d5e6383c4857216abd508bd589a21d))))
(br 76 (br 94 (br 79 (k 2 2 0xdd1a723) (k 7 15 0x31a5c2ed2f4701ccaa288d697179472f91e9318634eb73509720c5117d724e63369044e15935de02b49218c9b22429749d0f34cc727572a50ae4394556e6a528c2abd26b312e3c8e6939a624cd363b748795e6984790e9318cd32ed8e3753da2a6f23)) (br 97 (k 6 10 0x21b234d4879a2a507d91a6a52b645287291a6b2d1073b24652c7c39906358bb4394e478972ec8b2fa4c24ec6156c727ef65453ba5849a4646c050d44e4e17ce61b50d2351677) (br 88 (k 5 11 0x12eb9224cd2d44998e3cb4483089b48971b69a42646bb10d2558e5d9a2b31726889d9eb4cdd) (br 79 (k 4 6 0xb34d4639a72315e9d9b23b9a681) (k 7 15 0x335725a9b2971725f12d4d47d5ca24508a19a926b31273354b68da2aea9e84c8c6399a5cb7445d5623293538a1459014ad193657640463d0491285214655d53d66284bb5a91969921185012322760290a4c310b5a4c834b96663861459dca15c99a1262ab1c8b244cd2e5a2a5))))) (k 7 14 0x294cf14aab21f431cc39aec6ca5a5eb0c5e8a557b4ca0a922830d37543909175054f242d180891cde134d0c348c834b8e622cb7cad175d93d4364e24ca5578a12c58e43452ae5092844352641ac43a17a9190661a5c732bc61b1cc62c45f2851a16b1943490902a08beb9425a739)))))))))))
(br 97 (k 6 12 0x16953523abd7d271373fa871714d14c6750cff6f13c22e9691a5648e4e9ba2e8f1432cc8f1fd16a894b436774f26a59a469f) (br 94 (k 7 13 0xaba4e8b86996652eb52d1965622e6eb908b31d7290a84204a15c9612c6533d11e57869a5cc729c9bbb84492ed0af361486d2545214de462bcd327d4f59c642bd77529274dc9f4d52d44d21ad97f2ba2fd7c9babc9f9196701) (br 88 (k 6 9 0x4ba4c476beb327a8e93a86aec598858e8b34e89da149586ae4c99234b51d9ea564752b9daa2d304aed6b94deaa26eb9b0a1acd) (br 79 (k 2 2 0x2e4cd) (br 82 (k 6 15 0x1012024652150949555016caeca7119275775f23d4f0d929c955d8bb5092eaf137afa4e57a9eb30d95dad420c934b8fe1013791e932d4b3638855252d24d7650ae45455d4f63294a426cb4c8ca52cd) (k 4 7 0x3343364645cd9506d2af0b35c99b4f1728f)))))))))))))
  · exact (br 106
(br 139
(br 105
(br 95 (br 80 (k 6 15 0x814453541c972347713b3f8d6458ee1ad022068e9aa1ca38a3a6a7b998d68f89c44c879ca6a1ed355ca32330d6445134d4813d8fc44e0e5792c62e7628c5b21e66b5a9635a568d95cb7) (k 7 15 0x1d4892ed36254975893a8512e4d8ea66913c785697695d345d41d15be89fd2d2ba3a6a5bc7c5a9225b9464b99a49d6d58c441ec9b8f9761fd832ec4d69a92c7cda47d832ecae0b658972632ecb7113519627b21c98a3e9b99cec25ca326c9d1d46b409192d4e21ac9d4886d27562af)) (br 92 (k 7 13 0x13144d272564d9314fe2683d5c2631341eae691361224dcc497456564c5434ce0e4fd314d626af0f6439161027b4d92e558b1c1e8e1f66a5ba841325d95ec1d0d36b3a569fa664c53f89ceca993f41e969597626d3b4acbb12ec9d2f1e4c4ba2251541c5dbe92144e6a1869b41e8e4ad6f1f) (br 80 (br 91 (k 3 5 0x95abc4890f3b1e527) (br 90 (k 4 7 0x132af21d2724421d123a9624ca6c9f) (k 6 15 0x9f1a40ad4ad9e33c7b25e8a4ace502272cd88a8e9a89552d3d102ad336321ac9f4cabc83aac1373dce42aa247927c83d1c838891e5036b2723cc459ab1))) (k 7 12 0x4ad4320e9fc4c618b63f83ca0446932c3282b12d53644d764b96f1f03fb3c6727c5f25d3612e992dcef3b16a5b826c4d9ad9e2fa2b3919ea38ae359770909f2559e83c650219e83a2a4b9ac1ad9e5aa6d32af))))
(br 97 (k 7 15 0x1132fc21e69465ae56a5689834ccc571365ba338b5f8bf2dc7e204c1119a394a5ba6a69268ef3b1394a49ba82a5ae56a277554dca8d2d7e35e331f28287a324e529464a8ada93a32895fc4428c9167a9a8a94a09d4cd02b48ea8d49c551c5294657e4c982af) (br 141 (k 6 15 0x106bf4dd0f20e26c6b22e86156b9916bf2be2ba0e4c9174143ce61414dcc4d79989b41a841cd427726e5f96e26cb743e673b0afd4d7e1455fd7d0f998c69b91641c449d8ee5aa22bb) (br 137 (br 93 (k 5 10 0xaacd47f26cbec9d692235f107b2b425966a378bf35e23191118ccdc344d788a3eb5) (br 69 (k 2 3 0x119234bf) (br 140 (k 5 11 0x2e450ab44dcfc5cc1c136a1578f26898e5ab3cc119a5c97e609ec67a7e2e4bf2b53683) (k 7 15 0x14b2347f0992e5422b6969b1554ddcc55536a1da55f040a2252a6aa14d83d9229b20cfe3051a06524536a14ee86afcdc9a88f47d5b16d9c972c4a5293850a227b1bcfe21d3a58d54aada4444af1ce6626aa1444873f9112beb75f2f69acdd36bf)))) (k 7 12 0x8cae493a8a98a8463666419462339350eca17f194df3a49d31b9abc5b8c64d97e83cec4654293a76989a3110ab57a1293953445419885b5ae52a4e98c44a5a6eb1a3298c7c93d5e662ae861ae5b52d370b6a5a6eb5119225ae6895a83aac11931a6e6625e9eb0688d5488d04e65f511a98a526d0951afe76bb)))))
(br 131
(br 141 (k 0 0 0x0) (br 157 (k 7 15 0x50466adb1927a588935fcd467a6a43cac1e53d8ca6e24d332cd7e4652b50d6a8f8ab2d4ae8952d6fab693abf2c622bb0cf304b90a2d2e329894b99ad4aaa84516bec7aee2887e25839a4cae3193343afc8acdc6793326745499722cc9f45c3e6b13) (k 7 15 0x1534c54788aac524af2d5562bd094982be4ea3a4a8cd2d5b23e8aa6343678b50a1668cd59aac55a4c5ab3e22d313357d435599ebb1099a857b3d11698b928493d24af2b2a4aa2283595264e26cd34d66311558cf5dcac173358c88cc456a879374c52b048962af21511285a649d215a85da869bd1414260dae8abbd2c9bc55098c89387cd59ea689b91643a850f2fc692925f88b87a4c9aa6e95c46a713)))
(br 141
(br 151
(br 147 (k 6 14 0xa9aceab1260bbb9cfcc760d630a6a5d4d56bf1dca9b5c3350935d5b456324557e5a84f54a6b99a5cdcd97a0acc8cb065d911ada82a79aec3061d55735f9422d53d27aa799f654563313) (br 140 (k 7 13 0xd730d09674b90c1a4a836d1665c92ead1661567d0b4416b899274952fd86142b32acc36693f335735514959a76166a14ed72899760b63ac4d261af492e44cced873d15950811eceb9a9ed9d653f9d959b2849a845a6b2b1cee7aa0a3f15) (br 91 (k 6 15 0x17e7354d3309dae55635d423357e4453b87aaa173412130fb689bcecb9afacc8794221511285568313b59a2c930b95f96a87b0cbb) (k 7 15 0xd7559434b28ab5166689434143c5d956504b95994e44ca7b6884aacbb226b330d1a256ab22666972b32ecc30e8ab2ccc31588356d374ac5cacc5fc4cbb30c735f11a9986ba128d59a262b49dd7d864709d8fa669735f598bf43c5f9735f6194b4dd765516a87861cdd4f4ad13af98ca0a122ccbb30ebe7119a61a1e19a5caccbba76ab1379db0c8798c5993b619c6bf7b))))
(br 136
(br 105
(k 5 15 0x21c5d1acb1539264dad4ab14550b3466adcbb30c4ee4e4ed3666a2661afc8996219e4ba859ab3)
(br 140 (k 6 11 0x1810c360d14a11437d5d44ed36899869d1699da72a09132068a688da4edb45997e1c92a2351326d42348e2cd0a1be86d506db65) (br 135 (k 3 6 0x19a49986b72255f) (br 155 (k 5 8 0x30c4553a86931515396691b7b262be8b366a7628b3b176cf89d7c4349dd256661a2657e7327) (br 165 (k 5 8 0x2fcab28a5de629d853afe275f16a1222d583496668aa08bf2d65327) (br 160 (k 6 8 0x2c4d10cd589a214ce461a764cd3b47edaaf8a12d5b966539939e4294b723522689622445992a8d4354259) (br 95 (br 180 (k 4 7 0x6350d5b426c712de629da275f) (k 6 15 0x49c93d748d13a26adc9da538d5b50d28a9d8a28feab136934eea641927c1a6649d454eccd599764ee275f0c1246aaada2b7d156c185164e3f91aabafa7628b5f63d834ed6f73)) (k 3 4 0x870b3afc4cb1))))))))
(br 143 (k 6 9 0x59afd7b13b5fa832750c172ad4959aaab4c9da8e5756a24d4769a874b16624da70f0cd2e6aac2aea2fecb19) (br 157 (k 6 11 0x11913fc592e29966d31694f54a60a7e59e62bf16ea389751d36358ee1a6931dd4f4f155698cd8ca83431a657cd35bd4f53aee50cd3b3c4c4fe323053f93a86d7) (k 7 12 0x1a54c54b34c449323cacb192825069a9ea322325bdac52d7c87d4c8727ccfb2a145256ebb949678cf60d867723251eaa2beb5d2d41ae9475067aa688ca9d1322656a6c8cacc9896635afeca262a5afcd346469a1e8cd973a44c9b28ebf3471e4648cd270293)))))
(br 137
(br 151 (k 7 15 0x14356c5caed3b08b2ccbb93a6a12659ad6ada2d3b1662b8debb4aebe14e46d7ed2bf08b2ee7aa7a86614cd4f6722b33d27ac19993d4ae7e848cf4253f9a96b5254353cadce56933c67c26ca5ed7129ea1a765f8af50d65655844eeaecaa9e9fce457acb358ac64a1a6a4c93550e8a8caae4661253e733716646656b9aae1669f22c879d8b9aaf5b17e8b1718ca873b4988b2865aced870f) (br 136 (k 7 14 0xa755cd74dc8c942459462ecbf69a1c34d37467169992c50a6e6995cafa329b8876998c9b85999b19af93b22d4214244acda69f1422fc9ac6676930a5a7ebf5a44c64e9fd7ca14993e9bd4c93a6a284b114244accbb6986987b5d4356a1827d334b58cb3c19b195988ca24915f9a6c3) (br 157 (br 154 (k 7 13 0x23e34e7f7f4e450e9eaaa3e265b74ce1eaf88fb4d0f2b90f47d3f57ccf772eeb78d3dbabe8fa1e23f3950f0ea70618bead29cb369aaa4555b2c33f8cd9c5a9422feb5d7d7e8f8b587b5c53d5d8a96a1869929e6d879435857d4f64233d3153696142aeb3dbd294c15368b37) (k 6 9 0x5753d0cf4c5a68ca864b1a68c90e2ccbb26d9e4650f34c854f9554f4b5d771e5d296878abd1632a1a4c9e95ac4a1e5151a5aa86a5)) (br 166 (k 4 7 0x9ac3c678a4a3ecf9a93561b4c4d586bf) (br 169 (k 5 7 0xaca92cf09ad2d2650ad42851f9ac3c9aabe2beaaad287ca526bf) (br 103 (k 7 14 0x31aaea7b4b5544295e8fb4c4999b1923f0f2b2a49464fc49942286ef4b1435f5556a1324d962af47c850af2151f4cacc0727d1353d5794e5692b59962a1698b524c8130457d322656a68982af1394fcfa9e91a2f8b328d364fd5f57a863216693296b5a852b47e1f35) (k 6 11 0xbb24c99c64d32af0f23245a6e508bb69a1f351a65f899498bf57a3e5ad8357c989bca5232878895fa4c8c9a65f8bf49d245fa96879a71f2be52c3)))))))
(br 135 (k 7 14 0x5397f3b28498c4424e963d80eee72f5fc6ba328aa9b359d858b34a588a3e4d53b2acb285fab8b79dcbc66c4656b314b5ae86948b91aea1a6f2f112ad15aa7ca52b129c5afc5992a5697e939d82ccbf9dcd63e224814ec4a498cad3b44accd788b0c5591f30e56998679dc9347d3394961564935ac95a3e5f8b959cd6762fcb316259b34c38892ad3) (br 105 (k 6 14 0x28e53b3cc31534ed7e07f48933411948d56a329315a59972aaa32b712b6787b18ccf1f4919d8b15b8b12fe4e9887d0ba3e95ab71bd724ec9b2fd873517e2852624e8e378af5b8b13359e61c4495) (k 7 12 0xb546535090accad2e63228d4b143a2cbd215a8a9e2c45622a6a5e9ad24af5fcec5b932a69374648ccd586232b31673552e7656d3b2334b97ccc22b1956858e5ea2a6b194a4b55989aa32c35cd7e4be972b2ce979629092f50e9625f2b4cc2d65e23a424fe973b8c85b8cf5aced339b92f1263190e21e5f3b2764dcad7ebb)))))))
(br 103
(br 139
(br 101
(br 137 (k 6 12 0x10726a888ca514bb4f6534b5cc88da44a511cd8bed149dc85094fd2e295354470e2a529446d24a48fa5886ce54b4f535b9b7495ac25949f30d9ba2a2252d5549d2b4be5319) (br 140 (k 6 15 0x4f52115647a5211a6e8bb4b4853da2adab993d486b6c328a97cac04dab53d4895f292b341a1897a7b2950511619594455bb9a572726ab795952d3da293d5bd45a0a233b26b09) (br 110 (k 6 15 0x24ea5535294d427caf9398a54a6a2a535314ba1768324c770b8a544535176549744a30c664d45d20cbc50e4e2d4c561a628494b4f6768d9ac848a5314b5619e4a698a2d4c594a6b21) (br 135 (k 6 14 0x11115a689425498a2956a81186572776f1a25a9cca1926256c312b61ced27468988a593d0d094acc60e74352d2125d36ab2b246a830d0accad8729186b98e62433b515311ae871b) (k 7 15 0x24ea2a4b294d53b46c428ad3193624d2f28c795485155961ca4aca65114ec206524c956af2da49e7aa55a88d88355b0c9b2bc5765292a6b271573b4689b2bd094b90950d2c3c946359322bc9b6889b54811aad51a7a9b244af295425153149c7311a9ea4451abd6b41)))))
(br 141
(k 7 15 0x34d27424c50cd49c7d244a522cbba1846b353149da6a10335314dd0d42127335429b698ee2ae0f7330c21e3150fa1b16bfa6eca29499b9a0e931a6b1986628344dd36834e2c77208dd2c5214c8d325d37374cd43d2162a6e8618b264c5a19269b358bb2d60f3b0a11a661b14d19b91e34c47b0e5711)
(br 105
(br 98
(br 134 (k 2 3 0x1414a511) (br 148 (k 5 8 0xed37a1a6c33509a5a631f23e42a222d53957cad530b2a055e88a3f13) (br 50 (k 4 7 0x11a58a22a6d144ca3284cdd53) (k 6 15 0x12723e9d838c4d314ed022bc9da04762765724cdc8fa220af25e96c8afa5aa82aace458a26a9226a092a88c649940d1413b55d624ca3e54a6c8341d0353))))
(br 110 (br 137 (k 4 7 0x27290a13371428fd141bd3557a3e88ca50d) (br 131 (k 3 4 0x15639abd09) (k 7 15 0xa1abc932858f55d1154c50d119b911c5cec888a1216877f15e86dcc98a6e3e9428685798767213375fcd6285114ec8e222cd2549bac53d298c32d4af2dc8b2fcac848af30e5624337516764d9dc83109408e62134b50e5286aa71f))) (br 77 (k 7 12 0x4442bd071d46d2350220559a987b16c4f9e47f55ac4bb15e9a8eaa92964a8f25da7e15e49d95572a6619271f948c35049f9a8ba0fa35a04c31c461922839e4a1468af30c6523e87ca4ab4c93b0cd51d0294b1e9ac7c41d024f91a4c9072648d55a8562ad) (br 74 (k 4 9 0xad334122ad3350254d047515a3e9529915ab1) (k 7 14 0x9da4c7b22c08557ab696335272bcc3959ac57a3e9d84b9ac3b2050d5088e2fc4c2b55e2b553848af2b59a286270707611aaf27caeb78e64ed1f9b91f16d2b2ee52868af244cd0af5699a8143542770a3408ea226ad4c90d336227d15e21b115a9622c4a954d0d6681ce269910239956b10af216562134b2ee3e2bd1f89ca55a8909f126488bb2914741226909468d12650a655a83)))))
(br 137 (br 110 (k 6 11 0x56c5798f4b4ec58a1a2c58a1270d5798e9b13673039abd367b15e5296a831529aa52589652db1f4ed4a88aec4ed1fa291f18f39a593b2be4284a4ec3) (br 140 (k 6 11 0xee5095e9917469095afb3556b1a08f9aab4d1b689aa86ba810814dc571cd619a91e8d14268c449e849d968ac0a2329) (br 170 (k 4 9 0x914d8d641cf6419769ea84b5) (br 90 (k 5 9 0x4fc444fa4894b4b14abb08fca55ac326f7315b69) (br 97 (k 0 0 0x0) (br 93 (k 3 5 0x1352c498a768fa9511) (k 6 15 0x294b10c558aa72b245424d529444ca9b0a13453654a86629e4630b1314c72a5424d5292655a4d4a9314f26b052a6d4235a347304da855e609a27b14a6091a83))))))) (k 7 14 0x5295f071267754c9ba32374e69b106a0a969ba325a85ce8626d0651a844d8c641946af107a19473b1274bd0651c45572b09bcad6a1f48d3363287894d2ca522c9b2ecaf2c51f10f4562220d5e8fcadba465413748c96b1f296b9a1e9312b2656a6eabcab568ad47c6e9dc878a56e92e55a6c9ba3e4daa640b1676c3)))))
(br 136
(br 137 (br 105 (k 7 14 0x20e95a1aaf236b12ec9ba4e47d27298be83b145a9865da0c5796a58a244ad8a619768f162869524797649d7716fb5a764721c9741d8a9b27e8f9452d64eb38b1162466ee9dc6d319ba0eb314b307399b8a5cde3659cc1cdc979fa3e8384cad49193b74b29666696a314b54f8cd4b59d61d62a7) (br 110 (k 6 15 0xb698e95d3d555349aa333929a9cd8c9da3f5d0899cd4494a6eaf92b9cd2c9114b556f6435374a56ac69374889b2ed8f2715f4da4e62a331b25e58935465222449e2c4ca31f652c52f4ee573f) (br 90 (k 7 13 0x38924792242d2aa9a8e4811d44a4c32bf0227d2f2c444abcc3a28b346cbb112549ec334bcc33e8c59892b29d4b2d2365851ba58b34f8512685d27c4daa88a619621868d9f5814c65b5d26ea8abe29eab0d) (k 7 14 0x26cc313654a6aa898a1825d94a9b2cca386859c34a33e858a6ca366a844d926618c56594528c2ed8e51ce462da4892369bb1a5a68a51aa5420b15094e9b24c50b2cc33285498a58a84c337863a725195257ca9b4a84f218aa141cb44b86d1d45d608a125c5d548812458d2a4a1628a92859b19)))) (br 131 (k 6 12 0x14528b2d4c51f0abb3917271a6b1858a8247a6eb334e4e10651aacc798cad4f15639b2c559456599a4de573b) (br 141 (br 97 (k 5 12 0x1629b12b53d1f14d622f91e4f96ac50a94655609bc6a3291265ba1e56ab32b22790ecb) (k 7 14 0xa723c9899a93887ac4c116e4bb14e69b1ba50aec438a526ce6c1b2c29ccb47e4e52d594be6229d1f66a4c629274edba588448f25892a7f18c711624aadca95289524e5bac5591568c9434523f3b4d90f2ac559458c89b465ba91091558f2a908e4d95211632a166acc314b5a589da6c48c9d6243850a6c8724c0a68cb15369f23cdd29cab14226c77285224291eb32dd9ad3)) (k 7 14 0xb31bb1f033b0e1e52c5b55d376970f93b2cbb14e5982e8fb451e5374a45ee6e94b34a291e9493b9bd2d0d8fb4c2ccc36391994a1a8a8505514d549939494d54b536629d986ab2d6aca4e4be773726261a772912f5994661b1e1f2b))))
(br 131
(k 0 0 0x0)
(br 154
(br 137
(br 151
(k 6 9 0x1772d1625db750f21e4e65a32d558ca049c96b4ae1e665492ee5b451ba555195ceb6958a52c49920d76c708f9aed6d5986262619ecc7598c3959154257737)
(br 82 (k 4 6 0x63c3d2d25ab51369eb329591edd) (br 88 (k 5 11 0x242aea9684a8a9ccec90a72a2c7c6992e851a2af3024ee8b2d) (br 64 (k 6 11 0xc7abc8532d1f16ba28fb2d25a65a3f931452450956897235a26e9452458b7d296a7a3e9b937a997c65a3e96c3c4c55b5690aceb26c4a86b0a733b) (br 46 (k 5 9 0x911550916a6ed4c3eb128490e48aa65719642aa69f0a73ea1248936398c13291e8d) (br 40 (k 5 9 0x34d5a6e98a154af32d6a990d35696a7908d5696a91176c1) (br 34 (k 6 12 0xa9374711b4792d4c50cad107d32a5648b049d8af59493afaa60b5b2aa646d1509d39454244216b454278211a8cab4b5344c12aa6531) (br 28 (k 6 8 0x16a63ddc93a6e32ed64de769f1bb531ba5a8b5154a33298ec3122608a93049235e95b04ca34ce68d) (k 7 14 0x153276a9b0c3f10a375893d8854f8cb57d864b0ca6391ea99273da4c2ccbb256b5a98f66f14d2455a6e96a2b4dd29c6523d521cda22ed8249a342bd5268982498242d4dda98ad1b4dd618d134a36a4509468544ad825482a91a6ee055925a9c9f4aea9a96ae25dd15094c8846e90669a321b56a30c2aa486d9690a154c15658d2ce5392d4266e9389c689226f24d1a2d)))))))))
(k 6 10 0x61ad6b3a8ecb26ed328698a771f13130c9baaecfcee1f2b26e8fa9f27156619616590e30d454ad318fa4f2f))
(br 137
(br 157
(k 7 14 0x174812ee53ace2ccbb30e6ea521e8c9434666f590a93166ebbd34a99532be96a868c91a6e8b3699deee34d530d33b93ea994b774ad2e46469946a98a559e1d4e5554307faf98a29e872d15a6294e5998f5863ed32dea2a9719b38a94852d31496d7d19232afdfd2f50e6f29)
(br 166 (k 7 13 0x13f46c98a73675dcc714e3bb8edb90e32d2b56ecebb98f0f21f55177371962a75f316364e6b72d13729c5394a9796865decb3aef5f09b4894e95b161e4dc9b99454936629ed2b6e84dca79695e5de3e8123e5d21e8f9bca4d65a729) (br 148 (br 82 (k 6 14 0x57b753743cb50579972747d5f6ea6e49d5f8796a4f15232e864688c43d9625c8323536a721e5aa44afa6f2b) (br 64 (k 7 13 0x2d4792345f25ccd43cdd1ba9b92e4da1e69c7c5d9268509b29d1f6984917d1f5a846d15555754b8cabc1865d9f6ce18a7dbe8d21a75216b5fe965dd9e8a6547d2fe97d14be8785366cb46e8bbb752d4649225a8cd2c6f2fa1ecb) (br 88 (k 6 15 0x5d2d45dd2f5acbb1f0d2668b5234d3b589b21f1f2d1a687a14af0b543ed634d674ac7b2eca32cc671dc8f15cc7c79bc348974295f59) (br 70 (k 6 11 0x19b18c7b0f75f12d24ace69a1e66dac3d8969250f336d78f2924299632cbb5904d93c549975e6989b344cb48a566f10f938ca1b8f64b8ee2a4d15387334aaaad52293) (br 46 (k 6 12 0x32c658ef9b0ccd9d7c3bcbc9f1ba5a9a76b0ae6f0b56590b592a62465e931966e99a628b332c9325d525d98269) (k 7 15 0x15e99244579159508a244de32c69b539543c6f4cdac3d92d4650f348ae6385ad9c5ae4c5693e30d525396b0f336d7650ee349968f82bd1f32d5a66a445d95e6e98a3d96a9937df41e4978c8c1878651ec8ca456a1f5ba1947b1063c92e9134a4c2d596232879a65adf69205799653c9d458ca1e69926ad3744c9a2c52d6cb59)))))) (k 6 12 0x10f234c515edd23663c6457cdc87a6e43d37a48c324edd31c97176a118eb51275467254539b49532d0a95dad68dcdeca4b55543d37566e2a515a0c735dad5b4ad46284dd43d595986396d3756576b1))))
(br 135
(br 148 (br 141 (k 6 10 0x15334c98d252d0c32cd9166aea90a971f0c729d1f59aa6699872b2eecb966a38c5a83470cd7713d86cb) (k 7 14 0xb347c11acd16eacc2458cc492638b3947315150916621ac651ced5647c8fced872b1092956614ab347e7625d2759cbfded8623f3b26d19518b3aff4b28ed614747d7f319163b966b3d2ec621252accb1ceca3ad93b2ccb38cec395b2ca394e4b66e26c7b22d7b8f93d505455251f2928fcc4c3958a709962ec2b326f2b47e76d3)) (k 6 10 0x17d3b14eb18becfa929daac285494b43356e2e95f2aca952ced662cd271b13b55d66969062d926c30c3a0a9a49d1a1463ca044baac49e870d46d4acb))
(br 147 (k 7 15 0x27cb3a0845af65f13e47529637304f96abea595f52eb258d6ca0d3c318ab49b1616327d4a58dcd66a7296466763356748433509c7a8f4b2433b6982045d2956a4b6326ed2d216589ed24b2aaa9ed0c69a14698d654e872d4ec9694ba1a9c42a5a6993fa5accafaa6699192d4d34990a31cb550c69ace5b5b18b978d643aea576b22acdd2d45b9eb2c2d4dd34e96466ea374a2b4d9b1f8dca52b) (br 151 (br 141 (k 7 15 0x599964b895acca732d56afa962ce6e0e6b38cc244a6127d21c5984de76b34251a28eb35483f8ee39acc8b2ed6ea50b16ea32508a74dd2b55b342b4dd3ba561dc9351c6731d6625c4b8be45d1c4fa1d96c3) (k 5 8 0x1165d8972ce76c316661947a592e5050d5aa332b1baa595550e5296a3250e82cb)) (br 149 (k 6 12 0x21469a873f51ccb33aad943a28cd17ba2a7f6728b216e96a1a78f1a6a6a63472d6964ecbdd1543a09455d5655ad3b8cc7d37) (br 155 (k 3 3 0x50cbda433b) (br 141 (k 7 15 0x98d242dd47a4d0c69a144396f3b2765054a50cc766cb461cab52cd3a797c69a866b1a6b194961a8650cd32de769f9dc3752624c5b5593b3365a16ea39263350ac0d3d494b5a6a725a9da8e9facc2cebea795f31cb750cb34fca7ac747a4852a874518652d3e5b5b1864254b1625994e5bb353130da63365a5aa331f177a5a7a90b2e30e8ecb) (k 6 9 0x3754152e86277458cb0c4d9094c4c3a38bb26d3130ea65dcb751d5330e864e53f5159f2cea3d2d219db4ca59364ee8696a32cb))))))))))))
(br 97
(br 139
(br 136
(br 98
(k 7 13 0x693746e8d2b12d4a2aea0cb3217ea6a6e7b25d31488cd58ca40e51a3489712f851b5154c4b5408b14c4e33909717562518adc345d274dd5a9769911a4e89d48b3a669bb1909d114992c52e505552d6621ec8325d5543e9aa9)
(br 107 (k 7 12 0x26d56dd15654afd371734dd370f464b0a8a464a959d569bcec51ab6a9b2c588834dd0f2fd6ec484494a60ded895485fa94b1b69555064f1b1332ecab4ec4d9571b588b14c87d4c552d326e999ba4cd2769a3313) (br 110 (br 140 (k 4 5 0x1414e53526b6d2c6ada2765) (k 7 15 0x1394a499d65632633b1559cc4c235995e4f22d34d448a52c6724cdb41636d9ca62949c422a87cad3756d368d89b4de267f1294de24a390d556728a90f98a832710f4d8c1295065653b9ba3e43d2720c4dccd1b4ed7eb7156448971dc932ac9ba6289aaa9b588b127cab4889b20d3226687a367f5c4ab5a8b166b4c52a52c4a725cd3335)) (br 95 (k 7 14 0x29a576624b97498c34102554492e8d11f23d1a23e47a36da2e8a926d5149cb786a944d4150b4452066246912204691c4790b238aa4aa8a2146d23ca254a9d29a27225d52c4a6a93974ca52ada24caf08257a5ca54553a24c4494a8accc47abd1ab10892953abe8b4b0220a2491294974693186ad44894a948c2348e28c89d25ca53c8a525d52cd) (br 140 (k 3 5 0x2b64bad454b34c1) (br 135 (k 3 5 0x2fe98ced1b2632b) (br 160 (k 2 2 0x1acb5) (k 5 15 0x97294cd3041292a69636c9d594eeb6c29824354a4e6e698852a62a9546d2b5))))))))
(br 101
(br 82 (br 110 (k 5 9 0x85750d4712b41e45d4d8e21cc792751a4f50915b2993a249aa4493879388939a93699) (br 135 (k 6 10 0x46a6a93a768d90ca191b24f43cb895aa535b795ca1a768dd1c9d84ea6c55236b227aa9a689d9a93594cccbfae626e865fcbf8da7693) (br 95 (k 6 11 0x4cc998bc4891f4713654a6b1f0e4849525c9344313a57152488e2b98a954471b48b9146be751554a4b247a628fa249391a9a93693) (br 160 (k 4 7 0x2b93aab0f22ba0c9723493) (k 6 15 0x2047d1e47515c3ea74ad2249ea1a286a8a4f59305cb686729890d4c6e224e6a1467d6344d2748d4365211aa8d6529b49510793aacea8d2ebeb5))))) (br 148 (k 7 15 0x515274c487a4e991bab4a62314750e686a3499ac89e8fa92a1a6e9d45130299d091949cb49ba60d66fa3924e988266bedd4644cd550fac88cd64aca67421ba8ca1e5fd66fa4b12e51889304974c56a6e91b8797e93155466b6a69ba1d58298cd45fa320d63ea128fab4cd448ad3169a13a86ad50f4652e5050f98890a1e4e99aad2d45aaadba81) (k 7 15 0xc125c6095b1943c26cc5435195a93e579435e56756b75152b23a9023148d8788d2bcc56e8912b4a95fd348c9524254d17e5acc42b73b50eaa47a5c5698a5ab75020f247a5c2ab656e56a4f95e56b754d45533412262d48d464bf25c8c97e5f15646adf5516a5f9b6b61e48d57c9755456afe9a1455a93e569564da648c8d22ad328116a5848d569e5ba25689dbd45988b98a887a326e9d58335)))
(br 87
(k 7 12 0x5042ed128aa6a4551a4cb4c94983192942b47d1dc8f4c86692c9491a93534a5448a396f294d4996091f44c771268f58b74568ea6e96a0ea2b93a8110255528a52d452a04e2234a554835a5698b4d134cc54d341cc772b51a388469ec7154a951208b46a0446a3c1d8d69d1a69acdc95a6729152ab58afc9484912e98ca519408d256d31374e24e46912e9896a24dba66ca509588972c552c5)
(br 143
(br 140 (k 4 7 0x56d6910223d354cb74c12245d656bfa8729) (br 110 (k 6 13 0x4cd1aad1d4972dc5b982992d44af2ec4adaa18f24c912287454de72b11a695a8e51e8650d6f290b2ab5734ae864e4995e6daa513b9ca5335) (br 105 (k 7 15 0x5154b21b332770909aac57e4d5725d9527b1765497e4316256944b709d2e48d40a6a498a92dcb93d97c5f93a668eea3893589324dd534ad435dc932963fa8695d1e528911a235622a53a28e5bac5294d4995c99a4858a4ec95317262da4eac4c5c28bf17c9bbba5c54d554dd71589324ee824dd419ac545569ad992b4ee82a393b49a6a44e5331) (k 6 12 0xb731535282529629bb169a8a8d04a54d5379d93b4a6962969ba9452ac5294d6264cd45424b129a4ed0952a63414a53595afc588a5d0d2b949434a5554e5334ae6a294974c682b5))))
(br 73
(br 107 (k 6 10 0x2f6a5a1b732a4596965dd0d5b1ba8cc4c31d36ad8b733161515624c9526094a2a4994645d2333927d3b3b) (br 95 (br 185 (k 5 15 0x4eded652d4f232ad29ca124494b611cc44c9d588caa08e652d4d0d) (k 6 13 0x52c9494a58c4cd326223c9496a56b16b649efe4c48f4362652d6369d942de378105731533145aa8bfc6f4ac3a978b56d6213346b1651509add55ada0a6a62d3152a273b)) (k 7 13 0x256ca4a4d6ad5cc2d4a521add1bac5a197f34c77ab863d97021024ea1f439d94354d0d31ee69b15a8ca1e52d1943d368f15a5293370d8757c94a6662d2c2c65298e053518f7313b3b6e92e2d4ad3148d24e99ca63313)))
(br 52
(br 157 (br 154 (k 5 8 0xab2fc89d2d0f21eb92968aa42a1a4b3721ea5d1519) (br 82 (k 4 7 0x1ba46b5d2b1dd131335496e93aa2bf) (k 7 15 0x11970cbb165314453c8a6a72929e4bb44d022a4c549c2ee8250ed3592e8b9174810bb44d034dc78dd1e449cf21b97435cf281a381b97641315335bac420a66629d466952608da62a3489976374c125d6e35e8e99))) (k 5 9 0x94cad5b26cb3a631350c5f92e6ea3c56d198994b2ecd346656a1d14516568997247a836f))
(br 157 (br 38 (k 6 9 0xab46c62cdc2386d2c98abf17e6b16558a8252a6ad726a32c4c9a94a2046eac48d628b0a056f1ccb946e66294da77) (br 31 (k 4 7 0x5baa66546c731352dcca3985fac4a55ca3677) (br 24 (k 6 11 0x56d3708958a829a94ad71ae5f0f25d9026b1021654abf232a9a6e32c4c5c8ae234a5368bf1ccb946e661528c976812e58a77) (br 17 (k 6 10 0x4dcab46c8d85755b5c16f1b4d5372ad6252afd1309926a4bac45fa95724d48d504b12dc46a825896f37329432fe3677) (k 7 13 0x1acbb08635aa63f97737137a3b0699dcc55a6f5b1651743ca048da6eb7588a9a0a6a2ad4ad70ad63c54a4e5d2dca2cd5621e5271b4dd2b53526a632ca31d05020e68dccc39e2c6d15d4abf155a2a32a9890e0e6e4d4cb130ad4d502334ad588975289ba6ab1234a53689bb749b46cd712eb94c85b994aa8f25da04a197f1b2e58a26cbf15d6f1cc44d6a6997eb946e6677))))) (k 6 12 0x94d6c266bf31497a59698c89892f296ecac37656bfae69b094b754d25d3195b4c2e5625657d948ada56a5afc4091edd52c4c8c91a4b9a743))))))))
(br 135
(br 149
(k 6 15 0x16a60962449ac8322a49e3eb3af249d2f4ee62bf23c93a6e5b9316ea6c6fcc7564b7c1ada60c9993959cdb1e98a5e60dab47e76b30a32c4d24c53b948b540a3210297548dd2cc8f45532c524ecb)
(br 141
(k 6 11 0x2632d525655745f93324d474dd377b10e5f99a2fcd721d536d1ae54d7e2fd66b7036966913482aa46524082e962972cd524cb14126a9314995991213ea9b492d335826ec64989bad3)
(br 105 (k 4 5 0x9b136456a6bf2a71f1315f8bf26e3e565af3b) (br 157 (k 7 12 0x32c5a9835293360d522a58abf0ab1cb16a290e2fc95314bdb5cb3c1ac49f18f18b535f89d2ad2959927658cb53c9fdd8bf2cccbc1b34a794d9b9278f99649d7725d574dcab59d2c9497393a629bd64a29555cdae6597b4666f2f) (br 169 (k 4 6 0xa5c7d371895bd36d714d2ac8762d374f) (br 153 (br 151 (k 3 3 0x156d71aecb) (br 193 (k 4 6 0x16b53c9aa9ebdd2c4dcd759aaccb) (br 181 (k 4 10 0x2524c95643d9c4f18d8f27cc7) (k 6 15 0x9b9ae598875ed8e4fa6c53d379493243a9b4b2524ca9acb136a7a6eab0c721e96c5997cb2f665957bf17b27d36a595627d97b3167a5af6334a365957a70b331c9f4da9655e6ca2ade26d1f639578f)))) (k 5 7 0x4c7168fd1c05cb35fd2f77131a3aef672524c95727)))))))
(br 137
(br 105 (k 6 14 0x272aaa5b295849d514df93322f4e4f8a8aaaa5a377b1dc9fbb9459d87722f073709f9b9af671764db4645ace46d3359d4bc7c7c4a5836ea6327) (br 140 (k 6 12 0x2a49b2fc952649d11b4a552b31675b25a2a4914b8994b4a959b144ca529d9394d53a62b74cd2369a91ea29359b98ec1) (br 110 (k 7 12 0x999339bb129b13735e9a26ea32d4a6aaab6ac672c529a9492f9ca6f352b244ad29b89921d3b534c19cd444cd37625364e58aa8a6b4b1374be6a2245aa66a21665aa658b2d0b124499629374dc6c9c9374b535c1b2a29f3552d550d23e94b3926ea5a66aad653226b2d2b2abcdcacac2a9d2c4bcf6abd565327) (k 7 13 0x3fded97545350c58691e408c54b84b8da98b1493b2cca2048949cde3c8a93349b315072d18a4dac2a78c54d4a8c9e5a5854f4b6fa316e626789545975eed22ccbbaa7294ee9612bc1acc511af294ecc59bad4a2aa23157b8d9299395753d7749e965756d434add2f0e0b346a9a4eac4b5336fa4352729a9dd2ee65155152ed221a6333462952a8a6b4d0a593a6b294ee6e5b49b315514d54f26b3749e5abf))))
(br 147 (k 7 14 0xdd2fc9ba326eccc5f8b3afeaaa59374a5ba8ccec204c7435baa5a332b17e668996ea628ab4c25487488f63365a12b5998ab5a5a822d66e19755505372829bb5d5619ab335cc58c94b0fea3a5eab25ea5a6428b46c4e0caaca45dcedba162d76984e912529ba98ca42c5126ea2a871450d8863f906ab1666ea2a3751562ced7f1b) (br 149 (k 6 10 0x2974f4cc9cae6a59a7634c494cec31dbb15156a69194bd37b188cd1cc759d37ac8bf25d4b1ba992ad295369e4be631b) (br 151 (k 6 10 0x8aa962976da2a333b2968cccc968d72aaa0b7455afeda2a6f610e94a76bf26e5db5cb35b841b752d52d371159db062892d94afd8a5f4dd4b5755b4cd274ad8d7b3ae2c2d56331b) (br 141 (br 155 (k 6 11 0xb1264a3ad69d8c5c1ace4c4a3b073b5f93b66dec5fb4c66ad6c187731cb358a962ad7f970cda2aea2fecb19) (br 143 (k 6 10 0x28b3b4e5312774118b4b18a2fd6edd14152f2eb528e0eebf1f56e13ba9ac5aed32964a89d314dd5f99b19) (k 7 14 0x129232969978b232a5aaaa08cd96d6cbeaaaa08bf3365a8c8acb5cc7b595933676a5d3c6ba76b588b335934a5331ba66a5aa5cee8e63dfcad8cd5654ba7ddcb0aaa5055519b2d52e9f6f1534ef56cbade99829b553754b4667696a66bf12daaa32d73325554b9da7299a5ab3133b6af662b2e8f67))) (k 6 13 0x5a4b5bea5252ca598266c64b54d466d468b3b167a2aa218fa2afd314ec9b37696d308926cd769d4c54d379dc548c9195acbb52cc62c4d352d32374c752d37296c7b4e9a43869adc8735e7733))))))))
(br 91
(br 139
(br 105 (br 107 (k 6 13 0x8dac5354a46944430690cfe76359315597c5496a3a8f294a6a8893246d621dd42dd17557c4168c3b20ea6b5ac657888b16410b958a7a51a42af9d9ec9da668da2315) (k 7 12 0x88ccd1b4ec24f1b2ec8ba1a0c2e4d18a9312f846abd3b335096e8af4b89528d3d235072b0cd4245ccc45153366a12dd456564597615e48972b11747928d21336771f1163d93f4564e24c95c4499c7d9a2851f5c850a3f2b848335098f86eac48da39045c93a8dcce76bf)) (br 141 (k 7 14 0x1331ec4da664c89b609cc8309b398c62de9b418ef651ae262a29af335f86b51c2ae626ba8b334d89b4aea621e95a6d37318d749c9b41c445face9b89ba1cec1ad114d8ee9da2c0dd306e69b5f855a66bf2f927425063b8ada6ccd4272e1274eee6bfc5ace0ddcb8be3ba1e9ba1a4c4deca4de229d926bb) (k 6 10 0xa0b168cafe565319bc44b1a6e376631f55c37537465ae26edd294c14d88ca6f2f59e3f3b08312741e1dbaafa6e5a8c128e323445c942639aca3a6631cd64ea6c4cc6320ca38893328d429dafd572b)))
(br 135 (br 105 (k 5 8 0x2a6afa76d71a25893a2cc9f53552cd055b344f9629d264a92856691) (k 7 15 0x15366c476ac9f2b298dec4b16c6b15339b5c97aa62a7779b8bf4ed6ca3a5e4bce6ab0526be35b34a559a9e98b0651a5f2b12b2ac5298a688912c545669cc3ba7d673b28ea98f69d959318c535cbf398afa5ea9b34afa5e5fcc429cbfb9a3f3b2b6c797ba9a76d7598732945fa6d0614a6bacd1623e98a769b4989bb354f4c53b35d571b)) (br 141 (br 105 (k 5 9 0x12b0d158ab216aa15fb5c7d25c58a442a66625c9da28c5acc62d6698a9d22cd) (br 93 (k 5 8 0x5aa33591ac54ab287133515376ba5652cbc50926b1) (br 89 (k 7 14 0x9d4ec49d7e47e769b1f423f2723f3b5f98ea52321dc331065e358a9244a10fea55f89dafc9b4a92d284dd58b5c8fa8eaf93b9b860a34c523242a54a527496aa4b199937504b14671a06946b04d1aa4b1a298e18bafafcab46522cd) (k 7 15 0xd72bec19569b1314d9ec29d9a689ae2be4bac46e92e55b34bf4d9cc35e665094e638afa6e5597f334d90c51d3b256734dd8caf8de4ad5611a4e92240afccd344d71716b57ec8aeaac99a9b39d4c9583756a4892e4eac48ca3ecd4d98c528a7668636b89514a60922cd0875c6a61dafd36830d71229b418e68b17e488cd2c4cba7e54d7362e4ec1a8e9d85f0fef6bf47d3693)))) (k 6 9 0x1ec5fa329b4ec54d3f1ed83998d71aeaf18bbd91539a72cd9db4c869ba8c8af69a9f2b25e95a329d9a6bb))))
(br 137
(br 139 (k 7 15 0x1424da7695a348b08f4a51abb2aa5151a5d1769d14d5653521d42aa88fabe9fa62b2da4b4d2d55a293535ec2534974c652d328ab1945a585151ad39c850d36664e89ca8450d159b3713ab526a2ab2923d532ab379c850a6cbb24c98d7cc52c36d4d66654e4edd) (br 151 (k 6 10 0x2e7454d49d11b7d306caa6a5151b4cebf6d1665d8b35f8b322d1b4d52e265432d1769693a51ad462a4e9ab744b6bebda6b37) (br 157 (br 73 (k 5 8 0x46c652366f1e494a364d53abf09d5f9766b99aa113ab52c294a36dd) (k 7 14 0x4b4d34dc2767eaba0e9bddca2a5259e364ea0f8f20e2344d174dd44933bd8bb5ad7c3352d698c5334bb5096a4ddba4ea7c2cd7e27e96abed725d571cda69b844b4c972853e570a317ed3bb8a755d07c7abe14ed326cb53753e6313f699761dc5725ca2d5d3741c2657659b5cf66f17e4b48d53895afcd72d4dd5d916152d13154627ed729d7709d9fd9ca2d5da687)) (k 7 13 0x973524b6fabf25a43932a12be31a524cad443ace4b9ae83b744fd272edba5096a374a12d4bb15246c962ccd73d8d731b4ebe4a45094e688d7698a1598a1499775fcd84eb744d946b52364eb4f1e176dd2849715b29cd7698b5285362d4a1499775fbb8b50d14d9162b6b329cd769926508d324c9d5ad7ed69f))))
(br 141
(br 105 (k 7 11 0x2fcbdcdc4dcf637c7c26d3e26d562fc9b4ae2f3109b29e62870574a99fa6e8a3756a2349d375232714713f374d84fd9d4e136ab1424da7d6626293aad1795a3ecd13760ccd59c879d95b4fd0f4dcb3a6f3b1332d5a3475593f276bbcdc66ac3474f8b9ced2943c5cea693a7e9dcc56722a505bb611ba66cde2ed7) (br 93 (k 4 6 0xa926cab12724d335fa1c2a65e8b8a955a6ed7) (br 85 (br 63 (k 4 7 0x1757e9b2d4d131c4398e91) (br 84 (k 3 5 0x59afcb516d59b34c1) (k 6 15 0x33409a93adacc9e4b6d6499a8b394a59a26e87a5acd6b96a2cd8229244b749d3057e9b13629d2224e94a44d12d5ae166479242927259565291e59a8d))) (k 6 10 0x8727639afc6e96a87a6e10c735fc5c50a7c338ee539ae49c91264d7978cd35c912b8c64facc2a527668a728e43afc49d3b5fc5d3693))))
(br 105 (br 143 (k 6 15 0x336524c69a4cd4d3315e04b49b5c4497749d3763d473d86b9ed9937a6cbdabf0649cafa58af49d8f1bece284a726d9b3b17641e962969b9da624889b668c1cedaf17) (br 131 (k 6 14 0x5854535c318d759acec7a4e4c52795ab62623cd1e96c1895cc56d514539772756cd7af9454c498b5ea6ab131a9a4c4e96559d6d4949bada92d159a28acd2a6a2d34c5224bf989394cdaf17) (k 7 11 0x26ca72fca2cdd3135c439314a537ac855cdca735d9a337073b2629dcac27d9a98a763992208735a84c534656334a6a2b3154d3b296a285352d3b5159a9f1425d86b6898a1f8c537cad3609ba9a6f3109d98d152727695abd7e26f7b26f6b1a250aac1daec9b9564dd773328a59d569bcedaf17))) (br 93 (k 6 9 0x4dc57a96ab57c2494256d61af8a99b8d741d379da97171274ee2ea7cac4dd4b8ba5e21caf52d2f9da571f) (k 7 15 0x26d4f09b23527509521ad27455a218ca34794ecd2d4c12664895e31afcc719a988cd31ce6319470f1562757e2ae5a9b89f54cafa62ab35c529af2f2e6ada633b87843d9a17f074daad471bd2f9592f51c63a4e3eb3)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, true), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.main
