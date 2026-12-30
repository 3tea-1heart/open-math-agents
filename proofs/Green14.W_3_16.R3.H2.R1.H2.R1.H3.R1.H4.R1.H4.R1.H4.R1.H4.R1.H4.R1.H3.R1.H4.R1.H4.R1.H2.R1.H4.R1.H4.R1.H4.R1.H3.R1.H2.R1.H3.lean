import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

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
    ClosedState 115 238 (0x200040c00000000000000000000000000, 0xfffb2082000000000000000000000000) ∧
    ClosedState 115 238 (0x200048000000000000000000000000000, 0xfffb2882000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 133
(br 90
(br 88
(br 93 (k 4 8 0xa52fea7a3f231a3692475f4b505) (br 91 (k 5 9 0x48c84d3488a02a514447c83495363f9024e9b438a02c1) (br 87 (k 5 7 0x244508ac3f23c84ab64a69a25cdf368716088fa4eb19ee469b) (k 6 12 0x43c278a6a1abe1befe0a14949e969bd5fb78a69124b94b37125bfa9e25c8d053f82492d928ea6b6f484dbe3e13b01445056fa6c2730d4043d8716092f25285368f))))
(br 130
(k 5 12 0x264911232253623e9b59889488b357b44273231d4895c4b38ca9a959a2a123a26cb794a72c1)
(br 158
(br 128 (k 5 10 0x4ba44c12e4810c129536418834b86f4d5961fd666b29e479be87a1c294c12cd234db72a593279) (k 6 10 0x86b449ca5a92ab23ab0535125475a23c84c9ac794351d1848960ca42cd6948da225cb30d69b2dd8247cb921d4319))
(br 165
(br 60 (k 5 11 0x1bc52a9e4f43c27473284891d4de3ba6c35abe87a2ca698291a3cb7) (k 6 13 0x8f94a870f64b8de2b91f1bc974384ba1c8223ea791e6f9ac9e9b0de4b90e8b29ebf87e15c878fabe2028787acc1827b37c8f4d96645abcb706b6890248826cd719608c226e022453a5d))
(br 172 (br 53 (k 4 10 0x53c8b20c8743cdf10e8f32c87a5caf) (br 46 (k 3 4 0x2e468aecaec049d) (br 39 (k 5 11 0x1366596e599fc5296660e3c4dd3c8f37d0f26ea3a9e879be87) (br 32 (k 4 5 0xc12dcbb2ccb791e6fa1e87) (br 25 (k 4 6 0x4caec8b2ccb725a6fa1e87) (k 6 13 0x2cc7b20ccb06d3d94a4c875264de3ba6c4d9063f07eb709953e46a68da449828f1670f37c26c832ecb332e6eab95714a9daae7b5aebe55d6ba785b1ccbb479be2ce1e87)))))) (k 5 9 0x21259cdc60a9a6f0f6b5d7c8f53c464c14db7d0f))))))
(br 130
(br 140 (k 6 10 0x2f4cd2ec91abc1c532b32dc26502b8a2eb90fa45aae2d96e6fa2ea1246b497259b44ab8b3264da284bb5ecb925cb6c1) (br 132 (k 6 10 0xad44922589154e5733726ed11572451b4566f490b394a2e8aa3a9cad34315aa485b5c922589a32b) (k 6 12 0x9ea6e99625595a4b5ae21bd2358982ae9371239b9bc5116c8d1239ba0da26fca457caf53c59cdc59c7da349086d3d175c9be1b58339)))
(br 135
(br 104 (k 5 8 0x1321fd52234794e8a160acc1d50e5ba2c8f12a4e96250966af) (br 136 (k 5 9 0xa95b95f5916e60a557515256942284a9598b765b3425cb3254a19295a809beb1) (br 128 (k 6 11 0x1231ccca3ba32831339194ab722c57962ae8b15ea5c64d7f5354399aba03b3d1dca1c664ab30b93c95e3599acb) (k 6 12 0x5cae2a88e214479589832527a96c742b4bd2dcaa94ab3438a9274a52ccad1426089359af450adcf22bc3daccd6658a126450e66b3132cb18252add9b19))))
(br 140
(br 102 (br 80 (k 4 8 0x304a52b41ecfe378be8facc59b2c3f93aaf) (k 6 16 0x3fa9e8fcdd2352c5493a529328308360a02a8a2229132608cc60a12809724c8f44e93247144224a5404b93f89e8f9be5b1265699416e8354a02295824c9bc23e6fa6caf29582444a530489549328d)) (br 158 (k 6 12 0x609748f9be4ea1c68a024cd827922eafa3e6f96c60ae2a8a02650a9294ad2bcb716da28092945c8bccc5b609bc808df16d82970fe266c143860a1c4a2cccb198b3304822dcc12795ea1) (br 165 (k 5 9 0x2a4a5344ad2e41e51f4993ab70d12dcde1fabe8faccaf12e1bd1f598971bd5e6b) (br 53 (k 2 3 0x59d64af) (br 172 (k 6 13 0x1ec41dbc7f23c3f91f4f37c25c659bebebf87e5fcfe2dcb9478c12e48fa79be790fe47a9e6f8a2c750d4b4f2410bb3048f51edebf8b93069e6f95e4f0a53056e5c95e5d) (k 4 7 0x8b9bca3a2eb5d7cafa3c99a2ea3a569dd3cdf))))))
(br 150 (k 5 8 0x8ea850d2a28d13d26f593fad3395149388d8fa3a8bca4344979b8bcab337929bf11) (br 80 (k 5 14 0x17a4ccf5494e6469aa970113580b05154749ba4a8eb4455e4a808cd9baab11) (br 70 (k 5 15 0x32c94860d7c5f1fd4f37c92a0286a546f93c4a8c65d1aeb218295ba90143696494894059b23) (br 145 (br 60 (k 5 7 0x23d4f162a599a9ec7cdf12b8495f9293d8f8b930501a79be97) (br 55 (k 5 9 0x2bc55c8f32e6f5f37c809a288932cad3c58a9666afaaaa7b1f092ac57697) (br 50 (k 5 10 0x163014452952c8fce458cd53d05cc24531849937d629e92a97) (k 6 9 0xc75f534972f45793d5169e6f87d264df4bda43f9254ba3e6f96c264974aa7a66d5458a963194b59d3d15e25caf258f65bac429b350651)))) (k 5 10 0x80c6d2b47d350b32f60254983254545653547e4aaeca42e56228f5fb394fa5ab30916311)))))))))
(br 139
(br 93
(br 130
(k 5 15 0x246ad5554d45612a09824ca73372e53d44c264b92267e889512e4d144646335132e58319)
(br 95
(br 67
(k 4 6 0x3f8ad9fc1c3f46c2b67e8f)
(br 55
(k 4 9 0x23d1b2c5825aa6c9d16b46e0258a94ad)
(br 37 (k 4 10 0xc12e4235463b9164d95e5698c609d444972a5) (br 31 (k 5 11 0x13a1992a8314a50c5341d365698c5893a569ac7704f318ea46a8caf2468f) (br 25 (k 3 4 0x28c7f1ac63) (br 19 (k 4 6 0x20c8f2bc58a6c50d074d95a0ea4693d4663) (br 13 (k 5 9 0x8915a38a34469dc51a0caf27451a0e579063fa6c8b) (br 49 (br 88 (k 2 2 0x2549b) (k 5 16 0x794d9124288e419163bb04b52e4af25422d12288daad1295ca2219a8180a9475)) (k 5 10 0x2c4578fe56c9b1ad4615a0e8dc8c3ca325ccec4692a58a0e4e91950d3d41d4b6b)))))))))
(br 90 (k 6 14 0x4445bc0423e0256c7b92e0c4790eb7abea78df6709980a825c95268a6a94a5a5350792a3b3d2024067a1b50792ac49693f296321fd1f23e6e1fc8f258df13) (br 140 (k 6 10 0x5718c838cc9f983371379fa3e3f91c4699ab3a7b2311e278fe3363e5b2528091244ccd469949e93d6090e899bc266870f683886969ae7a21cb71ed461be2683) (k 5 10 0x454cd089344b9589461624ac0507ba93b515299e8a31472541d1f3357546c8d1d)))))
(br 101
(k 6 11 0x14719424a892288a132914283a4a9ec542bcad2a6324fd7748d424891954529456129d226264d64f45d21d6727e83c4c43a8d6a2d52343d7a15e4f9157921d7229a43cf48cb356f01)
(br 69
(br 78 (k 5 11 0x252879465296a5b933010b5334bd2de0256c25050bf2de0f19) (k 6 11 0x18252c64136a50d707304895a85ba945796f070eac18c8b78784ccc23f8d70710737a24c15fc042fd055c91130542444b94a53992a7a26eafa96bf43e0315))
(br 81
(br 88 (k 5 8 0xd12e492a030f24a1e45d1b49d80ad45697289c148a9125ca22a1) (br 78 (k 6 13 0x8980880a3b3942529465a22253246542b513ead0894951a5086d2845f22632348688d23c913192454a3a93ebf0b580a3246542b7) (br 128 (k 6 15 0xda3f88d4f45d44a949111aa108d574209f46d448893c93250ad44dd1a8c86b5ab442856aaf09b5449f4657ecd26aa18df21e32b90f64c93e43a323ab04999821ecfeb7) (k 6 10 0xad9ec9b07b1ac9b8c9a284ab64649b46e52891a25cac2344b92b8d63a939504753067a1527f1ae4b15))))
(br 61
(br 77 (k 6 14 0x1748780a22b520288a84a52bcad1292ba4ec0489145296028ecf56a50a0ab106f5f5234456a5290a5688357b44224994654246a0acd1152365284a32809194eadc202b541562c1) (k 5 12 0x2c5133890e2acd431d0c8fc648d0d68f1072535b589018fadc57))
(br 57
(br 77 (br 49 (k 3 4 0x2c5191830116a89) (br 91 (k 4 7 0xb14f4c141d190bd334868a9830106a8a8da9d) (k 6 14 0x4a98236ac44f51947e468aa0e1a9d47f107454da25512609bc48c60c1cde1b080c8c8321a2a5884aa24de608fc80a4a272861f8ce1630719d1bc18670b53052780c6c60c1e4657))) (k 5 8 0x274890b11fd3e4796e5b13a2fd3e579ac8096f1b))
(br 53 (k 6 12 0x4cad4a52a4b12e42454a4d5195a9725889d4fafc4892a4f96b37abc15e4f8b152c053d344809a3195f8a51b51b37c809528ca23075a8a511233af4ad46a0a9b) (br 49 (k 5 9 0x3b11f5b91e2d48f27d7e5b0d1284ad58a322d45a94266ac60210abf11eb544a6c3f8ae15d371b) (br 45 (k 6 12 0x294a92c452b042a89f8cafc5fa1c3fa3c3f93358a3eb70b5448bf4162a4f60e608a1424d12a48093ab52b4b730496334ad2c457304335622853ab7918369123fc045a5794e60292ac45ba76769b) (br 141 (k 5 9 0x16f0b1809a2669829b0fe24f015955b2833d4a536bf2024e9094a4b7c0506b7) (br 77 (br 88 (k 5 8 0x3444893a578839bc873fafc2de0214b014b67a1543f5764ab50cd2760268a8505) (k 6 10 0xad2a54a3462a7f0bf2d4868a8da5298301122508af2b5a254a74445422859a688cd2748552952284a96083a9bc6f91e874156a89)) (k 4 9 0xb712a10cdf2753e3f91e5796e4b))))))))))))
(br 145
(br 73
(br 140
(br 130 (k 4 8 0x1be4ca84c12e50911fb592928515abb4511) (br 81 (k 5 11 0x1f91f3f27d1f27694933a50c12a479286da4ca4a80de4689424ca7457932df) (br 102 (k 6 11 0x282712e46fa2499444a10e250a02264a1c4a22550a52bd828488d549724c9ac1bf7f4aeae88d1c26542ad) (br 95 (k 6 10 0x568812b5764b9bf5727b450af1ccd62bd36274b9204ad5dccc3132968a124ad29609014a4795297a569b4509725d9367f) (k 6 14 0x97266276029490d4749d2f497a585c9764ca0497ba9014a54725ece37d691fc40ccd459e9e429419c9760a02b32b4af15ed12e69652eeab38b49e54525e7a6b)))))
(br 128
(br 77 (k 6 10 0x3343f902b116e40a543f9e4578b724af6ab8813693f20eaf55d223fafc52889668ba3592aa595e2bd7e8d17e5899a1d4de3e932a1) (br 165 (k 4 5 0x9917e51cd4669665797a8d) (br 93 (k 5 11 0xcd282b48febf16c651bc3f96e4c9e45f92a66a342da5ca3) (k 6 11 0x611f4991629716ea310c6888941cd1ad95bc5889346f61fd0f4eed65b20e6882c90a8d17f274d6764b12e5091a2dc8d3c92a669467b0bf25e4e195419a89d2549f334b32f51a6b))))
(br 131
(k 5 9 0x8fc94a88c186d053d1a32d4d447da31d2662fd762f563091762ed7e2a33b57d472f56311)
(br 134
(br 136 (k 4 5 0x51c929bf292ce2ccdf5f91b33) (k 6 12 0xa325471a6a764c88d26ca92dd2794b044c8a92dd2794ac42a52794ae454972297574cca394b0220b51bcad224f292c6b225c8da0b444da9e688bb4b91a4ad2957d7f09))
(br 147 (k 0 0 0x0) (br 143 (k 6 13 0xbd26492a725263ac10a8d153f92a7a4f6829ca5a2fca18ab444d91b050972fc91416a21e50558858ce702415a2a0c2468aa260c68963632bea8d164a554d14961329) (br 158 (k 4 8 0x4e44fe4ad116230b22609a2a0ca505) (br 146 (br 135 (k 4 7 0x13558932549832926711) (br 167 (k 4 7 0x2fca3a8aec9d2da5462284ccc88a12a8a8315) (k 6 14 0x4a5154ec7b212292aaad65dd7c58cd652a8a2a67c54692d0a3a4ce0d4bad8a4c552956e57570b75faff67256234bf25c4b97f5f2d695d4535948b3d457629b5f5456d8a8bb5aca4cee673f))) (k 5 11 0x1454e557445354b45c9431d41469e234713f84a0a87ca45097226cb72a5a315)))))))))
(br 91
(br 93 (k 6 12 0x588f22555217c7f518af47d3652a0c478cd13e326f0c13451f5d52a3447d47c7f518814259a8d15234446aa54627562b509b2c4832148d254a31371f2bda22548f2bd8305) (br 78 (k 6 10 0x24a3e96a9b28c66b2c80ca44aa825699616a9b2cccb80963090bf28d0550a1294c644694239962a9) (br 88 (k 6 11 0x2841a35b4ecb615c6f20b1f3d95b8da0c2fd05428a5285062a52ab324a9e88f4251b8693d809014893356c83abc31a531f1bd0609e36ad4328b24a8da915f8b51e4a350894b45394260a9b) (br 128 (k 6 10 0x147472764dccc519966697f1f2363d946659fc2e99a4a84a90a9b1fd7e430f69d8814d8bf8d996284b93f9344ed06399663da36285366595c20cb639a363d8792859661) (k 6 12 0x82b2d7b56c20aa1304a98ca52606128889b2a5a221218d04712049123254a85113f88ca3e834ac82b2cc315)))))
(br 49
(br 93
(br 55 (k 5 12 0x2c4a914f6696282abe624375546896a408fd7e35a6c77132549fc3387e65abc33a3697) (br 175 (k 6 12 0xa8a2258899809fc4b9465f11a4babca88c23896268a031f25649d194defe01867c992bb58d12d6ae158a5838c111a8cb4546bf) (br 187 (k 6 11 0x47caf1a24dd072bd3f47d376d1fc132a33451a2bd1f4b89ba0f834a53b5f91f82d44184b55893b5f99b350be8f95ea9) (br 43 (k 5 10 0x51b26bfac6bf2bc26f2a968874f0994197f58d3695cfc3f93657c9d07) (br 199 (k 6 14 0x4695309182849727d17e178be8f95ed10beb52ae20268b2f1f76d8753d2755ea622a88a9a83d3d8717e3fd5d2747f4e8d8fc8f85e2f9374fd075f95e27) (k 6 12 0x8fa0ebf2bc99a22335054f63e9389ea3e971dc17a9a7fa788d1150911ab52b4a508a8fa8d7e58c4b97f4f49d5e14699114612d5059f88c9259aaa34f61ca7ac71f49c9288a3096a82cffae3f))))))
(br 101
(k 5 8 0x1424259a4aa0b1f1298fcf45c94244c545793d28d6a27a9f2d49926d7b01)
(br 77
(br 88 (k 6 12 0x99202b2a7aa7ad4d11015a9424197e572362b8bc405295a97e6b1468386b41d1e16caf4f8b55fd6c2d4a1478a6339468395b3312e344f6ab8b53354625c832fcbd33a0f1f) (k 6 14 0x5f92a5195e6697a27ccd2f4af1a240afc5195f3347cd61acaf0109e378508ea42b44454246f5f8bf2445b4f8d11bccd529522a57a29e6b56d3347d6a89))
(br 61 (k 4 6 0x15e6b47c5710f4fe02285013463e4d562a3) (br 57 (k 3 6 0x23e2b9632b1fd1b) (br 141 (k 3 4 0x1010fea7a7ea3) (br 149 (k 3 4 0x1ad3d0b544c7cb1) (br 45 (k 3 4 0xddd6c8f2b6a3) (br 29 (k 4 5 0x8096237d37bda8c2c5462c46b10d2f3b) (br 53 (k 6 11 0x27c972bc41d2e23d5f5b11e8f8df43ed7ab0c1468b14dd5229b012031f43c5fcde6a8ca8c479be1158f534df1bf0f4dd478b12e6f95e47d77534df4dd477b1375792e1154d37c809633743d473b) (k 3 3 0x21f5b26683)))))))))))
(br 79
(br 101
(k 6 11 0x54972408e2a0922465431f075548f2389124894288c54549229d132579225094a2323ea4e792857202aa8e7f50b357b01)
(br 77
(br 68 (k 4 5 0x2a4a50a166accc10debf) (br 63 (k 3 4 0x2f4b323e9ea0ab5) (br 88 (k 5 16 0x5aa7a651c40ea4cc04a9425110e3295a96666c348690219522bf414952b4a1) (k 4 7 0x388f227ab52bd32408bf2f4eb01))))
(br 81 (k 5 9 0xc1445121d529266024ec6426602448894ea341ac5a9ed1b5c87b669fc5c9825a962a9) (br 61 (k 4 5 0xf31923f052d447e3283) (br 57 (k 6 13 0x12723eaf9675b0a795e6f97e93dad0723cd62b12cb582e8391e41c564fc8f29b0725d2c93a6a8c9071b) (br 53 (k 6 10 0x11a4a9325cc044ba247f0fa4ca745fac48d91905d1bab84f479be1be47d6d1b9b8468ff012c60e52d8b64d7f2d7570fd3715e3e83) (k 6 8 0x37c418ef5723c8f90737eb647d5b5993f47d5bb596c41cb614d5705c58c1d064dc573b26aad8809fc3f95d071b)))))))
(br 43
(br 61 (br 93 (k 5 13 0x95232bfa6aa34f52b0a30de32938e25f0bc28e32a8a6a4f1bc8f1fcaf) (br 101 (k 2 3 0x5cabc9b) (br 71 (k 4 10 0x2c8feb14146b13d6a669829b) (k 6 12 0x142b50892d51a3a93a58a8c2e5667f0891d5460e2b53353a58a0c0da7f0bc3f93c6f16235a0b1f5a83fad5666682d49e892c46f60a6c13a4f44f80ad465334a14d8b543ca15191aaf)))) (k 6 14 0x11b1625aa6c599dc1229999d9f13d363bafc4d89b5ad7e7f03f99d930ad36af23c41d1b4d91e8313647b2c8d996478995369e2f6b5a566723ccbafa8e4164ebb))
(br 37
(br 55 (br 93 (k 4 7 0x13759d1d2bc82c7c4d91ebf20299a7a5897f4f) (br 101 (k 3 4 0x2131f45501) (k 6 13 0xaf1574def71f51d330972bcd616cbf178bd60c94afcaf3f8a5a5615d5da714c5ec1e3e47c8f2974f99a6c4cd775cd4f8fa8e939cc8f91f4d92e479ec83aae6f8af13cd6218f63fa365f9334d91e83))) (br 163 (k 6 11 0x13aaf15e7f4551f08d578be9fa3e26cff6d296454bb9f8fe20b394455e8fc648f8d150a0b5137d27) (k 6 11 0x10f37c9387f2ee7e1fe1e0ee41e9e3e6f8fc93a9a2ee76465279487f47cbb5e82ecf33d1363fa8ccd0fe4da55271f84dd6c23aed1f13e3c47d1a38a3228cfe20b1f4d88d1c4b54d57777)))
(br 31
(br 61 (br 93 (k 5 10 0x27b1f57caf37ec39973f49c3f89e4f63e57e9c57f0c38901444fe8f1359f8df1b) (k 6 10 0x519066593647a24489327f1125192e28cff1f1366692e2d4b93c92a47c6b1fd47011123c902488bd2ce0223479255a29d)) (k 6 14 0x11f0bd3344a021531f0bd334e8fe9b04f4d95e3f91ed59ad2b17f1b0fe1ae968da0c8aa02cb11e4b8feaf89720c4f1767a2051115e47b0499668c12bcad2957e3060abb))
(br 25
(br 55 (k 6 13 0x51d1f2367f0712a51e598993faecaf23e358fe2575f47d764795e1c52e7b13755c1723d76cdb162ecf6a5a36831761e53d1c53580b2c73) (k 6 9 0x1fc9ca13354652709a91a8f2bd76235358f89c49c43ad88d17caf5d85da35351c63e2cc4c96a05ae659aecff5f0bb4695f544fe2bc97256a332e324664f47))
(br 19
(br 55 (br 93 (k 5 9 0x8d2a49b27a469195b49b8299b1f24eaf2566597b32d6bb3d7c9ba3ebf) (br 153 (k 4 8 0x11e94aaa35a6d6b16ccb) (k 6 16 0x10767c13c73cf94c5899d363b89b3d94b4ac9b1ed2e20e808ea9b57883a6c775f894aaa9b1ad0665c7c2bc8323d964325647d2753d3637d1b1ed2e4789b5799747))) (br 93 (k 4 8 0x15e4b93a51c644785e57c9c4795e8d0be47) (k 6 11 0xbc9b2bcdf23c4d8a380829abc8f37d3a32cb344817a6d2737d63470245624493a8f16251ccd8093aaf4d9064315b4d99628e1e6f9ac57a7a1a29b2cd631f)))
(br 13
(br 55 (br 93 (k 5 8 0x8d96ab12341334f57d1f41b344f527af87f26e3f05136bf) (br 101 (k 4 7 0x28319285094451519b01) (br 65 (k 4 7 0x839beaf2cc838ea4e855414fe9b1ed1b) (k 6 11 0x14f55cdfb59ac730ec3fa8f1b2661b894af67f29f3320a33c7d47bf87f0fe9999c2bab85f99a4c97b8113b552960e9b2f6358fecda568d88299a7f57d360fe95a6d5e2c49d1fd2e7b)))) (br 163 (k 5 10 0x469425aa827f0fe8f93c8fabe7712e5dabc1fd665d97c5792edf) (k 6 11 0x80a7f51147354649fa6c5892a4de0b1f26a2bea2bb1664d95e2f8b32bc9726ccb3f8862c49552c3fa8e3e1fc5f47d535dd7c4163e6fa1e4dc5d9467f47d0f37ebfa7)))
(br 55
(br 93 (k 6 12 0x5ed3c809a35f28a3f92e3456a1fd06278bb3d24e368fe4d886aa5351fc9b418f2086755aac43fa6a266322651acd182288af304eabf1094a55da8899214892d48d49da28889b49d622658305) (br 101 (k 4 6 0x1054a48fc25114542bcd6668f301) (br 65 (k 5 8 0x839beaf11a52afc8f1123a9053fa6c8f88622536479ec3f9671b) (br 61 (k 5 10 0x1624dc7c43d66159ac4310150a1258a362d59b335367f06b4d8fe21abc3fa5c8f) (br 53 (k 6 12 0x4048fa9e93a1e972bc7f29eb3a4ebda56ab82e0972988e1bdec93a3e23e2efe302bd1d49983a369b1221b8b68f) (br 77 (k 6 11 0xc9aaf2b46d4f0752949980a7a414bd6262a5fd5746e5241d1ba39fc14c73c486e183895572662437556fe0dd5516c368aeae1d4c1264bd83c7c4a48f3a9825557a2253333) (k 4 8 0x82deca5d7e3e9996c7f0ff1b)))))))
(br 187 (k 6 13 0xb32ec579768d11f2ed1a6fd7c16a4c88ebb2bcb328ebe6f9fc6f962baab2a599b350a3808cb8fc649fabe255058f8b5264fe9b) (br 163 (br 111 (k 3 5 0x589fcaf23c97) (br 147 (k 3 5 0x42484a83014f519) (k 6 12 0x5da0a972842f91e57a34659762792e4455e47c648c8b12771e5b5199f951178b12249daf83aa5e3e2d4a11948d57a6c23e5dc6529405112c56a40529446ba26529a095126d1941e127f))) (br 175 (k 6 11 0x26c2d5664d901659fc274894fcade5c7f4d9016590c2bf06274b11fd462cc58abd0fa5c7c1b85e1591a11c3760cfe2d4832f95e1fc672bc5fb3a3e17c5a9fd46bb) (k 5 10 0x15e2fa1e6fb2e6b21f5b0c26f9fc6896a51aed1f)))))))))))))))
(br 91
(br 130
(br 78 (k 3 4 0x424bb4a4b1) (br 93 (k 5 12 0x3cab2b4a9ad11a3150f2814e468a2b1146468c242bda237916c1) (br 88 (k 5 10 0x12a9bb44ad284b91a294cf4a48ad849722b53d2e4512ce531f16aa6c34c1) (k 6 12 0x5eccb56d4d1726893634522469424653d47cfe2e519344a12b44f942cb30c549495f5ac8f2d6a0a133f49d0f0a12fade4795f479591949d0f9e8c137e1a23aa2a8ed11428c9f4df4263e93))))
(br 136
(br 93 (k 4 5 0x66947192c42a54683962b5) (br 88 (k 5 12 0x2b44dafc5061aa1a569bac2a4a4a50a02b52569da030f) (br 138 (k 5 9 0x4954934468a92839fc4ad3f5f83ca12bf83a5a87a4c5fa6e87c0547) (k 6 11 0x25683afc83cb4609525095b192770f17e87a33290798c9434711bad8c199a8e2cca53f8862f4cd3049a254bd3344da36bf2b95d2f4bf334953089fa4e94afd0f4652701))))
(br 142 (k 6 16 0x334bf0a93c90209b28d03194a5092f43054683ae57e4648ca0ea98793325ad14654293182428849c465344a35aa5a146d1508d124a9ea772987ac447d4295a5a87c542cd429d109346329692abb) (br 157 (k 6 12 0x3062a4e9771921e9293d51e33010d10b3498fe58c34ad46d7e2e4d12fc838c85dc35193056a4ac5522b5d2b61f29) (br 148 (br 163 (k 4 7 0x182808934057268c645652786a368ca12b5) (br 140 (k 4 7 0xad126d11c47940480926b9126c1) (br 150 (k 3 5 0x5fa96aca4f0d) (br 90 (k 5 8 0x404a6a1a4eac4a9093ac4bb86a944349d589b424f0d588c2c1) (k 6 12 0x1623fc348fad645c051b0da59c243455d2b48dafad2a08afcae1b15086acc6d499826895b435624e8cb808b91f4ad3450d8ac3cc195aa9a1f37))))) (k 5 9 0x142234a149851a853a5dc648fa4e8aa6e5a8cb878a3cf4a32fe33010b92c5015f96b09))))))
(br 157
(br 79
(br 128 (k 6 11 0x99a8a5295751d37b4aee9fc6489a529b9575144b916bf17a5fcfc5aa669fb042f6962f6265fdde32464bf8aa4f351412a337466b24de2711) (br 78 (k 3 4 0x334b12a491) (br 88 (k 4 5 0x17e5aa0b2917e8296b11) (k 6 14 0x2858319232a0c743063244e5aa0c4460a224891925d520df609724c9071925caecdd05266bf4488ca0ab92a482a22892d4ff290a10fe812a4c18c88cae60a8e892b04911518ca5aa994a2315))))
(br 61
(br 93 (k 6 11 0x46a0b370e24aa5c46919828954b851a22b520c93c14be12e7f1784174ea99fc7f5f0b15a8b5af8b52d9194b50517d064bcfc468feaf) (br 128 (k 5 8 0x4650f26e93a82a58df2bd3f8c89ec652787ca460cb5c4d3d8c96b37e1f35) (br 78 (k 4 7 0x8ac6494a4a5795a8a962d1) (br 88 (k 5 13 0x1371a24c9bf0504dd2ed1184993f89e6f9e4831a25ca8494a4e9aa230f086ca53d4d906b5) (k 6 12 0x22223292b7c88c3e5211aaf37e8e4652726e7a93049ae6528889b2bda25a9fc1a248ad48d1e65216b2945a7a419262d4bd1fd3689)))))
(br 49
(br 73 (br 130 (k 4 8 0x95a932950d3d4548ac6487a7f13) (br 135 (k 4 6 0x13d9aa53190b12f66b0116266aeb11) (k 6 13 0x9b28cf2469015089c99abac4529a08a15070e22b114d6fa44529476d224f29aaafc142c1999769e93d808689833319b0188852cce3a37caccfd2794c6422b5988a3a949194e52989a7b2d))) (k 6 10 0x5b4cd1280962a32fc8317e6f8d69b16a82ade46d072f882d6c6b3f8a5254466ae171166741d7ebb))
(br 43
(br 73 (k 6 13 0x146238b6a5a342fa0c282b3294833f8bea107d37e3222a449674f59c6f9473f41e223445dc663a28cdf1ae52bf11a2c4a35f95f0f1158c93f43e2643e1b05) (k 6 13 0x7908659976b54144d89b59d07418b69b88da0d474dede4f03b598b345851d7d7626eb5285362d9fc3f84ea8ebe8397c345363590659afcdf0b930546359170f))
(br 37
(br 67 (br 135 (k 4 8 0x18258a8c5892e831ac93106bf2f6b3) (br 111 (k 4 8 0x5495a669829b17b4d52635afc3fa2c66972a3) (k 6 15 0xbb09720c5d91e32aa94244e5a82893a584f52c5e20a47545350ac8d1c4be25a82a5cff3f25a82a962ec972664ba0c9e126973fd3c3462aa893a58a7a4d60217268c65514de52bf))) (br 163 (k 3 4 0x25a9716d4b) (k 6 10 0x43c49d7e8ca1f1121e96cd4a7a4eab85999c972be1e20b4f41d2725288c3c7fa70bb456329ca6a2330f49e524d60245493ca5011fe3c52d555f8a5ccd511bf154a6329689aca5014461f77)))
(br 31
(br 73 (br 130 (k 5 12 0x2a2a7a929ea868aa268cb442ed2e3ca6459a224e9f4df) (br 135 (k 4 8 0x99a2b192e4b12666fca42e66b0125711) (k 6 10 0x15f892046b0a3609a25da342ec7f37cb98c9e49e8b92b4af2ce325da5c0fac1224b98c92b495352668095b19888d12e45cc663a2ee8aab75759e525364ebf))) (k 6 12 0x46d12809624e83b3fa8c6b09d4056a669829b1334d8a6178d6bf0b12fd361d8d6b308ca8d0755d1b9f882d7c2da5d8f3f821a5c831475fa7868d5d0719d7ebb))
(br 25
(br 67 (k 6 12 0x19a5c982a31ac8318237c7f4ba4c1c44b91c1b492159167f49906bf14b4d62a4486b46e022a562b3023c65414b5050bc7f9f851a0e5faf9351fe9e545352357ebb) (br 163 (k 4 6 0x1e4a105b3f95e6fc154b) (br 199 (k 4 6 0x1194e445632a8cd4879be9fa4f2925301) (br 175 (br 93 (k 3 3 0x5f146bf22705) (br 45 (k 4 8 0xdf05c7f0fe13afc878dc6724a5f17f33) (k 6 16 0xa53f84e1746d4b94c771468397c4652544d0d8aacab7907adaa29e93a335134a53580a668b4ac22d7e41a1e3f95e218ce2b))) (k 2 2 0x37caf)))))
(br 19
(br 73 (br 135 (k 5 8 0x50666305718ac65052aa9ea2695ab72944428e6a94a4f01) (k 6 11 0x21d052347725c8aa029987753dbe10e1b8eedf28e7e839014a53393afc4686fcfd0749d7e4197c2345f20e0a182689725320c475f946af)) (k 5 7 0x13659a244cd12a30bf599351ad3651c0434536519529d2324195225c9e41d7ebb))
(br 13
(br 67
(br 111 (k 4 6 0xc125c2fcfe54a4c2392e2d4a55fa6c66972a3) (br 135 (k 4 5 0x17e931822d916a3146b3) (br 39 (k 5 7 0x4dd4b4142da973f17c60e6ecd8b67f0b59ba976f) (k 6 12 0xb92d48d2ec458d64d97737076218d6afa5c5b1162d9061d85e1588b338a62be8cc45354fe0e22c832ee36bf0b785d7ea3a7eaf8562ec93338a624c6b2ec834fe0e5f))))
(br 163 (k 3 5 0x5b25cdf52caf) (br 211 (k 5 8 0x83aef1943d2d1275f93396a3287c446fa1e93ca4b4ab705) (br 223 (k 5 11 0x23287c44aaa5b3525a8c8bf28d193357544e22222bf44d2d9aa1e2ee0b5f) (br 175 (k 6 12 0xee2cd07298be15a409fcb6bf17e8308b16d7e51a5c3049d2e4ad5fa266694719232808cd5d51388a3aa143c4563295a1b05) (k 5 9 0xa0ccd152ec96a1e44ca325d6f267518cc4419a89a97338c9132c6033525a4d5514461f29))))))
(br 7
(br 73 (br 163 (k 4 6 0xaf8ca5ca10df4b88e2dc154b) (br 187 (k 6 9 0x2850f4644ad7eaa9155465a879518cc4480aaa87a5a4cc9940633352aab3abea0a5a69d654361f29) (br 199 (k 5 7 0x8ac648ace48caa3351252e92743d25869054b5279cca44665301) (br 211 (k 5 10 0x2fcdf41c83c3c87857b7d66ad8af218da37c6722cbb4b8bf43caf609012ce89c460f5f) (br 223 (k 5 11 0x272bf5a52d2671943c20e2fd7d7e4b9428ca1f112d253d3f8c91187a5b351198aa7b05) (k 6 12 0x20c83afc5f9fd4f17e4bb7d6f0298ec5b9fb0eb7c3c2c4a322cbb4b85f11588a6a37e523b0fa68916a79bf8b20f535f94f4e5424a51187894c653d44c2ce529ec360b5f)))))) (k 5 10 0x2750109b2e4b328cbb176033509b809198e91982a04808c217e9b28cb3588d1304b12a57711))
(br 67
(br 136 (k 6 12 0x2cc612542257e41a1e37d0f94933a8a8e9316633359254cd4d9470126e808bf92c545195f1822cd05054dca3ded36a892d9a952b106720a5faf87f9f89719e9e304b13457e3074f4fc9ebb) (br 130 (k 4 6 0x4649b1c4306324da4c8d1725d) (br 148 (k 6 10 0x2cca92ec87a7eada2b352ba8dd648ca9696a6f475444debe9f86714d1b4dd7e6f8b387a9437e32879061fd0f14cdf26d7e93) (k 6 11 0xfe4d94a2ed05494e414a9351e665dc642041a4451462aa1305618caa211a60aef1927ea6c3d370df8ca9653e1e9bc549bc960335))))
(br 163 (k 5 7 0x8f051e4afa841fca38c93d96a5c6f96c578ef4b) (br 199 (k 5 10 0x1194e5350c15fb264967e6fa4e87ca5010bf4b56743e5377) (br 211 (k 6 10 0x4048ca1f114a48294620e7f20e5991247146775f8971293f8eebf415be445050160f92e33b7d27578af1fe1f5f) (br 223 (k 6 16 0x2fd694b4999771943c133ac99a89aeb5f24f87257695faaa4565a4063287c444f4cd2c4a3afa1e969333527b05) (br 175 (k 6 12 0x1e451a5c28cfe2fa844045a45499a2a41d5944e022d888868b63a177113a8519bf5d1466fa5cad94afc8994688c3c879298c91189a1b05) (k 6 10 0x89a4b33454bb2565465aaaa1e17e89947335bd518cc448c976a8a02444bb5450116933351354461f29)))))))))))))))))
(br 163
(br 73
(br 130 (k 6 11 0x27e57a6c8d49cbca925097256d3f949831f1498fcf48896d689730d0bbaf88b2d9273792795a97130bb2cd134ac9b52e7e28d821a3294f539b492b4a62b19) (br 80 (k 4 7 0x8ed04b1344518a34f49d8ec650123311) (k 6 14 0x10d2531d4d51115f2f445ca48e57d2b1988ba586b21c6d1fca34b8872f4459be80ca4b6504bd264813449497a97404ca2ec609a2809e4de3450125e2252e6b190a08e268a03298c85ec666a8d)))
(br 61
(br 79 (k 6 12 0x80ca51109eaba86ca5118093a26d62b51826591697162808b188a8437ca144941424df8a8a35893b05) (k 6 14 0x464c12c48aa270142496a331107f1c56a9688fdcd5f52c5b4dc45a5e324da6a466a32909b5a91f968bb276331d12d474fe13b1926d6d5467e2cc4d92c4d9763e478599fc8fb79bf05))
(br 55
(k 6 15 0x105366b59ac466d6cdc6c50a0a4056a9b1825a9358093a8b2224a602cb02688938a6e80ad4cd2f4c14d91e3988fabf4b4ac9b22ca7c6d661a24d17c7120b134dd76166b4aec731fd1128494c059687)
(br 43
(br 130 (k 5 8 0x659bea6a3646cbb9b176388ff6b22a8f93a23e5b2333752c9632c66177069f) (k 6 10 0x519965dca5111624a50e10287af9292a6969ba6a1629ba1e22b5052eaa86a2b19948cd52e5a19aa5c652d9aa344493a5889ba1e023463a2c622a1))
(br 37
(br 79 (k 6 11 0x2849712e46a0a9e94252d3728666892329498284c7c8c8f25a942506230116a2f4b5809529d13639946b1) (k 6 12 0xa592f19202a1202b54b48c87f0fc5332c5f23e6f1114b22345604a5d65138ca6e9a945426a32926aa891f9688f91c6516ca123e9752e331d11fb6847a6ebb4549d8c93f4b5394dea305))
(br 31
(br 169 (k 5 8 0x11d0e25cfe39a6c46a0a6b13a80b2c47d4fb992ebb) (k 6 13 0x22268a6e8ca5c0dfcd9a286a2b294d6324d65a8d05f9493e9aa224d51127c66b51be32c9d4f89f19c144d5111294d51143a5e32223193c94b4a49bc453527d6a32e0b83))
(br 25 (br 79 (k 5 9 0x5b0ac3a95e6096a446024ea2c8da962d4b6b323e4ea02cb) (k 6 13 0x4049d2c47f11988a6a46a0abb1524148d5da3c1fc21d3d5f5da5c479ac469523f9cc5da2c47c9eaf86b46cfe46cbeb3202afade8f91ecb)) (br 19 (k 6 12 0x1098aa7d331851f0b525e5288c044fa742faec2528ed2c45966659765b8c8bb4b8df23c809629f5a8b140511508df5447182dac659012c52e5d91332d01a584d9969f53d1f37e6f53) (br 13 (k 6 13 0x8f8a38ca5c4b87b2d52c22d6a474dc40a22651466f96c9a94a88a34404b93066a52a22a11361c49b40a230505f336320971cc665288a3a9681866a88c049d5a901445422760a9f) (br 169 (k 6 13 0x25d8743a6c2b2b73709d405374b1363b09f4bb36a5c6c4b92944a229993a80b2c4e93580a2c25c94d2d378083c4ba6ebb) (br 205 (k 5 9 0x4d4a125d3726e4bca4459665d92e464b525e5282dac2d632848b5c64972d4a594a0a9f16311) (br 181 (k 6 12 0x6127542a5c648ca12a8a5c80a32b54b4a0a5a08765c7d332ee331d03c94a9f8c89eacf194b93527d6b2925a8cc4416c973f8e246aa305) (k 5 8 0x4fc64b50cd8c96a50cd42747f2ee331d2324b88f9bc444e96305)))))))))))))
(br 169
(br 67
(br 73 (k 6 10 0x5f9542b2a4712268b56c4197e23256a8d5b20d2e82aec41d2e6b1062149d1fcbb5f92d4751150a0a9b) (k 6 9 0x32c9b20a414bf94a24548b5284bf4d946b11529d2129ba2286a3e89a3614b2fe6b3719a9ec665301))
(br 61 (k 6 10 0x2244f56a50a0ab11629d0a5cd56a5063250a230123a2d251ca535446324454225319405118791927ea6ab6b5c7e0a93) (br 55 (k 6 11 0xb7a3f4b0ff1b14a449be578fe9b1367317e4e9114a6028b25257a02cb20e2f92e23250b048917ea523b07182b4c153629693a1f294cd0145888afc56c64974157693) (br 49 (k 6 12 0x414bf47cb589b28e222fc7328c9b9a997011054dad64163639946b1129252b4a5b1d2f2389bf115f8494d15faec8b4b9421e46b12e8b19a51aee3249d4f50d1327e4dc7e0a22e1e93) (br 37 (br 79 (k 5 10 0x99a3f194b499c254d10130632968b15f96b290932763296c743065258c449ea3f05) (k 6 10 0x80a5abd60d4d4245fad296a125dd338ca1f1d13f8c9199686b44d9b22d5b87ca41f9be43e531123ea7a92a1a7a89a3226c7f05)) (br 73 (br 93 (k 5 9 0x23a89a1a80a6a88afc2fca3608992b54a28d2f1925a3063e56e4f05) (k 6 9 0x11951afc8323e83a5cbb927adaf70f11d4457e508cd1e46b252bf8ca0a9b21e8388cca52d2853621e6b9aa0b4b14b43d279489f57e66446028b)) (k 6 11 0x998fa4cc65052fc266325097260a123ac7cac94a22d4b0aca326e6a658bd32e23010bd32e0254a743595214ab5285054d946b1)))))))
(br 101 (k 4 7 0x82a6b1f4f53327488a9b01) (br 69 (k 5 8 0x20a4b93349d263fca44460e8987f9bc549d083afe6aa6a8244e2301) (br 77 (k 6 10 0x465090c18c97e5aca45fa5a5ad348ca1229653412325897e5ac7421d428c96a10a48a4d7f110c14a63f05) (br 165 (k 5 11 0x4652d4544cd1f8ca5a5aca48f9ec5aa5b4d16b29653411093895247c9d8cc748c91b05) (k 6 11 0x22682c7d2718323d6f9faae89a4e8fdac47e0e479be47ed621230afd2d414df49882b7d662d5462d48ea848fc14f75b))))))))))))
  · exact (br 106
(br 104
(br 137
(k 6 11 0x15e872354341c24ceec388e406ce839832be6e2843ea8c6b2bd0f3b16657952a1cbc2350146546294ad2e4c92bcc14d88f90e488de9b20d7f17)
(br 132
(br 130 (k 4 6 0x5696e5f844cfd374d9671f) (k 6 11 0x1012dd0b222978f241cdc59a3e85a3424d6e8591b2312b50d37436522dd1748e2a555238f92f4ed2980afc2a53a3f8a548e1a49a0e1ad075888da4c7b26e3e16f2b47e16c923eac92385a2b19))
(br 142
(br 131 (k 4 7 0x143294af2cc96a57154651f) (br 143 (k 5 10 0x48d0f858fe8ca8cb70d695afc8595e4988cc5d7e20ab124d6e9b16eb3) (k 6 16 0x91cf4a8ccc5f992a0a1f2942c29ab12be9d4548a8ab835ac635592d9da5e918b15b8a396f2385cac439234e8b32fd2b948fe50c7b4ad2385c64828bf23c9b51cb353d261728f1569b2bcb74ae170d)))
(br 92
(k 6 13 0x55a5f0d46c97c0519504b148c2de56a1c2c4d9154ce4a8384dc5d298091548e321de173b1529185aa3c831dc9b10eaf85d3c17f1750602406529689ea530148e3345)
(br 87
(br 162 (k 5 9 0x83a56978a988a74a1a572925e82c7c2752d1b50792a22b10bf8ba0e8fa5e2de2301) (br 172 (k 4 5 0x4a50120283a86b129f0b) (br 177 (k 5 9 0x11926d0b2dc36b7a2c6dac08fa52da4858b142e76b52164167691) (br 182 (k 5 8 0x4bd0548ca390f0b1114553a499114156280a173b) (k 6 13 0x9ea0a8acec8589d2c50b9d8b11f483a915480901416769129454a164648cc050b9de5491a1624c9d12683a027d20a912950b9de2c549368590142e778111655936858bf50d014dcb341e7777)))))
(br 157 (br 72 (k 3 6 0x22e95a2a9b41d05) (br 67 (k 4 9 0x2da7a4b97ea7a029b1114650b4dcad07) (k 6 16 0xbf4ad070932c49745d7e04aa4cb15ba2e5b25cbfada9ea185bc667a4a5199b8b152cbf808b742e569b))) (k 3 6 0x9ca829496d88c052d)))))))
(br 95
(br 128
(br 139 (br 137 (k 4 9 0xd30cdccc8f47cde31a6c69cec8b) (k 6 14 0xab097db6d2ccb1244a3294b344668aaf16e4657d2ad6b4d4b72968ab92b62ad9a52852a6a5bdb55d335736313755cfed58d61ac57c194b5ae3e21eb7092feb396e62c632dd3645933559a73b)) (br 151 (k 6 11 0x57c8711a932ee9baac8f98c4dc6355e5c84909afb2e7112655dec558c638d448997284cd49d9722ce12b7) (k 6 13 0x4dd539aaac8499ab70b22389b2dcab598d61429320eaba1e6b253552ccaa98d3720e9baac99ade6b3b092a6707334771363992669a1c33526572aa639d8de14a57a8b07276a9cdd563356f11)))
(br 143 (br 145 (k 5 8 0x475092e441d2e8baaf4b10749d6cb70de8396f2b) (k 6 14 0x1271d4256b0c116e96166b734d358da572f2528391d5ba5f5303786cb70752750e5b92d53162634d8ada6cd6b5829536892c46ba584da2491226a1519a717)) (br 88 (k 5 11 0x47a1d3745c4951545e126088ea4a50a2b4988aca45eb617b1199a7b07) (br 78 (k 5 10 0x19315475134a53d24694a2a266adaa2cd2bd1316e91c55431920e8c92b09) (br 148 (k 5 8 0x1232dc4ed2344c6448e128ea22225118c9fc2b62f1323aaca1288857b063225e871de2693) (br 158 (k 4 9 0x13b2dc8948e2b191263fd0491232b9) (k 6 10 0x43c65131199d891a2c1c4d866b04a18cadc84a222e63a4262e0b93066b3b1723aadc6689baacb75c95f238c84d6329ca133b4be265ed1b4ac2261260cbe1b15)))))))
(br 92
(br 128
(br 133 (k 6 10 0x4b87b284975189b5b85ba6c8f4ad571914f47d2b12e9e95b1951956b52568f91f5bc3c2dd3f95aee3da3ed3) (br 151 (k 5 7 0x59844acd56439fc4ac975598c59a5650a1e3ba3eb7) (br 139 (k 6 12 0x4f4cd9bace56d3fa1937495358394b8fd145899b632324199a2dda655c241ae6ea1ace2ae0f3b1365a8cd508a1579a713) (k 6 11 0x294459373509f94d1d5312b50e8ea9ad6528b128d592d6a3cf66aab27a56962233595150994adc16e9b4acad8ca3687a2644c4da0e899fc3e9acb115b545159e934b69626d2b66b3b))))
(br 88 (k 5 9 0x97a2ed313ec9285090592855611e59aacd348ca1a4ac947e1307) (br 133 (br 143 (k 5 10 0x129129ad8da308ea26d122267e27b5119aa19198319) (k 6 11 0x10e6995ea3acf194252504fd431918d465b91705d8ca3d56224c192d0c16e810eaa13063215f19a78752264a9b0811c4a1304184712852e919826b15660a26332b)) (br 68 (k 6 12 0x26c71b88cd475594b6a260ca414643d449b27a4389b2659ac128a71949031914647936699671341c245464d9671f) (br 138 (br 53 (k 4 8 0x4bc9a8cd5653d91c651f44d17) (k 6 16 0x5053d5645052584cbc26d2b84ab32913b2dd9a9e8479a65796e59a568fb353d91850c8d3b5190e28260b348728e5319066c65093f93d8bc1c508ea8e99226a64e05b19da5f13)) (k 3 6 0x2dc8723ca32cc9b))))))
(br 86 (k 6 15 0x4ed2f22657879225090ab24da69ba1f294bd0b1668ac659a2ad0f464a15b859c4d6b011014a59a5a96e2de1289c3447d1566a26848cd2f5622d4899121431966c5e0307) (br 89 (br 137 (k 6 15 0x2029356d33afa9f672cf8711c8794269d5c84a3a88c1d3725a829119ba0e57252a7852a233b60d77223339bb2eab9114760e57ed69f2768d92b379272f) (k 6 11 0x19a4da3b192c466912609624962b114243363e18295c755994a2a84c345a89f2c58241d564996e2d54a4ed2f24cc15788da5628a84c14644ec93448ab58ca455cbd9a1624c92ad34661301)) (k 6 12 0x4f94634c5d2f42c45d4d42cf68a91783abca521658a5eab12e8389b41e7648a1a27d174be2652ad45792e498934d8cd4ed56c129a4b94a12658a6e76b7))))))
(br 100
(br 98
(br 137
(br 139 (k 6 12 0x4cd1f23e9893b5b2b78b15c6ea6224c9f4e8af6f1314ed4c516629ca328126296a324452d99a3f3702257a8e996912bc9b4b86da6a632908b32c9b41d3e34ccb41caeb9) (br 151 (k 6 9 0xa8ce44ba9a8fd24a6cc45189715d5e5552d5397e2bca7236bf4989ba253f292e224ebe4c937276a294a6711) (br 157 (k 6 12 0x524d1465312a65ca8b515bd3304ea6232d6ea6b7967a2a6e99a37110931ad0f27d2e55d4e4c66f29) (k 6 11 0x1574cc4d9168dcdd070a2c952d4c6b64b5374e6a22bc9b17aaaa5a87a9c671124da7e535314fa9a0e9ba533512e238ce83ade28caf26c4b93653a0e9f1bc26d267ba9a671d))))
(br 92
(br 133 (k 6 14 0xf6ad94291a2a47563252aa92a6aa4a52968a5d863b1f1754bd0995a3edd2728ea530d1a61323a93edd1346d2f51d4344ea1aa1518ba585152852b19) (br 139 (k 5 9 0x692c44bd964d9ba83a7c56d062624ac65966e8cb8fa0e5709b8fa32b7) (br 145 (k 6 14 0x1963da3e0f62597c4715e0e5dd5f0fd2f15ceea320c8f99645a5c4bb4c51a5e58a0eaf0488e2a34bc9565a0e9f25617e3eb7) (k 6 12 0x20ea34c4b114658ca5352564f8b194cecbbabea993e2655f8e9624a84ba6c5fa3a762c66ab7132afa762572543498c7e5224b293753e47d6f2f))))
(br 132
(br 134 (k 5 9 0xb727c2a547232466b25491afc05a9fa2a98a447394cbc5a6531d) (br 148 (k 6 13 0x25eaf93f52e564bd7f2548c2fe4b5517b430790e60f85a24a347d12e9d2f64b3724648e56cb0af26c9d4b9694de7e91c7c4e97b31) (br 155 (k 5 9 0x27cb71592a5464a97e58c8c26b023c9a2134796ea8e8fcbc4ec9b32cd3839358c9ba26e3f17) (br 141 (k 4 7 0x32cdd4948cc2d2344517) (k 6 13 0x42d354bd234c448cbf4be3e9597559c5d8c891c94cb37543247194c4e74514557952538772dca722f4b23e98a879151917b391d48d17176b23c8a74a898c5c4ba0e8b96f235f8a1d7e5e9d)))))
(br 87
(br 95 (k 5 10 0x3691651c5c476328f86e4b93b5390d83a4c4ce2e9d917499bc45d373591754eb639a5657) (br 88 (k 5 9 0x24c94a7123928d653cdc2dd0b48e4b2b26ea2b744a63a8ac7c48e6f07) (br 151 (k 5 11 0x1314b5494e498ca49ba57112531522b5923e25cb7958519ed4f1d13e49d3d3b) (br 172 (k 5 10 0x45d1d4350b24a96a528aa1a51e168b8d18ea8c8ba16345465d) (br 179 (k 5 6 0x28f4b57c24d468ecec94a768eadc20e6f24d4717) (br 186 (k 5 10 0x45d0b28e8b9475ac83927230af1798883a5649c450b45d299d89f24d4342e9ea3) (k 6 10 0x1294448b94f1d24649a174f26f3b21a889292566b8eada51537b19474d51d48e6248d5fa79079d92345d0b29ea2a6e86a8cbb4b)))))))
(br 77
(br 152 (k 5 8 0x4a45bcd494d1c4ea3694cec9f14d5ba8e4f83dd9e771d26e8d9254a515a9a3a46d295893f17) (br 167 (k 4 8 0x474bf095ced4ea289665c2c9f) (br 162 (k 5 6 0x10b4b5354a45fa6f11112959174b8a6d5c533d9bb1d) (k 6 11 0x4ad191ce6e1ed534ea37112b6a1a570b2ba96ca449a2e4f895549155b892a57293c90b12e8aadd175192958849c5cb75fc7485a52465153750d2172b41e3b59))))
(br 157 (k 4 9 0x7b17e838f653d5b50cd14650749a44d3) (br 142 (br 57 (k 4 7 0x4bc952fc959968397e27d4f29a4691) (br 52 (k 4 8 0x1964f96f4d57d172f47d) (br 47 (k 5 7 0x2525ea8c24616978f6a723e53adc8ba465ba36bf) (br 167 (k 4 4 0x4bc45a36932be5e9630b) (k 6 13 0x29cb12dcbf0bf28cb7868cb5dc248e65248cbf40a3634ccb28f1624c9f2dcbf3e89f2dca3208dc5b97e24c9f2dcbf14e5b8f64f9a665946911b95428c6b46d7e146bf8f8b7958d3839964b))))) (k 6 11 0x58c95191235f962b3c4488cbc4bd26318f6a39534bc8b1ed6e9193e58ca42fd1f20d63ad9168d99717))))))))
(br 95
(br 143
(br 145 (br 91 (k 4 7 0xfe24a9d2a49743a2ca3) (k 6 11 0x31a74af09daba2f4b046a7489142299fd0e234952bca91fcc6cb02a50e831aeaf2b09513aa928487a5d174395e8b15b22eee57a9ea30af46ab64a6329a8fe4651755c7725d1693)) (br 91 (k 6 13 0x7f11abba9c2566d98ab68a982274611d52e2a68756eee454c125cb125a2c8499a2c74b8ea4c5dc5125c96a323a2752e2c5829b) (br 151 (k 6 14 0xcb1fc44caf45a568d8a62d8d6659466f0a293b511fc4baa53545a568d8b65ac46a0cd61fd3565a1c46b363fa6abd943a5a3693) (br 149 (k 0 0 0x0) (br 139 (br 101 (k 4 7 0x105464318832ba74849844e9ac899d515) (k 6 10 0xb91514652612650c64774b0d75b16c2e55b35a96a31454a494906870d8872588a89d8ecc5414a6a612eb119a8931865275269b2265793626caf3193943894ce5268b)) (k 4 6 0x287294d54141c4da6ab5a971d))))))
(br 138
(br 134 (k 5 9 0x2beab21c9b4648d256b711a5bc8c50c8d2de532f) (br 137 (k 5 10 0x11d1cc94aaa2ae9aa0f5346d299889b50a4c49a6aa191b2f) (br 140 (k 4 7 0x2345e682c48afb291b230af05) (br 131 (br 136 (k 4 7 0x126ad997535bc4da6aab27737) (k 5 16 0xab04c4fe35926d5a6743545562ae366591d4d91b1730653946499435b5518bced35)) (k 6 13 0x12323a9194323a9b25ab7988aecc66ed10fe4d91a4a5231369d5352d68c948b8931363fa6aab157110b946d37a18b94deda9ac5c8dcbe62565392355f4452f5464a4be564d646dd)))))
(br 148
(br 88 (k 3 4 0x1254dc8ecc49792713) (br 83 (k 6 10 0x4353508ca4eaeb3a7f3b4dc8ca6aa1a762ee2bd0d514d6a6ab1314352655886aacfe54cbc0be21cc61a8cab62630d3448d36a9a43582b7) (br 73 (k 5 10 0x13b5784895d419899a20d498ec6468c944da9226e4a334a52beff0d0975194a5793713) (br 63 (k 5 7 0xa1cc52b2dc2de62ada471910e5b9370d10e4ba46cb) (k 6 12 0x55a5e8b96e432469ba2e5bccc4696f5b0834e95257a5e45d2f1bd46465352a5565b95c8c92f89a1a6114123646494894748d8b8ab9d871979aca08ae23aa69a9524d96e9791a2351275)))))
(br 83 (k 5 9 0x878eccc2ad3599d4c99c1455a12888ab4148799cec55cbc21a95a76c123295a766d99add5b) (br 88 (k 6 12 0x4cc99c5d6f2dc50c5b2349b899235bc92d4e0e8da4c21d2b2cea1c1e3a8b907285318893182a12ab1ba89a2c4753348d056ea869b9354453383a2765109415264d96f5b) (br 68 (k 5 8 0x4753b20aa991a8ec5d234bc438ab54e2e838ee93) (br 63 (k 5 12 0x3990e8e94aab4ed5b20d2b32c9b11741d4f21d562967641d3693) (br 58 (k 5 7 0x222ab2233b2dd2f0769d99723226a2a329aa5a275534be0b17) (br 53 (k 5 9 0x10720e9bc8d3b2622351d555ba4c6869b8cd83c5d2f) (k 6 12 0x4c632929ba83aad530dda8d145b91a4dc3423b194d43790ea92dd56375072dd362a59695a7445d072dd56ad8a90c65496eab4ea565713b2955665936445054352661))))))))))
(br 110
(br 133
(br 101 (k 4 6 0xd682c742acbd958a78fa4b09) (br 143 (k 5 10 0x414aec5ac6831ec50d725e8eeb385fa387b53a8c9314697) (br 149 (br 85 (k 6 11 0x424ab95c66a8a84a774714a53c53cbe9dd1d3f669114254997962a70911ec735383f8e6a7668a71bca1589452c52e9b0a7d5cae83) (k 5 10 0x1dc1ef0e87ae615c7b41a9d47018cd650ae4a54354645a5c5489960d4e9b)) (br 161 (k 6 11 0x25c5745c335566097a5cc64424a52b936a3a8c335674be82a4961664cd27509146b927eb5aa2c0d151b8ca9ca0ab268a330d) (k 6 9 0x1454ed2d46c99a5e87c9429cfa2c8b3942a70bd53a0c7792d3c92d6c232cd2951d53afeb992d48eb70d)))))
(br 143
(k 6 12 0x4149712d2a63aa332c51d058693a8da4c5c851996a91fd431968dcd60b2f03d8d76f6152d2a54645883abd26274891fd97231963f92717)
(br 138
(br 145 (k 3 4 0x57cac8323acb) (br 139 (k 5 10 0x2bf074d42e4cd8390684d0c136ab3451ba1a6a3bcc42c4b9424af4d899a6d573723acb) (br 136 (k 5 11 0x8d66a763895e8ed455f11d414cd5590e50aaa2ad1b35a6c66a3b35137a395346e6b31) (k 6 9 0x2869aaaccb26c9d9514ed3555a5f3713b55a6e8dc651313b24ece4ec93a18ab3594f1734346ccb98896b454925e9dcc51b95a271d))))
(br 88 (br 163 (k 5 8 0x14f4ac4d94f310b23592d4ed1b4ae862ac95ae55398c7426e6e3591d46e8705) (k 6 12 0x4ac89a5654d450ba52916b91124a95257d36aba8c75172be9a891cdc9d136aba8a631111ba192f4ce27050a18ab98d463a8da4688d9491a2f5b)) (br 83 (br 173 (k 3 4 0x28e9daa311) (br 130 (k 5 9 0xa998c751146d3511d1ecaf21c9fa394f50d339dc648ca129ba5e87a2351) (k 6 16 0x28e22cac8d131a3a77191310cc4761d7343cb3a633b20e9327d43a381fc9b43d1d433349555c7466a6651a3b3527684859d434c5565ca8b4728f3b54e3a9aa4b51098c768f2f))) (k 5 9 0xcd26d3b2762362e91a5eaf2945593686a4aa92e450e2e2b8af28e263ba0e93))))))
(br 101
(br 133
(br 130 (k 4 6 0x1455788bce53584c650d) (br 60 (k 3 4 0x3461b5917a2f63f09) (br 151 (k 4 6 0x172a2c9492c251f14a1657747d730d) (k 6 11 0x11943445e128e89b2951d426ea55583958a78fa1aa323a28d72a7a1367123304af92a528aa1225ab94251d8c826d46b92be1a12d51a4a68ae47d424af434d759))))
(br 83
(k 6 11 0x2dc754b2337334d3541469ca43f9312bd09548d343cbc60952a3a7c26a8ccc652828a0a6a2da9a9ec9f88cc53651c6b4152f28ea9a0a97b175124a95a332920f158ea12ab)
(br 143 (k 6 9 0x59c9d1fd054d4a5ca44e9123f87f378a89fd3543cbc4144bcbd5e2747f235354394b4144eabcc7231318ea0a4c63228c8b23260d368720a634ea2b17) (br 138 (br 63 (k 4 6 0x10555c249b47450e5e4ad0d91a3ab9) (k 6 13 0x9aa2282a5f3153cadc2513129989728ea26892625c8b92f6128ea26572128ea0a89984989825e9175ca264491a6b11934c9b5c86326cd32951d5584da8c8c9a66d4cd5e9d)) (br 63 (k 5 11 0x1a31d2e49b1234650d5c93625f3153410e3ed7d4392a568ca263a48e1329) (br 148 (br 58 (k 4 7 0x119295312e50944c8c91a89) (br 53 (k 5 11 0x5c97d631f47321c1529d98abc2be32a1a634523292a1b1d424438c6378f64f98313) (k 6 10 0x4bc3b8cf6f21c91ccd5b0fb47232829725292f98925465318e8874bd5389a243b8ca5c83caa4fa50c59233311f5125710e3ca0aa28c189a1261))) (k 4 7 0x11d2e4af44c45d5e5ea3489aa45595e3ba2e9b)))))))
(br 104
(br 137
(k 6 12 0x4a48a9372bd5f1bc939495f24caf99cec53a2a998de29c8ca8d6b57d27050afa6f3b94c442755224d4e14e93a191a252a74551f1bda72f126252a326d6226e3e47da717)
(br 83
(br 133 (k 5 9 0x237191730d47c5123ead9ec9da3a8925a8ea3286c54a5) (br 136 (k 5 12 0x34d19559265bcc4a3a7634d569796e588e68ac744dacaada530910d49a5eaf10d6991aa5) (br 130 (k 5 10 0x1369321cb719d624a8d863ab691fa6cc5371612c33194c34a3a7719) (br 151 (k 5 7 0x13116f0d4dc69c7c5596f4311f53d43a594387a5b1d) (br 157 (k 4 5 0x10e9d11aa8d752d232b3b0641e971d) (k 6 11 0x1291a643d162353623ad30cd8725d274709b11d0f8e851ca5267b11943498a7e83cae8e2334799a2a2328794883acea1a571d43519b5aac2a4b19891f1ec4ad0e399224dcc45f4563ab7))))))
(br 131 (k 6 12 0x126578892bc4aae5571d4948ea6287a5b654455b23a2871d5c8e28c91d6995e88c5486a2e88ccc28e4669a2f1f) (br 143 (br 91 (k 4 8 0x43972b142c7f24c25487499465f162859269b) (k 6 14 0x8c91aa1a16548fe588a61dd1735a8c970359c48957a4c28e2e3da1649a6c2bd9b3da369589791a2e8591742cee3f91620aaf2c47749840973171ed36d3)) (br 149 (k 6 16 0x34d192a50e21cde2b92eab2bc8b28c25e5e91a0c4197c2e48b2bd3ba3acf0b2dc94a824563a4a51d9d96e2de169b) (br 155 (k 5 7 0x1464da0b291562bd6e4dc54459a6253312dd1741536b1) (k 6 12 0x45425cd39d97284c94a2a0b491268b96f312170d097cc62a4993a45d25998ab28e6f24cb74da16275474550b8689726d158cd0c454a3a0ab142d374f)))))))
(br 92 (br 137 (k 6 13 0x2631507b476324d95e25ca76989631ca4af95f3309b949624e929a98af9298ca2c9b9d9299aa7c1164b95e4fd455f4d4e229d1f69cbc26ca51d6528f8d34256317) (br 131 (k 6 16 0x26cd328c156dc93ecad1d3b98ace08e4daad3ba1ac49d0a9cc43f963675598329e764fc5459e3a96a4aad91b1464a9255899aab8ac5d33020d4669a6e2f1f1092856234e3f23) (br 143 (k 6 8 0x53e829cc2d29143a0c746693f28f318ea6a3356752e2e52c26e7ecd8587745c6996f4b1175196e69b364719) (br 140 (br 83 (k 6 10 0x42d3b0f62f8a18a93b44a62cd0f64ba2a98cd44ad4f50c4b96ea143616a3141596ce95a1c44aa2a096f435299892f1d) (k 6 10 0x1314ed4b9b844a8ca0b36862265729253471369ba56438cd4ae471513e5b84aa5c5b8ef3f4568626e9e2af5959d472dc5bb36570b)) (k 6 11 0x1414b5332962563699a5b394ac2acb72be5ba7d362dcee958b8d6617292562632b226532f2564a6822572998c7523))))) (k 6 14 0x2ac232ab99cec0be4dcc54f4253b558464f73b27e6ea98cd5dd6353e1b4714658b3ec8c544648cde42c53b33556a9cc49ca570da38952262b1d1271f)))))))
(br 130
(br 88
(br 110
(br 136 (k 4 7 0xa4af2cd2933b4e41e68ea4a669ccc513) (br 96 (k 4 8 0x13715255a6f315844cd44892268da6f39) (k 6 12 0x9ba47796256927aa915aba8bcb3469b44bd3c85993655afca6b12cd344bd54cc447d234759a4557e294af47d4328b3115691cdda34919a2c31d47d314dda25ed0445d23475155f97b39)))
(br 137
(br 89 (k 5 9 0x4dc7725c1823bcbece4ed352f4c19b8a5539ec4e97a6092e2454e47a4c5694e6997a9e9829f) (br 79 (k 0 0 0x0) (br 86 (k 3 5 0x45c29d268bafcd3) (br 83 (k 4 7 0x1168d91a9334c9b0a92349b49a5ed1) (k 6 13 0x22c21d168dcbc9b13b438ee4ba4c49953445364593a9b82f51331446c3170d65797e55d6757d261acd32fd1b9785aca5a8a6288d158b5bd534de2ed1046a4c9b5f8af6697aa1)))))
(br 156 (k 0 0 0x0) (br 104 (br 155 (k 5 8 0x5dc730ad84d8caf3349b109164795b8ab45cb74d8cd9495331) (br 158 (k 5 6 0x4254523a84ca484a9f1b2c2426a64788f2cca755a5331) (br 152 (k 6 10 0x12a53a9226cbfa99cc4451284aa6811368f17e5989a2b54d4751153aac33479bc8afb4d84194ab5395a36a925263b29) (k 5 9 0x9646ce6439494dd14af25e91a174f2a254a922953f2ce531d25e27f1d574ad6165309)))) (k 5 13 0x45c16f4539922a790e8e95e8b5ed5b0b0a6f314262e5ba6c849831b)))))
(br 91
(br 134
(br 96 (k 5 12 0x264792a54e4a536b9a3e2a5295fc7453accaf13d4bc1cca4a9122b35397f31) (k 6 13 0x4a59aa926257ab488afc5f88ec64792a54e12f1ed4e4dcc4af0b3538ff1d94853aff1d8f853a871d11d53a87592be16d10aca46cd2bc4fca553c75a2889669914a8595ea1))
(br 104 (br 143 (k 6 11 0x26429c7f8e95e5247f56e625fca784ca429d4d3d916194b329e964d8ea3fd14538ff370b324c9b84897d159b1b) (br 155 (k 4 7 0x1310cd2b663094bc66a125947b4ec9b4be62a7) (br 133 (k 2 3 0x94a9d5b) (br 138 (k 5 9 0x9b2bd0916129485304ad9488ca12a717c9b14eb32fd5731) (br 148 (k 6 11 0x2bd1d0b38ea9c15a97a9d7f526ce0e64da9c53dfd49a18adadcc42cf315388ca9d7f1c686ad9d456e627f) (k 5 12 0x26e3254afc29e335b5547f52453d0c50d4e4dd1c2cd561569f8af1943d2d4bd4eb0cf51b)))))) (k 5 8 0x46c9b284c109d29d524da224cd2947d152558221c8d26d4319)))
(br 94
(br 110 (k 6 15 0xa72ad6114e55abd1308997a2e9189118479204892862a2371f48d264654e23ccb4bc46e7a9fc7d2385c2445613390ab549433112224ca757a26c103f94f094d62a99a628ca2711) (br 95 (k 5 10 0x2530911529d3d44e3284a84948a39994ea9226cb2464c4a948e1248d4232d2346e331f) (k 6 12 0x14e4b926c134c2b541204a148d31849821610d49950a222255242ca760b348f92385a2a53c26320812865f09305114655f45e26cb)))
(br 79
(k 6 14 0x374a904654e448a74ee16dd6095e30566ab22219a57a1315274a728f0b45e323061a3054acb0cb2b5564249959b4cb5)
(br 76
(br 85 (k 6 13 0x53a9e9b4dcaf18252b2cb32b4b534c4ea2a10b24d8257c65ba0696e943194a55acd182578cd51453c7448d1766b2cb32be3219a52a9c7f2266ed115e5a85393acb2b59a23aa7225830d) (k 4 8 0xd344c42d5ed1444a90a7689a6b32d4c1))
(br 73
(br 85 (br 134 (k 5 10 0x4d8a53354e56b04d32bc50da269ad46094e4bacc2b90ebf) (k 6 9 0x830c12d632a711766d0c4d8fe15c8748c48c8930667178cafc5facc4ed311374323234b3582578a73356659c8745c8ca22a7911b392f53ccd7edd)) (k 6 10 0xb51a286acc68ab45994657a22dd0b52a4af689bad32624ed1b4349b6891b4352250a22bf0d11e54e46d1f4357ec1))
(br 85 (br 134 (k 6 10 0x26ebf2ccad26ec134c252a514b1d688ad4659a508cd1362063b1960a9c2ccdd334d3549429d2520dd2954e65c7453b35830b) (br 110 (k 6 11 0x408fa3ab4468a84c1109489021222b59a8ec653960942a722a9c95288a3260a24489a6549429d119658a38d33d48d3b335830b) (br 101 (k 5 10 0x11d4dc3fc5451c8763d774da9c4392e5388a93aaf1315098254b351da394726d099ba2f19) (k 6 12 0x2a4ad1832918284942a74542f23ca931d0c18e99a56ca50944453ed64084890250b068e56a2319538b313726d664457e7f34c5692b198a85aa9e16d1)))) (br 96 (k 2 2 0x216a7) (br 104 (k 6 13 0x21a31cbc8748c1dc6322ca31fc8797a4617e5aa262f1f11748d7e569671504dced0ea719a569bb0b) (k 6 16 0x2bcd3334b30519c46142d964094e56a625489e9ba4092f98a257e0f7133756648c24a114e94a2b11))))))))))
(br 133
(br 94
(br 110 (br 136 (k 4 7 0x12b0ab29e573b297192951b) (br 140 (k 6 11 0x52cab4f49e847a565725c8729d46b90a334ca7b391fa5a7b4512534ecea59514967b091413054f3b) (k 6 12 0x8ea5e8b996ad93f28aa6aa2b79732f142a0aa33d8f88fa2a8ba373d4bd3ba188124d239284b8beb0a8e43a8cc5881b0a9cb0adecb0fa5090e51aae5709))) (br 98 (k 5 8 0x47c4ae4709091c24af92c4453a768ea2250c57a9d1fa58b9426ce5153b1968fa467b19) (k 6 12 0x12e5bc7d2b1152254e2263ecd24a8ea7234c69c7d2519a97a5723849822132555622054a869755c87a7cf49ec2448d359ec74a3a2e21d174f9464a4ab53b3632cb)))
(br 88
(br 110 (k 6 13 0x95a3f1d454cd2b250e766689ed3d490ce5194ea4d0c5ccad1f8e91d9691d4ae2ad114166a3e5291f0119a52a3a47859d366999a50aac9d3165711) (br 128 (k 6 9 0x2e509089508a71eca5878539ec9b55b3412eaf2e4cd96a1ec504daad9ac112e44853d729714cb78f93f25d4ed3) (k 6 16 0x2bccd4e50914eada2a3d91e91859ca143a1266aac8494a8f08f5868e4dabc23d565799c87a9c94ade56d119a849a2ad0d368ae41a71d9485057352d6a69a1e91c754f68868972d3506131f)))
(br 91
(br 98 (br 145 (k 3 4 0x21f8b2bc66a131f) (k 6 15 0xaf4742da3ea58de4989155d061075b5cd2b47cf6444da2522048d86c75592bc3cae495a973b609298ac641464ad0e324263e466569717284a8412ea5a6e76304978ead49da8a5c8c14563b0f)) (br 104 (br 143 (k 4 6 0x123594a51a68ca1e91c7414d4a91a3309) (br 149 (k 6 10 0xaba7a47509b3a5e879d47f099465294359a2b30d5c94d68d614563a84a9c21b194b4b543d4e284b543cea9b) (k 6 11 0x13b109496ce13b9fca51b4555b8c9425648cc761aa711d8caaa96a9a4362a1ccaf2e53b12653a6d824354b43))) (k 6 11 0x2572910691a651d8ca3e465734ad2519a84c7da6b904894aa71ecb966c0420499b3883a1a5650a3e4d853b3453cee020ab8eae61ac1)))
(br 101
(br 132 (k 6 10 0x4950130e4f67e97a5c43ddc9fb4ebb92534e5ea70aa942a7c8c8eaaadd9591d4d6324752992d5c6ea3317) (br 142 (br 140 (k 6 11 0x62d0d5e448d726e93a5492368a5435a1b8310e8ba8c9fa1aa1941a394737a6a91cf49aa22a388d214992a5ba27ad12e4dab48f64358243646cd) (k 5 10 0x345294e5110b94a4c1a0929445a70d0691239ea1a992254968952132a4c348949622dd)) (br 92 (k 5 8 0x12345c971012b92e4b5158ba648ca4a80cd459c9719a3ea5b17ac93548e8b2920244a1aa5) (k 6 11 0x2e94643c051114fa3b0e2552e8babc15b415b4c186a4a94941152a54a6022ae2b9598b8de51d7791a643acd44d50f53a2f298c860a470d37467cb0d1ca7acac72b2474f12953c94a3c6622cd))))
(br 105 (k 6 13 0x4c94a0e6c581e9da9c4fd4e11b5eb3a1c4bace5f9588ea6a52a9e9eb92bc2954eb523a29d472e6872554b5c8b9b395e8f) (br 102 (br 83 (k 6 9 0x12913268943194948e94a94c345094b0110952a6aad0ba141489746ea163a4248ca525d4c813c83a1aab194966ab9) (k 6 12 0xad2e501086d1d36508585a34726d5e569721acad2e467b38ad26ab915eaf2b0dd2e50912a5cb4501a3aeeab9254662f430ad2e656b992b2e6cebb8ada18b9ab8ae83)) (br 92 (br 110 (k 5 11 0x1ad2f23a47a6a875244f4ba4394634a4610e97a9d024f52f28d3252b4509) (k 6 12 0x4cd9c8f2854e285361333da1c648ccac12943a863ca06332509597481295238ec348e932528ae474992954e0a79fd645751ca5a19472528e94a871328ea9e56d1)) (br 87 (k 2 2 0x256d1) (k 6 14 0x1114a44aca743a969eb04a1c0429d6a6ea9448d1ea3a861bb6751e5624a6ea3c6ea4a9b27b0d0185416ed9c7543a7a86cad82256874f4959ba399224352b1cc48cf48ca1a95a1d8252b454f1d51509)))))))))
(br 136
(br 91
(br 128
(br 87 (k 3 3 0x2845199a9b) (br 102 (br 140 (k 4 8 0x304505774895260e9c60e44609529f) (br 105 (k 4 9 0x13b3b8a651e5622d4754acc832fcd1) (k 6 14 0x68acc9b29c4d92946cb44c6a697a8abba762bb691944bd1b59a34432044ed6651276a5456be102689e4692a6824a65abf262688fa257294dc54a74ab599295258b0f))) (k 6 9 0x162c53044ba9ab6aba4ea5abf17e2747d4b58a69cc496a1a5356d2742d5339dcb50d5f8354352d98982a5)))
(br 134 (k 6 10 0x136bf28a8ea5e344cda3aa2a712b5f93269a74a68bf8e92f578751c4813449966b142478b98931cf8bfbb90e1a3314d834e62a75295f29) (br 140 (k 6 15 0x9d4a4a71660e6cd538fe29e3a57b442fd5952cb54e51a3d88d1ec824fa624a89d8e95e235252551d0f69193e92a3a9124a8da3ac12659ac5) (br 146 (k 5 9 0x9b2bd2924c57d6c9699b151372a22bd14d24ea924c4af21e5fb36520b1a8cdd451632927612c5) (k 6 9 0x43cb546d2925a8499a8ea9c94acc589098aa52bf0b2b354d94a360b5a3a5299a9d572b25a3e9634ed9a57a122958d424af16262b348a98b2d1f66337)))))
(br 134
(k 0 0 0x0)
(br 85
(br 88
(br 128 (br 102 (k 6 12 0x68d2517136318fea0a5b6d1175b536791a52916616679525294d8c75f12b4c69226cd124ab33c8d134a52d3166a9) (k 5 13 0x22ebf9891e5085fced669b5148704eaa4dd26c8d5f942af2d44c56657b4c34d5ed1)) (br 110 (k 6 12 0x26ca10b32853625a9ba8a673b20e92aca999791946b344b323cb21aca123d3234cd2cd28e0d24cace569995192c748ba665f860d1e929c8a72cda62fe6b31) (br 95 (k 4 5 0x4c4b3454afa6a286a24c66707) (br 96 (k 0 0 0x0) (br 94 (k 0 0 0x0) (br 102 (k 5 13 0x14ea108759e9292820536519173113499a846515246a3e6e5951583892a0eb2a52d326d4ed1) (k 6 14 0x5392b4dc285694b68e9d9338ba2a94cc53624715595298489b89795a6c4d9ad0734d5ed113114f1d2bda2b5)))))))
(k 6 13 0xbf2cd07112598cd50a7409d50a765fc659a52a12a705fc6525999bb511ba050cae129d95edd55457c96a23766a375a71510992a3329))
(br 82
(k 6 11 0x11341cdd2021a5ba16653a345196650a6c46aa5a25a831c5c83a6293246b35f93741d1326ea9a36dd69982b1)
(br 79
(br 94 (k 6 11 0x464998a9244af1cd8a5094f1319a8ea32314a74ce26cb0cd42513539622c5134ccaf62a2b070b14cc73454a79b899c4d1edd) (br 105 (k 5 9 0x4c515226029b29c53c4c26e6e8994ea993add0a3a6e02275bab3) (k 6 14 0x11e9b98b74b32a42d50f102479494e662dd4da3a29244932dd1b522136a13755e84b1410e34c04995098a9181cd5310e25a3d36499662ccfe4e8c6791a44ea65bacd)))
(br 88
(br 89 (k 6 9 0x1ecbf425470e6216f6374a197b346991a6ea44314dd66923230c52f4c14892366a4c4dc671dd0724e769b) (br 95 (br 77 (k 6 11 0x10728a8da0e37ced2957c275454a51b9d93bafa1c4ee66178d644d0943d2610f99aae49cc53b44d093190943d0f17) (k 6 11 0x48d171132be02a8a528721247509839a26e84b6528db14a123e2623c87244af80884b1662930dd41c898097a9493b4ad5e84a3a45e26d3)) (br 83 (k 6 11 0x2d4af42460a1e9b3344cd0f9294f68a0226c8f83a26931828e8e68499a41d274719a49cbc6688f83a2625ea9b4c9b2a5a25e98287) (br 105 (br 73 (k 3 4 0x375251ba5093707) (k 6 15 0x45e2644d2b57b141ac5ae2f074ad5ed108bc1d134ad5ea12266e8ee1de0e8710e8b14d54e6257ab2a5a8a848c53760e2967b66e261ba8095b899ee7620f171f89612b4068e8bb450e9b)) (br 77 (k 6 12 0x9b8a12d43f8b851d2f172d4c687b148bb74234971be2ec108e3b8a34950144c638bb4468a0e6ea1c93) (k 6 13 0x49284dd23c68d149108f265ba21250a347123c6b1dca96883bcdc4de46a9c1d132271722e8f62889a0e47b14a13357aa30c5424bd3060e33447abe2693))))))
(br 98 (k 6 12 0x8b9261a644997174bc8ba0e44a4d231325e89c74538c254847c950744cdd48c2434c9348cbf84893899cc15c46a748f488e2409234bc5d2fd52af) (k 6 11 0x11257afcb3089284a944d2b5f83fa1d969d066b2c93a3a5ea7084a9f376eaaa212dd92a6283c5453898967135f82352291afe3329))))))))
(br 94
(br 145
(br 142 (br 96 (k 2 3 0xdd464cb) (k 6 16 0x10e5fb165bc7d071ba628d32a44d57e6996e3dc7d254cc21e3e99b2c99b745bb15728dcc42dcc58fa0e41dba1971f3164b0917e6753962c4eb3a4cdbca8d163e9992631e5fa44814c58b19)) (k 6 13 0x32d3a16eb92bccd8f89896eb92bd8b192c4c14b48c95a6291947cc565ca4628bf2e4c58f99659498b16326ec2515))
(br 148
(br 142 (br 96 (k 3 5 0x156898ca2acb) (k 6 16 0x2fd0f25a87a56116b91ad2b5fc7c988b992a12cb0b14c57e69a1e4c9725e56196c4c4b98a538816589116957522a8882a08c540d85b167448a8240e24712b3255c8cb2cd3319)) (k 6 14 0xbf1120bf5593e8912e9d5c933192b412240c652d43cd35c8912253f4c962c53044491a262acae4cd44e322a4cd6098acb27a98a266593162c2515))
(br 151
(br 96 (k 2 2 0x2631d) (k 6 16 0x3514e851c4a55ca72dd2d54b43c6e9965aaa6631d495410cb5ae3e3762632d5f2ac5467a40a4a8fb763b09))
(br 142
(br 96 (k 5 9 0x29cab9ca36dd0ab27ca76ed0441d4e8fc64b322acb) (br 140 (k 6 10 0x1322dd7265a8e9d1969d93e4995617eb92656ea715227522b8ac245d725b8bf4085b93eb90d53998b142fc1ed3a62b2e2e51d262fd6f1f) (br 132 (k 5 10 0x23ed34ad2557cab08d4889f45d8a498c2539028fb748f93d4e52b47dbb41) (br 160 (k 4 9 0x11724b3534ca94e5ba4e49f83996b9) (br 152 (k 6 12 0x156bf41ca72ccc51969d84eb4cdd43e2e3750f4f8dd4950724b3534d565bae45f99662a245c8b93c862a3e58ae4696e96a910b96e95669a1e272b99696aa9) (k 5 13 0x16957cab1624ece2a8859d630729cb350d1f5468e2c6b252b748fad32d))))))
(br 140 (br 98 (k 6 9 0x57a3cb924b812ee27d77acacb511463c97f611135c9525845d626b33116e5797e8113a23d2225cd30729f2dd72a1) (k 5 9 0x374a1334bf1314cd47659a63133d508b92caa8a833d5fa74225724f565848bf2833d9899b1f)) (k 6 13 0x6999ab9262dd314cb2631f09d47d722829bc1e6217f1f568becdd1f4c58a2249d3159618a58a3f3757c62a3ed389865c7c8fa62c56ec2498a7666cb4c12a25ba6a8f85bc5662a098325))))))
(br 143 (br 104 (k 4 10 0x1ec23abf4b519285022c493399729b0f6d3) (k 6 16 0x4663a84b1480b34d30963990e14b01314c1109a0a6eb124d3612c8726e9be588e9294dd62e5a6cb62525c9269bdd88eaa669e2f5651509bd923b584dcc54558eb624709494c146696bf)) (br 95 (k 6 12 0x94ab6849153164a9bb44107314555645a763369da6c4d8fe7320ca3ad862a6c631ccd328f064c4cd42526163315145b5ac564934dd6d3b99c0462931564cd236520b5336524ea4c7f3163b19) (k 6 11 0x8cb4c3fa32609262673756d8a832724551d15b50cb958c94c5286936884ca3ac5276322c4930b59babe8ca1ec526258b042961e8cb36029b)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, true), (106, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3.main
