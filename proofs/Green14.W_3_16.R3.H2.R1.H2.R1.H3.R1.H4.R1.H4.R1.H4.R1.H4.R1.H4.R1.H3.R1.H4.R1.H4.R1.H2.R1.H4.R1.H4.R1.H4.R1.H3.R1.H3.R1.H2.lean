import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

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
    ClosedState 115 238 (0xc00040200000000000000000000000000, 0x2fffb2000000000000000000000000000) ∧
    ClosedState 115 238 (0xc00048000000000000000000000000000, 0x2fffb2200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 100
(br 104
(br 137 (k 5 8 0x58a164b8872454eab23a3ea628cae44651d8590b8ab1d1b) (br 142 (k 6 10 0x23645532236b7a6d2442e42bcd84174715365a4be4e47d499fd4454562584b94357643e3e8acc4a88615e55185d6519) (br 152 (k 6 10 0x49c53962a52445da8e546674d29ace9723d174588856c565535722c5654458eb0cb45da3e7d2eaa694e5ba1f0d) (br 147 (k 5 9 0x454584da2e9333e88fa87615361b2124296d6443cc78a94d99a3f111768aa3f19) (k 6 13 0x99c845e6932d5754d1751943496a92b0ab28caa242ce622457a4286c2cfa29cb14391f26aaea1b0b48896d25795c56156486c655152d3d11)))))
(br 92
(br 152 (k 6 12 0x2d51721e1dd2d43cb79eacaa714e2ad2b8b8f6b104917d6a53aeca796e8ba471f1566593aa592d2949d5384d95665d4d438bc5415f53498cda391f918cd8b8ab5398e45ca72c56e48e1f33) (br 144 (br 139 (k 4 7 0x2c2b69f5434cd152d266a331f) (k 6 16 0xab97b3f4b52f52535b5c2cb14554747c17a2ce5f61525474e535859624bcb742e3e5262b4f2165da3eb514b455914669e33575b68bd4b54d29f6d4e6b259455d59a6aeb6d4664f33)) (br 140 (k 6 10 0x19b0b47c44e726aaeacc8acc2ca747d15c0a049d27a8f8cd99a9647d138d91f93b624fd27c0a449aa5e8e8bb9ca4f61) (br 172 (k 4 5 0x29f61435332e25ad4fb0a2b49) (br 176 (k 5 7 0x4b4b108f2ce1645c815767a29e479670b3896339) (k 6 13 0x53a3c7d4348594e5d85dc9d4f86dc45386a4ce1a59ac486a3a42d132770226a9cd3ccdb8913055a16b31650d47cde2290d30d3c2171fa7a3a89a9d6349))))))
(br 101
(br 137 (k 5 10 0x2a33d4654922f3144451d2f9ca9693a1f6127a8c91940a6288aac97a1e57b551b) (br 142 (k 5 9 0x5451547c9d1513e8e2409b33d256c5a46a98e331272b2a6290a166ca3f0d0b34c67319) (k 6 10 0x11914b4cc998864dce61a449519e859cbcdf47e332705497b53355614d8bb29c55a25191c55e14eab15e538fa8ca754a1be5b95f331fc87a665ba9cbb5961b31)))
(br 77
(br 83 (k 6 12 0xfed52751b54c254639c4df1aa398ae6399c99a9a4c8f886abc4763298c7d2d444de439271709949a5a44e22ab0c7388a62e8c725546cf) (k 5 9 0x995da2a872c4479bcab1214448dac6662c48aae9221c581585512455d444facf))
(br 74 (k 6 10 0x3651f5283fa14d9439bc3aa3e5d9b27d1518ea6648d74348b68f9b2b526454d2f2c50b9390b5289149c7321c3e94a932632d26252c7e3a077a4a632d36626a7) (br 71 (br 83 (k 6 9 0x4c50d11b6796e85c7c9894a4acbb939194c6271119e2456ed903ec756a4c95243531156891c54a930d6959763188ec650d22616af) (k 6 9 0xb655a634f2166c912438a5244a92acfb332268e8cf2ee62b516a224b5269493e94c859b25d91299)) (br 68 (k 6 9 0x21aa52aca325c990b51ce1aaf09d858b648438ce53d17655c664e2bd1115f198986aa1f2b16cab2ee621771f1dc0e26f21e1a4eabd9aa7) (br 134 (k 6 14 0x16aa316a910fa9717d858389528725cb12748ca464e2428cc9d4aac9572bcd947c549637d1621d6a4485b2a4a3eb743e3a23f612bd2d52559465394459a4b4b743d332ec95a6655b3e62a7) (br 140 (k 6 14 0x244b51769905d445224e93224f1f52433cd6244cf85976af364932a66ac44fa204a9354990bb57a226c9f4820ba88a44b52949a474a4a22cd2a4b5294b23548b8bec756c5b18f0b46ce2a7) (k 6 9 0x545610815c5512268e9c54f392c28ed2467a2a5897627a91294a92746a8ca1ad02638d531e562d9c54f31))))))))))
(br 103
(br 108
(br 95 (k 5 9 0xb309d2ee6653a6c59a449996a53a2f132665a94e959224ccb529d1789d146e941244bb8ca1b1d) (br 110 (k 6 15 0x14e20c51a24a7174b723d4a294fa439224dd142bd6e2ecaf2dd522bcb74e8b7588af53c9ca0aa254922505175e9631d15e4a93a54976588b1a7a2f13) (br 128 (k 4 7 0x4ad4eaf2ec49d1359aa45392a5192657ad4bd) (br 77 (k 5 10 0xe258a22ae9bc451525eac2889227d0a54ad048b1aa4991a2994649d13474a35890a6394aa7) (br 74 (k 5 8 0x90acc3e96aa094b21f2b53abc53a44598a9478ba51a945a92b46d4f13) (k 6 12 0x2951d22226941465615554e24461a49f48c994a8ac2244a749c4894f1313a5e9231d8c9c4446264394e4889d29e4e4654a8f029e2238923130e33d12238a4257d25668910e2a4a72ed5f0d))))))
(br 128
(br 102 (k 6 12 0x23c9b1524525a6111b4795e4d96255b7c1e5194d95248913171125496e4b5112156257a9c2a4852f491aeaf224444ac4a9539314e52d6facc4e64e22a8dc5e56dd11b8b94ebf) (br 87 (k 6 15 0x1cd52488a75896a11a5394649ab42a55a9108d5052b44c7b56a6c85a823794e95272b52c5034509529d5a4896a58b1c4ad195255a59962d5162ab) (br 137 (k 5 10 0xdf588b15a97e34d24244b15a953111622228952487244b15a91b54cb45aa2ebd) (br 77 (k 5 8 0x2b4b12a655aa42f6a66a98f31166539ba3c95b5924e63d3c589aa4b64f45) (k 6 15 0x2dca915663acc90a3c9529cbf25a8897a49895111a292a55aa451552491bea0e64549642cd52691e45aa7a5ec645ed6522152aca4495354bd0f2ad374fb27)))))
(br 84 (br 136 (k 6 11 0x10d2624cd1f4ae1a71119a29ab132628c89b2be1aa726227632be8a786afc2268a869aa379138b824e667144ed64bd4e1368acc55149c91a09314356aad) (br 140 (k 6 12 0x17a711245d2a2a0ce59d28aac9222464e1765ea6c91256622f6262dd9aad13316c915796a5ba9c348a248a82475278f85156571605315049157acc47527674ad8f91b2759d2b57abf) (k 4 6 0x9d434428ee8faccaf21aa7))) (br 140 (k 4 7 0xab2ccc758456d43bb8b32fcf6b2a8345) (br 144 (k 6 13 0x8fa5a136ad2fcd25e90e0b5a2d24568b222e30ab54d34cb511528ad224a49ba5e9129b1494e48937889458ad6facc4b51288a72a7668bd4b63a2f288a24bd4e64e5253921a8910d44a9d5eb1) (br 72 (k 5 9 0xa4ab4b329c7919a5ea242247d0d52c512a72fe6256479262b4a255519a6aa8b49569bb11) (br 152 (k 6 12 0x668d29d28a6aa6ca515651a24449be652929ca9ea0c34a0a3e42a542567222c88a6cab4490d3ca9c52488ce48f9e5362728120c8529ca32259a434c752ab4294d28f8a54297abf) (k 5 9 0x6695e5fc3445c6129d9a14f4989a4e44ab49c9399384ecccdf58626dd))))))))
(br 106
(br 92
(br 128
(br 145 (k 5 8 0x49d33266a7d649ea96b2a4f31534baafab2a9b2126690a3f19) (br 152 (k 5 10 0x56499a8695a1e89a3f472cac0996c18a7bb92b49ea6ab13344d3fa38af29ed71723e99a86b7) (br 144 (k 5 8 0xa72d453553a7a2e5acfc9f96aa7a8727157364bd32eb333) (br 143 (k 4 8 0x24cb795a4e2de6745454a3abaa7a4f41) (k 6 11 0x8aa8f3d53d450cda2c2c9eabe4ce168ac4c2fe8a50667171339ea9a8a94353e831b14329eb232e8aa0c6456519454b3a8659d06d6c1abe506a653cb54ce1727)))))
(br 108
(br 172 (k 5 14 0xb30a7a0ae2c0ac2909665792eb7256585212468eb5a4c49d2b4cd2149d4c99c2c90a6723) (k 6 13 0x23a968a3716056113fa7af2998851949153ac425696adc8754d178ea5e23e8ddb561a2829a8ab74be4f411179e93346d27b89275151da0927b0c649694da289996a53d35455064e5254d4363b21))
(br 140 (k 6 13 0x47527048e9eaccf527c0a3a1878fcf527a2a04499335154e4bd768ad056114e48cb78f9454ceca53d4116f331577b8acc430afac69318687d6684ca831542d7b21) (br 160 (k 5 13 0x4b5155689a5e8fa8ede48fa2b916150d49c9eaca49d179997654e3e27b3343e2b31) (br 164 (k 6 9 0x99a5a9fd3c5d94f85a2b1d1333aaca8ad645e52d85a3f4529e9f92144e665d9472ac58ade2a29e3e5acc55d) (br 172 (k 5 9 0x10b4554728a53a9ea1a668ade442e7ea1c3424287a4e669e965156a3cb62a29d7731) (br 152 (br 163 (k 6 11 0x39ac48924cbb25a90a7e8aa3f1719a5ba1ea71628aacb332cab528691a674f0cd43d4e29e3e4cd215d88b53d3329c852268fa1e24a256379) (k 6 9 0x8b923126b799ac455a5e4996ea714e8b92399aeca794e0fe5da67238ba5e5bc7c59686a5933a78a724ea715)) (k 6 10 0x14f4757133a5687d95a874513f858a78d63ea391f59547a6ad253ca7c9d3f8ad8423aaf55ccbb0e142d54f4769b0d))))))))
(br 108
(br 142 (k 5 9 0x4c9235122f412a2b4a9242ab2549230d09d40ae2a090a5497b19) (br 137 (k 6 11 0x4655945549244b14442c49151e9288cbc5797f2312380a3296c5c256928c8275194ad6745809230b) (br 77 (k 4 9 0x48c7b1962d49957d4f15c6f9190f27) (br 72 (k 1 1 0xbf) (br 167 (k 5 9 0xcb09d2a51965abc8923c2168b90ecb4055e950998590eaca8e9196eb3) (k 6 12 0x42d2345ca8ab33d17b1912b254bf50e2e4996e2ce17010af10e5bace028ca1a4491e0de85a46b34a8875f8a9a368723280add4f27))))))
(br 84
(k 6 14 0x56d550d127222a086a2092b45578b326e3a898b34383895a448c3514459b191962dd4e598aaa7444c56233109737c44a9e62b1)
(br 140 (br 136 (k 3 3 0x49c91c4ccd) (br 68 (k 4 6 0x48e031324e9b17a80b3531) (br 152 (k 0 0 0x0) (k 6 13 0x51666a1a829ea3e91a4eaf26c93a471310128aad2543693a56b2c43a5e49a9d5924655c9d5e2ad274d86148d274bd61898a8a82b332e3a18451104590ee45877539064797a7126c978b2cb5859a99)))) (br 76 (k 5 11 0x2b4af0bc9232b48549a2ab2918af21d5f24248c2c9ec8e4e4cd5f2ad1746cafc9d234562701) (br 88 (k 6 13 0x44cb317e9b43459a02952024aa9c4d99aad12622693afe0286931263494052a335495e55a6909348c36a7a5e95a66da662336f226c912b4cda888a90e89cc4cda48ad88a2493a828ea4279) (br 68 (k 5 10 0x22e85a4624d234d85e92b134392217b1742d236685d97a65aad7757d2342e4f01) (k 6 14 0x4e92a5e94f49c85c4ccd568cd262a299aadbc9a47909d47cb21495b9266397a5596a4d92a598086697b01348f291))))))))
(br 91
(br 152
(br 145
(k 6 12 0x11f8b8b2a749399ae45ca22a917766cf62e6ca1236f46c0408b8fae4d72fe2e0ee57ded6b52c6b9984a9668ba796ab12ec2e5335456222c931accb8f976d1)
(br 153
(br 139 (k 5 9 0x165436b45c9a254a2a5dd045ca2248d94909a28d0f61b92b1acbe5d95eb1) (br 163 (k 5 8 0xa9156d12c4a0aca58a565963290ae48ca5a87a5745) (br 193 (k 4 4 0x32d4b2ec938b92a55f6b) (br 205 (k 5 7 0x9695f8d23286a1457ac54b0b34aedec590f49d19a28a72ee1b77) (k 6 11 0x11f256bda965d98c2fd1fbd9965da967b282b2aac5268262eb2173154851915eb1b2dac5d8b965a56a59412c48cd94566cb27b5ecc52c965ed4b3d89d55941235ad24e90a336527e57ac6d7a7)))))
(br 165 (k 5 10 0xb129296a224456254c54bb1528cd445257914eb92a6bec184e94eb9a3c7c5c92d47d633d) (br 177 (k 5 8 0x2ca2e65aa4dac5ad72a2e6cb08d6a2decb0aec504b55dd1780a7a3452f45e3f2b) (br 181 (k 5 8 0x1455ca33655cc29cb15ccb486d248b8a4ae4b12a62a27e8aae4a99e88bae47952493aa6032b) (br 149 (k 6 16 0x9382e4b12a63eb2a035f87a8a9fd04b5121afa7e4fd558ab448acbc2cd2d53521515a2486f2516834714750e8a57e5a4067317) (k 5 9 0x1ec9322ecd8a3c5cd13ddec499225493aa8a7a80aac6894ebb)))))))
(br 142
(br 140
(k 6 10 0x51c51e7f3d27b2f15b6c9768fc9c2834b6c94e5dce4a2a732306894134572539671f9fa4635cb3364b894ea0ae6730b)
(br 104
(br 168 (k 5 9 0xd966485de5592a56d15945d5f9fa830d28a2658e38d2452686adb12938b2bca1761) (br 172 (k 6 10 0x27e96a4f0b216add045953254aec9fa56a3a82a1b8a296a1d14a5c6c4188e59b1d324fd454b69a29b0d5e56d486ead9) (br 144 (k 5 8 0x992f30b28b47132529631516449e165396532e2ab922a791795968abe88f2cd79638bb8da1ad9) (br 176 (k 4 9 0x664911e450d418aaca8fa16a3a5f49) (k 6 14 0xa2a968dcaca1a2a8fc9ca6b52bcada38cb4295b24997685a2a47cbb42c9fa8a8db645cac4a2abaa5a1f6518e8dc55323636f46c0fa1ae25b24994ee2b6258d14e24fd1ba6d24ba92f4b59d5369371)))))
(br 144 (k 6 13 0x12d2bc53e162930b56e828b8934b54e2bc4eaf4cb8aae41670b2c57291282958711e4752f2a5234bd2c5bab694d1c69229c8d2c4b586b6427e59c2c9d2c46597b155c9b299) (br 108 (br 134 (k 5 6 0xa1a1691d44a8972062b9b896339122c8ae227a9cdc57359) (br 92 (k 6 15 0x4e44e51f49d2bbcb22b694d125b16267a10895dd53920d0442a9b4914d5067aa4a444f453d26e271023a1575a08a750672b1) (k 5 12 0xb8a82811849118e505715450202ea9636409525e98f413091b20562dd2a2545bab6a9271))) (k 5 10 0x1154c9c431105591269e94e8114e8baca9695eb10a71861658dc4274411861658a8632e2b41)))))
(br 102
(br 140 (k 6 12 0x17e8fccd1b52c45e023c9223f9a2c4a2a5d9ec436668fa2a5dcbc5c9ae4bd9648868cd52f48e3e2cd7b0b) (br 128 (br 133 (k 5 6 0x47caf24e91ce44fd335c8b19cc8429d335ca732d) (k 6 13 0x2a49128cd129c2a49128dad99891689168b9ec272b9344f7892925354528a5d28b11549153c88b9064797e819ca3429a9195d7248cf2a4a736515b4ce8a2ccd74e8852bd7210aa745e36b1)) (br 136 (k 6 9 0xa495733615175e42eca7479622c45d962811368a45556d1097a74ab5853258b742c448a7666525218f9770d) (k 6 11 0x11f48d1b0b15c94f55b328dc5447c9d29d7246c25c9d8594e13bbf8fae53211750c398fae496d244cabd632102bd56408a74790ad14c90bac8ab54d4410ab15846597b2121a58a057254aa339))))
(br 107
(br 88
(k 6 12 0x99091a16b946e2e2e533212d44891b2ed328b92d5ac044c97e2d61a244a324c96a7290c5d72d90a5145a4a56362649339902254a512a4d10a3cab5722e4a586b44a2a1b11)
(br 104
(br 133 (k 5 13 0x95a2a26b2752d15466dec5afa8f0fa2e8a52665a56ae4938b996aac96c34b78fe8fa9f1b) (k 6 13 0x4ad1b08f20d4a21c8b23d7248821572a559895a3c912955e46d4920d32d91464291a4c9278fa4c468144fa3295a3b20d325a92abb0be9f52d5c95a5252b1511b96a2e8ca6a9088d4d55f93a4701))
(br 108 (br 76 (k 5 9 0x204910fa4e52d85a4646c046511a7112748e8a418a58d91edd) (br 82 (k 6 9 0x8111e8dc64206c2a287d8d90622d1edd0f2455274e4a207d96a728b23cc211e8528c8b1f50245e42b9) (br 90 (k 4 7 0x10238b2a168289c4fa9d236a3) (br 94 (k 4 7 0xb9504a7a3c5ca8a47a448d1164f5018ba74b3) (k 6 14 0x2863c90a8b29e1f682202a0d145ca03635662e43d2145a74a591753d414e91630a4c3ea3c2028b4eacc0de814e90652d2b5183eae51eaf07149c7d4e9664294691282869228d))))) (br 136 (k 3 4 0x2466ec0515) (br 128 (k 6 11 0xab2748d91e4ea649116b45cf64e527a0aee2d68bd04331ee3645d4f9189cd3d6b2368fd048fc5e16b9085a75324ab743c9815b53249d22b5) (k 6 9 0x25e9d24cbb123a2a370b23e8aa16455411849d9cae45861612657c2cc089e9c9fca78af8ba3e9d29f155cc841729d24c4851b1857242c2e3291))))))
(br 147
(br 92
(br 156 (k 5 9 0x217414f55d53c3e943a094ed92174548497a9e5f95e48d2f4794b33) (br 140 (k 5 7 0x133a2d947b2864fd668fd04a1a8a2bc8ca08ab32e7b2f) (br 128 (br 145 (k 3 7 0x3e91e59cf52d48543) (k 6 15 0xa18a1d948b53d4ead9418ddad330f650d335ce83594d453a6646ccbbb93322ccb2b9638f23783282ada9e99a422768a2d7454d53f58d5b9694f505332ce7b0b04ad05594d55b4fe575f)) (k 6 14 0x115266a72c43d8cb42c6587d85dc42730653514a1cbe82d92cac6945506f21ca86868af374ea505334e8758a915539622b27d3453329d416c90b57e3f21))))
(br 87 (k 6 13 0x2564aa6448e02a92c4499765888f31c91d150d6c86ea66f2ac945435528cb441ec832024a9a30b13abb3e85047b3ba5f3348d0b31cd686a3ecb14531e02908994be222a6721ee32ad) (br 72 (k 6 12 0x5693a5a97b01484b14443ca0288d6424cbd8096288aa45ea3f1913231d1b25e91d150d465a250d3356d2b4bd4e0ecb34ad7ed9) (br 62 (k 6 13 0x858f6d92f48d2d4950d9445ba4aa325ea642fcb3435b28c97a88aa44790255a1ad10506c21499d444b2446f2dd2368f11aa72cc91967196c846b646cc2da2a5) (br 57 (k 5 9 0x3453d3751911a87aa468a7a6ea3686ac465a74b51a25888332ca72cd3d465b2a5) (br 47 (k 5 6 0x17ad912a6eaa42ad524ab442a5a2b10dd2d4a723663b45b2a5) (br 42 (k 5 8 0x152d92c454ab290b453d1530d2542f51e3290301) (k 6 11 0x6c8cb80a222a5a24e45a8cd14549b35915290a1629d0b68962272a7a3c95a9ccb2cc8d98ed16ca942649d6c9965e8b11bad95290486a36264792c53a558b13654a4b))))))))
(br 92
(br 172
(br 133
(br 87 (k 5 10 0x2669ea7296a2e91e741b2689cc68ddcfb8b2026cde50d) (k 6 14 0x4ad330de27967b1b16cfaee4ad393989667cbf6f26691a727f25a9aa429cab691a977f12199a829e8d932e734f2429c9214ae924853996890a5a958fdb33f))
(br 61 (k 5 10 0xaf1339093991b645c581585416ca333d272b0a429d1399195d4e6670111ebca96a196715) (br 43 (k 5 9 0x13352d4757d236fd9b246afe248a92199a1ea3a46a1a9777) (br 25 (k 5 8 0x101454a710a9cb648aa7a4f54e4e5b259603410d945501a0e246c8fe4b54f77) (br 194 (k 0 0 0x0) (br 196 (k 3 4 0x2669ca5b41) (br 187 (k 5 11 0xcb2f6026c94e2433358d5b46d4f52d43b59214b73f41) (k 6 12 0x48d3921a4989645501559674359fd9880aac93d391b58d4356d2bc7917c1abf4124208b1943d214553d36501a0dac90a724ad212424fe676b60c96d7e839b))))))))
(br 177
(k 6 9 0x4845367247e7b0b2f6b5ab685ac490d0442d43b0cbc5d5616c9338091743e821533352d238c88fc2d2350c8fd2e42465234867345)
(br 182
(br 167 (k 5 10 0x516428f9219aa469ec2c9aa5a9ed041851590a832f12d6cac25350d2b64247e02b1) (k 6 10 0xae953335845857553682d915d2a6669ea6a91c6422e85e4ce616273c08994f54d2b52e54abb011b2367023652e45e3e2b60321))
(br 187
(k 6 10 0xbaac2d91b34126691a7b19236c095299abb012568590eb8a46a1a9721101a093253ce480a4220290ccd3d22a90ce6162730d31d7d5865e22b2115f394056230b1b52e834f)
(br 192
(br 167 (k 6 10 0x27f1f4f44e66a8a97b52d4597840cfd2f4f54b8f94d31aa69bb612b49cc36430b11721a8bd06429e8a5ac30b6255f2c6724056596c6c85a5f23) (br 87 (k 4 6 0x12f4ad735acb5a830b1a290a9323) (k 6 16 0x4050b23e28f41525012a53995ab621e732a5398d91fa5a47b32d630eb9adeb5ece1647e964b2564197959d0e5f12fb5ae64854146696ad868a2e732a63691e7c809b2919238c95f48e738b)))
(br 197 (k 6 11 0xea58d148588db9273236972a55da2c045168228b2d4ad3db0b648da1a85a5691856e82a3abe58c6d334b69f3928eb5a464ce164cc8aac2a2a730b10b4e6eab2d069f19) (br 167 (br 88 (k 5 8 0x14b4cd2329691dad5b08350cb2869668fc6c869664290d6c95e4d5234f63f0b) (br 151 (k 5 8 0x1411934e64268a830d5f42cd1fa5ab647d47a185eca6b8a970b50f0f61) (k 6 12 0x4052109cd7d175ae3651eb62e6afc7d3d60d6ba5d04a2a9a9e94145d455254b4566a464d14550199a464d5334564250517405154855b33abed86730b))) (br 87 (k 4 7 0x404999ed894bc8fa1b410f6b111e5e6d70b) (br 207 (k 5 10 0x15d25e47a3f4b0beada46a1a5c8ca02a908be4e16b7aba4f535a5a8697a4673) (k 6 12 0x25685a5e91e4d6f2574b4e448ce646d2e405525052fae88cdbc3725d7f4be9657c7f2fc8f9c88bc0519216a5c843fce7b6872f25ad1b57d6f25f4b4e7664b123959062170d23d7959d0e5f))))))))))
(br 87 (br 172 (k 5 13 0x10143408d4cc068a8892286952ad23c95147282d94068ad1152dd) (br 177 (k 6 13 0x13258d14638a5976d9625795a5492a2a94668ad104e533014851108d5060288aa491152a5b468aad202888a56c84ad15a223268d1552cb) (br 182 (k 6 11 0x992c4a5956436162c4a524458a6480aa2a94668ad11a254a329523288a0218e99295b22034554b2c20288a64d1244a9a298ead) (br 86 (k 5 13 0x274c743413985a66a191a9980a4288895a1701445524887f405a345) (br 101 (k 5 10 0x10b10d37519505b290a2211a5accc3ea3f2b8086c8ea992d4a52547f405a345) (k 6 13 0x28aa915663a1a52454976dd404b5a96258b63d9c68a5143b2445fbb8913bb44a285da5697d15a28313242c4adb25da034568a3c58880d14b142da295)))))) (k 6 12 0xcb4445d92288aa4b1344505712369c8f28cd8499d44a6a73212c5ba59824ac2889f4991d4911238881aa6a35a2d9))))))))
(br 94
(br 92
(br 139
(br 152 (k 6 14 0x21c934accb2ac28f3958a5a90897abe5fd4d438a957486028fa668b22a80a668f8cc9ea5a8a9014570251533246df6713918f1595b3621ef6b592344d962452155e4c4e589589655b6028aa3ecd) (br 128 (k 5 11 0x5b48b246c0ad635e7f4f58c52f2eb59939fd644fe7290b342bd5935d4353e729ea6aa5a7f13) (br 140 (k 5 8 0x1213dad645b644bdaec5a7eb3c2c52ccd90c7d33) (br 144 (k 5 12 0x1fa2a3eaef612eed5d9c8a9b3434cc66c7ca1a3f9122a6ca1699a3edd14b3363e6ca676d) (k 6 10 0x4998489274bcb166bc2cd9b08bf0bec9ace6696449956d70f29fd0d6339312274d90d7b0a570b4ce7341)))))
(br 133
(br 153 (k 5 10 0x8096290df4202ab31d1e43a2ccd11ebb99663b236714f47a7e66a5e3f95eb3202a4a8259) (br 160 (k 6 11 0x7d0e24f50109242b64fa1f48b9314c6baf28f984c8d9c28caf498fe308619a94ac88a65f11fc891f2cc7e8b) (k 6 12 0x11940440922908938097d59c4b6c977448d725c8f45921404b12287d29845ce4c34f13d8ca9253e0222ccd9c8b119b215249cc06f299)))
(br 85
(k 6 11 0x23c24c62a09020973fcc52130c544862a89069a78c24598954e66a088b4cd412b82b9f5411bc8b3f9335048b28c3349c042168245842a1e66b1)
(br 145
(br 76 (k 5 8 0x448c26a48b3d91948539a988da427fb2c04909332bd2f9cac51f) (br 174 (k 4 6 0x1714e49e9779aa5a4ce724e6eb01) (br 167 (k 4 8 0x52e631f274b1484589355a5654c6eb012ead9) (br 153 (k 6 16 0x10f3781eebb4ec7a8f5306f51ea7bf1473db7e211214c6a6df9148093a6c9a46753d98a422746180a3e6cddc479b2b5d9498a3e59ac52f) (k 2 3 0x15b24c7f)))))
(br 151
(br 149 (k 3 4 0x3655d4e541) (br 101 (k 4 9 0x98a7290932aec554147d33) (k 6 11 0x26663d3c8aa7a3668646626486676b27290a66a7a835b15da3a668fd2c45a8299a968f933506b62b266a7893a59335054f18eb63b26236686899419992159d4335eb65b)))
(br 175
(k 5 8 0x15d5ac87a3635d628e865a374f27265d055da9a4c46caed4d267b)
(br 73 (br 181 (k 5 9 0xfa4c9253329f6729f7d2670f1ae8b29e43e3b47) (br 193 (k 5 7 0x991bcc5a8f332a6cb266a3d2c61d0f49ea6a5d6d1b) (br 199 (k 5 7 0x4ac572c51d236a2b0e46ccb8c98b26c6389926d1f4fad9af53) (br 205 (k 6 10 0x52a6b415748fa648b21e45cccaca6ba7179465326453932e82999165716743e822fd16ae89b32d1ba7a6747) (br 211 (k 5 12 0x59c9995dad5f48b43c999eca7a66b11674d5592cf47a08fa59d32ae857d9e668791f43d1753) (br 217 (k 5 9 0x32265a734122c8dd3cc891687ccc43e66458cba0a9e22d628da1cb3a1e45a9e43e6747) (k 6 12 0x4c52113da0915ae98b56e9e22d0f99d64ae95ba7df44e96235cae4ccb143cd451682a79434cc7d265795754fb395d53efa53cbf45a1f47))))))) (k 6 11 0x26caf25c99061348f62289a1fcaf0109287a244c66645a7446c7bb3afa4b61e4854b4b53345b644dab695a363d916b1))))))))
(br 108
(br 89 (k 4 5 0x13d21644e5e91c6485848a764701) (br 110 (k 6 10 0x2c52128a49ec28125e49a1624e66298de45a3ca0a668bc6c45d5e505212048f0813e9ad4a24ca315d36c7) (k 6 12 0xd72c248a8247881245121f4e33d2262d64e578932fc972ec2462ea7a82298deaf17e4ead5af1908f0d2ac9229d2ecb56bc0424e32809191ae89c06469b)))
(br 128 (br 102 (k 5 10 0x2a445d0b4e95e5592258b5c10e2ba751b9984e9535346e2ebf09d22d0b44962b3) (br 152 (k 5 9 0x12335d17112a4a72cc952ab16623d9310e8b4d8fa2cd224e5af5315934a929c962c7) (br 107 (br 88 (k 3 3 0x141272b518e99) (k 6 11 0x4642bcb53e8ab390ab2d4af2ccfa2bc97274828911646e2e2acaf275026913a1a512711162ad5f48d0b9385d1c4c22ac9b2cd0a4ba44302379229d31e464fd1b8b926274b32be1699)) (k 6 15 0x11e6395e2eecd963334fd3d11a58cd52ba3abe1324e956b332cdd8592d4e6462fd3f8bc4c54c6051934ab248a74c746e4623c8b0914792ead08f25d1287962b332d562ccdd32e1727)))) (br 88 (k 5 12 0x2ad121949d584ab4d967314f444849933214e53d4c5ae2464e89936ad1416ba4e57a22dd) (k 6 12 0x2748a93a23c9b454b3376c22768224c9d4888fa24bb4549d888274bb51dae65c64448c28aab642991768a89d4557e2251556856996931970b2ec989571517e32a7632a9)))))
(br 85
(br 136
(br 138
(k 5 12 0x3990e4db2ac5b34a52624d9baaf2638119a54d644c912528996248968962548a997c9cd7)
(br 128 (br 139 (k 5 10 0xd719a6e9a26babc5f5fc9c95e7f26698cfc99a96df) (br 145 (k 4 6 0x10f26687ade8f1fc5898eaf) (br 169 (k 5 10 0x2d5be3367eb78cd8798f2710f93cac2d5be47a7eb7cc493a62d7) (br 193 (k 4 7 0x1274b53125a98ccd5b44c96ac347) (br 199 (k 4 8 0x57a329aa676b56d1324f2b) (br 205 (k 4 5 0x35c899ae3f1ae8995c5788f899af47) (k 6 9 0xdf2269994195efc2be6695a266f27e99ab649e5689a1c98ab2899ae44e8ab0d1c89a5644d2ba3ecc95a62465394c6ca4c4d749d6249d5951498abcd7a0b13a7))))))) (k 6 13 0x5153144c869ba226d12266bab4dda3ab6b10b5539ba2b4569ba63966a74c8cb44913132cd6895215ed1136ad375620ad5a99663c9caf49ccc5694e23c3354e99224b511ead68889374ad58952bb)))
(br 128
(br 87
(br 133 (k 5 8 0x992d4aa99ad11965a962892548f326586fa6767a96a9a66ae490a46a7a4ed7) (br 145 (k 5 9 0xa6ae4cd31c115725a9ba66d941eaea9398e7b19a5a9a263ac48d) (br 139 (k 5 10 0x49a8e5da8735287214c41ecb12366a98c4ca299a898d68aa632b226668b911acba2a6333) (br 187 (k 5 9 0x13131e2b334650f0c799c9c8ca4e1dd0c6891e65a8f2b) (br 193 (k 4 6 0x774fd3352d1321e96a42c7a8347) (br 199 (k 5 7 0x27e3b8cd29b4599a9f6b24f2b14758aca4697713) (k 6 9 0x9598e8124c58893b2a826f2566e996872ea43d755884646a834728249ca0d9da3b5a7ebd98fa71334092622627d3895a5a878f5755068e4cd0f9b)))))))
(br 101
(k 6 9 0x21ca731c2a626669726b9bc89813a1cb35c8a7668b9b79fc6b8fe53a8f0f1364c52d26293aa4d166899335aedf)
(br 150
(br 133 (k 5 10 0x16f133b7afe9fc4c5153d5fecea5a7f2733447b5cdf) (br 163 (k 4 4 0x14f173452dea2cc46fa7ed7) (br 187 (k 5 10 0x16f35cc767d4f5fca79fc4798e6bc3cdf21ea78fe6b98f23) (br 193 (k 4 6 0x8f2cd3f31cdf0b34798f23) (br 199 (k 4 4 0x3336529e6bd046ba4e31e9f23) (k 6 12 0xb15a54913148572bcb32b4d9449d4fc4cd42a64e8aa374106f1fc8f1a7b7e7e26596626ba4e1fefe2e4c7a7c8c6b87f484dfd38c723c7f37cae1a26697659a3c7f37d0f9b))))))
(br 164 (br 73 (k 1 1 0xd7) (k 6 16 0x28e858be47a1e91a7f135654f216bbaa7452569c939918eecd29a66cc49899a4d1ae988bb6696c44d4f589766b99a85)) (k 6 11 0x1bc439ae5f37c7f1624c84928c7f5c9ba4e59a31cbb1454792ebf8fe54d234869eb91733113f5ca1e639626eb5d2765)))))
(br 104
(br 133
(br 164 (k 5 13 0x22a8fa794fbcace59ae45365aaca829aa3295a9e8aa36d70a999a968a9679fc4c95a7f1d) (br 140 (k 5 12 0x6697289ccd1b4555152c56a47471ae99a3b411272f15e49a3b3f) (br 160 (k 5 8 0xaf2ae3b99657c9c49a5eb299657d3c6391bab9599689957b5c93a7e95a5b1d) (k 6 12 0x2bc45d7244d35654b55511d2668ee653226699bc9354552d4751354d4571121a7a2769312bcad223a932bccb4b6436123a86828cad5c98e931bf2d32c4cabe4359))))
(br 138 (br 164 (k 5 9 0x2c58959541282b2d3c5be571d4c421d71b7ac263ddc8ea6353) (k 6 10 0x93a3a98ae4b131c4c9125c9524768298889a645d8cabc2ce6a9392747642a88b94768222662cb152265692a6a2296b9225472a6632d)) (br 93 (br 87 (k 6 14 0xeab91a4812a4992244a92e448f64cac4449338d10d99e0c449624cde48cdbc4cd2a449624cd336508123a449752ab099a58899a543b44d3351) (k 5 9 0x8fa688f5693221cdf23e92691339696c8e891a8e8f25d7251dae9318f10e93cfd1e3f8be77)) (br 88 (br 153 (k 3 3 0x12a33532af) (k 6 12 0x29e89a3b4958496952a4cc456d049684ca92d74984ca548957d442e4ad348ee4984ca24b957de443e92b08ada08af4b48ed26a36f262a093fa4857a648926349a8d94349233b91d2e5275b)) (k 6 9 0x4c44ac9cad12747a5e23ca32655e3fae4cb31c9998e4cc4cb35963b8899689332eca1dccd31c8ea1acbad919226a2a7)))))
(br 140
(br 84 (k 4 6 0xbb1315da2ab90894555e6fb2cb3) (br 72 (k 5 8 0x14e44ae417c6bc2d335c98e931a442c895c9ba5293aaf) (br 68 (k 5 10 0x2052115e6593329d150bb47a5e932bccb9086e996811355d176c255caf32e62b9) (br 64 (k 5 12 0x2d4998fe51818cea19a3c8b17c7f498a72ec42b42752833dab93d0bf0b0fb1557996b9) (k 6 12 0x14a5d95a5a99a6113d49d154ccc2b927a93a67710b50fe5aae4c36119a6b95e2ca3ac2cc6acabb13256c5447a9d7321032c8530ae49d2b431a0899d0431b88b9909e48a9762954f31)))))
(br 144
(br 76 (k 5 9 0x53a5449ab42bd7651d624fc7f12696a3caf85849cfaa6a3aa0abe2a49c3ea82af29e66b9) (br 72 (k 3 5 0x2bc499629995eb9) (br 92 (br 138 (k 4 6 0x124a32b49fd2450672baa9aaf0fecb) (k 6 14 0x14127e9791657a2ebb29247926a7030ab54d4e44514e820ea66d3cfa53d2f24d2d45896a928f35caf5a87f35caf8b90d23c5353c2c52ccd2b293aed1e97a7e3f8cd5d53957845a4d4f33)) (k 4 7 0x19a8ed242edae53936931132d08914d2aaf))))
(br 84 (k 4 5 0x2828a91515ebb98922b9) (br 152 (br 72 (k 4 7 0x10ab9a9296a66a711224d332bd72b1) (br 88 (k 6 10 0x45d765ab5ccd26c44a9c2250ac0ae63b88951d3948e5ab3147a7a8217d2f4fe2e5397622f2d4f4cd2b62a17d0f99ae426c8925572af) (k 6 10 0x59c8b43c30902228610c5271516a9994a408be66916bb0451fd0f429121c94a21e851099343d02a7))) (br 88 (k 5 8 0x7f09a49e5a35d27669ba550a3c7b4249d2625a478919ab09bb35) (k 6 11 0x4d55bb8c2cbb29ed2ccd151969687f24d1529f033d14f858a76967a99c3409b3d4b4cd476160b6bda062b6111da38615956185a661862a29c8341)))))))))
(br 76
(br 88
(br 92
(br 128 (k 5 7 0x2bc4990a57a3e9d0ca48d39429233acb44b94ead) (br 104 (k 5 9 0x28bb115b991678119a1a55a3363b21149569bb6919a6ed842423d1255a428ea6ea3b41) (k 6 13 0xad4b43d4740f65a2a8ea66a3a4ede58511f4e99b612bea795e2cb1d274ad9e89d336c224dbb390af42ef29793fa7a662b54d1d49d12a4ec74cd90d245e549568aa3aa3a4ea7341)))
(br 78
(k 2 3 0xb3374d9)
(br 99
(k 6 9 0x4695ad71ae4695a411015994e550953695a6904ab5da253a7b1d0ee8e91a9e91f24c534a94eaf15a91)
(br 141
(k 4 10 0xd940539918b325e168bb5d2744ccd)
(br 43 (k 5 11 0x4ad6649976d72449b2026cc4d1d15a689bacd22f61) (br 36 (k 5 10 0x19a8920d3d404579269526c3b9beb304ab455e4db74ad) (br 29 (k 5 14 0x14513d2b4dda2875b68aa34b5c9126c85c4c2bd4168a7a6ec74cd0d1a29ba8e99b61) (br 176 (k 4 7 0xd728ab308da2b4468a829ca7b1d374cd) (br 183 (k 5 10 0x24e8a2a8d2d724453abca4a726ca23130a4d154168c74539126eaaaa4a72cd) (br 190 (k 5 8 0x6899a569bb230dd40647530e72f096b5d1d6896a93) (br 197 (k 5 12 0x2bcb32d4cd0ca9691a8eaaa9e95a6e99b45222475261117642d176ba4e8e99a1f) (k 6 13 0x7b579263490ed120256aec6ba3a4859a938af26c91328d92465395122d268bb443652a809064d96656aecb515a6eb368a2449b44d1d12345e8ad11064d96656aecb53373273))))))))))))
(br 136 (k 5 10 0x14e449763e8a74e99b191666698ed128a63ab45795add) (br 108 (k 6 10 0x32c8f29d5e63a0451692208c24f52d31ca740a540faa6c849d186925447b1764e96a819ea244091b598cb14c91a26b323ca763b4431c8f57952dd) (br 104 (k 6 11 0x1725787563a4c3aa9c66921466f30b0eba11214b61699a3f8d15e47856c2c5724c47a9d8e1ad6751047abe163d90e8b8c723a56ae527151664b55d534dd1757289) (br 144 (k 5 11 0x568fb6d3345b4b6a1e316054922a999c52643d96292ad1754d2763e0493eada56de456e365ab9) (br 84 (k 2 3 0x9132cdd) (br 140 (k 6 14 0x2bcc72d4638513753a23c835102bcd75996a9d23c65b1c93a89c42e4ad2bcbb5acb51c5264d51d4f456ce533859394d53d4ce2e97d045a891c7d2f65856b2cc72d55e42a046696a91) (k 4 7 0x23a38a4ccb214bc93a99a2a6ed0481))))))))
(br 73
(br 88
(br 92
(br 83 (k 6 13 0x1a2528caa1a4ead21428a68a92ad3752790849e42ada090a80c7c568d142c3417f26b58811849121455295164da1f31) (br 104 (k 6 9 0x1943894a4d0e32d434dd05a33a3a951aea0a4e0f461989414c49a86a144294550452c85316ba02ad) (br 69 (k 5 9 0x5f3648510d4285f4e92a871dc7f0e23bb1c938911c527568aa4a895154dd3d93331d0f3650abf) (br 139 (k 6 9 0x5151d35d312721c4ada291b26e9e5ac42aee63670909c53a2a92a405395688ba92629ca02476168d97793) (k 6 14 0x10a51c2c9b0711366f4bc56c2f264bd0bb38d91bd2f2fa1e0dd4f6c3530d88519ca32b4520bf5690b388cf6727297ea50f1b8ad3745515a51a748b412f26e92b93a8a5ad4743e6333)))))
(br 107 (br 111 (k 3 5 0x85a934515b5fd4c9d) (br 104 (k 6 16 0x34a3a121444e22d1a4da2291a4a9465290ad90e24690a419e41ec8d15e8a40a1a3494a8912d2351d63a8b49) (k 4 8 0x15a2290abb31c8b97663984418ee5f9bd4f))) (br 142 (k 4 7 0x71272539529537446c871e6926c952d1) (br 147 (k 5 9 0x203534bcc72223890a9ca5e6cafc5290a6f92d364a957b44ad) (br 152 (k 6 11 0xa331c3d8964cd235aca9a66df4d91626d76272af2729b24656bf14a5d936ad0895252d2a50d5790ed1) (k 6 16 0x10b26cdd18e585112d44d1b50d1b2a568a0214ad16e9390e69c8f65dabc57b7d7e3455a14ad129cbf439222fcbb2b53745))))))
(br 84
(k 5 13 0x15399cc4308e3410851c4894551ed145c8b25c6f936b50a34ba22cb2ecaf)
(br 108
(br 72 (k 0 0 0x0) (br 93 (k 3 5 0xa08a2b951511) (br 87 (k 2 3 0x4a94ec7) (k 6 15 0x11d45c184a6c5d3322ca79082210a9c9f54d0f51d3743192a539768208996b1abeaba6ed857553449e825063a90a325d2b285688a09753928ae42e51b3e8d64842e86ad14449b47844a3ccb538feb5))))
(br 72
(k 3 5 0x47da2bf2b4b5)
(br 136 (k 3 4 0x29d5b51d15) (br 68 (k 6 11 0x43c9e31917311c41eee21c8d20892a458e32110e5f94e4550b399166595e47ca742d6ad1159908e319) (br 60 (k 5 8 0x9cd0571044174671ecc33113343ca7988c4b0c84638c671) (br 92 (br 104 (k 6 11 0x13158521506f2484ea4871b1f2b2a48e2428c23a893c871b0b141bc941c68eb330712b4724c519c58712150f15) (br 144 (k 6 14 0x7d4cc6f2d4a729a535392e939caa5a5652f5c6c21f4694555a6125a12a61568444e45d4b55b51e8253a668a85d51f42049334546f34ae271) (br 24 (k 4 9 0x5112f8b96a1b14e6cf5366e6653a1f31) (k 6 12 0x139127454c2c0896c2d4729d334567341273710441a4929c89fc7ca72ed47454b39173343cc247ca74f487ccc23310614c4c65c5311d88ad053128249184b271)))) (k 5 11 0x12a538e2c716a8f14f4546c2371f4cd155fa162fd5e1756a56c6499a1759)))))))))
(br 70
(br 88 (br 133 (k 4 7 0xa94e490d24449531f214af1a2d9) (br 139 (k 6 9 0x2b4310ce569dc8520229531888ee21d0d57a24374cd8890d5790a96ce48692a689baa91a24aa1ad9) (br 145 (k 6 12 0x1014e440ade4ea1a63c4422c9b1be872688c3450126c7c4d98e7721a809a254a728508744952af21a6e9a252922d9) (k 5 8 0x1ae57d2c8acac8b18e26a3e429b2579ec399334ad5b8693a364599cd1b2768e87)))) (k 5 9 0x11527553110a9226163f94953b4414e815251b5d8a7639a23456ad9))
(br 67
(br 88
(br 133
(k 5 9 0xd110d51976599dc28d015c9a32d14968a146892e254a925c855d886ae4d137546d9172af)
(br 151
(k 6 13 0x71214262b9435a28ba825a9ec5c94610ab915c735994e3652dcda2c989ae4447b598d6266a3a62b929d174b0a72fd55458d75b22aa49415267b2b1b234a225794145d2e5493a2750abb)
(br 139
(br 108 (k 4 6 0x176591a25397e6b434d7) (k 6 16 0x5f85dcc50d5c9ae68a1429599988b26ba8a8da1ab0aa2a08b0d45a290cb4988f62049d3592386abc9699a6e9338693b11))
(br 169 (k 5 9 0xbdcccd12d49153c95abcdf0dd9c8e23450a4755535db28886b1ed5f47) (br 175 (k 5 8 0x599366f37c9ac4c505724ecac59c6c3b90a5150d6896aa79bf23) (br 181 (k 6 13 0xa957a5a889b3450a53893344d0f42ae46fa746cc6c6259d5365a1893d4cdb2888ee578af3d86bae51b428dd35c9d46dbf23) (br 187 (k 5 9 0xa59362bd763dae5611be3da74539bf1b08dace6644485435a22cca3214afa789d46dbf23) (br 199 (k 5 8 0x88cac6bb36b38d6319671b051d150d6890f2fcaf9995ba79bf23) (br 205 (k 5 7 0x1b345226a7a66b91be9d1bf1b26621481435a25a9bf23) (k 6 10 0x95d156f1cc95976b916a6fc6c5c93a4fcdfa5a26958d98d92cad9165d8e62ed724ea36632664e8b38d9ec46c8795eb9236b399873205112150d6894b26d5b46e9e22c9d46dbf23))))))))))
(br 108 (br 93 (k 4 8 0xa08a24fc5d32e42b94446597242a051b) (br 87 (k 3 5 0x1f5024eb2cb3) (k 6 13 0x8f46c42902bc85fc59ae46d1e22c7d0c4510fe4590ad15988b1ed2e2cd234dae48ba9c42c8e9bc5f1672f5c94ecb16148572a4881485118c8b9268612a481445122cc40a8ca723da2b5))) (k 6 13 0x28298a42505710c4712052d1764ecc50a2669d2242d57e1f89e2faec8c8be25c6137c2d96b924454c445c8cb152a490247abe162045065a65ae62ad1)))
(br 64
(br 88
(br 133 (k 5 12 0x8f8b26b85862f1f4b4af90901a0ae4a91ae5395a42a5b392a2d1042d05395852d435726e9a2d9) (br 139 (br 61 (k 5 10 0xdd344950774d89b2e55e26dae26e276715e4d97c4492a4d9a256d44579764bb348b) (br 55 (k 6 10 0xaf29ca30a725f2651acf2b0832bca7958ec5192e8b1ba19a7114cad5c8dd09a710fd6114d0d2e57e9b1b31b) (br 31 (k 4 7 0x2fc9718e6f97e8b0c6bb46c9b) (br 25 (k 4 11 0x51916b5a968d976b90dd4bb34d726caf) (k 6 13 0x6397e6fc8c5c99a6b9375317e6fdac28c5329e561aed628c7f37cdd29cbf458d75da366306395ad68d8975d9360f1b289a9e2ee628e85f5c897669ae2ed5e4d86c5f885539765793627))))) (br 61 (k 5 10 0x22c38b44b52a4172af33666224852b5114c5016896a375bf23) (k 6 12 0x1464bd2ca9ad66896b2b22c2ecaf6891646dbe25ca32bca795a9b3785cd3c889b2a8a02d14e5332d49cb7c9614595a365d916d1176df2d4af23))))
(br 133 (k 5 10 0x65c64890d196921504d18f996b92443f86ed854d4e4855c95e5ab64a9) (br 145 (k 4 9 0x8c8ea68ae44e47f35d725796ad91229d152bb) (br 61 (k 5 9 0x2e4a91531509728c51c5d725a8cb57b648b97e4b95e889526faec549229d) (br 55 (k 5 9 0xb9244a93644e9a44e9b2348d92a76632d1bc18c7411b31d13a256b92a4b519651abdb32f) (k 6 10 0x36495cbd1b13a6c94f530d3410851c5726892254c7447ccb5ca2248851afc6737d5229c5f1fdb25705f5ca22489a26c8fc2665d9a48532d72889222ecb52bdb24b))))))
(br 61
(br 88
(br 133 (k 5 10 0xb324447d724cd66689ae51b1c44e2e9737c5c9a2af) (br 151 (k 6 12 0xbf0d9214af4c572474b92bd8e86b44486d6d0913276229ac5c4c53943696add045793a2bc9149d8f330c74a9a2b5) (br 163 (k 5 9 0x43d72a2a36d1236df4cc4492a52c57d4ce61cedeb0857d9ccd22d722e4ad4ea3717) (br 145 (k 6 11 0x7f2729093946e029e9b21773152d114063f1712a4591f4b9314d58e2949757b448f8fe8797e57a4e66ccc46d124aa0268ad45792e4a91f2bce64ea36df) (k 5 9 0x11f2bcd912d989b290a036b0d9528a53366689a37a115e96a3f351a26e99a6ba2711)))))
(br 133 (k 5 11 0x4646137412f172d533908458de4112e61a089738ae491172a90acacc8323caf6ba3a66a26d1) (br 145 (k 5 8 0x2231f4f4bb484274bb98a42b91174ce4288922d928a88a622bdb2d1) (br 163 (k 4 9 0x2a44eb64d107e378fe22d2e5fa1eb923d1b) (br 169 (k 4 6 0x2e4489fc4bd72889229d28a93a222be2ed9) (br 175 (k 4 7 0x3651f1fcbb56c8ac4d1b) (br 181 (k 4 8 0x3651d11356d336ca7a31e2a2a5772f) (br 187 (k 4 7 0x1b33346d4b50d1f196898d945696365772f) (k 6 11 0x4459527b351a37d266b9ac6a1a374123f1d1338f896ae62a9e8af11f15d33a5b1c4b95e99b2d5b6c890a62b92a5772f2368991f8e898d2d2723f632c666a4f5b11f134ce5f83)))))))))
(br 133
(br 88
(br 55 (k 6 9 0x29cb335c51abc969ae8fa922e55f011bea48b52e63e35d1d968b957c8429cdf449524a94631d16d11a26e8976b95ed9) (br 31 (k 4 6 0xb32bca715e4b94e25ca7be92c809ba5c9a335) (br 25 (k 5 7 0x46c899ae57cd46fc8c68a3e429b257a944b9ae6f8df28d5e4b) (br 19 (k 4 5 0x31cd723e42a9c6894e5cabc6b95ed9) (br 13 (k 5 9 0xd71a2aba3e4295e6ca946fc8c539be146af47cdfbb8dfaf8d13665e4b) (k 6 9 0x3355122c6fc8c669ae5c95e42cd468a3e4295e6ca9447c8e9af2d2be4215ea722cdf2d6021665da24a322c53a55a228caf374d725db24b))))))
(br 84 (k 3 7 0x4e9a247abcdf25cb9) (br 108 (k 5 13 0x11228922b3344dd35c18d1e42a5c4a8a0a6668a3d72c712ecb068acd1eb52ec4e91eaf) (k 6 13 0x1391964b6734113a30a2a3a97615ab09f5178fa5a65c8457847abccb8c84ab1c8f46e9229d72d10e2909e44354923d5e485729c92132e32891a1a48b24495146e3291))))
(br 139
(br 88
(br 55 (k 6 13 0xc718e4b94e3395a51cac6b8a329cd74b0af29e563b086a66b9638ee3f9ba6f97e31d468b0e62b87315d7e5aac2254dd28cad4ea1a244a329c7f1a4772fc51abd729b121969b31b) (br 31 (k 5 9 0x4d9161b25b3551c549726cdac332d635e235314e359165da3663) (br 25 (k 6 9 0x54d1b10a3ba3e6cc8c5ca3644ccd35caf9198c4865a429b257dac4ccc78fa5a57cd42b5553468ab08af8698f11) (br 19 (k 4 8 0x8b26cbb31c7f136bf37c294d75f94e2ed5e63) (br 13 (k 6 10 0x8b20c792466914a853656b1ae57842cb51f2bcd9528af484d9406d66323e9695f352626695e6b93711) (br 7 (k 4 6 0x4dc8c4d8ce6fdac528a55da3635a2263) (k 6 12 0xfe5f9bf6b23e6397e6fc8ca3ad66ca226b9375311b2ed9a45aa24048b0ec6baec6b46e4615f23b586b22d1b9a92d34521042976b9989a254c7caf3654a52c8b2ee2263)))))))
(br 43 (k 5 12 0x2ed9628a8aa7e99cc541197218fae4454bb5f9bea922a8fb4431c7f22ca75c9525a8b946d76d9) (br 37 (k 5 9 0xd9172889226c9a45ca22489b39b0d2889226cd4c4b572689b32f11f36572489a31d) (k 6 12 0x8fa5a65ae4912a4d911f5c952688d1448b9444a98a8b96c976691315ca424893d48551245b268c746591695ad6244d11aed931cbc2a4d9a98d21735397ad69186c9a46c9a248c74c63f))))
(br 145
(br 88 (br 43 (k 5 10 0x891dc3fa2c9399b33236df1011dd364e9226f98e45946b5) (br 37 (k 5 10 0x1464492a45b448dd3d33236df08da5caf306c7a78972b49522ca36896a2ccaf46e6646dbe6f) (br 25 (k 5 11 0x31c46cdf4f0b91cd1b4b97e6395ed118f332d4df) (br 19 (k 4 7 0x31cbf2bc549225f9464d89b37d5e6f) (br 13 (k 5 8 0x4b94657b454f4cc8db7c25cdf458c735cafa58af4d8b595a366f) (k 6 14 0x1124ab454f0fe6e97e8b0bb39aa68db7c28da23f8b328d472fcdf47d331fd1616a9d15a51c34d625ca38d88fa8f4f4ccb54d9bc998a3224956896a0febb46dbe0f)))))) (k 5 9 0x989528c8d74657289111549729d1315c9233d18e3f9725496a57b64bb))
(br 88 (k 6 9 0x539ae638cd35d6653d3310a56a9c774b1772bcd7a588ad3d331ddec2b8d6998915f9464b8c7a5a2c47513538c7435a2a096b2b) (k 5 12 0xd90d91ac9db58fe4b94663a2c5c89731d174b11547ca636a7b2b0974ccbf5c8a763a1acb)))))))))))))))))
  · exact (br 145
(br 133
(br 156 (k 5 9 0x3346799a8ec64a92c44f55abcb04c90a12ae322eccd58982d7) (br 140 (k 5 9 0x63cd54752413abd9aa8632d9e6ad151b1a2658dd324bd32d9b33) (br 144 (k 6 14 0xd72bc52daf6d1a23e912649971d068da2af2f4a1a79ba5454d564dd1a3498e85e942ab31e3baedaf430d732e925b5595250d292dda1d146ba9ea2cd43259b332b2a78aad4d995f66a375555668b27) (k 5 10 0x1aa63a6b2d53d3302c4bb6ba26c746d3368d2545))))
(br 143
(br 140 (k 5 8 0x2049d31d1d15e66a3acf23a993242ec93a2a3a66ab6d5) (k 6 15 0x2d5125152d4d4a958992678d75d85468a96a6b495fd664d59619ab1326d2d1304599964894264953355522a4a3324cb3fa6b310b332cbb4ed523346eceea311))
(br 103
(br 101 (k 6 15 0x8d9114654b4b5354e53d57c9c2cb194d4609528d57d144e90d2ac9d57cc457c744e90f1318217b2750855b45393055227c339a8a94e4c146a22a511d68935326629c86ea7d9b596227d) (br 89 (k 6 9 0x49caf0bb579392ee271909f6695e5292311222a9aa48ea4e2949198a7228622b10a9528919392d8e88b2ed4b578bb1ae26d1) (br 86 (k 5 9 0x304588d6a30549f48789886a34d55794abb46c42a924e4c14659a3454aab) (br 80 (k 5 10 0x8393ce449d568d9265dc851108ca4eaf4c4a555a36898af23576d1) (k 6 13 0xcd475568997a5db245591651ac49c962a915e63a96ad9494b4206329a952624d53e860aa512af15e8cc45568d8498653752a41abd761ac93aee26d1)))))
(br 93
(br 153
(k 6 12 0x32c9ca329a8d198c5092a9f32cb3938ab2049d68ccb2ccd59d85597a8552cb198abca30c7c851193a8a163272a662a5)
(br 158
(k 5 10 0x5155d5ed690b32b562509529acc4c95245e9926aa3719)
(br 173
(k 5 8 0x14546d0d14286a9256a9452a333b1926395a689ab13222236869aa7f9088da352149da2d7)
(br 178
(k 5 9 0x50c4e632a1abc2bda250a226088d49d626494552d2d49dab51)
(br 183 (k 5 8 0x68a228cd4454a6a2a5194d55e43cc4689bb1d19313) (br 188 (k 6 11 0x1212c4b6a86af152a52bed708d27d5e6b8a98e8c1474a95286898298d149d31d37589922bca4b5dab51) (br 193 (k 4 9 0x35c27cb1296fa4b5aa86a6e4b62751) (br 198 (k 5 11 0xa1c848ec64304a13755e6b86eaa4995a4c74dd622c4a94454a649194355520d37475ab51) (br 203 (k 5 9 0x294870d5afa32a1b5c6b93144cc74dd621bb11163213054a6485898288b5dab51) (br 208 (k 5 8 0x8ec6457aa55f09f579ae8e898d14c74dd6249d1d1cc7d6a99351) (br 168 (k 6 16 0x46abcbbb5c63c7493a3a15abad2555305114c68a4e91d63a6eb11424e87d2548f285566396665a7c58902aca725256d88932444dd54982a51219bb2428a90a4ed12cd5e569494c5212c511305aed5) (k 5 7 0xd5324a51ae3255e52a24294d7af9524dd1ba1ac49d))))))))))))
(br 88 (br 137 (k 6 10 0x13b096b78d74b0c9a89ec17e4f966639a293a8a2c345394449db1cc9a8a8c1174531da29e9829ca235b) (br 89 (k 6 14 0x2daa4d442a68e1c4fec6b06b2adecd49c335a24ac746898eb7a94a4a224aa44689392a59a48ccd3d) (br 141 (k 0 0 0x0) (br 73 (k 4 6 0xd72f4c71ba5095a488a198d27235aeab) (br 69 (k 4 8 0x344bd31c3351db7a8e3faac6692252d6d3d) (k 6 13 0x50c9bced5b1a26b9ac4754f4ed0f4b686b68a123a6691ad119a48ab4dda888d1fca92a727ad850a62af24456b36664c5499eaac689ae508dd11aa115246b45567b)))))) (br 153 (k 6 12 0xdd2325e9aaa1264559aa5994aa91274ed5624eab4ed7e8d8af29596c9276aca2260a7264a42157192a4cb9885e92a6aacc639564eb2e4e2a6ab28c65a950e354bd4ec31a4eab28d5e93) (k 3 5 0x5ea84912a4489bac9)))))))
(br 133
(br 104
(br 85 (br 147 (k 6 12 0x14153c9dacaab99657d4c9da5a6328265a5a9fa0c54d6146e6a2a68296a7e9310d234a91fd264ed2d504e63196755d4152ee79327e9daae3195e96907832b2a0a9a54e6a505718aa1b33) (br 142 (k 5 7 0x524a495f4132c4fe92b0a828cceca4b0641946525414fe872d) (k 6 13 0x12106327d3f99a83194d4525518aa5a505018da333b014359575551c93b2bcbb3315f358ca022b28ca84a7933a3b2c4ceb32d90b348ca2e8da7631c7320c5ab169dd0e5ad7))) (br 106 (k 5 9 0x16a37abcd731c899272d5ae24d5ebb2429fa26999ec968bb99a0c90a4e8b) (k 6 13 0x12744caf06947526d7202cd15a164cb6095e2bca34c88e9aec75851b23c99a48b52c51254a944352d579214b48ccee3a32d212ee4e146c754e26c914152d2d4ce4e4b5278ea26cf)))
(br 100
(br 110 (k 4 6 0x46ccd47d1d1334fe4e8ec84528b14863b49) (br 80 (k 6 11 0x1398ca66292c728cd596c4d21090a4d4a48c9caf0a641946cd099abcbb9d94a908a9ce64e4ce26cb) (k 6 11 0x5e95f3d26a8f8711f4918e9358995f4919a99a3696a930d099c9d1d86951434afa4c8451a762ad9a584d58984798e86ce63b190713067a1c69290a324e51f4849cc9e1acb)))
(br 128
(br 106
(k 5 9 0x17713335172771b27f1f48456d611773d5549ed46b2c4a4327)
(br 103
(k 6 13 0x4e4a912152d414e443a98e654d455850727053d0d935ce8ab1ab2938e628556af136b098e539962bc4e68ab0b2e4e8ba331323229e5a4b64ecd)
(br 88
(k 6 11 0x11cab14e459768d8ca2bd56c128cb50a789a4e4888ba3e932adaec72d226d2d2be723489b4b4f254853ce4892a54615a53ce5692a556cd)
(br 79
(k 5 12 0x1746f93b04912bc509524887940b34d72d4c72ec0f2c1acb122ecc19ca9244952a5)
(br 102 (k 5 9 0xaf304a92724293993a5a4e62e4e6422ab334fd214e632ab03c942cb559828d) (br 99 (br 82 (k 6 16 0x7347ea649a66b194699056d1532696a58924e8ba4296ce5490a124e4e8da2f5909b32e4e525395365b1312d45d1f49a26d7) (k 2 2 0x244d7)) (br 96 (k 5 8 0x4e4691e496a64539165d9ae5723ca909f91687938ac9332748847c9d174852d5295eab) (br 110 (k 4 9 0x14b1b4d51947d211572744cd7) (br 107 (k 4 8 0x2365593abb2bc9123c106c1b2d56b5) (br 82 (k 6 16 0x4c91254d15334e5354b51f4849ca6696d8c99a729aa435923690d3c4cd765495a18d572711fa285a1d93a55abc4cc572a68aa993b13) (k 2 3 0x31a6caf)))))))))))
(br 140
(br 106 (k 4 8 0x508cd60ae33347d1d484d7) (br 103 (k 5 8 0x2b4cb5b5592a49c9bacd18265a7a304cb9cc4d1d) (br 94 (k 6 14 0x24d5a5a932d72251d1a440a427d11e2248f6b94e4e956af334910a73e89350ca594b9ac4dae4884ecd56b66a84a9) (k 6 12 0x6b9994e50b05432d4cb2763495220d420e6992a46320ca365b346099a65c74554331ce663190651abc66922d7))))
(br 144 (br 96 (k 5 11 0x1e435ca1595329cc34892556d12d448af35eb29cab42849332d565a57add) (br 80 (br 107 (k 5 12 0x99225390bd2c54d33672534f24e5135514a6ad64ad2eea3a9eaca834926add) (k 6 14 0x31d4333caf0a52f5965655a4e61a6eb3499a7210699a6479225a94e6aa4e7224e70a2f4cdbc9395354b5153fb085dd65bb27)) (k 4 5 0x5244ca72a4ab45e99add))) (k 6 10 0x1ae4c92d1b48dac952a11ae164cfac952a2ab4bc91dac952dd11fa2a3a6bc3431c8997b3d14ad750852cf4b14a8af44cb55692745d1d24e6694e55cb465b3e1b39))))))
(br 137
(br 103
(br 101
(k 6 14 0x159afad616c33a7ac613eb2a069699a2f4514fa2a2eb7a66731926893945d0232d4c889531a5023e94a344a732437a94ae304e7372324e54d5253d4b6031b135465922a6229d)
(br 93
(k 6 15 0xa52bca89652be028c93388b7457a5a08ca05365ed957715e52a3542449522358258ab480a2254962b30665188d3d8964987b24ce663d835790ed1)
(br 81
(k 6 13 0x177585452ef9b2328b8b631b364b24d5f54c52ebe5ee66a9a2e7b2ee3db16c79acc796545501cd8062c4963d8852bea69b2becd9263daa75b)
(br 89
(br 141 (k 5 7 0x49a6aa11659b8a996c0480ce49ca5ab11154d533a4a32d1) (br 77 (k 5 8 0x1aa354c78ca84912a4194d23baca50ac42c4912851999aa23560311) (br 165 (k 6 12 0x44519254be9a488a446393aa51335962249d2d809a226f654d6336b1114e501548b7aef3324d1d4c5398ca879b0b1479aa4ed7d53) (k 6 13 0x465354b55153c9bc9c4466ea29456dd6f5752d2de9bcced6b3ac62ca88deebe2a5012c5bb62e4e346a67b))))
(br 65 (k 5 8 0x8ec5c479aa6396c31cb76b117a59ac7b1ba50ca13055a9b) (br 61 (k 3 4 0xbd2bc5894e29d5e9b) (br 57 (k 3 5 0x15b46cafa1e569ba9b) (br 53 (k 5 9 0x2629aa443b8c68ea1caf119569820ca60ab55e2b58e649ba2354e9b) (k 6 10 0x479aa6396c23c3b2ddac5fd872da96af8de87c6c2bccd509266093158858ab496a22c115ac71aa50abe020cd5f43c5b13ac92354e445ba9b)))))))))
(br 139
(br 128 (k 6 10 0x139df91254a7c274c75d93665e6c65ddc98d4c9c8a9a2ade63a6a4e66e4dcc799ac45151199a62d5) (k 6 10 0x4b44659227254cc4c92b6a58f65db451158d448893a529a21ba4fa758924d9226ebb1eca31ba56a6d62445ab330b594a6ba6b31588cb37592274bb356333d))
(br 79
(br 169
(k 6 10 0x1314dd3549c608cb375924eccb46da3151a36556d11053b2662a4cf42cccb938c732e6249e364f5374c5ab01)
(br 187
(k 5 8 0x1613542ee2b3746c26d0f6390fb092d5754b43e6e406361195ce6711325ab3b)
(br 193 (k 5 11 0x1736bc971bccb43d372ccb9a6ebb26c46ccb356024dd1d4d6335f) (br 199 (k 6 16 0x2e623ccc75224a7274b11aa58c04a191b1570daf4f480a7a6f2b70f2028a865cf58d5e5654554ecbab75f) (br 205 (k 5 9 0x1a24ed3749e3298a731519a1531b2748f5298e49d316ac0466535bfa1e16e7f33) (br 211 (k 6 13 0x1795db66cbab64b17649eb67b2368ca7a9aa629322a539762c6ca14ea53560257d8b5fd4f9e831ecf4b67c5b70c2394649dcd4f4fd0f999734ceb73b) (br 217 (k 6 12 0x5d9473f67d4f59ca7aaeb3d2ca19bc9743d371314e8bb478b12f519a29012edaa32e6e22a9ba9a96c06375f) (br 223 (k 6 10 0x54aec9b65c8d9967f56cad996c5a36932b646d263316280a2a632022f68a4e97f55c9743d8e4053d8d931325116a89ecd55d5266f3b) (br 157 (k 5 12 0x63e251d1a25d9ae63a7260a624ce22b12c260a6258a22bd2364e8bb9bb2480a6288992d5) (k 6 11 0x9b1cc8b13646aec2a5764d9ec8d9967f31665e5c3da9f5b098c0551a58bbc5996ada6a8da4c80a2a3f8cb4572e63))))))))))
(br 73
(br 175
(k 5 15 0x2629aa37014f4455a15953d5454b43d6198a32a29158e8d5968455ab01596373b)
(br 181 (k 5 10 0x2751b464bd236c913654a86d50b135602a1a2a8da3a2c5655bc65c566228b315253546e7b53) (br 193 (k 5 8 0x11b49d1d0a568a228c95363c639bd92465115e97343dab3b) (br 199 (k 5 11 0x8d0d1686329c9624649d98ccd5b4f46a94b01192609a2ad9313560353) (br 205 (k 5 7 0x4ccb2ab699e9cada86571359face8711b4c4d580ab753) (br 211 (k 5 11 0xc4af4c90a79c66ab691b4693654ac45ed9454b54808ad9973526c8d8aa361ab014564f53) (br 217 (k 5 7 0x11b3169aace8724e8d92746d0f5310ea5a1e271a28ca0246e666f) (br 169 (k 5 7 0x6498249d1b68c555b2628da6aa4cf4658cb938c732e628d88ac9dab01) (k 6 9 0x16756cb3dcca7a86abab6c595c9fa1e8d91b6647716335bface464a957567c5a1c2673fbfa86232c75155dabace4fd67b9b0e6f)))))))))
(br 55 (k 4 8 0x8a9fc5991651ac4bd3248d9973326687) (br 49 (k 5 10 0x6490e2b8d7155948ccf5011664394663ccc5999783) (br 43 (k 5 10 0x9d29ccb2ec5392e6e9ae5f976b114665a1c2a63260a22bd05d445665490ed5) (k 6 11 0x649aa52aec6ac045f9965d9368c9116a9923f10f9baa68d8b322cbb6addc8aa7a808c92c4bd192a535d76add7c4cd7e6e932236b15d9464cd9646d536491b5e8bf2b44d8aa468fe54aecada2daa87))))))))
(br 101
(br 141
(br 103 (k 5 7 0x9326a405393264ea5202909928ca6c54982599a31d) (br 100 (k 2 3 0x11947527) (br 94 (k 3 4 0x485492a519) (br 140 (k 3 4 0x3348749cd7) (k 6 14 0x54ab2a52663192628aa0a7a96db49dd7c4fac6a7aa54a2da54aac871529f6696d1fdae15ba9aaca9a7c31d4a4d93bc793e9357e4f012daafa6b210a957d3552829e02ada3ea593a3ad1)))))
(br 157
(br 100 (k 5 10 0x285111275da7a8fd8449e2a9ea3e40d4c29ca5998c65192645d1d4f6a6b0aacb1aa737) (br 94 (k 5 10 0x22b391baa4c45312a411298983334551f66a3a455af19) (br 79 (k 5 11 0x27410154d54d113679136538ce66318a9518cd35d66ab) (br 85 (k 6 11 0x8c88ca6ca549ccc167194c6669d18298a3215f3549d1968c5460a6254cf44c5273192d2953135d6617d99967274c515b38a08a95ed19c589b296fb334c62e0fe2cd8b69e66b3933adc9d3145ea701) (k 6 13 0x29d1f08fc9c49d7e23ccce75311f43c6f45e663194625a8b91ad6a830123e53b448ea3ec139d1422a931bd426889ca4d82c7176549833711545c9380a6224d529d)))))
(br 169
(br 153 (br 102 (k 5 10 0x24e1667f8a915434ea2654e4eaac4493b170832ccfe1e4a9539124ea7cbd) (br 87 (k 4 10 0x13993a1a24f5953d6f90a2ecf26b15274a7) (br 147 (k 6 12 0xc7b4ebbaac5394b20cbf498ab2ba945dc5769d567b1264d8d1398facf15652d3752a7c21ac12149d2344993e7f5588e0feab2d8c12d50d276960d244aacc92f57e87) (k 5 11 0x296932daa8c5c192679136d60942808a6c850d47cd1a889327ccf544fe1929b17d1147d5331)))) (k 5 10 0x11d4452114598a7b1f28f3505593e930bc63a4298ac2a71563e90e32b3e02b28cf3263f27))
(br 173 (k 5 8 0x5cd63111505ad8bccc1565ec5e66cd0c72d6cf99c9cd7) (br 177 (k 4 5 0x6493e27c9399d1c8fa4e4c54f49e66cf) (br 181 (k 6 12 0x18e8ba4d8312753cd755a3e67acc8b82aeee52992326caa0a6e624dc2362e4c94b455786397759aac55c5cbd66841b1c3b2ccbd96652a8246b3c528ee5718e679ec870b355a4e4f33) (br 153 (br 139 (k 5 8 0xaac04889a2cf080aad3731324bd111bba725456da094198a942da98c05155597acd) (k 6 11 0xbba6c2ac7b689762aeaaaf1412595649a941552ed3e9ba6ca59889acb519a28b309d455569f2f56566d1c53d9b83)) (k 6 13 0x4dd0f055927a322c9f5189f2ac9335ee6c196747041dcc4449d57acd8367ddc24cd760cb3a3a4f5f14a8e936669aec18d749ae717))))))))
(br 141
(br 93
(k 6 13 0x53a82c12c4c921a0a99d956bf33cc7808cf47d4790992a519e11f67c04c95285f9cc9320d0f27182909a31d0a3a7f4320d56439434d62ed7)
(br 89
(br 103 (k 6 11 0xa1274912a5414e4b13442852d47d495660290a94286a14848547c54cb49690b27808a7a4e9aa84a98cb351d) (br 73 (k 5 12 0xa9aac9f0d52ad82908d52c57e63a6c7d2f41533b62d4f49da25fa729097aa527b1d) (br 79 (k 5 8 0x26ab14f49d0cda3c04a713b4d55366ccc6b97aa5) (k 6 13 0x2024eab2a91ae68ac4c750499355392f5190a7509825496268a42162bf22ac113654b345654766a445499a5a9a263a948c9474db5c2952d3fb2e53c9e02ab))))
(br 73
(br 142 (k 3 4 0x24ec9484d1) (k 6 16 0x1352a4050cccdd29d564f94ac14e4a92c48cb2429d826e85adb5195fc06769b0c133cc72b2bcafe02548a9589012c53d9c8bf2f63264896c049156da327))
(br 69 (k 6 10 0x23ea4a7290d4c730dd6797f4320c49d174eccf2994314cd73192d4ece629d6f24ebba2e6bd6ccfb9849ea70145d06ab) (br 65 (k 5 10 0x22a4e9495dc63a852d808cd67d4f99aad5f45d1f) (br 61 (k 5 10 0x4ee022853b9c9935318c67893a85494ecbda9aac11f4657e6498f3b33d362a496a6d9b33) (br 57 (k 6 12 0x1929f18264b3c54e9222a4e9629ea03439d8a1d4c9f45d424ec2763d679687f0c6a75bd5b33ee62c4b532480a728cb349da9666ab) (br 153 (k 6 15 0x60aad0f119559aabf31cc926e8797e33ea2a9f490bf80932549922730129d82589a33b5952d2f556cd15626e76a5) (br 169 (k 5 10 0x35c9da3e9b16c5493b93864a8290a85494ec64a4267c7d36530a71fe765ea3e63) (k 6 13 0xc94f8ad6786ba3a59d8f9d90ccf45d3f5594947d3b2763f93a2f54e9e89db060267aad173183352747486214bd31a7eab2f655b3d1735d0c29e7645d9f73))))))))))
(br 93
(br 157 (br 85 (k 6 11 0x29d3310c9308ab44dd29cfb1d10124ea1aa57e6398264a3aa510e3453e8b91949c47234e6344c6116d118c45ce6bfa18dd49abc60e6a939172028b28e86d7) (br 67 (k 6 8 0x28c40a4d3315c5f99273099afd925e9ae9d0ae56d8b5cd2653853c9d31474933984fc9c1626324d7e56a6e66d5) (br 73 (k 6 14 0xc595eb1324572942957e689927301a47f609925a962bf2b5361cc5d27d5e594896bb54374993254a354994db1c648c92857e9d) (br 139 (k 5 10 0x2bca535c2fcc75297a6493ea314a27d36579cc9ba8a9cd0ca298e2fd4b1dcc727d362fd5f33) (k 6 11 0x812a5314dd7e648b163a9499966af0951aa52c056651b5c539660b159b54c74d8b357889375012cd4a9f))))) (br 147 (k 5 11 0x63c39d9cc715ab398e5096668b3c7b19ec78c63ba1c67a4c2990e1d91e4d9669f) (br 87 (k 6 11 0x17b470dd5597b6b232b6a82346ca3057b1723252c35114b44d4a54462f1f0809631747d5227d4b47e322c4cf27d3731) (k 5 12 0x11f23e45517a191f2cd52324b1080afd476a94a58a1c8ba4c9f0b65099241b3d3731))))
(br 103 (k 6 13 0x50e62a7a6a93898b54a549d514d622a117753caac9caf1115266eaaa6d431921a559421569aa7551a487d2449ba6ca4aae32a91214551f98a9ea2a4e9aa224894ab124e578f6d1) (br 79 (k 6 9 0x2bc57d4c6aa4e7b1ac5894a2c59a9b0c5a9f47668cd4da4eab08094e58b349b5593a22258b34af43dab3b) (br 85 (br 82 (k 5 9 0x4549d24480aa52134493a76c71a25494e4eb34bd) (br 102 (k 6 11 0x17363d836ac8c9538b2023a93a58a6c2c622b297b2753c809624eddc49c7326d4f8890a2c54f29d77a497b5309d214beaa67f1be021aa3d8ff1949d4f3b) (k 5 9 0x465432a42c458aa57e435014dd824ed8e9b1376093b5f98e63c575dc60cec9db44bd2fd2327))) (k 6 12 0x6097e5eabc57a9e6b04b5fd476bd9b6aa1e4c5275f98e52a6c49d9a305362754531cd15297a2a45a97e931622fd26a5a6c80a628895258b35ab3b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.main
