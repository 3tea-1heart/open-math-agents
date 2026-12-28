import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x400040000000000000000000000000000, 0x2afffba800000000000000000000000000) ∧
    ClosedState 115 238 (0x8000042000000000000000000000000000, 0x82efffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 139
(br 137
(br 101
(br 94 (k 4 9 0x1729d1724493aa58d68fa670113ebb) (br 106 (k 6 12 0x1394f52d27c1773d4cd1f2bd9284a025ccc44ac6d47e029895264a134d1b216717d5f39809015f98f23) (br 100 (k 6 14 0x57aed474ccd90c71f0514ab98a8686cf4d90ae96c7ca6cce5e229194c63aa70892568a9994652952538952a53a4c53329d1f869569f) (br 79 (k 4 6 0x10934451d27113338094eab) (k 7 15 0xa940c7cd93d91a37a249d15e8712fa29765ca1a4eafcc712f4748d6c88131e12a704baa4b514a4aa1ad92351d57a9e97846aca8e9b2af4bd3a3658e53d2f53aac2051d5790e2bd3a5c98e18e4ecbd1d5383752380a3a1ac956cabc6f4bcc729d5699)))))
(br 106
(k 7 15 0x17a8fa6247d9e6399927f19264915792b4fc6d2568fb3d4d1133153c04405121545ea1a8907b33ed6c7931a3a46b19c9791633988896c45224c498ac48fab6122ab018c8b1445094042f6f2c5a87196cafc6c92210a891627b4d96a5691f51880976b59933113949e02255768f9b3235792d23e47c8544cc44592d44d3447cd944cfd4eb9)
(br 136
(br 110 (k 5 8 0x9f2fcbb19e5ddbcaba9684d84689363393233c9f56aac4263e679b2c70b1366730d) (br 104 (k 6 14 0x59cc726693c342953f99a8e4fd274ee025fd018facf451459da5e95d855906cda53fa29332953f404d95598f35464a2912514c7999335da3f3118e5654552d3f6c9772d) (k 7 15 0x26ca36794e4b91a4faa454672b11624ad9e559464c879625394646793a5eaa49cac49956856b3cbd3e8cf2f50607f27c3b2ad86ad364b12d415e5d96239d150d2ad5acf2f5122d4852ac992728c9524cab537010d917a6cc252db0969424a91647d555915845d93a274ad58cc4679766cc645899f01a28d909d549b2cf27c2eca333d1f54a94546721ed5210b395e51256ac61a212b13658ebf)))
(br 86 (br 151 (k 5 8 0x4c4a934519177091a35133c535518497b4ee631f) (br 156 (br 150 (k 0 0 0x0) (br 92 (k 4 9 0x42ac47b204992aca51634baf4af) (k 5 15 0x40d968aaf31d0d679565e9573c93301101274856797aa905fcc6764297ab11bb09))) (k 6 12 0xa2c04a92c5352e4b0972a295e5ea773115e5ea771928a99aa28fc2447d43435594c47968952266b130cab2bd724ed732bcbb33c30d7263c7e1226a91b0cab33c9aab25893255cfe034d))) (br 151 (k 5 8 0x256bf29c86a624ee3ed111f5c9b28c94ea884095663d45a299) (k 6 15 0xc7589764093f2bca7514b531e0299ae49f0a9808af27d62dd1861b33b3351f0b13251298a463269aa7a3eaf15ec7186a75c8d942429d336193e6794b391734d5f87b13f4b5aca2cec4faada2a3))))))
(br 134 (k 6 13 0x2bd6155d5a19ea72fd6e282cd30e366a99701266b79964ed572bc6ab2e02b9099cc56158912a8a02d118693a36658cbac857b2ea2d90cb9899ec9) (br 128 (br 101 (k 5 7 0xbf29cd12244c4999ad56365316aabc498992755e3556e63ae429c9f31d569b) (br 95 (k 5 8 0x4ad4f4f4515218d9aa88d548dd9c225792e5ab31) (br 77 (k 5 9 0x5690a4cd0c2b59e538cfbfae663c44a1c6c56a374f) (k 7 15 0x2b4b93445797268a0c4ad5e4393f6716e6793e6e9a2770b731e574f0d59886199a5c9e5553453fa194355d11364afc58c32633b16e679ab2bbf898cec8b1ab2bb98b7264a33545b9ab2b54e9e2ac8526498aaac0b56ce1116e99ec32e636a7)))) (k 6 13 0x10932511454d90a56ca468a82e545a1aa29e8c995a66a714e42a5e88a2497a22b198b448484ed72a2d0d574bcb098f1132e620cb2dc5b972d9b0b0268a6667c24b1145a1a9a2cb2b4ee5e65cc67add))))
(br 135
(br 128
(br 102
(br 83 (k 6 13 0x1864993e58956ad15a7123c6199ea3276b585ccee86998d6558b1344852cccf8dadc16667adc712b4f258891948ad688cf54c444a52217c852cd72388429273b46d12d51526a956cb) (br 104 (k 5 11 0x11ea928c9115248adc585568d21c489529f2245691a54a2a44b0c5689f5ba36b1) (k 7 12 0x244711e4a926ccb0f6288beb927649e86b399611e6755c559dd2721c6eade9e6f2b2aaa9215aa92043b95a95ae68221cb7a79f43ba4e32cb35b90e2e4af21c289726eadc88af444972d53087749c59adc8715a4396e6a97a61228ab27d4346cd50f6599bab721cfa1ec9f21c27dc75b9dca1c9d6729ccc569128fa261123c96ead479362dc9f16ea90878da257ec3)))
(br 92 (br 91 (k 7 12 0xcb1cd8149c6a8436187349c8558c8cbeade2c541a1861d0ec22f4516a977355964ecab32c871510e2fcdbb2d162fccb47ef650e7e126cb5851b639ec3ba7ab09a226293d0d755351b51e8246d4dbb853d34995d56146d62255aab3) (k 7 12 0x18ec32ac9189695e6ca3d566196230cab53d0c91a269d96248d864b4a755c6c61890b655624cab578af438932465721cc35f85d22a931bc4cc999daac4c92244b0d4ed51aa49a761dd3b11e3bb46c7af659d1c47c9d56cb)) (br 97 (k 7 13 0x24d4ebb96f4558e11f4799e57c9c49cb649a9e8649d29abab448d3b5f959504aba9b3149d3b9592b0a353cee3e11e4f99f2755c2ae7693a8a9899ea7a1c4426493ac4d96e845a3e4621854a74c78a8f6b704c912ad364a9a693b44d456e873565136789b50e471b1128a9324a5271e429e4e8aa24995686949c39a4e8aa248ab657ed5) (br 137 (k 6 14 0x1123daac51d272bca728d57430b365d8465d5c5ad571b15b4d28627e36b10bf2cd0e378cb26294ced3e32cd94ecaf55857b2c952ccbf91b542b54e46d6acf) (br 87 (k 6 13 0x1112f4cf17e53895a6566d50cf162dd23cd1958f61a31f4ae76b7246378994a53e1a2dd5a4a9535151ec8aced454c56ecb099112a91154cb44d52d596ab) (k 7 14 0x4ed7e5ad1e53a57111662654ed514e62559a690d516861cd812a485888a751873254a7604856a848d31a1adc27ccf31d664491e2f4cf5f94e6ec44277291a4893657e53b564e912865199617b4755c5aa9c8716265946bf9d82b51eb321ca731c4a49f31d712ae22bd0a788ac55733c31d8f27ca755b2e4e9b))))))
(br 134
(br 108 (k 6 12 0x42859ced23438b329cd14894f565294857248d8657adc599a21524e9929123a89ac69256513b098190c6c579225888744caf598b8d6493c8572d510a6a8ab579368992134572cb) (br 104 (k 6 10 0x25f3147d51262a8ccc2769695f2f156cb53ca447d2b50d615b95a16f292b5339794132636b10a723d2197a3689) (k 7 13 0xd5262a0cbc5e55a52459aa56e979aa0bf29c8124d5a1ba5ad6d2b5bcbc48d7e59b5652b125e50c89998b74bca730d3a53cc35e5335882dd23abaead52b6b38cd4c65630cd589cbc4eb2e52b90733369293912a892f356522dd2733497aae66a4f295cc848fa5248529598b71669799f315652116e4bd6729539361c4812673148596c9)))
(br 137
(br 104 (k 6 12 0x29c6394e15ea7454d94a5332f1434f98e53ab4113153655622aab48d8e3f897aad4e5f840a24a731c1fe2a53aad3e29d92cb11f2cd621669f2ac9fb0d4e30d7e3658f1b) (br 100 (k 6 9 0x12f16284c6cd51aa7d4c4585314265e47caf454b1425aa29cc78dae458481448814a84f956a79888927572cb) (k 7 13 0x659666ecbd573544a95a409bb1b12f598bf989bab10c32acd5b8859cbd622cd2250c5598691b545acbccb9886acbc8715eab30ec220429daa65cc6b24bccb2869799731a4ae448d3b30c4f4dd97a366aca51227c87196ab30d4e2e4a314e5c98f1b35449cc75994ead09f30d5a6aafd624bc17b475dd12538b3569bb1b3559f0912a449726e94330cab4792f55d4329d322c2b9254b34a5096a8a52ad96d9)))
(br 110
(br 152
(br 101 (k 2 3 0x97ca4d1) (br 136 (k 4 6 0x4eac29113b48d3394ac2b1) (br 151 (k 4 7 0xb92c41632b59e52c34244ecaf53962d1) (k 6 15 0xa4ac4a9172b0a8a67d0c5ea3c2aaa4ab2a2ca56556d3d33e5627676162b90852bd729d5168650cd1426c227a8fae4a94269ab7))))
(br 158 (k 6 11 0x1612448dac29799646d574bda34918e2772f25e8e936cb6cd444991b4bd8646ca34393e1a240aa2a724ca89a25cb656e5e92f67c24186d12768eac442dc6362771bb0996344b124f6724f5523e5f29) (br 161 (k 6 9 0x16eb3a4f15242cf19f3314547563688d1a89495161269d87172cd4545b91e65c9e422755346e231f) (br 143 (k 6 12 0xa2a1290cac264c358ae25dd5351d3b689b2516124d49aa7673212cd90c6c95a36cb21253c8b30d0990d3414d5b1a47d244c39d8a98d194ced6d6693b51d2b28ea8acb298489498ea9ced2b4ce4f11) (br 153 (k 2 3 0x11132d4d) (br 138 (k 3 6 0x2b266a4f1153ccb) (k 6 15 0x44413b58adc9dcbccb25f614849ac46aa4bccbb38b748d67291112dcc32f6536513b514b359e535b1b290a12cf)))))))
(br 143 (br 104 (k 7 14 0x334ad2c4c988946ab90933463cee360c79da95969f222364424af94955a298f119da6622aadae48f16693ab7454fe8627f2bab93b51459c24cd8dadc4ad3b889154fe8618f3b5153f5dc7b14ebba2636c32b63b9b215a66ac515366220c9aba8e89455962dd8751e8723) (br 92 (br 101 (k 5 15 0x3651b2f58ebba8e4c9aa648fe57cec6f08b63cc713ab39da668d8b32951535656b726323) (k 5 8 0x27691ab4bd30ca6ac2abadc5b92991986d52765b9871b)) (k 7 13 0x3352725331127568fa4a92946c4ee62d544898a7a8940c2430d0a6a96e88846d4339c2484c9c849a40a43784a6653a9453b0d5ab1056c6e5219e4eab5558891153662a927a4aa22d915a24cb748c5395791a261229c91a37292631154898a7d3b27b232dd921133d14a64a8e91a55b2cb))) (br 104 (br 149 (k 7 13 0xc92acbf21c2ad6613bb4ca56f52855b34ad25f3d989112bd3d9f839a9e93adeb6a70b746d9a44485468a756857cbc98a834346e7ab114e43abe4c4b35dd6ea9ccc98a924ed6315731277278893154d354f49ecee5e4ecc95dc6914e63cbd2365c542e4af4256e56d154febea9859ade764ee5e4fd15618bf2be46d9) (k 6 13 0x32d2f16118689a1843ae58b4a4c79dc5431d7f65a9e14a8a912a8a7aab186b95168657d2f26d3bad85b99261c44559874399a9c15ab9514aba18bf9796748d432fe22b1)) (k 6 10 0x2f863a4d4a598af19d132925ea49aaa08c92acb794a9c2e662908993255d88c544bd234aa7a2ad72d909d1bc8929e6249abf33)))))))
(br 103
(br 110 (k 7 10 0x8db6428e7298a0213ad9244cd296227d19a4454d4e4ee4bece17a58923112b64e63ccca8a668da5e8f8a32bc55a74952228d946a56c8ad28d6247e02c309188aca578914451b4e57a668a346d5228d111c5b309) (br 95 (k 7 15 0x4e95b495553123e2255f4bc91c7e92524d5336aa546629e85ea253d40c244ae4ea38bd1de131908d93aa2d255509fa3aee93a5f194c45396a99aa28fa4f0d8882f99b1b516120bb97a735146c8ca1acd94aa42a49117c875a91b26d4e47d87012028490d4c62224f094ccc329d5a4c529425aab11271dc3ad1ca78d8b32c4b50bea76a8a725d464fd2f51c5492e4e9630d40622d9) (br 89 (br 132 (k 6 14 0x29cb0d1d672366ad3d1f146224a96acc497a373d0a9244856043368e8fc444ce22c0c9caf3386e22257b028fc9cae15248d1d4f3b98ead0d938a622b52319) (k 7 14 0x91222d90a3549224a9b25ec0480a22d510e237192b68e10d54c44bd2c4d993a3e11b435531112288b648db24fb331920ad8d9472936562a8871244c93ed3c4392a5783e95b11489011128c95b115488cc451b28d924444a88b016cad42ac5890a55c6c58abf6b2b625a36959572f0fc4f974678892b52c6ca02b5c6c809b2ab4791b1ac8d86c4b518d92a42f88966ac5aaa7)) (k 7 14 0x25e8fca414ea9226663e8a96192757ed65ac4446d4d8fa86b39672997b31cc24fd4749caf244c75a9432d6d62cf4f31c4191f27618d546c198ea66aa34714b6a91ea1a23672375f04f4acc70fe22429b23554b26d4357c9c479468dcfc26d4353696bd93f4b6371f53c051d))))
(br 143
(br 97
(k 7 13 0x123abc04518891363b9fcbbabb44dd1bb2715226a296231b4a50d689154fca54a5315c896d353526b154c602a70a3689064a9114bd4e971aa4788b26d1bab89dc452f46d2e4bd5b4ec4fa6d4e09f4fe235b3555f46e4ebf0a759e7697abc8da222131b0d927da2539064d9bb119d957918649ac84a231b22d3b979aac7)
(br 145
(k 7 12 0x9faaeb385895b574f8fe570c9b3966319152af454f99c27e86889922e5aa770f62b53e8f25e658c617acb4049525e65accad4fa5c8889f1ec6322c4597677196574feae4553fa38b14bafc58996405aa4fe2256e5ec7)
(br 61
(br 151 (k 5 7 0x55d3b27c59a8e2b499acc474f99c972f615e8e237573392ebf) (br 157 (k 5 8 0x534a2a2a9fd1c374cb324ce9f1aaa3943579dc658ad4fa5c0778dacc9f4fe8e4252ebf) (k 7 15 0xcb354c92361d996c5d9c8daae772af9725cad95bddb6e99adeb98cbd1b272709d4a622a18bf6a8d10ead1afe363459747262c994a6e8c94264e4bb2e23ece32ca4a031ba3ecc64909938bca131b354cb4cece34509a3e9c848a399c7725da299e6c589925f8b54cd5a6a9978311bab89b46cee4cd3d9392e4fc80c6e8f77)))
(br 79 (br 151 (k 6 13 0x11b2d45994e4a8b3569966ec2456ac2aaa1a6ec446695e094a16378317e4b4ec8b32d4a5db446896ad1a2299a12c9045976a5444c951e12cab462ed6b31) (br 157 (k 6 12 0x971a26e95b7f133889326499c4b98ea32c2cb0d1435615897a648ad888bf12ab3949472f6031b1454554e4bb2e5d5514568f4313f2a68ebe93f88992d5) (br 187 (k 5 11 0x14e4ba4e3fa66cb28c99c44d526b1b1aa84a2a445018da7f47) (br 193 (k 5 12 0x29a9b0a3b134932529265a286a031b1928097aa3b2c94992d5) (br 49 (k 5 10 0xab97f68d8ba3c6c55c47d1e228b14ea3b2cd524e46d4b56d3fa3e6c32e4e52c4b1a31b32e8f8f) (k 7 13 0xb0b2c99c454328d1b2226a946a19968dd1c32d4e3bace93a8fa72924f61221a4eb2c58c451b2595b17e6e9a2bb32c84c6e8fb324e49d3fa3927212a4a7a9fd1f678f13388a6a648bb296cb5ec9ac6ece3b8a2a965dc44d532d1b9392ecb868c45432b406cbb68a031b0c71fda2cba391b32c3386eb78efa765d271a2a796750e13474cc979b)))))) (k 5 11 0x2ce5984b65a9c2cca553aec2cc63166b3ac54e166a76497b3b0b1538c69723c59afc8b)))))
(br 99
(br 151 (br 108 (k 6 15 0x166cb19d1128c8f0a74354688ac4689629921a2bb240de95274b1445668ab544797ebd0cb29cb33454a4c9aa5e98c5fa5631ab62959723196688d55990d3454eab08f5c94e435a2c3) (k 7 15 0x15a5193e61932d114a4c986b93242b5114c8ab27d312cd0d244af68857acd9214a40932852bd72a70b34c861d84bd4c4915c9929d10d688a312e91ab4995c8ad34422d2b46cde918c655a145b05b3790f3b08d9bc68aae5217252cf4ad9ccb499c456615a429a288cc4989a2b34357eb1)) (br 147 (k 6 10 0x53c3f2bc469aa6494a3556253d3f32caf55d1c3a9629f08f2bc9f4fe2227d3f63d4f5ae366ab0c6495b15e029e9013a94d8a9b25ad6323) (k 7 15 0x88b44dd15aa6ae46ca668a9154ce373b29a88b063faae47c8cb2a3a32daa6486aafcb3588d5324ae0fa4d96668a648f17a6496268a8c345631114acb16658a0265b550e1ab01364b1166658fe197652c51d3545e32c7f1637f29c7f6f1aa3f93c56946405966a8b327d3c688ad0ad66345573fcfc6aabd560fa9942491344c917e68ac53f47)))
(br 95
(br 147 (k 7 14 0x46c65898b465f55d9f9174725e57acdaa444a3966d558888ac54a8722a808ad5882c65eb34fd4a6a9ec32c6a92f661f4b542484997a73d9114e4d532cc61626ac44bd32f3657f0628f1150d392b4cbbb8630ec4b22c7b66cbb32e5e9f0d55ad1627ca5356b64d915294d965909345772304e8ea58a2c549a29f4feb60b199b4e406de8bb58d54455f9596b4be36c3) (br 163 (k 6 10 0x6accca52c46a94a58ad48da9c9996a53a7d23344456569f9662a2d92757a2ecbd4f853ab51b589310ed3f162b348c65a7dab2f) (br 167 (k 5 9 0x30c970d59d91e8748c10e7f4cd5babb0e4b88b27d4f2f) (br 171 (k 6 12 0x98c45629c95a5197a27d5d1ed336acec889a246db258b0c61c8c6ca126883193ea722c8db0d6b2a333aa909364bb4789f4e453c253f9892927cd53661b2f) (k 7 14 0x30c871a2971aa2ab293d91e6596b16265946d122cc34b8c34fda325f4f2f0406771b23d0e30d2e30c46c25cac8b32eded58cb46f2e2b93f2cccb22d15998d5295768797e1c528a6a8d4346d864f8a51b252cac4c656b12b661c4b95b0c52986adb2e6598c8b0b65da366586e9fa7e5ea7)))))
(br 87
(br 159 (k 5 8 0x61c44a395a61d854d247434e4344a730d7625ca79d8a72d4d130e562d451b45572f) (br 163 (k 7 14 0x18b17648d6627a1c63087599ec5d9969f115234b13571e3453eab0beb2cb1355572b1663793e2cc3b18c9f355960c64fb2cf6344cb18c65a7d56294d52f42b16c5898c2713c2942719d6664b2e589ecab0f655d9ed60c655c25572ce98c56572f) (br 151 (br 83 (k 5 12 0x23ca343acc8d0bb1bd669906f658d61662ba2247b25764f19284a2b2b13144566d5132632c4c3) (br 147 (k 5 9 0x31ace6b13a0e6992b4d535acc999aa3193ecb1b24e8763193eab1a29993e6ed66bb) (br 75 (k 5 9 0xd908f6c8eb3d1966c90c61a745ca22b11a261a12bb0d65d9b315) (br 171 (k 4 6 0x13247b74d11b25db2cad) (k 6 15 0x4cb44ad1295291e6a93eb3133658d61ab67455332ed66418b359d332392b18cdd176b347933a7895acf6f0d7ab11ebb4cf8e545154b4bbdb859ccc4310647aec6bd388332c6ca2a5dacf2e87))))) (k 6 11 0x5bc589095d8cb1ac7b1aa4fe2edf230bb91b56c5e0c2fea79bc3f3594557cf61af561acb3336599eedf6b16b12335597c79ad3365aac2ac7b4adba17695b76226889d52cafaed2b569aac3))))
(k 7 15 0x1111ad671b2ec32e5e32c8b4bdaa468d54c8659665c9772f2354a1bd2f58a1cafa7e12d1b1dc59b2f66197b3c7888a2c7732d8f318cbcd92d266cbbbb06236b332e5e9f173a791b9f896b7699a86b332e5e2e74f4ff664fd2fcd8b3454a54fc9f9672fc789f1a259cbf063647713e2ce5ecb4b6ee0b3454a5c7a3c37d3c689724b48f32d665dc59e4d15c78b3319161fcbed6ab0ad445a24b4d95ca02c3))))))))
(br 137
(br 106
(k 6 12 0x50d865a94e22a9ed664f012a4c1044a34acd0d2708ab2d654b68697aa662d127a8ea2a80b646c982588d11e468a44c136491ac64e14551d976b46d5329262589b265858cc5455f9454c5a309)
(br 96
(br 104 (k 6 15 0x99d45594dc468db4b51c32c93c7d2d94b32bc889126d2ac8b232cf2565b36128a51ea25e5696752d9899d366b34325a9492921cc36ccbc80a531b) (k 7 15 0x2c4974d93f012fc519ec8324c2aaaccb0bd4d926559296695e0b69f65de45f956156af65ad42fca2a1acb98a533304b94eab98a1a6c89729c8d91b434972ad4e892d695956bca0c364bd2949353a6c95808ab1530143497a3691ca55ac3))
(br 141
(br 128 (k 5 12 0x12d25a9ba529b316575552154d4f52db696b62f12a914b65d2b4bd3f5390ec3aeea3d7c96a7b43) (k 7 12 0x2a49b32ca3997335acb513f4bd4e3b8a526f0e9b93557d9b2bf1da398ed10bd4369251c8532c42d656150e7a10b495a63a1756196b64af856db4cb2a55fa48b6996afd269a29ac4aa4b113754dee7a1628910aa10b159ab421477a4ae66cb44bba5e61b2e6b091ba224ad23e969b2d1374cb9a9534ad2f4cca9a673532ef6524ad162dd14ebb8cba3b46bf29))
(br 101
(br 166
(k 6 12 0x29662a7151999bc6115153dac1ccaf98ad4205a15855ab889b528815a93112f9ba05992ad4554840b75922aca29a49b29543090a2aa586bcabb01)
(br 161 (k 7 12 0xa1584b525a25a8ecdd6f584bcaa291d1692d109d5389749d6a2b44b946ab296815150d6884095686b454233ac4a9cb50b33261a2b66e55b4553311a250ac24091da8b64b19464f4d18690d3290d399025668a456c301) (br 176 (k 6 13 0x1842055e5f9562bca325d4a4a559164795688d5453549c5f2bca55ab44a4915a8a62a113549da24d551bc9655dd2fb59274d51d5ab244ad374d8a5abb3d4be4f0913e618895a861a255b01) (br 186 (k 6 9 0x59c774ad891563f88a51cd3772929397ba8d94295a2c30a8ab471215a250a34a8a8e4d581a2aaa26e4ed44feaf9559391b2f) (br 191 (k 5 9 0x12b2ee91a5659d55979dd9761c5565e9eaf68fa56a5a5c214ada8a8aaa955516d737) (br 196 (k 5 11 0x12f5553d52d7d27a177a4a6a6ed744c552809b355546d72924693ab2aaa565565f0d24f45) (br 201 (k 5 12 0x51d4b688c3236e26c9426494780a12710d140692a5a8e8514780a12ad) (br 206 (k 6 12 0x29dad2157764cc4516630936494ab2a3a8a86b4484a8451e5286a8b010284b242a12a957d35a493549e8aa3aab2f) (k 7 14 0x23468b0c4ce924a6a24ce8f2f13557e924cd27a8a8a59e8e525692a268ca531404a4b24a4c265e292a8b0680d95ad2aaa3ddc38b0c40652649492f6132f1a93724e9bd15471099baee938b5a3cbc9251ca8d9484ddcc326e9eabaa3a1a4268aaacbcbbb12d6545490b3a4cbda22b2d13c8d1408a4cbe125ac5265f094490950886b44b530cb1dae02ad)))))))))
(k 7 14 0xc0a3e47d4926c7b2ad665fc24565870115a5a8a725ca48a155ab45199ca4b3a96a3e7b2927113751ab2a4a15a212f3719d47136a70c328ed6ada964d89328556ad1a2858086725ca72d5926cd0c959371ec54cad86167092850149901284d14a509558c72ee63d6cb59ec4dd524266aafcac63aad472f)))))
(br 101
(br 132
(br 149 (k 7 12 0x1632586e58cbe625415289ea74ad224d1618b3c8cb357aa49995e5851b48eda18717bd96146ebe9b1452ac7fbb95e4d868cc5865168230caf97cd44cc356b23788ca52be1b94a6a956c625c932595e284bd12e7b50536b726a284d9a0855d857d4de7b27) (k 7 15 0x6160d795b53356c4d15b9d1758d4f49495d5148ba5e8ed35579bac24752f1374bad933aaa92585339eb745366e6aa8a35426d61989a26edc46a9a545a58b5cceb71f0b78f91f30c9b9ba6b1b2522eb1a514d14a5ba515494ce3f23))
(br 142
(k 6 13 0x484d94a426ea925cd5584b08e69b9ab4b1aa94ccda291cc49d1a2aea4ea2a7a15798aa4c913d346a290b64b2d26861926ca9343ad9418da52135414a6670d2aeb0a9ac189bd268691a671f)
(br 97
(br 108 (k 7 12 0x12b40480a827d25680a949e9a2345ba46e022a61b592026ea3e86e5486e2c6ea1a91a378124e43666a5a37772569993d5cd33564dd47e6e6aa1a436376d2028fa56256a1a976b11d2f9b92b52d1bbb92724ec195d23b3895a025749eae15e529572b48c294ab95dec95a869a94a469368b27d2f63) (br 96 (k 6 12 0x12d25a50e4eab48c405572b4f51b2569e8d72928290a533726e94816876974dca78dc7c2b8d11644690a44ab44bc04a7558d19bcc44b9412833154a530d) (br 104 (k 7 15 0xe24da14a31368b0592b8e655a5c26f7b2fa42ada9ba639513688aacfa3565a405312e8aca02a0d0d7f4bd1b86aa4558d5215528d11b9b95f5b54351527958d63552912da1a9737989434c5278fa543791a39a4e539665593e3d92a28c6749cfe4186f2b2a548d0a2147f2a55ead) (k 6 11 0xb6c446853314f4988cad3d2529689d35453b1a5ed7a9eca657314345a97a46cab52893aac73163a6a470d14b56a2291ca51b548a2897b1a4ea9348a521a3999548e528daa4e20e655a36a9354f301))))
(br 147
(br 82 (k 6 10 0x59c04dd4f51f4dc51d3ed6b12324d9979014dc9d47e83431ba499375f63e86ccc624d24851a51537276832b0d198959485298690d4a60323) (br 62 (k 6 10 0x95d8c531426ca0c930e636aea41d0c68a82949b288ccc9ea032310618c3310c83a19662d71f436664cd4320cb39593150c94c34a1cf646af) (br 57 (k 5 12 0x4f45d483cea023f8d93255f4324cb31a25aa836311751d01a1ac6b98ff5b21b33) (br 52 (k 6 13 0xab22e2a5162995c2b4c199a2e688fe472469708b504b50cc83a1863b18a6599432ce561ba8fdad2999894c353140646af) (br 47 (k 5 7 0x266a716c7f10699a468b10d4f64647e6665c6cd568622656af) (br 42 (k 5 13 0x246a1b4449ae71729c88a533303586664a5f43319062996620cb3959114a6661bb6711e46af) (br 37 (k 5 12 0x218432255e198d12d5074324cb31432cda25ad8d5b152608fe324d94a55f331369996b23) (k 7 14 0xd55bd294dcdd2870d19294880d0d234dd142cd522cd929496711e461a23fa03431263fccc4fc8d373113315d526093a158864592e3f9114044047fa18a659a6691b64c94a55e2d11668a86b98a60cc7b999264c6463704f25c7b1fc6ca0e862821bdae6627c8d919632cc6c8b364913432d694ccc4a6ce23c8d5e41))))))))
(br 87 (br 172 (k 5 10 0x2432b43501152918dd998a9308e648d2e25d37db96b4cd41a5a2b31) (br 177 (k 6 11 0xb5d2cb5296bcb46c3ad7932235d50488a533312ea1a46a594b455574af462965ae4695b46f20a968a2b43c39815a8a5aa5494a52ba08a6a86a94566731) (br 182 (k 5 12 0x296d1a1966b9a668fcdc95a670d1936135445d41a5ae6b58a3959494452191911223935766745) (k 7 15 0x19357494d2d735ad331578fa1b233125066a4068690cac449921166328a73295528a89e9bad1506965cca350ed650ca32ce561aaa6a52aa937b5aa49bd2d1599899aa45aa2e972674b91cc490a5222aa5d0e6250ef629731b993147ed62d7319984cd524ba9731456478b1664f46aa533191e04958a8af731b59114a48acc66777)))) (br 152 (br 62 (k 6 11 0x1434cc15d523891a5f08d6896ac3a8299d8c405065196699ddc6488d999cc99a222b48925451916a521aa92dc3f92eab68891b44a745ca5ccd922ae029b) (br 57 (k 5 10 0x2865494ad1444890a745d36c94040f655a6da2ba9aaa6a2226d9333) (k 7 13 0x2d45ae1d4127c4fcccb1a6695a824b0961ba66a5ddc22f2b5192655d1f51d3722ec6126a952d15a18458fe49946dbaa4559274b25315998c0d15291a250a028ba668d27e469b115a1a56506969993327f6615ec645d4b4ceee21a4e95694aa5b7604b09574b253154d97c5ada25ab0ea0a6619d5745cbe2a45a9c4962bf2bbb87725255a6ed1504a1a571713754a2aa58ae3bccd3669))) (k 6 10 0x53a669f2357750494a8290caca893a408c95465290942dd242a49930d11f4a5524d96ea8a6a95a8701)))))))
(br 110
(br 97 (k 6 11 0x8f95e435a2147454dd0d80d0ca4a6294a126890b2f36495844cae6ab692b9396d4d696a889b49e4656531058cc563a4912ac9b337a1c444dd4347cb3b19014a4d1a2a3a57e131b) (k 7 11 0x4bc97cccad1279ba3e42657110d94bcad26f1199d0c84a5ea18c78884ad1f2feaeb7163114bd4351c8c2f54644494a9d1725333167772436d66828566c4aa44dd1f4ad66b724d5f2429ea929ba6e121a34926f094a63b1b))
(br 128
(br 141 (k 6 12 0x14357c2b254a529b28e8257d752b3415997e28c4da4c39accab26f59538919e469224a924cab8bb3445c97a18ab98ea1ab63e9b93719cc759850d262dd15375654e23f6d4dc56aa57ec3) (br 145 (k 5 9 0xa1ab49b58cbf2cc5f93631d1f2fc9b618c32dd67310ad2fd868bb342dd574d92f2dd6727) (br 97 (br 165 (k 5 10 0x126ad2249535cac157435692a8324e55873354aba1a9c51a869b25ea19aab3) (k 7 15 0xad66d1f29c9babe869569b2ae63a5297a226a911354863051621a55d0d472b13743686979aa50d837b0d526e6adec8b286a395dcca6a5e515826a916518a35ec7361d3759c988e645c9e876b15a4492a65ca1d9d0618f2b2392b2f893cae6e2872b22e3e50ca329a86a86ad4d9435997f630732aca3a1a5e47ca750cd160868d0dab53)) (k 6 11 0x444d505fd8c5f5de62304d59382a4fb4145ca7668a1a849357aac286b722e68b04499671155a6c5599aa3))))
(br 134 (k 7 11 0x2bc9b33494ab4535615b8af335aa324d94ae86b31364ad1f1469b6886a8fab75fcd150caea672f59c8c16b54b552f68894ab5626c85f256ad4dd1f2549b2866ca9d82c30bf609a2648c314ac9a49b31b) (br 143 (k 7 13 0x1431534d8e6bf1234ae22569aa44439d0c918a748e96d568b0c5195a498c725c9b92aa1afca72b5775b5862b45bb448b24cc3848a12b4c366c6cbd9aa95aa6a1a4661854937093355330e362ba9398695c456123a6ad0c618b784c6da2b3) (br 149 (k 7 13 0x17cbf0a14b511988d5365119391135612254834252759d3717d5eab0b72b499a62a295ec155a6c558ab49e222a5092bdaa24eab2bcd5a1acc6c86b4c65a214d99792d1369395aab26a93b1d2988856946aba1859c9c9ea5a56aa496a35aac313da4a226ca5ac092d2ceee1675911eda1aca72cc9b166c3848b326d2d30e8b1b) (k 6 11 0x2ad453545586adb4fa2ea5b1112d49e2214e51aacd52b2a4953372ccbf15a9a9569ba1b0c5f9864d8ab4a4d550d6723)))))))))
  · exact (br 136
(br 107
(br 173
(br 76 (k 4 8 0x584a2e655d136a9225595246292e54abb29) (k 7 15 0x16161c6556589225494a5795aca4af294d74a2a834f05fe8db90746b625522f6b2948ccb12a95652922c94304d2a48c1948f21829b5cc60d3d52449f425c8954894cb545556de3562a2634f61d79497025b57b54495374a1356ba8b))
(br 145
(k 6 11 0x16729f8b282a4a5e2b967526668fd4c53c892fd522a6f60834f1dcbf5b8c32658b1b096aa712132b11ed6554ebe4cd314ed8b2918a30d36c7131348f244a52d5)
(br 141
(k 7 14 0x262a4aaab2a9b696e5a925a98a9399262a4931aaacb891462cc8933d5247c6b33c8e28caa112a7aa4c638898aa4ff6d0ca5052f4cd1f3b8c35f828c9acfa6ec13769eb7292304cf548a0de5995253253652265495b68ac529ea0a529f8a95b4cda28ddb295553e5a505294b6bb19)
(br 157
(br 151 (k 3 6 0x11549adec350533) (br 172 (k 1 1 0x129) (k 7 15 0x6251957cc9f4c9aaaab6a9aaed3c4c556949aacb25251632891454dcd58f9569aa6629eab4de5a8aa622bb5551653ad232af929659335751254e9e4dcd52ab194b5154c46aaa729d6f5caeaa2aaa9aa28c14c7324894d5e931a08d58a894b2da725255a6f4f2628ca2777c91aa556328a8d59895d5165383)))
(br 177 (k 6 9 0x9fa826ad6f96a4b4f2df2f4dc305521566aaccddae8dd2daacd36de1ba599bc599826e984609ba7d66862d857d32ebeaacd54de2b33) (br 181 (k 6 9 0xcd304bf182a3312b113760aa4ab22a196bd19b4dbb93f5472a545675cd37ac9414fcd54de624de8b33) (br 185 (k 6 12 0xaaa53355252d29f3f4dd2f30651481355295b8b732cde439971465be6f4e29eb1af8d531d37bba5f33) (br 189 (k 5 9 0x96a3f4f62d815b5594bca6a6e5754da794153553b694d9896754eb333) (br 193 (k 5 10 0x1254d5294dc5185188c5bdddafd1857abe5beeca615e632dcd62dd66505514fd9733) (br 197 (k 2 2 0x27f1f) (k 7 15 0x9b14c15251a3dad2646314f536be79bbe8ca092923f47bb19a8aeacc3a7e69edeaf8bfd3c59d7c7e53d6f2995f5bcaf91c6ed3d6e51e6ca8a92aca8b2f1351e53f8fa6696ada5268a47d294b52fc0ab2b39819b87322cb8a5238a6ea6a8c99adf7f1829ba9a9fade9f5325296a5e2e2a0adaaf9e4536be97e5cafa9e6328ad9a5ea9abf3f2626eca66793)))))))))))
(br 102
(br 101 (k 7 14 0xad4ac579be77284a7af2a0a4a24698d3d41494de4bd776f8c56187d30cdf4976e53d792eedf23262b0d25d388d314a5ab69595aa9b3a5c949491a432a5b2946522464e20ee9d4a4ad0fa378ea913c87b53c61a5d52b70ab9994262a32464de929bec7) (br 89 (k 7 14 0x4643d91aa09f40fe8d136ab5bace3b90f330773c8b24acd2949458cb7c4f91e4bb0c504679e52d56929958951f63211e8725cba4ccea4641d0a47d46aa45195e2772b1dd1926dbe3564a23d1b35586c10774ae4a1bd674de663142698a38a6c412becbcadbe2b52b61ac44d91a54a3226caf24ccf4391b1e4633b92ea1) (br 110 (k 5 9 0xb74dc23c8ca6e9e266b7315199b9bc60942579846094257aba7d16e6998a1e5294da32c3) (br 98 (k 6 12 0x26661ac424b054128453d6d62579b2a5a92937a29a411e871fcbe609be26cad4ac8f4b91f67aa45a55ba7a6247e8a07a7d30eca53c8f4de5a102589521eda64b2929eb88c12868abaa4b19) (k 7 13 0x18e47cb734d5a3e9ac5ba9e8c9194ad427718e464d32a55a830771ac8330cdf6991a1ad6e143455d5258ccdc548978c9a61e44392640aa460c655a8f232609522a542951526083591e792a5025883daf48d13725dbe37ac5429b)))))
(br 97
(br 89 (k 7 13 0x99d15594ec1ece68d9aa47c9347a1cd5b2ec186adcc8f32cbbaa72b998860d5bb87326f3ec7afec1cec398735949fa2d4d578fadc2a6664ed534ccd652d5316e8dcee3f372561d92b6a94546d5323cd523647997bf3f92697) (br 101 (k 6 11 0x17a6a98aa32fc34a8a3ea62a917e9f2bc374c512ed94553a314d54884ad3add25d15365321ecdd265155687b54adc4ac94a62c7adf4b48d2f67) (br 95 (br 162 (k 4 5 0x4ded2891626aa5c5b66731) (br 172 (k 5 9 0x4a9b248adcdf13ad52f45ba32ad14d235895b9a6b1) (k 7 12 0x12325cb726e5b8bd3152f3b24625e77950899da478b1232f44aa5e8cced237713b918f64b8ad1a99dac489245ba5c44bceeee6929a6ea460d68fcdd1b4a4d59de046e96e4b8b755c62a5e776d12b4eeae4b8d92a56e2f5024ec8725cb78d8254ae4fa5f5721c9712a4898a5495ab79493565d1f0c526cae21a3f4b15221a3f1b297339b8952b456addab31))) (k 7 14 0x2dc2dcb14bb145f16e4f89751a323151955cc70f6b70c7a7d9d5a8f131266a59638aab51e15cb112bb7b14892549daa66b41cdc2dcc72bc5f568c755c872346f2bd124c48c98e5b8c198ab4a598345478c54652b1f11e3390e6396e17c2b8fe9762a6c31cd626a98a668fa784cd6e23c7f4bd3d3654d632b29dae64eed621ac6a9a6d334ac8a9ae6e256998bf4f0835bcee3edd))))
(br 87
(br 162 (k 5 9 0x1826aacca324a9bb4d6b0c74de97632bb3b1aa354e6589824d69621d372dd5333) (br 152 (k 5 11 0x4392e5b9bb2915d605155ba6a69b1c2b4cb304b3255b22496d2b56934a52d516e4ed8169a6b37) (br 172 (k 4 5 0x55d37246c19261ab5d52e674f) (br 177 (k 5 7 0x4bb2ca12cc50caca0cdc6098e3554231dba2dca925d974f) (k 7 15 0x65add574dd331962154b2a4a8c8c9328d234f30e5ba6e12651a469f9f2829989328c5e9f69fa92463556169d9725d574de779526e1b761ca95bace63c8e9f8b2d628c6ac8e9f811611f53a6aa6e11e5bccca31ab23a7ddc4cefad39aab089d2ac8cb56776d)))))
(br 152
(br 67
(k 6 11 0x18e9b8c530ccc1a69ea09aa46a3e9b9bc2a53534d7e6396e9ba2cdf16e2fcb7479692de8a9495669d77638d34d66e9b)
(br 62 (k 6 14 0x1dd5715c659669705155a65c7c6f4d6ba4591f4ae666f8c1a7adc969bb3728a4ea5225c9f55899b14d34d66e9b) (br 57 (k 6 12 0x54af53f564165772c56eb3a6e3158f3311e32e666f13e678ae3b98e23cc532d6e8b37c2ac5eca5455b8ee11eb75176e37d45bb86fced4b4ce6e37d8e9b) (br 52 (k 6 12 0xdd25a33cdf4106ed752d30a9654a2a29ccc969ba8b37c9d90267933a286733d45c586e98b572de522dd562b52d3766e4cc8b37d8e9b) (br 47 (k 4 8 0x1331dc574dcc725cdf26e1bf37516ee2f58e9b) (br 42 (k 5 10 0x12aa91641fe9e6f29eb1a773329eb1a768b37c4dc972dd1e328a922502a28bd9498e9b) (br 37 (k 5 10 0x2f55929e65aba6e9a66f18f3317e8b37c5b86eca545abaee314cf2fcd39b98e9b) (br 32 (k 5 10 0xb34cc8b4ec37ddc62a974f0de9737c2c8248b2b127d65948c13c9125056527db29b) (k 7 13 0x999bf2b2cccb2deaea965486f4b9bf4f29e6fddc35537a09166f894ade673b0ee5b88b37c8328d2e2dd0225cb7a28a7a4a6fd5c25d624fe9c5697ab7948379beb7559334ec949b2c52677b2c659a83352eed3a76d39b8752f58e9b17aac88324cd337854d3d3b99854d3ca653d634585d1b5be48d734cd4512537eaed38bd5bca42356eab0862996641a6a69cdc569825eb1d3637)))))))))
(k 6 15 0x14f2a65593aa28b0a8b412c294e249f2c72eb701a75aace2445266572675327c60ac56fa72a6a0a1cb6873a9a9637d3a4b68b7716e4f89f2fed62349f54dbe4668254e9f37246aca9757))))))
(br 145
(br 141
(br 107 (k 7 14 0x2047930455a6489252b28992a6ab9ff562b96d50666c18bf22573678c7b4e37aee7f60c6195c92b3f2ea9254c2ae621292afc8f3049954dec9f899e1d3fa4aae2ee9fccd5d426e65ccbf54f465ccbf4bc9e97f63c582a4ffab15ccc92db6ccc31986219063b8e6518c59cc54a04fe99e5e9eb71655e94b6158b1254296ebf0a93f8d74fa08a7a64c3a683fa674f30abeaeaa6a5a92e5e52c5) (br 101 (k 7 14 0xb930c14a976199a8d19e294849fc6b33d2e4ed4fa383f95a9733ebea931c4fd3b9e95a5f855b0eb8dbdbf17261d1d331865c9fe9e53ebe424c5af2aa9434fcb93b266afd3ee6b72122f5295c94f14cad6192925c752359ac5) (k 7 15 0x276b19875769c9e8ee4b8699b2c32e4a51526998b090c369d657f670439dd6ebbaae4b8ab98f094ecb9212a55face1fc84a4abf41dcc17e6195d334790930cb92fc7651c2f10dab4cc7f2390922c4b68e3f8ae8fc594765ca3a3c5755cc72985362cbf2fae62fccd2e4c55b4d335909294b90b784909438b75c94abf3b82dd7e5710c6b061add7e7f57d074f)))
(br 146
(br 107 (k 7 12 0x252a91528d2a2664a0a5b7d2668fa5b0d4a72e771294359e2533152eb69998131d094a5318f92925b0d4ff2e146b14a70a9b27e28da732c66982b72a63e5456d4d53fab85c98f351919aca53fc0a5b4f2ae4a55e0fe8f2dc855e885354c11ee3e618b196afc2c48510a5cafa28af44d57254a870232ca12f73a2e52960577c78b131e5b3d) (br 132 (k 7 12 0x16e54c7ca8cac2dc97b98ee1df0a95acc86956214af2c4d92f5355ca6c2acc72e57a234d36a8d95b92942afc264b92a57a4a63e6cb142a4c59488931cd92e4549126c9a66aac8b76a97d113691957acb0b12366a5e8a7d4e9aa1) (br 102 (k 6 12 0x162348b154d0559159a0a345092f2c572a998e2e55331e82bd16da9d34624d23c8d34485eadcd35cb545786396eafd8d814c5593559632d7a2e74f6063f29) (br 97 (k 6 12 0x14f4f467096a5cc9d5cffab10cc715c659364788fb38b152da35f8aeb2e9f470a953d9651c949aa9731d7b9711e599973316daeb0227952a58a3ca58b2dcd59898f1f) (br 152 (k 6 13 0x6aa825eb648694b25cb75765263a6c162af94aa42f55d94941869694a5aa6917e5992931d367315a4a91e598a0ca50d4d9f494a1c354b14a43dc094d5443dae858a6a9b316965054d4a552b9) (k 7 14 0x13534ab4d44506562857e5751565adc95aaed30bfc0ada32cbfac8d2a5a1ed742dd62a0aa68552ca95c886afcac952a116327485304a95b94b3bae4d211ec72f4952fc47afe151aec7d732a3812a56eb93986a93acb254a106954cb631d53b193ab93e84d4d22a54ba08ae4fae50f4f21a638aedcd5716eb9aae96d3c5e96381079556b377282acdb451f02ceae6ab953a7d8d729b))))))
(br 151
(br 153 (k 6 10 0x177536925a577b9973cf8bf5cf2ad7152b794166d8ca48b723535526e6b388aadc8d546b75921b09) (k 7 13 0x12e2f5dd572dcc72aebb896a7b6fb394d2656e7f2eeb39ae6b17e479a365a27471352dcc52a454abcb998895dbc6b65d47565864f45c95262cad9a1aaa693d4cd6c9e97ecf6bd0466a5629295adc89d1cc761e1c54cc7a4863cad49a08c7356620cbb79ae63cc51352553a682be5c89eac6b2ce54d4b55e56b9dbccf9a85fa56b73161b09))
(br 166
(br 96
(k 7 14 0x27ea3c4c6acecd71354ae266b90d3552998a764ec9b4acadbc8571ad1f1976fe6863a8f1335c37653311ab3b58f621ab3b5670e2cccb2529b2b72ac31aa6395f4fd536b9962dcc735d53ad86aad33b4c6fe54cc74c63f330d72fd5f5bada5bca325e6a3358a17a95ca5532acb95484faa661a64bd13386aa655a34b14d84faa661a64a9aca619d4bd136b13543254d6f5b4c52a65caa49b4f)
(br 106
(br 105 (k 5 11 0x2fc84ab261a26abb0e6706f57b0e7723ea7d1c508c35f85195966b72265f942c7) (k 7 12 0x365094c4194a198a7a9fa665f56928541a89fc6194a449ae98a124c509b695b0aed744ef6213314ad3fafa346b89735c5c9ae4d74e9e22eba2c4d72ccc72e4bd2361225cc735d862a2a9a52d799cd49487917e59b6529999592bab799a1a92f4f378cb47caf3658632cbf458aaa626b96f55e3ebf1966ba3e7717e47956c392a2ad876595d6bd3e12b7))
(br 101
(br 134 (k 5 8 0x1873b4cd3d15b4118b290c34d8c35056ea513230db28d) (br 148 (k 6 13 0x989333de259b0ad2f48ba793284d94334b931462914512f4993f84e51ca7a56b7298976bb0c619ae2de12988cd4c58b41) (k 7 15 0x5c5871fd5b16e3b8b46191a4fb36a08a5234bd50452a66de13e9723eada56b7e1a7408935d526ca754a4695c4c8cd426de650313668290890abab70fe970fec3ab68fb7a04b3a8e1aeb3d049fbeaac618812653e65d3f55ca52656735e825059761d67e1ae42953e2dc98b1551a0909b2b1c84a661336f2ad1a4850912e47dbc4cae587a7)))
(br 81 (k 5 11 0x27c2bd62a991a4fa6426e3e959666f1363b8776b87759c248b30c59a664592b26d86ad) (br 76 (k 6 13 0x2e4c312e63a8e31e9e61c4d3b021a56b93749b25ca5a791f365592bd862e4ab9d86ed3c9b5ccb384877604bd284af2a454f4e46a15aeb7) (br 71 (k 6 11 0xbd4d4b12948d0c7436634111f63a8f3314a1f92a4697a57b0c9892d47e6626cb34acd73789b294af45899d3c1ce9eb1e5c9b2cc5f9371f35e1229eb6a128a99b1f2bd86b7) (br 66 (k 5 14 0xa7a2d414cc94b4ea98b335cde16252a830d2e4ab70da723f2935c47d3753849092fd16b7) (br 61 (k 5 10 0xaf5bb0c2dcc743662669aeb6d042b266adee66389895eb7336b68fcccd789bbf8ee5f9af09) (br 91 (br 149 (k 4 5 0x25286aa7410d38f95ec3) (k 7 14 0xb89564a90cdd25cb9916aea822ab6f2ac529426cc352984986bf0d6998556de86a530922cb797258a1a94aa73330d7f7f16f1bb5d2a441936cda79415253f51c4d97e6eca61219bcfaeb6f2aea3ca6622ba9adbd0d9dc7c61aa64a5531b2c3b990915d4d5abb7ae686cec5ccc63eb30cd999412c5725955663a5286aa64c56d58caf4ed592fd175b2a686a522526fa09534361222b1f4b586d7)) (k 5 7 0x31d8699e4c4bdfc2f4b945aa64c54f4ee822bd8757))))))))))
(br 101
(br 171 (k 7 14 0x1355049944c30c8d9a9321aec35e899a0a74a0a42b2a5a810999a97a2f499a0ae4a4a5a16f5d5d4a5a7f652272d191549fcaea5a8996e9bc485e95b655057d5d4c4d74a7a7689cb58a147aeb0d2d596be187314ed632ba5ec242b93e5b9ae8f8a52f4852b49a35c674f9aca4265099494a564c5546830d24294a62636a24a6beb691f2ba8fe74339fd870d68fb5e6ad5) (k 5 9 0x94cf5474fc84a62acd456d18c5ea5219cfe238aea2ad731cd44c666a0933a7916848a3ca586b7))
(br 96 (k 6 10 0x22a9aaa33322c5cb0c992766a97225b2954cb911295b55864d4aa91f9aca494df4b916252adb0d35486d469f57) (br 106 (br 191 (k 6 10 0x53d3317e25cfe35d8731cd45e9426197356d2b578b36c93f8fadca78bf1ecb35bb0eb3b4c9da7eb6973306d759d2b47d4f9a95d214cd69abf57) (br 196 (k 5 9 0xa117e50dcd8f25298a6b1f17950d94a7a1289b649a95b4ad139d8eaaf95d57c56cd6522e53357) (br 201 (k 5 9 0x66a131f4ac30d5b1328e4ad6eb921261afc5056ed7226508c3255415f96d57daf57) (br 206 (k 6 11 0x7f5b450cd4a398e3bb4c4f4772fcfeb68a19a9a7bb28c47e664598684adc4d5156193b4fd4b257358492923f35456bb57) (k 7 13 0x4d4d3133424a530d7e598a16b8d9425298fadcc8afaaa8f2508a3eec94ade3e54459adeca8f0fe284b35b8b369a8c595b96855998a7e8a91f53d5119ad3a095d16f7b57e5247d2b29e8fb5d879ad5c53d6744d5e1ad474cee653d95575335092b44db24c509435554a63ec78accc52b4fdb96857d2bb2945495a9ec3cd6afa7))))) (k 7 15 0x53d5156d214552d4ad3551c23f719aaaa189aad048fa9335486fa8aa74a0ab284a429592b4ed47b7a044266a5e93ba0915ac92b4d6fa4d5592f74e334a9ccae4b1a76a7a92908c350589566baba890ced4129e8fcfeca4ad4947c6e97a4d95b4f9a8c1d3d3b96ca44c5554b547525625293b5965229ea4c253164559a0c344263e4d65753))))))))
(br 148
(br 105
(br 106 (k 6 13 0x1e444d1f579beb923e7b17d6917a6388f5ca244489522573311332651e41cfc15eb1a68be2b49f27512694b4e04df98a7ebf08966a12438955c9322655eb3) (br 111 (k 7 10 0x98aa454a74b70898fa5a9d93b98ae45c986204b117e9a1e43d1949d8bf4164662ad1625c91f5253b17e62c509b569265189b589565bb3c89b16b192b23d1fab93b4c66e4b51f4ee8e58c4893e4cced314256eb3) (br 146 (k 6 9 0x4797e9321498a126199abd1364cd1e5f941598c395abc26e625799a618cd56e8a535695161219b45426a71f) (k 7 15 0x1134c55919ab18ab988a9a2ab2812de4299a5119a5d22627d865ca645f99eb113284a9e61884b747b33cb3a6861d4d334ef4e30f3a2650930f264253b53f121eccf2ceea1dc8f2fcb9b58dd33cb3b0adc4b53b9988f98eabcc53b53e822f45497ab32e4c5166dd84887244b94c85f98a2fd347b16e63cc458b75871b))))
(br 154
(br 110 (k 6 15 0x992a4b114f9dad65493bb0a66b704ad36b9ac74fabb2ac3932bc8a9153abd2ed699959b0b04ae92b58e9e1cd4b3045b9aea9b586193e3da5699564a5b08c327e9a30e66cb) (br 152 (k 6 11 0x125304d50c5a58af2f51f32a27916e460a4aa69734254d576d64268ea496b2f4d0b635d9da27552ea929916b5252c55a66d5530cb1a6aba79) (br 159 (k 4 7 0x1095654f125c8a33534b45ea5b3315db0aaf3b) (k 7 14 0x5d451d2b9da26acd844bd5d25079144654655a5ea5a30cdf26575157294b14655a276df55e5a791beab0b361a5c5cc9726c128a26745565132264ce8bb9424f2197453288f9974a4244c94a294f2c32925eac42c626a5a7ca794a8487b89be91354cd728f21565632b34b42557aa82e54b4f4ccd751462933568c76f9971396d3432d3245a1244cb156545295096fa4acf))))
(br 140
(br 146 (k 5 9 0x30c9b53c618a7cf5336b8893059acb172850f6cc94f95a82af166618892e4a9669ae5ce9ebd) (br 151 (k 6 12 0x37d4106bd2d879dab2b1b1a636fb552cb750c725cdfa4a6ea3a7e4dd5b4fe772d17ed193b6fa833d) (br 111 (k 5 10 0x19a4d97265b0a89186c2a5c8f93b44db961636b0acc1d586b29aa56b048999acf) (br 106 (k 3 6 0xb92ea61a82cd2f53d) (br 141 (br 97 (k 5 10 0xa2aaab2a7adeb5ec114a599824bda496aba5ee1423c9328ccd569662dd452b582dd) (k 7 15 0x5553d11faea9ebc93b9985c9a4812645c99abd10d4c53d79a9eb431cd7a9e6c133455d5555753da99141ae7d22d33a995c54d89ae916bca667b27ec298259a26528a566a7caea9e4c94b6528ab1a9f41)) (k 5 11 0xa7a7e54cc39dcb57555496aca4fc7b33c53eca3da7ea0b5c53d33505ae7728b47b5aeacb))))))
(br 98
(br 189
(k 7 13 0xfa379be504692c4dfa7b16c0b3499a96c31365994fc1ae652586b592fb1863ae4c38d8a0b2cbd99cc46096155d365053337d9a26eb337531618c11b53f4c4df5ccec51cbf2f5663687d1b4bd3350d678a96ea7f090bf37eae534c14be6e4ed534dd2f4b89897f832f58f13)
(br 196
(br 152 (k 5 9 0x614c897adca834d29b5559432ca34bd525898286a9add) (br 132 (k 5 9 0x1255a451ebab2aaa2f682b3146459361f4bd4c95248b3c506bab2cfc5957d435554ca5edd) (k 7 15 0x14d3742a4c1658971b4dd1be99b069e244c1c0b343698259986b902f77a992a4c13e922505334959a5c92f4cf2a27ea0d3f165254b25b3f4952fc0b5c5e9babe8a797f1b1976b37d57ae866da555376ca5061a53d73434b2d865b3b2ca2389735e769594d978471839959692998bf6668f13)))
(br 203
(br 97 (k 6 12 0x752f42f69a974ec2de3e576aeb28cd434eaa48d22b57a9dcc4658ad1c4d24c8975eacc46c84d55454bd0d53532dd) (br 151 (k 5 11 0xd713f55d475161292dcc9d909495af931099dacc9dccc4ddbe84a6713) (k 7 15 0x976591e6faa4c12fcab15255af4ad1169988b4cc6da688b8d94d2b4a792e37b344bc4cb96f86d2f50d37e1255c8547cbd92ac4548f26f9026091b172df4245ec95625715760a4a4c5be3044cc6ca7a1298a5adfb28aa93bb2c6d754975a131b28ca5fb7ccb49736691634ccb11a59a25d336b8974fe9e46c34972df496622c4bd848a7c6e7741326335094c56bc1966b993142666304df89889d5e769f)))
(br 217
(k 7 11 0xc12366f9a44095c4ca6684a366fa4ab11aec5a9e84ad69dd046f9965ba4ab5b0c66a7689a132f23e304df495854d88fe14ee59cc344d5a4252f494c3b995d675855f5752830d13398a274d4965618265d351b276df4969f5f)
(br 224
(k 6 10 0x674588e25ed34a6a7642a042ae9ab922684b5295a9e991624cb046051fa7b525fa572511b4bcc1b98cb23d1f32889d34df305254d8cd44ca396ec356941227654354d4965624a6d24a973069f5f)
(br 231
(br 210 (k 6 11 0xb14b467d04608f496a82472669da2655a56512c28991337a565b26260994264812f742204992f56e4ea5c5b9be60afc5e999605094c9655352f5489958982dd) (br 110 (k 3 4 0x186cb4bcc1) (br 85 (k 3 4 0x14759d1316ed7) (br 75 (k 4 7 0x27cb32b45697ba154c9d166b7) (br 50 (k 3 6 0x1624fb3d311b4c1) (k 6 15 0x5754b37d221cb32ab8c7959e467d04aba8e639ae29282ab8c7055419597a4719e369823d16e618910e5574ad664f944899ae3bac23069e506565b))))))
(br 175 (br 94 (k 4 7 0xab0d261b2c3ba572f186ad2125cadca0aab25) (br 76 (k 5 8 0x26c6ba12cf304b0a5e95b746ba4b5b1aea29734d2133f) (br 88 (k 4 5 0x1251728b15ac342459d6637a26df) (br 58 (k 4 6 0x2ccc10654fae4ab09b4b90a60966a9) (k 6 15 0x494dd15a6e92a4b93e559665498365152569565cd342ae69426ca978dd61df456956609722a498ab4b9409142e48abe861ab4ab2e502511ae23f454ed131965bb5d02262695c9825d))))) (k 7 15 0x12e98966a916649552690712cc695497e5593a451be97a4ac1156a0ae4488b2244d23898251090b0e36608bf6fa1292ac426cb930d1353e5a1867dae8b3304cf8685cc369a25d3a35d1330d81425ba99152c59ae6186d5c8249534d15271496622366f97361172999da042de9e89899676765c92f84a4abd))))))))
(br 91
(br 189
(br 173 (k 5 8 0x1254cca4b7ec6cd157305734f15db19666fa673130629a66af) (k 7 15 0x37d4f30d5942433cb78ae8f99e9fa4583506c22437f263373074fab8c358ed62a73732d7397cec61b26598b32fee65cd53a797354cb38fc6c9d9db1dd99244bd1949bb991e4ec54adedbabb7368d7e3065ea94c13769e2f52d53e6f33))
(br 196 (k 7 11 0xaf1ba609335795718641956a55cd3c4953337eb646d33a7b349f95f29353a7a66d714659986b193d596562bd4999cc4a3a7aa795d53d41958a7a4abd47ea62f66709262236abd05665a56355eaa5f5415561a46cb333eba12e609660ada4b1d56ca35c2feaa9edcc9f9834f96861b2cb114f34aa6619631b15aa79539ea4357186adcbdbb3b) (br 210 (k 7 14 0x5fd4f47cb7b068f99f2b2e68fa9f1b1675b27e4bcbd2a4b14adba4bd573318357e9e16648587573057f3552f9d867ceed651d8f4eec613fb2b4e39b5c9dc7c4c972cb2c651d3e3658cc32e4a0acc3d986dd95896acc9697aa51ec6518658b7497aae6797) (br 217 (k 7 13 0x45d6d7364c6ba8cb330c95b1eb5d8c95ac69fa9f1b1492c6d696b1e4265f33236a0982bf8b327f41ab88b42533589556a9575556b5cd094ce5f3b2feb9a9e8f864565a29ae9dc7d4fa997353e362cccb37459aa6cf60c98a9e9dc7e565cd531be92aceb636e6bd6d4f4ae675f) (br 224 (k 7 11 0x55cb9a9f1b2de67b068fcac49566b9d6c6ba4a51531ada56a7cccc1ae65982b9cca36196f5ada763d8324ac7d6ec662c6597ea3d8c65b0c9fb5ca39474f8d858eca4f68210d4761d5c60b5432dae5be3eb9a9f1b1872f9d8752f46fa4aa7dc4a0a5e53182d54266797) (br 231 (k 7 14 0x1fd1f51c969ba33ca5a08f635d621fd476ad8c6b90c531366ba8c51e126facc8f895a3edd4c5419d95ec31563546e8e4929559a4b525428d5ae94d4bd25549bf332fea794f26e5658cee4ad5b4797f4ad5b5995b6b9532ce3f5f) (br 203 (k 7 14 0x14f4dd2b41e0c95b06d19aeb3146c3186addcc26cd7519876b2de55ed6d38b3c7b0655d3f4ad8f51eb76306eb0d96083c1d95632cc9f166c1ac7412ba90a56c3ab9556a8b35ccc397cecb198760d555acb7d5d2f4fdae276c328cb38f859ac47b3552fb98659676330e5632ca3d8ca3a7c6ca091b4952fb89254bf7e4bca613ecb4ecbd848af23ccb6a9bf33) (k 7 12 0x2664dd3c4cd726ecac33d5a3b936186831dd7f5ad4755dbb1f12b4ee3ead9a751e66374d52f4b9264fe0e2dd2a4652ac974e96367b2c33d834ce562af7f1dee630f3bad93b8facc5263e9fa9e585574be765852553e664ccb329f734c6b6d7))))))))
(br 84
(br 189
(br 75 (k 5 9 0x24d966e966cd30c61ae6376c637637312feb984dd5e9ea3a6f3b15357eae97b4e9bacf13) (br 155 (k 4 6 0x1654f489a634d4bc8fb7d25) (br 163 (k 5 9 0x2cc8f33c4f66284a76bf23697b7465936ab19e6e9563723e5ccc35ad3398a7667) (br 171 (k 6 15 0x322a0cc54d1be57e4d5b4fc2717e35186579367b0df5f89fafcb63ca945797edd33c61a36a995389a76672269d8c354c6b24d1f56cae47) (k 2 2 0x4cd13)))))
(br 155
(k 0 0 0x0)
(br 203
(br 196 (k 7 14 0x27f8b67ca4acb316051311e5990644cc32cd7e23cbf37c8f57132849094ed132768999d7e44cb355d1c5f84741a6289a5644d2b3e91247861a26a691ecb37d254d88f264a34bcc16e88f2655a265669712d5045727a4dad669166c365899b2d1e518c0a12cb2648f978994ccc360a4ad7) (k 6 11 0x55cc328aa4aaf1319e6fcc53b13e27cdf23cf255d1c1f5675559632d364a95a4789959a5c504692672f30d964796560a4ad7))
(br 210
(k 7 13 0x47d4f17a969babf1365f860afe8e6e95c2ae8e57533264df89a12670c15f9662feae6ea1c53d96898d629ecba38cb4792a0c358d9144d25abb2d36305255f8991d566970b33750e23692c24ce182bf25edda3e1c2834d124711a5964bcc34c982928a6ac2cb1c43496261a6461a8c4497e9ecbc9eb045fa7aa7c9712d7)
(br 217
(k 7 15 0x51b748337c61afccf19e57a8a898c35f8bf33eae37c99a2698a7789d3b0e6719e30461d5d7e598abafcb6418b3558832aebe28cc16e8bfdb8831ecc325a6e90692e274e264a3156a08f3253126791e5597edfb3a1c4269a4265e2cca7dbcb795c59a275b0c15f95a59e0c659669333d5faba5c55c7119f6b5359626d32519655353d6086522447afca0cf65e928cb55c44a7b2f496bed7)
(br 224 (k 7 14 0xc333513136568a5224c15f99e6e92d33d5c4b57e2b4b6379566ea1c2cc936fb2a96a262275b1fc89a5b6f33c89e0d8fb38df44d2dd3a5c6fa5e9293b33e1caea4a2feaa4968296884afcca4251355931425bb471323898fa693d608892fd3d978a7aad9592b5c44ece21dbe55aae32c65a36dd2ae8e226cb23c952b4b351c47d5d2e32cc1264ab495af5f) (br 231 (br 196 (k 6 15 0x2251323d2b1ae9b2b498afabf2cec39ae6f256ab30adaa6253549be9699e947929945953db4afb9127aaea4b411ae998d78994f9dcb4abac2aeb1ac2afa9ea5a0f64fb2d3251a9a5689960a5edd) (k 5 11 0x665413749295630d0944ece1bb67d3b0e6719f57156872ae9d93e971612e596a6a4a6091ed7)) (br 175 (k 7 15 0x27cb130d995048db744f95ecf9334d98651d3d89967848b3266dd20f4e9d9134253bc399c27ccf33d5c4d906559666ea1c8991e59895ab6cb23c952b4b3b3849b2c832cc8faba5c5052f12e5994ac31a59629f411a52f30d329292f55d2558582d7) (br 107 (k 6 10 0x2824f4d261b2c50469659869928c32e5ac2afaa6aca9eb04b0a5ab29125fa7b2f33ac0a3e98a9f25) (br 179 (k 6 13 0x186bf3744ad96449064797e5995a9717e60d2e67d5c5f966569ba870c398b02c5b3e4ae26670b337612669413766251d33a78b92ce2647) (br 195 (k 5 9 0x47ccf106494c15f95a598c16ea1cc0b3e8999cb1a9e8995747) (k 7 15 0x53c8991352a6284afc8993654d135f9ba27caf33cb1aa661afca9946ddab8bf2ac9da9f57db98333c44d7f47d395c37e7666a1289956604a0cc495ceeae44caed5f4e670c15f95a112bf1bcab6fa4a872e646e9e55626112cb20c44d969b2b461afcb322695a3cc1d3eae28ea9b1e9b29e7feb95346d131553290247d5f8e4ec576af1319f2bdb8cb2b4bf23d7f44d2b2cf4e97))))))))))))
(br 77 (br 196 (k 6 12 0x67b2cc137c3057e6ed1ca7b36a9a7689a5c4be9c2acdda3b4ec70c76fa4b872621bac725d9628ebcb0eb0b0ca6a974f5ad3360899294ab2c4b92cdbe1af695f44c57a3d4ad555064b5f) (br 203 (k 6 11 0x15953d8f5ad6323ea7c4ca0acb5b061b06aeb0cec2758e4b86eb1cd725d9632ec22e689b2eae35cc725c52d8461d5d8258d7356d339292b24cb353d4756d134cdbf5f) (br 210 (k 5 10 0x12ec353d6b13252d842b8ce3b92e5058e6bb2c5fb7c6193e4c68232e6695c94a3) (br 217 (k 5 8 0x1dc9731d870ce4b98edf18f2519b30eaed3b2c928af33eae4b86eb1c97d3b0e495af5f) (k 7 15 0xcd33cc30c3ab98e4b899b0b0451c97599562b5826198e5c93751d7edf2c66b54154eb699c944ccae338ee4b91363b2c47a3e37c6e238658ee679be792ae8e494df439474b91f12537ccb3c92f47d3957494dfc38cf274cb2e4dd18265c7d8e0c26692ec1495af5f0bfb0d9561d4f2f76b4cd8269c9713ea0d1c61b36b2a83576594619eadd5d7f28f4d2af5f6f96b28cc358d2b4ce4bc1))))) (k 6 11 0x3ba7c8f2bcab51c870f2ab8de55a8e438c12f4d56152eb30872cc9f25d828db744e95e5597a3b88e2ae8e2cd2ecb15e2bc976a89760a4ad7))))))))
(br 154
(br 157
(br 171
(k 5 11 0x14f4dc6e5a557eb2eba7b2b1729bcc49e8b9988b93666f15554b8a432d)
(br 111
(br 176 (k 5 11 0xb3596e665a3ea7a277769c2cc97296ee47d495669a3159f3723e99a3347) (br 181 (k 5 10 0x30cd39ba9e9b4ac26e6f132ee44ca39b9dc528936093798afccb) (br 196 (k 5 7 0x262bf1aa7714d8f97f9594d4c69eb71566aa5d47) (br 201 (k 4 10 0x514deaca4fa9e876dda723e95a9eb725d47) (br 206 (k 5 9 0x2fc9b47d2b0a2dfeee772269717f8fa56b719ebba2a98aaa56549a6cdd47) (k 7 15 0x1aaa9a8a2ad715169b771515655a4eafa9e8b8aab796a5595269a47f9f3716e6791f5569a186ef8711546b7a4eada9e9375dc99a6f14516ee9bb0ea7997bb0c34d898aef7f598bba2a98dfd375f997b12134722a9884cde489d25092ab5932e9ba7))))))
(br 166 (br 132 (k 1 1 0x113) (br 153 (k 5 11 0x529826eadc8761caeb5c62549a38d5305af1352cbeaa715226a7aab2d) (k 7 15 0x1592c4d516154e4295a5a9fd3c5ba9e519966ad741726badef2a78bd2e4b135ed6518b9609962cccb25cd76aa641666ec7d314852b4b45cb64af5b9464dcb32e5821aeb917361515962b26ca34b919479555aac3))) (k 7 11 0xa7893372ac42932b9061aef613997d51490a56ccd853a26489d3c4f9bd334255630c4ca7d7213b7d1af6f2ca4ad3b612c6b0ae712156a28c3b0add8713a5c956d725efecb179575335993353d4a4f5825767e2456d4acb11ae5c97ec12ab311af3f1966bc56d6d5))))
(br 137
(br 111 (k 7 15 0x34ccf314b932c4e9726aa3e958c1a78b9274d5cb9dcb399f872668f99e471966795c4999e47d6514b4fbb8a533f0e870b111c6326e9a162c158d2b4bf264bd53bb8b12f8b911c6326cbf528bf8a84fa64a52c59e4bd1f98b1cb38c72765e2748faf867d9d77a994d2a7772769e9729a6554db7b7ecb92d5cd65c1877178a6cb565524ae2ccc14c4bca934d8f88326cc52cd9f37) (br 151 (br 132 (k 6 15 0x2cc2f4b35098a5ca64c0a92b9d344913aa69744ea9a672a67117e5c9ec5caa6850ab6b8ab5152e25d8ecb2dec090ad5) (k 6 11 0x33cc164c5498eb7b7459ea2b1abeacaa69bc54b7a2a8b0969baa6dbcc2c98c735e2a5489d3053728e8f31d2ec31aa31c85c994d292a3ad777376de2c3475362a28ad716db0972a2d1d5333)) (br 106 (k 7 12 0x2ba30361dd8c34cd09cea3c99a9e84e9c8aa62cb2ba555479994761a12a7e4c9ea56a9ab2a793354d7953d5db0e2499a12a295db0a9f7f0bd60aba55559988c732d5935e2b6b2ba9893f4dd8153d5dac8aaa644914279bc8a10b5554f461934d32b5724c6134d) (br 101 (k 7 15 0x3d93e9935a2ac99bbccc8b53d651ba8ab0c4ca62459862baacc566651e3eaf94595a9f6b132133474aed6a79ad5de6619c9761a13930c72e56fa3ace8fa563769e56455ae455a948db0e2499a3ea7a7f7f2eecdaca6194a57559544a3afaa4adf1f57d2b1bb4f516d7751ae304ad296c2e1b4e3995651c7735d726246bae509be8d751e8a27d8f4d) (k 7 13 0xa905ca7d32a99862e94a4dd474694c5ea5a5caac5c962acd14536ea6c8bda3c95dfd936185c8a3d851e2e4f6bfc54b09563d08d2acb9b0a1455972a9998dd2b34d625752eb935fe9e2b258ab4d72fcdd13230e926e4ad5c96dacd36d6c1)))))
(br 149
(br 132 (k 6 11 0x55cd50cd9f25e2ef4b54d51929be5deaeb30a2dde5eab9aa6fa9417471978bd658ab6f9411948d6acc45598ecf) (br 152 (k 5 8 0x3546aaaea6d3c5ca8a639aaa6b0c5254b5165e515ab4115f53572558b130d8ea29aadf) (k 7 13 0x1aa50a6f4d374ab9aa5e4895669a9794f5053337d4d52833dbea6a9537450d55998214a99a68bb95e5b9368cb2c8a966529b27326689506b21aa52d34a6a246ab069eb912f4dd9732f572ae63d662a304cb6e967585495669a54d4955ca4d3432d7a58706a6d66ee32cabb0e63c55bd18edd17b77536da25cc12c2aca6f4d3769e3077710edd162acd368ac3)))
(br 153 (k 7 15 0x2e6b715c8759cc70cb374c1b0a922e4a56fad632cdf968d4aa22eea99626aae4afbcc7e9a97d145cd49b385baceb965a8b591be16e514ee63d34df8f9492dea8b04cb29adf968c116f3f92d3c4fc9fcb455c557565865c7cc152d15a69192deaea2b1f6a9675b5494b4a6aef7325a556e79f2939525ab9d8c52d15b9acf5929345978c147e4ad70b335e5eb5a7ea686aaa74d4fe4b09) (br 177 (k 7 13 0x2126bd9c534df96a3292d3cc18ae67a8e61cdc6aa8e6f8b9997092bc5999660a9ac334e578cf65b5d4f9293759cd7364cb53d739886b996a7ae725186b5d36421ae43a8e9bdad4d8a8d75dc32d19b9d1c6fcde5f4b) (br 181 (k 6 13 0x534a7b5eb3b869310d6f51c98a9a8a99fa326e4fe9f8312546583a7e4c6597e6b8bf30c9ba3a6e31d9f7312d2254d18e9bcfcdda78b6d355735559465254bdaea2a1353) (br 185 (k 6 12 0x1150d70dfbbe9daa63afaa2a4c30f4684a4b2f06aa6f255e4df988bf37c9b84d1ccf26e678df5fd25a786e702a8af34d2333fa294b61d792335d53d2f6b897a32b335e1353) (br 189 (k 6 10 0x17937c9351ccf564a399f932ee4bedeaf99749a8ec32aebea6ea7e0c6aa9a92a5e5352537e9eaca1353) (k 7 14 0x16f4bc849be67acc84d1c4bd6759afe9353c2b65e32ed72fdaf68d4f59d264954d2ba8ec3065a4ccfbf945b38d5abf2555e9f9326e0b78fd345cb54df4969e167a6967ab94b1f524a6cb5194be8a55c8faba90d348fa32d52af254bdae4851926d4f84d4c4b5194951f4de9e535574b519a28b74652528dae848a7d5d4d1ae5fafe5f557a7a6f2514f4de4a6fc64aba9a9bc569783)))))))))
(br 160
(br 151
(br 153
(k 6 12 0x2dc8f6dd8731d670c358d775b8c35f95e3387730c67b3acc66a12166b715c672fe775b197b0a7a67d69ad8aaad2a6ab68aa7ecb27b7b436762d6adadca9464c54fe92d7)
(br 97
(k 6 13 0xd75fd37196c9ac73b196bfd2c4c7472b16665d636ba56b398e930cbadf3b5ad6361d57659976dc57adc4719e56b39fc5bdab9d9ad47)
(br 201 (k 6 11 0x3152ea3aae4c53b58d6f5b2968d91b8cb0a46d199eb5c499ae2ceb6b5a9635e3659ec69295b6fafcb3a1a2b6b32bd635b9675484eecb09334b94358a2eb65336332b) (br 177 (br 149 (k 3 5 0x1192337731f6761d37) (br 165 (k 2 2 0x17723347) (br 141 (k 3 5 0x5bd7151cd721b37) (br 173 (br 159 (k 2 3 0x16146437) (k 6 15 0x22c45decb0a6eb79348c9e4bd8d745a94585375497b8aade3737c4dd524656d3c8cd47adfa35549beb45ed37d5aae9dacaaae644645fa32a952b5aaae3c4257e5b67a8cd9d0d)) (k 1 1 0x137))))) (k 7 13 0x15b257af1dc65dfd6723c8ccdc298eec2a32d711933daebf82fdae5455735e1298e8c2be62ac9478494cdfad89b9cc464864659e35b5e3632d57093d1b5cd9cdc1dd376f957d1d6e764ed4b6fd5b4de56b3)))))
(br 171
(k 5 9 0xb9435373542f7975fcc56b8679a7836ed599ba9f1b1aec190dada9e56c86d3e7b2d)
(br 141
(br 155 (k 5 10 0x25ccf2cc32e8fe8d66b196f2cd877b19e59b149896667b4d19) (br 107 (k 6 14 0x9917bb0842946c4e5dbb6bd8b9e97ea914a9f82a4999e97f9759b162cd9eb712e9899ec506b5999e9fc646191f4fea74f) (br 95 (k 4 8 0x11f53c0c35999f1fcba9eb729e97) (k 6 15 0x5fcb328cc36bdc358da34b86194a97cb89737e9ec384753d634cd6ecb065a948cacccf5b8668b2dbd3f57d7b5994a2cca367adf2ec38b333cdf2dd0f1f))))
(br 111 (k 6 14 0x5fce6b2af71f14a67cad4f17f5adbb8fa3296ddc1dccbbb95c5856b8fb16bf9966711fbba1cbba5ca7a32bfa562cccf455195be1cb5a2a8ca624c57ba6ac337) (br 101 (k 6 14 0x11925a5e8bd5654a9fa6267945435662cdaab70b34fd6323f334652b33d6f610b32952b5648fa6296a565ed356fc716f870eea7a7a98a3253d3d968b333d19b0b5cb0961959aa6ba2a8ca6297) (br 106 (k 6 13 0x4fd455badaa8ad6a5aff1f0b78f9af3313f2cd6e4bcac3354a8ac645753f52e3e998b72e4bf4de5761) (br 81 (k 4 10 0x9f598a59b9864ba6698a5a26d2d4f62ab7) (br 76 (k 5 12 0x16695a7e52a9eb725cd723f3716f3323e9bc552d) (k 6 15 0x2eec9a1d3725ca7a1a618bd0e62ccb9554955499aa521acf8f9bd27d0d9985cdbc5cd752b9890d2a3378a93135d4f96adc21ab78fa6e95a5a85)))))))))
(br 163
(br 151 (br 137 (k 5 10 0x1154c545133a6aa498a92aca8a84a9a99d442f56baa85fc24c3b2861d55aa30cd59ec645ea9ac5) (br 155 (k 4 6 0xb995ec3232a8d646f986a8cc545) (k 7 15 0xdf185238ced7ccc6f9526295951666bf14c315190de665f28ae397f531a358d66b58d52acbd156bf998c358ca2afea7671095156799a366b11928ab7ccd66b39dc4242a61299598d5294b94c4bf6fad75b0d599ad62fea658d53119848c23e8a64cacd6bada3c5cc4b93e5f91fa3619a36fad6354bd37c995aeb65b4b0acf638d95951666cb))) (br 171 (k 4 4 0x5658324296d6c90a2a4266313) (br 141 (k 6 12 0x30c9922cdf60ca329227eb0d94d55354590a331f0bf6184b96ec36594632e6669d3c5198630cdf599a73712657cd34f8ee2a4d331460afcfe314a514abf43860b0d4f575094b89917e62c259f13) (br 176 (k 6 13 0x2a30d5242268fd44d3172c5a688d1e6ca6e551194dda295f34d099ec8490cdc6eb0a66afab6aab1923333) (k 6 15 0x17115699a5a5756d52ca7c851544d332973186889aa3214cd154b6dea29151b2b4cb4b5a9f319bd345a662aaabaa28a2c7d314dd154cd13a6b544dd1547d626a8d55bd454de9adf)))))
(br 166
(br 151
(br 153 (br 99 (k 1 1 0xb7) (k 7 15 0x109b689e8d544c5212a2a4a8a82130d46dccbd4ed49b692daf9496292d52ea2d761c4789daeea2ac6cb598cb3128d986b31ada36b8285673d18aad1942f27a3291c2ccdd9d95e530cd599dc186b3b68f66b212a2972b1986bf0af86a7a294c12bd223297ad7b9886cecaf166cd35eb6b7)) (br 132 (k 7 12 0x4c54a6c9aa44d3b54cff5124ab08cd364d52accbae6bd30c46d7a50afeda15e61b5ca1afa3423c952fd2e988bd50966338478ce42af451ac4996baa468c6f5998619e35b5cb1afee6050e5ccf4897b739daa6b7) (br 146 (k 5 9 0xcb2cd371872b0cb98f6da5dcd7b0a299bab33e5763262625592cd936b99b5b28b53) (k 7 15 0x54b46bd0865bb2cd90b32fd2e58c7354d4b6b98e930a9d5ade6b226ca9134aeae54d2bb391b54d2b5b9fc2a5262dcfe9b86bced37cb93b36537b7ec4a299a618b32e4cb28a61a3463af8d5236a22e499629522933126e95ae4cd30d6e31c89aa76712eb318f2b4dc95adfb644d454c45b98a54ae465b2e9ba56c3e68a916e62952b922698a7749d1b7cb1a569d97265d6f24cc74dd8787))))
(br 106
(k 6 10 0x25715605694c5450d92e4796191545859ae4796f8b31225ec7e12b723e9586ba64d94251a48542b4d4489966213772648b3bb2e4c66e2ceae2cd6ed3)
(br 88
(k 7 14 0x1af1b37c4c9152fe66459572bd8622b495a4992e459aa7121224ddcd4f1231f8485ca653337c8b2af09d991b4c5374cd1f4552dd2adc6f8d74dc9bcc5334b5155b9314b51554dec989454cad230cdf265693c95237d72c50776f8b955e362f6df28d1b264c32be6e19ebf0a29dcbf84acd6ed3)
(br 94
(k 6 11 0x4cd091095263655afa9ba344c946425562128d8d9095ce24bcaba99a135309240af2b58492053246d5384d942e59660946568972b4d75f95ec3)
(br 82 (k 7 11 0x4542b58625d576f93236499318e21ae9b3fdb4619324c48d6fa6684d4425d96519322ac99608b36faa45fd63849466f886dcd632cc84ac6309be57b29332655137d09a98a354c6ccccdf05fa9f738da3f094688b23f0937d3e485154acb889126e131f4b4d92bd86b7) (br 64 (k 5 9 0x13e6badcc52e43316f530b66c95ec30ad335593c912455526ca128d) (br 58 (k 6 10 0x3752d16f531729f2fa629a63c9ba35e5ac30a15b86eadd32518d92852d21b31455964c515514ab609156fa128d) (br 46 (k 6 9 0x629a6a8d4ca2922849729f0d35463e96996499b2c30f22c912244cd515315485b1dc55515326ca128d) (br 40 (k 5 9 0x2bcd9619aeb734c5b9a7530b2389823c95962532448af6ca128d) (br 34 (k 6 13 0xdf42445abaa99ad999be61a13a118254ad2449b284e242ee6bd2579626da364a92b52227b1b434aaa291f4861228572990c13351a2e58759) (br 28 (k 6 12 0x1e61a9e8b9568da6ea7c4c50da7aba1ba6c95a65a6c86abcd74c931455613130d5145f9af5399855c55be262a9366128d) (k 7 13 0x9735c579222dd3684972304b943a7c35e3e9695e25d966c8d7498d932cc625c66c31526ca12262a9224d9427122628aaa455ad2549e4519be8936509b885452315605213126ccb4284d98695496a434542532455311826cb0eb28d098a2aa91e4d9426e2136579ae549b284a34659214da26849729f10e9b8dd3056e6bb0d3213146d1a2badcd74deb22d))))))))))))
(br 169
(br 151 (k 7 11 0x126218fec3277331ae66c949ec24a299a1fd6f364638863faf58629290af6122fdbf651374697356ca8cad375b89ec253317b258cd6492884b5cddc4b6659499212cf5f4ada6f715b9134254562899acad71bf134aebeb111a266d725d378c86bccd6e59d5b44cfed5) (k 6 12 0xacb7c9b88f97eb761d376fac44ba6e5556d4355d4f6c2d52f42f6ee4b890a931f2fd4f5b8bdadca798699c644b57a58aa4c56bc6c2125f9bea51e656356266ba6e96a3757))
(br 172
(br 151 (br 140 (k 6 13 0x2f4dda5aa29dc25872969bb0cdf1a53356f52e66b59bf5513b59e666fc542b4c122aa8a648aaa2d599a6e355be1028523655a66133d097584c735e96bea6e56e7b25) (k 7 14 0x30f3d5153b24a970ef5716695aae6e99c86a2a90a622ae6bd2e4a52531497125253fbda6e8d2c64951a6193d89a67512564eee62133b4956619306c43366de3fb573b6195f5eec628b094acdf30d378d9255aeb61855ee7a9faa2a4a4b5b0b335d559ea8a92dce66b7)) (k 7 13 0x98a66455aa60adc8aa1aa2a32d74dc2cb2b53cb32fd875b8bf4b8a8c853d695199bb7c90a7aaaa8a8cb2e999216ba6f610d51bb0d5164237cd51ab5d9e92b4f62a1a686c855d4f66e304a5b56635717ea7aae4b833d6677133b9afc60d3d6e26661c644cee64c69eb76b89ec666f1b))
(br 106 (br 151 (k 7 13 0x3653142457d7b546d257e126ca341dc97af93dbd933a89fc6f95b929865151599861a67691c8c34cc9229531594b25157d204b1684a8dc7323c9b2435254ce12b706ba6f3b56d33a890937d33686969f8b8ced4b4feaa52e4a56d515967b19) (k 7 15 0x1b33151455cd798a42a2a7b5f08735ed64aeae4853db08599af2147d333fd4490a2a23658a3f31515212d2bec55722cb3d514b247d21455b23c8576aa86cc54584adc55eba9e8994cd662f8da10e9bcc54544a7e5ae2ad30b4b0b1b16f332133faa961a88cd5f565a2a2a29eb1a96a2c6e7b19)) (br 94 (br 151 (br 178 (k 5 12 0x5254b2641671b63cab31e92525638c8ab31ca35ce42a8a630909723ede9b98e25cfec3) (k 7 15 0x44d31264b5926218973fb0c4c9878727a9fa962273da4aa25a55f58d554ed3f5465a8accc35d31adafb250a9152995d5259ea63091094cd25a88c34cd25aa925276b4aa333ad93342525a5eb4a4a4261a628a93f525514566684a4b9509731d865442de76b6cf51599a4a2bea8cf53f52d214c61389)) (k 7 13 0xab2e48491a52d4f2649ea635d0b7a4a7a98c26ca31454a3262b5cad2fd86589555255d4b5094872a2e35552521424b6ad2b2a92a5cf52d0b79ea12a4d771252d215552d576fb1b2fa569825c5094853d8da6e2dc992423666284c6ecb57)) (br 178 (br 76 (k 6 11 0xb1aaeb72ccdf12e86b0cc11beab9a40dd869169134e364dc48c6cab6f861a131babac437cc32570935d5b5b8c34263235cdd548fe30cdf2929ec25632f) (k 7 13 0x568ab609968b312b095aab88695d82c305ba44aaa8b838daaf090ab46eeec39519baaedf2ae8daba236b7236c12b5861a65fef6224a94097babac3372631b514ab6f88fa9e429471b236ab956df84ac4b1ae6898bf334c72e651adc8691e55ace122922a67aa2c256216e54b35091694251a426a21e5095b952a56f8c12c5710ff5f13758cec294d63f926810932bd623aa35872f)) (k 6 11 0x96a63570a4aaea7e5d6e4259960d57bd8c369abf1b28abb92ec391b5848adee6e4b6aedf1666e95735d7f56c9fe95375b94bbd854c4c84b5ebe42492987577144f4558b2f)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, false), (133, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, false), (135, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.main
