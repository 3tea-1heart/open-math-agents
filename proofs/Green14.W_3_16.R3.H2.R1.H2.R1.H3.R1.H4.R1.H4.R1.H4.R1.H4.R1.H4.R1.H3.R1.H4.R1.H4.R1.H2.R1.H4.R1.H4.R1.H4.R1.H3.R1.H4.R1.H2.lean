import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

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
    ClosedState 115 238 (0x20400048000000000000000000000000000, 0xafffb0000000000000000000000000000) := by
  exact (br 140
(br 100
(br 104 (k 5 11 0x2648aa7a6d0714a5373567a4d17448d9d5d92e9499e85afa7d27ea2c745f976dd) (br 110 (br 93 (k 6 12 0x139584854450b204448824aa62889829b10a4a91260902858891a43a4da7c4e9364451260abc40a22a310a9c982a9) (k 6 12 0x9d4dc4e9279489d23e2a444912759eaf13ac7204949228ab044dc9b24cc78aa524eafc94a2a6791257af51b048a729328d9e4a6162053aa9)) (br 179 (k 0 0 0x0) (br 101 (k 6 13 0x2d45154260cf42d1299e934305319e97494a8a263112153b8d0c14c67a6d22a679837d098d151522a84cdcda26ac36d25e85850a7d651ed2f438732a92f42cbe25c5da1cd22846584af499a8b1d) (k 6 14 0x1653562a930938aa8c9b2bc668fa611427517b292a445a364da748e8f6438d5475b623645a4e5ea715e29c9b2a4face8c12a49b5467a24c6f45d2f4ea3abb)))))
(br 109
(br 128 (br 148 (k 3 6 0x2b6b1d9d5d4cd37) (k 6 15 0x59d4f5dca7aee1665399a619ab5f34d4fb3865d14d58b98f330c7a4ab2aeaa24454999a2a2e657a228bcfe8b3711753d5bb5a76b2ce4608ad4c9454e53f31d3750832d15994dd5335)) (br 95 (k 5 12 0x3548f5bd1b31c54a12a713746d3d4755256a126a88760aec224a74755260ca515) (br 86 (k 5 6 0x85a2ec126467a1663a84306528a832acea1678c135576b3) (br 83 (k 4 7 0x1150af1f552355424c8992d522b3) (k 6 14 0x3050b4249499e85aa485952b52f5152ba8aaa28da7ea7830d82548af291ccafc6cd593860aec5497acf9baee183154bacc2f4b567a161cc5959ea8a7b3724cd525d66a1)))))
(br 103
(br 101
(br 80 (k 5 11 0x11725c469024eabca1afec3abea7aee8da6e4ba6c4ea8a8d89e1391a4793e87) (k 6 12 0x2233728a9d4a51b088d15394ce6e94abc9ba369b14ebb92e97894a977b9389b27e6e2be2ec11295a9026e95250cb356c045697a3a94528d53091174bcd622e732be8698966d1))
(br 110 (k 5 10 0xc331cb30a932ac2398a9346524eabc4093746d9d4e552bd04da36b32f4af2a298b352268a7311) (br 104 (br 136 (k 4 7 0x4a96abe9f463966c69829496a6d) (br 87 (k 5 12 0x11d14e8ba4ed516a73091a4e53b545727c7ba2aba8116b4d9773715a4b96a548bb42c9bc7a9329) (k 6 10 0x236ad624c10fa46b5446d1731d26858a15d9477318e9b9aa3546aaec53accc749d944dca75993f4bd1b6393721d7749))) (br 89 (br 84 (k 6 10 0x915449ac04a715937a6a91a8494a4e53a4c6a8d5939239b94eaf26aaab06b2880e7595615356689dc6945aeadb11) (br 142 (k 0 0 0x0) (k 6 12 0x3eca4391d49baa2bd5943d97a9d254b50ad24c953352257a23011492f523090cd2b466a6b4b2ec9b2d66e0896696a7b2ec9b4e86b52c4699a7b2bc238ee9b6a85ec45352ee6f24e3616a931bd8ea1))) (k 6 10 0x88ad4d5334c73049ca5e565352a493a4ae62a4cd2d685e2ca4d0c699776757ab4638469aac12bcc74da162bca92d4c75186396a7d2bd76a1)))))
(br 106
(br 104 (br 139 (k 3 7 0x98a468e8de9eaed0b) (br 133 (k 3 4 0x2933f45509) (br 145 (k 3 3 0x4f52925315) (k 6 14 0x60967595f51129e9f89fe356d4f6b24c51d408c14fd15be9014a6233b126cd8c655d4f4fc4b15c6327e8aa1e778f27eaba6e2cd3b4fe0c8addc8a90f6b098a4d6b1be7a8e93d47652426932f)))) (br 95 (k 5 10 0x2b45991e6ba2427a99a4c879da2e91a84aba9e9ba7e4465e4748d43a468bb0509) (br 107 (k 5 9 0x224cd13d4553e2d54ec12b4126b33060299113091154994e25eb324d1780a16a1) (br 89 (k 6 13 0x1115dc8acdd3f14e46d3f52d8715c5f2d98e930af60a12509329f057d7c834991b2ecdf2f24e455824ca1227552c317694a2b23) (k 5 10 0xb5254af2651531ccd19ac10c74093b24c9d926b533512ad14e57a2a6388d33582a1)))))
(br 97
(br 84 (k 5 9 0x12725e524e9339ba36cb11124e524a51b267374f4974e848a6b3780acc49d3346e524de02bf) (br 96 (k 6 10 0x8f1124788f26d762f4852633b236935692923c9357b7499a2a2b5854d6528da6ecb12685a025d92e4c96ad71272b40cabd88a265223d334dcc78a8574dc8f31e02b3) (br 76 (k 6 12 0x274b326c9509d59c04cb0b3456a2309222cc9ac5602ad2224246913a458fe47a4ccb56893578d732d46dd0d7454ad374b3106a22cc9d48893274bb88af4308e248a22cd) (k 6 12 0x9b9125ea36dd17a4693a669366bca466859946cd4892a126b3059d15279494932e362bd1e32d3a8956888acc9711e4ea256b010614c51b17a5855a918a8918597709))))
(br 133
(k 6 12 0x4e53553e8a99b0460e144d5af1519a18e94d5d2f6bc8d5b4fc2b4996090248a125d89123d464a552dd)
(br 139 (k 4 9 0xc72fc6ba7460923305ae568adb2a66ad9babb) (br 145 (k 6 10 0xa29519b98e2cede15b51b2ab6bb035acca3204bb9b93a24cbb63c544c95224cbb2f69a9ed7760a2b29) (br 151 (k 6 12 0x9b98f510994e8c15dcf44d56b0e46e58e4ea4c4994681508932cd2232cdd2053231c8160c541dcbf29e3663ccca4a4eabaa2306662ba40b062b29) (br 181 (k 4 7 0x27459a9c4a51bc4a3ab2a9e93) (br 187 (k 4 5 0x1290d39dc5432d3e51a9c659a687) (br 193 (k 4 6 0x29e9f95c6f63c335969f) (br 199 (k 4 8 0x13349a351d14b4ed1b22cbb32ebe9f) (k 6 11 0x1892b365474a892250931284c1ac89d29cba2ec9d8889d9aa7c1428dc49575bd9959d4953eca35cad374a932d3e4ee3a9326e9face45533274a714e65aed3e4ed0e454afca53349d279b))))))))))))))
(br 104
(br 106
(br 133 (k 6 13 0x12d4ed3d12333d3f5365a4a5238a94b99d2411a549a65a94da494d8494d644f4af99a76a4a5245a3e93c045265ea1a3e9d992aca2e93a5309) (br 77 (br 139 (k 3 7 0x5da7a8f9933140509) (br 157 (k 5 10 0x8727c43d9c43e1c5f8a1afd5c59d0e4f91cb393e1a93f988d65ee3ea710e3193ec72db3712743) (br 103 (k 6 13 0x11f10a4faa63b891138a1235531bcdd87142244eeb3ddc58a2a488f2469432715a58a2a3da1c60b1c6092a5695e54962a7) (k 6 14 0x48a2b2755c17c4ea731c60a2a59a7c33a4e4f92cbe8be2cd3e631014564eab8b34f9bc55c7729d3e7b22a5387b4fa1c42901888ee50ddc438df6b)))) (br 147 (k 6 10 0x9f0ef4b0a1a5a466b46c2a5114a5093a92333cbe2132f33d17b3aec2fd6b52d5f4993e456468b2b294849ca53254a12b3) (br 84 (k 5 9 0xc91bd764191628ccf49a1c648f6419165089359abc2d4c92252691) (k 6 11 0x10940435c8d5d9164ed23598424fed755c8729d262ccc75f08d45ebe712466794e276a599e5398c7f5191655c9d916a5b5c84871258e66b91aa7498cf2ae932bd7743)))))
(br 103
(br 77
(br 99 (k 5 10 0xba4688328502ad23e53a22a5085234adb693720f064dc9e8aaecaca52c112946a3ab3) (br 64 (k 6 13 0xb12347b42c5d94a4b9225396257983a31266594288ef442c9327b062be2a3d94e48a7c60976579928515e6b) (br 134 (k 6 15 0x6246b4750b0b32bf12428d6326ca2b71721d3e46e3a8591a4f166578a564db4a8ab288e0c2a47925ca32259239982469667b15e6491aa7) (br 141 (k 5 9 0x399dc1709c470f639a5c2f9432729c4a6ee2395f1b64e49) (br 57 (k 6 13 0x244a70ea87a5d17124238f61b8c12b47b2452e564c99394f4523a8fa4e99e648ba3e8ea677d14e8b92e14e8932509a2d848a922bb8f65391f43d2f290af444a71df4616c7732c6e2350a29d3f37) (k 4 9 0x8923e938764f4dc7745454982589ec91))))))
(br 93
(br 87 (k 4 7 0x4fc9c952b4931454ce1a948959baa50b) (br 67 (k 4 8 0x658ee9f2c446ab4a324c2b92aa9) (br 57 (k 4 6 0x11a9f2ee638bea311a4aab493) (br 47 (k 4 8 0x1ecb52ccb12b49528c93) (k 6 15 0x10b2a48d08927cad28c953f89528c8e224a32555221294ab45d469f4234fa2d11a49c931fc568ba8d126755f4fa3711a4192a410a94d50b2047f4f9464992c2147b224a32a495234fa55)))))
(br 101 (br 67 (k 5 7 0x23e93a667324e99935a2a04579465a94f2928a4a6670d) (br 87 (k 5 8 0x28c9f2164dd2954a24a4952950250dd1538929435525a8da97) (k 6 12 0x9728c892cc28c892ccae1d89324902a50f62b52e25cfe25ca7518a7599cc25d1a4492a50838a5d4a4f9175184fab4a35489f1dd8715c6759d2724d661529724d927d))) (br 89 (br 141 (k 4 6 0x25284c7c94ab32d18f490e711) (br 165 (k 5 12 0x12962d7d5bd7758494c9ca714f530cb3726ebb8ce3b11ac7) (k 6 15 0x61daf20c6f48c3286e3b94e2b8e60e72729e1a1265b6399b57d0f48c3624463a1a932945623f271d9352ca712a4975b4dcb3894cd5110ef6b66d8b9b94e7b))) (br 133 (k 4 7 0x86a9d7745c37a96238be53a66c7) (k 6 11 0xa714e931cc3b17c770a934a5e468a9ad8b529c46a6ac72bd466b1264098e57881538ee1948131cd74b0be3b94e29d8f1b0fe17ca72bd467b15a6095e194c7234a3a58f683))))))
(br 100
(br 133
(k 5 10 0x135a8a7b5319549292a9aee338b5b393d53a4f291325394a5896ac72670d)
(br 139
(k 5 9 0x4da6a938e254a4c54a3e4c6669eab284889a8aec2da96358a95d9a64dd36b1)
(br 145
(k 5 9 0x2bcb524e4a552932865b4dd9a952939a6b118e949a71524e49937549a6bb)
(br 151
(k 6 12 0xf6a723eb3a86939a65aa24a195246da6b10459f4a72bc9f21d52a1853a7e4e27ca769aec4f45959ea2b6abe3ea1aa1a4e1951b4355293)
(br 79
(br 169 (k 4 6 0x49ca74548914223946b114e224b54d952bb) (br 187 (k 3 5 0xa7454939a64daec89) (br 193 (k 3 4 0x1ac7d2850d) (k 6 12 0xbb29ccb176539ec389529314e4498c94a3663a6f3b13db0ab24f61288ecc3ea1ad987d1c5260e68da6e63a6c712a4d39de9c4a94a5a91b31d29269292e88924dba224fa86e6c53b36498c631e778f))))
(br 73 (br 175 (k 4 7 0x26d27052ac4b23e9c48daa50d) (br 181 (k 3 3 0x2ae4564f53) (br 193 (k 4 6 0x18ca917e4b8c7378a7c78af53) (k 6 13 0x1895b46350d352a44fea2b6a6aa1a4e49cc64351b1955255ca949c632bd4c2c53626eda2c66a9390d54e9c438c65492731c9724e54a1c938c657a9e6c54a3a2da9b50ca949ea78f)))) (k 5 11 0x204c743a6c53912459621ad46712528db4c8d94ea912e53abe29c7331d0e6311f439bd43)))))))
(br 79
(br 88
(br 136 (k 5 8 0x4a444a521e48952509a6934998971965291b3499a7edd) (br 64 (k 5 10 0x359aeb092d5690b292537909a4c45524a029486a38a247929a568e309) (br 99 (k 2 3 0x9328cbb) (br 141 (k 4 8 0x97a7652acc6b35ca10fe5494e4ba4e93) (k 6 12 0xada765dd45014cc48d27848f21bd7f40532266c27312e26f1e6b8762b8e61c4ad2d485498b31664595c73529274c4a4d0c93dfe6a5dcd749d0f2866ba635791ca4598f6a59165d8379cd3737)))))
(br 68 (k 4 9 0x13b32cae2463686876b329ca9) (br 83 (k 3 5 0x7315c8131d09) (br 128 (k 5 13 0x1cd1b166409fcc71d41eed2cc982309232916663de4304c734d6549126192a495) (k 6 13 0x31d4912f86aa422c9b31eae31c9e3d923290fe4ec3f8c32d94ac218e7faca92848b515ccb305530b07f1d65208da77371dcd73facccb31cafa483f926b331e1315)))))
(br 76
(br 88 (br 141 (k 2 2 0x24d2f) (br 99 (k 3 6 0x42cd729c932ecb3) (k 6 11 0xaf202d728ac494da48b2a9345b4a024ce2222f453351db09cc3695a9e91111a56c8c32a4d2fa29a9234aa6688742c938eca49aa222ee5e1167335caf2ed114a646404bb26e2f37))) (k 5 10 0xe29393654a4d0b15260c048590263a9c7f1a624d6689))
(br 73
(br 88 (br 141 (k 4 6 0x25c2ba9cc749c938a79dd7c5299b2f) (br 99 (k 4 6 0x3891b51252a4a67352532722a5a9094a6470b) (br 148 (k 6 13 0x50c7f23424aa49b153abd9d351159da974f2b727262b3957a19666b859a9c8759d5735e775f15138a4e3f95246cbc1be2a6ec2c49ccacc9494c6ae3da2b23) (br 64 (k 4 8 0x7f42c9b12d474e298a22891e498a6a1b68b09) (k 6 15 0x11a8915ea90db092d2bc9355ad1184a9259c38a22895e49ec2488d268a4476a49c8d42f4e26d0b0f327cc88d49c6342f162cf53be88d1fc6342ede73292bc8a2a6a734c6d22c8f361))))) (br 141 (k 5 10 0xaf271532f47494a2a99e6c93e3c63e0c93dac53a2a99d7c11a9a8c6575398f3b) (br 99 (k 5 8 0x4050b4548ea5e85a472920288a535911a4da17490fe9393646a1709) (k 6 14 0x17e871966735c1ed7e5495a6595e5994e48d2f455ae93a165711d42e2e4bace42d4e9387b4748d45d0bb084da16a759d27949cc4b434b1351586d288a6254ab224f435653d4c55152c85cce530d))))
(br 70
(br 88 (k 6 13 0xf2811947309a9027b6b8be28cc752cbc212a3329163998e69936870ad4468a45a6e4098e94856ca473205a621d77232a2808f28495269937172522ed8f0b) (k 5 8 0xd71fc519964da1654835cae7b48d66890c78590ea7))
(br 67
(k 6 13 0x4943422492b52a4699064dafcad25254b043f946c714e276195353d916711fc4a50929e3e50c2ca9518a95d891a5e1bb6942503450a596a7a6ea3b29698891e50911f9d8772945d36b1)
(br 64 (br 88 (k 6 15 0x21691d45110cd26c693d851a24c72fc972549b2ee2e29a56d45112ee461a53585da44da16809e45d936568ad2ee4626e17291a6939764da16252a334c9b6690b515293691742d4f48d5b09) (k 5 12 0x3f936699ec30652bc860a968aca6d2248d22d51284c2c26cb544a1680c5c4451323)) (br 61 (br 88 (k 6 13 0x224a125429511425351e62e34e4685844c5d0bb09cc2cc8b2ed173fa6a445524ed37371462fcaf5294e4587322d2e4ed372908b1cca7285665d9371b) (br 141 (k 3 5 0xa926c455ae4d92ed3) (k 6 16 0x10b1fc548a904491650cee6e7f29d6611f548fe892bd462cda62528a9a68991a2e8595c2b92e539a64d5018ba46859cc44a5e4be02aca52538cb85a470d))) (br 133 (k 5 11 0x4d52326a91ca46531c29ca318d17398de1d8ae304cb8686ea2c9b28d8ea5) (br 139 (k 5 11 0x4cd2f47411237a8c7f2568a5d86f4d89b9b98eb1) (k 6 11 0x4ec6b22d4612e42cec6b59ac44481a6b3459968911f4ed664b9467f9787346c638ca8d91f52c6b91accaf0ca638e6a30895095a518febb589366f)))))))))))))
(br 100
(br 110
(br 133
(k 5 9 0x29e9ecbd175652748d152e26194f6a585a898258ac329)
(br 136
(k 6 9 0x162552525899e44adaaf9c42c586585732fc395dc9c24e522ec9f24d3b9984f963338b89128ca52c59e9b)
(br 132
(k 6 12 0xa926c9390f54a7415ea949a8693c7d15142529d443c915494a4194646d2928ca54da4e21e48946a920d7a63b3c94a2e26f4528d5231e4ebb)
(br 148
(br 77 (k 5 10 0x31d26a1cec20576589269f10a49996c30854e5524494a4998e57962cf) (k 6 15 0xaba6e615675c6a22bca347c611ac75454cf146b1bd9152ae4cac351af9c438982588ab351973b8cf2c69e9e891aeca35faa44e96247ccf6589f154392a57727))
(br 168
(br 152 (br 179 (k 3 6 0x1611452555b679869b) (k 6 13 0x65986712a4a2a6c4b98e4d8bb274b147e4e5cd656253d8aa969cd4c9bac218f2752d39a9eb430ccb38952515364f49ba9e8c26ea6acacaafa7649e5f3f1275792f41abe456eb35)) (k 4 7 0x24697a3aa32a65b4ccc7))
(br 172 (k 4 7 0x54a8460d8467af2b793949e7a99a2b31) (br 176 (k 5 6 0x26a93cc44d98e58b3c2633d2628dd6d3656caabb) (br 180 (k 4 6 0xa1a6ab13042fd3d54a864353731) (br 184 (k 5 7 0xb7b3d3d13a9ac7cd2aeb3345446c8ba6ef6a1a6b39) (br 152 (k 6 10 0x2eccf32c4e962a91526523e8acd543152bf16567962274c72cb454ee6654c9331e2a9b179175393068a4e8a9b792763a6b3d) (k 5 10 0x276c2ccd152af9109bc8952a1704bd866a864fa124e9ae044753b99a2ac1)))))))))))
(br 134
(br 173 (k 0 0 0x0) (br 95 (k 5 7 0x29d1f1465398c4c64e8fa9255252525298f848b6d4e5da6c21d175d94ea9) (k 6 11 0x939a73d23a97a4f0b183330a533ec2b8833d4a711046560ca5592c22a543490bb33c54936a734e7a2bcc32eeca2d260a6d731a73d9993394cc426ef647eda4a6be29b334a51f939a711)))
(br 83
(br 101 (k 6 13 0x97a8ab8862208e24aa9a88d2494a120e27da887d3088960cf49ca7aa48c1388c185952a115e33cbb4cd029e93d94869cbc44b3ce62227d2853a10469a251f31) (k 6 12 0x21cbb50c438aea1a364a53346ebe263531f66a4ed35319311f4954da4e930e26a8912949d9889b2a52a49c9b4487b35542db073204c711550a63350811cd169dd0c43d169f8f68dc9d272f))
(br 80 (br 95 (k 6 14 0x2ec4cd4949a2a1b47d5d89322d625512624e2e275b69b036d8e4091f5150c9b49d330bd98a12a49ab154984d1b562711334e946a9) (k 6 11 0x40b3d1527491a2b0b04793a1633d154daeca323647a9438af4a5a6a4da5a4b6c226e6288b04102af2629b4e8cf48d313e97aa9)) (br 74 (k 6 10 0xb0aaa2a4732d4e35144414a5a9524dcf672c12046995213b3d33d15ce8a934c633113a1269b588aa21c674dc43c5d764549b0ba3e9d44dac4e22c49d2964e1d4288be4ba7552bf) (br 152 (br 77 (k 5 9 0x5794a89274932ecb111249952589c425239a24822eccf1083aa250260840a24cf24ce2cb) (br 95 (k 6 11 0x1769a95248a749311725263a95264b863a4d46548498ca3d14a6d475627108aa8c9124cbd25ca52c4e22949d2c64e89) (k 5 8 0x5cc4cee67d13a698e3610c66995224c73454e33d0b52f4e22a89d9389d15c7323d614a5a689))) (k 6 12 0x1265f9c44e5492897e38d441c54a9f92e678829b24426e7230596294999f559a88d31a72f5144e6a3710c4410da5296a5e9c511162196a50ee9325c498f6a32c4e224d36bfa490289)))))))
(br 128
(br 109
(br 84
(br 141 (k 4 7 0xde21a5c571875f9428717ea70c3bda8737) (br 148 (k 5 11 0x28ad3a5ca759d1f14f574dc5397eaba6f334e49b93e54eaf0f) (br 155 (k 6 11 0x293314f4989335e69b45266306af2d14917f6527ca7a29315266648aaf3f29ab5aaf0f2f6aba6696a8739) (br 169 (k 4 9 0xabcc54f4fd3d4d4abacf3943c21ca7479032d) (br 78 (k 5 10 0x1451f51252967331864fcc4529671f23e9ca1f992629ca1f8b) (br 64 (k 5 10 0x267454ec5697f2d0d4aaf6527e8b315e5392729de649fa8687a5a9da738b) (k 6 10 0x61a1717262972224ca9d572ceab94e4ba2e45d5761e8a47d572450f4cf4e8f2224c9895c511264a547e648ba7650d3f4ee3f8b)))))))
(br 96
(br 89 (k 5 8 0x4b53943c4d4d62b9125dcdccb912568cf670e6478ae97) (br 95 (k 5 10 0x1591244688d4da6b3910e498ea3691a894a4bb312949aaaf11aad) (br 101 (k 5 9 0xf29b2344e53625e9e9e912a11429f27294912ad11fa2ac286a52af) (k 6 14 0x26b39265592724ccf446a168909f18e869a834d64894e51a4b51f85ab48691e8f88d35926157516e64192ea7a7e9bce48921a9688946a644de664de626ad65429b))))
(br 102 (k 6 13 0x2b49f294a7046d9c474fc5725d37598af5381753e67b4d0b56a243489b5998e26d5aa1139224794a55a5098e81) (br 106 (k 5 12 0x29c579665688d4e49b50afc455315695e59b0c2b49969adaa18f25b457d0d022a8fe85aecc7) (br 80 (k 6 11 0x9c9329e912bb2cccb31c9b1359c8d21fc8d44afc8fa6616c611cc8b21491469391e499388678d64eb1ccb2cd36ad) (br 78 (k 5 8 0x2ecaf9229aafc9ca6aa18c369859b0cc685936ad) (br 76 (k 4 8 0x2948961966698d31668d5d89b2ed8ead) (br 72 (k 5 12 0x3891abf29ccf31c1a599625694a47921689618af6797e26d8ead) (k 6 12 0x27294afcbb0d31c67294ab49c94a2ca34544fe4d8bb46906186d30495d9334dd154e55e4ba350b56a245d846ab512790bf31d9956479568c333c69a16ad5751295)))))))))
(br 103
(br 101
(br 96 (k 5 8 0x28a7322e8fa4e8f24e8fa5eafc6c295523c9279cc34bb94e2d92f2914b0f) (br 80 (k 4 8 0x4e559a2ade812929c927acc3459c6c8f) (br 84 (k 6 11 0x11b451053126a40a227d15f15cfa5517c3e92e889a48ba6c2ba524091ea52228684940ade12652af) (k 6 9 0x23446a2497194449e42249b569466195e59b7413c7b9c87b94846a174514c8fa3624cbc7f448f2b5))))
(br 89
(br 77 (k 6 11 0xbad2cd343d5f03f5895250cdc54943772be5d55f2be4e57f0e27094ded35b595eaf8a12be4e4703dcde1a479aa399dcc7) (br 86 (k 5 10 0x52d1b0bb46f2e2bcbe478a2ca4a98fc9c284b16a91e3988f1ce4f671992a49ec19228acdcc7) (br 176 (k 4 7 0x5da9495354cd13952986b111a5894a6e99a91) (br 158 (k 4 6 0x50d949a9a74914a5494258cb4a5976af) (k 6 11 0x56cbb46c49c34d531c2d52a49e1a4b6da46c338ef0d29c9ba1a29e36ad95c6192ad5cb92f43c94a732710a57a5a52a233729f9a46c8f91f2729f7689093549222732759d3729d1385)))))
(br 110
(k 6 10 0x45d3652a844492250a3ead09329576a914628e2250ac44f54256b1c4455f58b0c24d52434a350922af)
(br 83
(br 105 (k 4 5 0x9aa22b1222b510288a6aaf) (k 6 16 0x638d625d2c5a98263c6c13e65609aa4b91a4083f355625798e9b0974d9cc2bd367b08d1ae963d84495ac12448129536831825798f0b0a1445622785f1cd6a5798ea3))
(br 77 (br 86 (k 6 10 0x31c9745c514af93a629ad642466e6392e4393721c9758d240e706588b1cca2a69ce4cc9622049e47c8524caf489a72926e498412be4e2be2e4392ea9) (k 5 9 0xac86d9cb054928c668faa48eaa91aa44a7235692b10a956502869aaaf07e1590a4e582c7)) (br 86 (br 93 (k 5 10 0x46cff5f5443fd0c94cd4454ff2708fc1ada32c2c2bf1e2bc8749a6aa90ae93a2ed3) (br 141 (k 4 8 0x5f938ee4ba4c6b1ccd3) (br 133 (k 4 8 0x8f23e57a2e31e5a93a72c322ea3) (k 6 16 0x9745cb6b1a4c0b69304cd621b26b1dac73126832b6a32d6d32b66992c54986698a334ed78b08ba4eb656caf619a77b0961dcd5498764788f24e4ba2e93359272350650ca92354625c8f0eda74b)))) (k 5 8 0xb5294a931c63a8d0b13d548591e4418753d2254a19432a055ebb)))))))
(br 106
(br 89 (k 6 13 0x35cbf4f4ad11593a6c46cbbaf936c1a7cb394e0ee9b4f9ed775ac24ebea19373b2bea19294e64f2f09b4692a47c9b272acc9c93adb1144932c313ed3) (br 80 (k 5 9 0x22ebf31c6f18244a7c2fcc7a9ad69da5e9307b31c874da86a316a639830b) (br 95 (k 6 9 0x26ca310e8fb4c29c874dabe4fd5f93a4c4cd3fb4af22bcbb34d279cc5c4e64f2f11f5693a4d96a578e2c3) (br 107 (k 5 7 0x2bcc711aa19175664ebb25e8ba3e93c2c4f9264ab0ca3) (k 6 11 0x14909313b315a99a20cb5608c12d4d3205114f56289098ad4cd44962244652d58329182991439d9268f9174bd1fa6866a4c815667e0c33793e49a24b12728198824d123c932c32c4a4a72cd31e2aad)))))
(br 97
(br 84
(br 86 (k 5 7 0x934d493ace4ea6eb31995b66a49b0449a5224e1a468931d93a89) (br 93 (k 0 0 0x0) (br 89 (k 6 11 0x24c35ace4ba6e3b11b5c64e4a585b386f4d66e4909edac9dafc91445359b92e65d716153d9395cb392e9d) (k 6 10 0x13b1124b99496ca49d1170d26e93c6c2b860957a6d14ca112974e8972fe1a14a975dd278db2c32a368693a12f0d2751b65a6c4c62256d31b594a95))))
(br 96
(br 86 (k 5 10 0x652342d5264688d2466a52ca4949e45a8c723cf3592ae328a51e7328ace48da1a4691e89) (k 6 13 0x126b12229f1574eec2cba7ab9a94bb00fae38565cee4a95911b1144a7ab353c4993725e229da6c24eb6c453524d624f8b15d893a6b1124d5edd09925d66435364f95e23d4acb))
(br 88
(br 86 (k 5 9 0x18f491672d47c85a4e5f91a93252638469245723d1242d2f49e726f0629ccd46391ea5) (br 95 (k 5 8 0x24c604e246d7c4da3623d1b6d13394a7327236d31179c87335) (k 6 13 0x52ca4529221d88bb5cca9ba246bc6cc72743b92688849d5d3547caf445ba8f1123752652a22950ee8891e49a6c9c85731c8f3bb0a4d67a23c9d06d394d8970ec8f23512b3)))
(br 76
(br 90 (k 4 7 0x448d64e926b313a24966cb112ad) (br 82 (k 6 13 0xfeaf91c9d95f3743c5793a0c8a43f95e4e8cc9133248aa28894456a364d98e4e9e42ba1a2cd8e5b0bb2b9228691e4ea0c4799697) (k 5 10 0xb323e6594d312691047d244ba4eccb2beb226f152ce6a11edd19526ad)))
(br 60 (k 5 11 0x1dca513aad35c88ab2dd136519ae4a48f2355a4a9ba668949274466e57529114e8ca89) (br 56 (k 6 11 0x1ba1a8f64b93b5299a6914a5a965890bf5295b2909d6692a15c4891b0d11a490ba9d569112348f2756a252572d51b0de5a91a2893e8f2754a89) (br 52 (br 102 (k 4 6 0x4ed494a4276fab592742c8d5292689) (k 6 11 0xda599bac486334c8db4a520de8f4a51b43445da6b58c63b0ba9d24d12ad0ad17511acb1242c8db4a5211a37a3d0d0fe4895e5195c8a8f62fc8d2e92288a7512a5)) (br 68 (br 102 (k 4 6 0x8d2742e87249ab442cae8d8914793aa5) (k 6 12 0x3193e43959685892e8d3288438ba9128c724990d1051aad1d4579462bcbf2344891a6f4789ba76a1abe7f12257c9d0b2b8cb2bd3aa51a60f669ce4352b511478d7868d756c4dacd312488d2953ab5)) (k 4 5 0xad3345a99a5916a4e94a2955b29)))))))))
(br 79
(br 82 (br 84 (k 4 13 0x1c489128b651a1ecb2c49b23c83304b5) (br 68 (k 5 7 0x32ca726c51ac457a7665acc659025891ed713abb) (br 52 (k 5 9 0xc701fa6d423baecb3176b11423d8e64191631c8f2c5365db0491) (k 6 11 0x26d0b2e288942409637917632c9b13426cf2ad608c758923290c72cccb3cd645d997491822b4dd35cb328cb52ec285366bb1c6093a409466bb2cf339)))) (br 99 (k 2 2 0x28cbb) (k 6 16 0x13513b112360de989672946c9d136bba3f1e2a7424b5454a485ce6fa11e4d9ba94954a94083ca6c374ee4d94e8bb4ca988b344a936b508f26cdd25cb5498935989b2cca988b04bb)))
(br 76
(k 6 12 0x1424daecdd1164bab465acc4bcb364d96b5126438ad29cbb22c9328c43a6e162b62ec711e419364a93d4b47750b044488242c936096a254a72b4b3639a6b1)
(br 73
(br 88 (br 99 (k 4 7 0x12f07f5ae7294c9d170655392a478974fd430b) (k 6 15 0x1291cc8f66a9ca126c953746eabc09ba9b364e4b94eb3036a247766966d72d45989485a52a352722e3bc2c7f6baec1b5a12bd33939394a66a4d97d6fc3322ca1af88d2726bcd49b9d9392262ebf)) (br 84 (k 0 0 0x0) (br 68 (k 4 8 0x146bf2bcb335ccb2d4bb) (br 72 (k 5 8 0x2fcb329d0b2b46b95e59982639a45f9665a9825916a79) (br 60 (k 4 7 0x14c7720c9b25463b5c63a1a8da76a1) (k 6 12 0x7ba9a764d65e8592e1656a46ce4a2a3663af2ac9a45686a31ce20c8d329222389822345a92726d1742d8e392169dd65119c8c74348f21789306aba2a514ecd2a1))))))
(br 70
(br 82 (br 133 (k 5 12 0x4e48540aeca12a4ad2c4912d46b92e6593647b04cd) (k 6 12 0x4cd2946c732745f95a224732fd662cdae4587b6586f142bf21a2bb5d7660cbc5f982285964191651936871122a250aec9b5f96a099da68aaca4e9ca24a16598226d9b17)) (k 6 13 0xbb28c9127257d895b46696a51cbe2219a4497eb326cd3b589b5b4412466a2ed6ba99ec5d94669a1c446729ac5c5d922669830b))
(br 67 (br 88 (k 5 13 0x1363ba2e318f63991745a5ebf28c5aa2e85b4cc1146c7) (k 6 12 0x24e85ce497ca42fc832d67294b04659062c946a49c44e549659064da849109b608cb5a92e519ba5d89b639ae7909b52c6f6597e891531ec9b2457ea9)) (br 133 (br 82 (k 6 12 0x1022059650aeca90de5090645946af244b109ece59d6257517596b50a35795acd0cb1e4692a61a1ce522bc9732cae47b044b91e25d2f45c4b95c631bd161bcb15d94628536c7) (k 4 8 0x9493a40b35350956baecc11425d9aec7)) (br 139 (k 6 13 0x32c65a4f5326c4d98c5d9379b0a9275765791e4b90645854afccd3053621abf335467b0fe4d6724dc9d254dd54cbc0da7b18d7e66852a6ca91ed7631ca951856ad69aa2345585a6b1) (br 61 (br 169 (k 5 7 0x2a4a326d355ac5f97649d962fccd519574da942a5765a99a6593681) (k 6 11 0x4dcd759c6699660ddc9ceb439e244ed1249d7e6b89d25d962a5166084eaa47f5d84dd129a8febf1359baccbb35d472f166669ae459465d84ab5c9755d67698bf35c9d3345493abb28e5eb1)) (k 5 11 0x6691b49c8b52accb535cc71aebb32c5d99a6b99681)))))))))))))
(br 136
(br 110
(br 103 (k 5 9 0xbd16146c7634cce256de8bac4a8a362ce4e3887b2bcb14da6aa12669789b98a6a91) (br 88 (k 6 10 0x4e49ca628da6f3326a93a631f27e9993734ccd606735105754a66d45359c93799a6229e672fe4f29) (k 6 16 0xc74351b14a4257a24e6995e65a94a12f5131f132849429d0935f834c9b4d54a57b0c9f334c72cd3206d236123e8fe52a66895e90260ca428d4a27c412256126d424e98213657b0586bb)))
(br 107
(br 148 (k 4 5 0xa8a1b494d486a129d99b31) (br 143 (k 6 13 0x1ccd544d24a4d4448d5ba4a128da7ea143484a36546767f4c49889fa961ad314335131436a6c7ad727) (k 6 11 0x1124aa6b4915134d3546e923e83faa2892fd6108d4d6a349508a14d4d398a1a292989a6b1356cabb)))
(br 101
(br 148 (k 4 4 0x15d5f444983310bf549830d) (br 153 (k 6 11 0xa9284792652d152bccdca8ce44f9326daca61d354b14a4dd128684db3d3b4bd43491852fd5211ea92758b1536f448bf609a731) (k 6 12 0x1494342f4a55089b4aa1a9890da88bd48d31a589bd24955553184886b6ca521ac393c7c1fd4f1948926d422374908dd24fa4ea5aa11370d30a4da3f315490d4c582cf)))
(br 134
(br 95 (k 6 11 0xb6a9f3359494c7c94a5eafa4c2f31f52c5c3051f62c9d52ad694917232665da5226e98a2539127292ed82db0a9294d5449294e926c3) (k 6 13 0x49c549aa6098e14a54b0cdb354d344ca45849b2a497619a663a74a70891fc9d619a66d9ab1f2ec4d8e249d4f26cc2a9f3729d52cf))
(br 80 (br 95 (k 6 12 0x15552446d094d90917a52aab2f2933fa8a6a4264e13a98a92db54c7c2352d2756229b515bc2d1f52d47d4abb2724ed52336db4ee9333) (k 6 13 0x1524d83b98e48a6ca9b2961c6961c1af2cf099b086797644cbd35a4d44468e233cdb25d369a89333e4e33c93304cd234d554c7cd4b2e31c4fcde9333)) (br 152 (br 83 (k 4 5 0x7125445b2e8958454962bf) (br 74 (k 3 5 0x36ac49d2daa6c7ccf) (k 6 12 0x615612a4194bd94afc116bd5349d4b64e4a497699521826a9748faf49d145425334ed7b295fa24599222fd9a36ada968bb174bf4b4cf4a49d44a6c33cc32946197abf54859b34a92d45faf5227d))) (br 83 (k 3 5 0xd522d122c57f49) (br 74 (k 6 11 0x18f1f162cf2ec5466e6392f4905b54da8a352d588bb4e97d53446a123edb5278f8b12a666bf1aa4be9361) (k 5 9 0x9fa769bc7c58aec9bccca2a37291615b57d536ce08d54db57d5366e4bacc4b97725d669b)))))))))
(br 96
(br 148
(br 110 (k 6 12 0x40a473b09715eae931671f126af13e54962419262a57663966126ad264b12ccbb6b8932cd5ebd15732d1f25843a3c9721657434c7498892ecb12bc546a6ad91858702a2a62bd4eccb47e6ac3) (br 134 (k 6 16 0x3b8be479065397e2355a9326c29d5b0b1365f9fcbb0ad499125d93385b6c2965a2ef022955e6b89365b0c599365397ed519632cca47f323d94ecf) (br 86 (br 95 (k 4 6 0x3491a932ec18c8d49976b1176db) (k 6 10 0x47c564d68fd8452ab266d5418733455953c96b311869791a4f9265d8c34bd2324d6227cbb6dacc2f59db8aa69a89c92ea5b0961c28792d6620e50b49d352d67ad7)) (k 6 15 0x29c9eb2cd7196bd0ca6599a2bca9177a1a6e4b51f93952b39e93d42ec2197272a465cf6aa32d3632d4e468cd6351d0fe4e6165851f93cf5ae1633d36d7e89))))
(br 168 (br 156 (k 6 11 0x8123c53c35370cab99554093186dec555033b1b62fcdd478ca4090b29e1b57086b2d9e58ad4529866d8d63a8ad8590b27d4e5899ec72ae5dd6753d578697355e6f33) (k 6 10 0x5b45d4f51d19f0d08f436d62e89333c9f2f50219f535ed37436464dc81435b6890b1479029b8a586aa429ccfa9b1633e6e33d8f59)) (br 172 (k 6 9 0x4cd150d729e4e32d57a19533d06acf576354c79996f204c7142d58a93767cc49ca2add0919ae67cf4d55095b0b) (br 176 (k 6 10 0x6326dc522b6b36c8a8a536e4e5acdb33d15a1de535136a1a6b6927a36d6b31d2f8a99e2d73d36d5333e4e33e6a0c75165e93b5ca794f4b88e516e6cdb2e1739) (br 156 (br 133 (k 4 6 0x28463b2c5784bcf54365c3428aa52d67aad) (k 6 13 0x54a4c54c8ca52469da7e978a92aea2c9c9b9eaec9e82fe4f3d97a76a70a12c4a750e7b6f08136ca5548ddd98dd469174bf2e2fd37938db5ae873313d5bd96cf1baa1c546e95a8a99f35)) (k 6 11 0x67a2b3731d534349999e36cfe19f433886aa4c65e3c8123edb19f23938b12cca732d368928aa988929cb12773d33d1f4d853cb5574ee869ada4bc8ea44a7a4dcc3294d58f94e2cd6212e50b2d9ea9))))))
(br 132
(br 110
(br 97 (k 6 11 0x14b29252274cd2f4a35116130dc4411b12b6524a6729e929b09c45e9262b63e11ead25c9b27e164a89342d4a535612b53a9130a4e722b0a7a328ad14b612f4af30b022089ed45813891f4552299) (br 103 (k 6 11 0x710a34793b3131215e531dc412893960463cc4d222b2748eb2a117a21f314a5528117a4e4c20d623abd61388bd4093950a245e9362f5662755e91) (br 79 (k 4 5 0x2eccd31c2257685a52bd) (br 76 (k 5 7 0x1a6af2a4c72cc4e62a13b9ed45158f96112651b0254a0652bd) (k 6 10 0x34ccd44c7c44942bb0815851329151285766399b0b22a9ea521532321d7615263aee762ee2e4bd2349d3d4a616bd08fa265221745565294e57a8d14254922515394f51527b0b4a57a93)))))
(br 107
(br 106 (k 4 8 0xb090248962b6ab458d244a8aa318e22ee8731) (br 97 (k 6 10 0x10a49a46950712691a8911e42c99a48234d3a4ac702296b113a89266ae24c69a17231763e65ab45992224499568a4a7aad589613284e9268924662bd) (br 79 (k 4 7 0x142cd4f4c7112489629895a42d42bd) (br 76 (k 4 7 0x12959b4ccd0a12b6b69f86f2449359a46bd) (br 88 (k 6 10 0x2ec56cbb988d34d69234e7b2f1494dd29448d331d2a52cbb5094b2ecd356c8c5d8f6519a7170a4c8d155a57624d8e669a70b) (k 5 9 0x2a33d13a911262cd223cab424d13311124ea041767f8ba46978aa47d1546a16a1))))))
(br 101
(br 80 (k 6 10 0x48c6f14ea520442d7a8707126d4a931152cd235ea641fc7126e2a296169f136578989a432a055a1026924e875e88f52b3c50d278f94e67a16db) (br 76 (k 5 14 0x13d554a93349505293e61ab465b0adaaaa7ac083ca95812a52a6108915a95529c481) (br 64 (k 4 8 0xbd0faa91c4216a524c9f33d12ad1b695) (br 60 (k 4 7 0xbd27498b34952b47108f21e3fa7662a9) (k 6 12 0x274a95b4cda88611049d2a67aaaa2434d12ad152950cd3fa4e2a93623c3e90a56ca4254a29d54894a248f69cc41bc4d5745d1869d5293d13b310d24993ead5491542d9a71)))))
(br 86 (br 89 (br 80 (k 4 9 0x67936b119e5fa34a5264bd24c9f) (k 6 11 0x8fa929d9c44f915918c38f84bd250a4989759d3731e7627c9330d7ab109f24d62b0a644c9aa98aa42c5234a51f27422c831e4fe31952896191f1a646af4af6792691)) (k 6 14 0x9311a519a69127645d4441116454a769cc42267649a364e9a452894a2586711123491ab69aa52a042ae8ba4e768d83523d1630d1746da6b1127589a6bb1264597a51a84a9)) (br 83 (k 5 9 0x1c4a9244b11225494a6da6b310e663a849517a2c4812445897aa14987b23494b55b6bf) (br 80 (k 6 11 0xa52f51f9b8ce4de4eb3b3c53c9b6869298ac2cd0cf58b1c4993626ca4a35762748d2ec3d926b326d622c2c4c7c91c54b15e8469275e9524993b1f2edb6bf) (br 74 (k 6 13 0x5f8ee7f42c1748d5fa2424e2bce33d5f9a6236bf4d88dafcd331cda524714e51ab126426d7e5d98e9d11b23cbb2c49d5f9a6a916658a16d5) (br 152 (k 6 14 0x16d4f56113a1b4a527562b699abf14a6aa442a46d2756d2f6ce2bca9c7e4e2f4d34b8bd4ee6e14a4b95ebd17a9d252a9252cd3545eac4bb5fa24529522f4d55f9227d1624884eac4cd5f8fa9b) (k 6 12 0x598d23c8c254af4a512f36d3f4ed378f9234de2a5d96722a5f523a8cdc34e3e4ea2a975984e54d5fd4461099a89c45992652ac4698e254461274715fd867a4e42fc9958cf53689)))))))))
(br 148
(br 76
(k 6 12 0x1bb514f4911ae4767a4d94e35d351664496591a2b4961555584cd5685ad51a28b3348938eaf4d4ba21369348d35a28499a70248caf20a3ac30d28f95e49a6a91b35bab1)
(br 72
(k 6 11 0x19e3a91a698ad15a8ecc53d6194a30cd386accbd089619024391a24e4b90e896d89e99a8ea250d528ea53afc428bf26a3a3696166936539aa6b8d326a91926b32364596669afd5ab1)
(br 88
(br 110 (br 86 (k 6 10 0x19b6f2fc42f16afa6634cec9dd948a8712349bab889b2a4c06459184294ce8a34a62bd11bdb91b49f171f) (br 176 (k 4 7 0x8dcec599765f91293262bd14a49a6aaf) (br 156 (k 4 6 0x18155c57d9497a4ca28d299a3abd29e97aa33b) (br 196 (k 6 10 0x13b46c9194b8b1266797b5f28a93abc6d1319daca8f8bf23c9b52d5e5e9245c5a9605311a4e25494a0d135a2b029899a21) (k 6 10 0x2270648eaec323e8aacc55d86d718659b4c9e9666b97e44af457936cf23ec092630eae0f2c0ec57bc5))))) (br 86 (k 6 11 0x13a4091a53b4ca313ac331c469a6bb1764d5271269b1c48d329554c62a273230de52cbccf6989ed14694c57ab306b91a939d98656da68d8c305949a1d1623c8d34d76bf) (k 6 11 0x8ecf49ed855531e49a46528a59eacc2f49d5f8bf478b31b51d335133112629493598b3274cd98a6c4f5315fa9cc2aaa1086ab09aa135584d55eb3a8e9c6629c86997a490d4d54e67ad7)))
(br 64 (k 5 10 0x6dafc9897a5fab45690a388892fc49214ad5e93e214bb52b742b4a73759f0d) (br 152 (br 110 (k 3 4 0x65cad15abd13abf) (br 95 (k 5 9 0x7b23a66a1aa524e9994e4eaf45152743465448ea2ae329a65e9c4852b53ac3) (k 6 11 0x49c97e285d334c32b48535732294976994eb31a6376cf24c1bcb5abb0cbd5689b94f0f15a5a9a727c28a71a7275167acb))) (k 6 12 0x5ea24a71459ed54bf166aa97ead05746c655e9665fb743132d3351d30a66ab69210e49ab4a72cc499c49f196a52fe1a19f39214ad17e439c49327cda8088622097ea5aaaf5bb51))))))
(br 110 (k 6 9 0x4ccc49535155ab0da44bd174eed65464634d3b5295149ce44f9454dd536669a23d379c89cd145ed4f12a9) (br 107 (k 6 14 0x45457857474af9c95fbc8c4a24adb48ad6269226f39524ab512a23d98c28cc39d976a5d0c10abb11ea99ab89449512be732716b4094a9196952539a2b4d35) (br 86 (k 6 12 0x934ecd31129ca2c3faec1236714a91cdc9731e923c8d39c96725cc7b4acc5f97b137a764449d9496c8e92525231c94948cb249cd317ab39c8344597661) (br 83 (k 4 8 0x931268b1ec9b2a42859e9d9222452652a6ab3) (br 80 (k 5 7 0x14336ce45da749caf48909ba48853551226e72b3) (br 74 (k 6 11 0x2ecc734c619a64fa5c4d923a486396b2d1b44d9769d4767218996a72a68f53d3545a9b51227552bf) (br 77 (k 5 7 0x23e9ddaca54d43ba4c45cc32d8d24d55e14544c5c44c9d26bf) (k 6 12 0x185104691cca54f5612925293a24cd32949d9c952bf0bda29029b9aa1cc52a4737355668912614a61a24bd0ec91a58f64597630c8b2ed7e8f))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, true), (137, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2.main
