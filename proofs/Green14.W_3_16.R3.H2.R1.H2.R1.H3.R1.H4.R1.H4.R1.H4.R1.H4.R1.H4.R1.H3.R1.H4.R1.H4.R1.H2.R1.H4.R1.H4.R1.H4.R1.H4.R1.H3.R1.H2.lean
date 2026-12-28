import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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
    ClosedState 115 238 (0x2000042000000000000000000000000000, 0x6fffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000040800000000000000000000000000, 0x6fffba080000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 110
(br 132
(br 101 (br 94 (br 174 (k 4 7 0x12b2c2a9a9ea6913290b394a333d) (br 158 (k 5 10 0xa950636dbcbd334ac4490f549472954c4bd2b505294bb02c7) (k 7 15 0x14f5867ea1ca491a574914221eb4cbe52a1a6619561a4d34b8ad218e9953561b2d04a0a92a6e5494a92a08a52a4912869b8d099ca69aa8a322a683851335069a24df495a8250d41a6a43752825069b6d))) (br 82 (k 5 9 0x27545879198d8c34badca321e53acc4b94253922c7) (k 7 15 0x123195595321324399eb72cc8a288ba132b730cb334d042756e5392254831c9197a2e89a468fa74a1195322ed349e94262a327504ce1e9192eb728cb32253a0694e91e2147d4cadca354850533655f450532a7d7459533451d58b29))) (br 141 (k 7 12 0xb330c35d6e6998e61a6459a9ea193f50e3ea51ae59a8650e662e3655353f8fd0453e5e29f2fa0a8659d3f2cd4391a6650d898caba266d72cd439e8408c34d1a48929aa15c642bd062af69e33cc7b9966a185b966bd6b8298d717d3c61a8a6528a771525ea263f29) (k 7 15 0x17a2ecb331e9a152bdb08bd248bd4cc6793e7f14e4fb1d3229c9f334c52a4bb2e853966bd47c5e98e99338e233cb3314c7294993d8bb334c5428cf43c3354e8fb1d472f14a29a42a963e2571f4e8979dc4ea14a1a5f1f4c8c70a726e9aaea7a810854c94e4918e511855f53d9498e5909b25d023998e61132979a57a27ea1a5e95a331f5244651e4a57d5d4fa53af55223e95d4c7350d2f31d4527542b7)))
(br 137
(k 7 12 0x4b52b4bd4f45c56a0e96aec4a5195698a5d98226e8b1335747d2f15ac396b1c96a22d30569831730d8e5d90769c8415a52b1d3241f0e32d9e8fa9e9785ec85354662f3f15a60996a389bc44cb51dae2ec6731e5e31ccb8ba9f33)
(br 107
(br 162
(k 6 12 0x2c447ab247d2d564a15b88d65a0f4d12665d84a0a6a58dd42dcee0a54e9530f25c7f659265098e990999aa429eab29489945d62c1)
(br 141 (br 187 (k 5 9 0x12d595895f4c4a5b4d434a697abcc845854f52b12bea4246c6496b1297a3311) (br 182 (k 6 9 0x99d3434932b4cf44ce9ab2a430d09929d7ab2ad32d14d5766696c44444b1a4845a44c74cd794cd04a0a226698319) (br 89 (k 0 0 0x0) (br 192 (k 4 8 0x4f51147ca7a9aa4890d3d0f45e7b294b537) (br 197 (k 5 10 0x1210b741cbd376cda350d230a7cbd4351cc645cb5a2f2f50d0625d5d2ed8629aa7cbce630e4763) (k 7 14 0x132a725aa92849d14e2f48d29d424e8b154a44b7a5e45e1e678cf32c54adcb12ee9e4bd0f33f8e5058925a90af4b15f44ca7a96ca77a45d0712e5dd3f66a50c12c4a79491254a32cd2e6d1afeb3ade5cd3d59e5e8ba0e4bd41129c792354e92b2aaf3d4dc88a5333a7ea429ca5336524a5113369a535218692f41e5b9f22ea3a1e97897ca54943466d05194869f95)))))) (br 135 (k 6 11 0x8fa5290a5b4d25291a4253e7a96a6f5727a968b5d3d5994894ccd5b55ec263b2c4c8fe3c9826692a508cd25d6259c4425c735ad4b618c3252b72ce664f62f2f) (k 7 12 0x18283aec61b1c53d43a48acca523ab949284bd55cc79794f242566527f19c27d2f539825eb1d960cda7ab3294652f4de233318223d7753e6683d2c99899ad72f51c63c1ec631d33cf8c72ec4665e31d4183d8f2a31cbbc590747f0223c3c97650982c7436db2d))))
(br 102
(k 7 15 0x43512bc92d3c9528c88943479466b2a529abc8f254893306b2b105b996b095b4558d52aca33410a79799e87a2e0f2b72b4853046924c8da5e4295a60c7c8b94ecba78a91d4c12c52dc08a1952ad124294a95698a8115a5498ab10a931502449634d3068a10a4999656a046930456a8660ac6b32917953d6d6e599564f216e4e90a6598b4f2ecad0a72b55d4369eb12ba86d64aea3ec194a3311)
(br 97
(br 143
(k 6 10 0x25f1b26aa5a56a3c3c5185dd5d6e2c57560996132ce983292c5418d863d2e5e14b354354116467c62e15324098258ca4a0da69b45)
(br 99 (br 162 (k 3 5 0x4b494d2493274c1) (br 155 (k 0 0 0x0) (k 4 15 0x4865eabd0d7f17d595cc6b1dd5b26d2b45d0f))) (br 139 (k 4 7 0x9bc6c58b0452b2cad17a65a9c65982b7) (br 83 (k 0 0 0x0) (br 155 (k 4 6 0x8f2f4774bc348b63bd14888b64ccef59) (br 135 (k 6 15 0x12ea3294ad27c4badc2dccb94a3690a46a5a8aa394d32e7a99d3c27cb7a794f30a964ba6c59d73a2acc658cb17c9b2cd2f2b) (k 3 6 0xc9adf1b4cca3256bb)))))))
(k 6 11 0xa30e62b90251b2cb3099504a796a3e3b9422828ba5d96b712e50845a2e999cc99d2c976055a24d3325d4ec705d838a15b93329cb356946bb))))))
(br 105
(br 97
(br 75 (k 4 9 0xdf17d1b51c8f27d3729cb7) (br 145 (k 5 9 0x31c44cb756a9684a9f1f14f2e44f47aaa8fc3cc5) (br 173 (k 5 12 0x7717d2d1124fa8e05744b7d1e338bead05719d122fabd3723e89a6ec7314b7) (br 166 (br 98 (k 3 4 0x125592e4d9) (k 7 15 0x519ddbe5b8638a64f96f450ee8b96f4f56c7c27d5b130ad6f96e8321e6f96e244b91e4be91a3ca255a2e48d3652a8f06393e478523c91a895696e5f0668889ab735a51345424139b9ad2894b6aeafc4e3ea791f53e6e2f8568bebf9471f8b96ea7)) (k 0 0 0x0)))))
(br 132
(k 7 13 0x2dc9733c6f88f62d235ccac3367290a569289ca568929a92a73235cc7c5c8b96f9ab130cf48e3e89b146a88fd345f5c976534bb46e2e6298e31d2e5b8c52c4cd67a9c6aa4a44d4e4f857b54a346c9f8792b5fd1f5b92e46d9eb3)
(br 137
(br 111 (k 6 12 0xbb2544d5295dab4d514eb114e549064a95acd08fd150d4a54e275295497658b1410f4d5791647aee3da7ead91f1629acfd4e4b60eb9) (k 7 11 0x56dfc9cafe6722e679ec45d9e63daca794e8b98f572464b84cce5799f94f29d798f84cce4a71f59e8f13f5389fa9e2e48ca763b54315874ce7e53853cfd9e5e63f1117aa8a564ae728893f9a89acfd514e63221cb933646314b92cca7908638c7678fe991bc8b29c9bdae5b07))
(br 102
(br 89 (k 5 11 0x5897a88a532515f6b23e57a9c43d1f2be8b414cc3554e99ddc444a12be1e29d2567a0f59) (k 7 15 0x33d0f2dc95314b91424492a48d7262cac5b9be8304f95ea1678df2bcda918af27d12246448d2bb9aaad4a8df246b75c8cf48d8b1f04ba848920ccf5897a284875d92a2c511204cf568a35c8d52b4955556f0711220e44afab94dcb8c6d0d5884995e86ac475acaca2365cac6822d26d2249723e9695ecf94850cfc8fa2497143076a93f4dc9fc7c6ac1e22a7))
(br 162
(br 92 (k 7 15 0xdf46c29dbeb78df5da964ad73073a6c7f264b4a1c28d5bb8b1356d2ad9b4465554c9aa2bdbe8922e4186397c869128bad29fabc8bddc738f9ec23e62cb4a1a68afc7d174652b4dd3923e3b92650a729913269a09194b48ca5a50a666a22cc729cb7588a72ddab071258394e5de3e57a1eb3) (k 7 13 0x1bf2b67ae6ada9e7717c244932355a17c93238bb0d6cf3e84f92258b3cee2b46b4482655a54962cf4fc894ac7c15a99638fa5d9be8f08d1d5254449928d9e509626a93963a9c2654115244a8f251bca78fa1eb3))
(br 92 (br 150 (k 0 0 0x0) (br 177 (k 4 8 0x2dc6fa7e5b93f63a2f2b27ea727f07) (br 182 (k 5 9 0x27e91cacabae66cc1c58acc2a71f4ae7ead8df1bf0f45d1243e464853f4f60f4f) (br 187 (k 5 7 0x29d6b4cc83c5cdf12b9fab637d12919394d60f4f) (br 192 (k 6 13 0x589aa4f532a11dc508ee1bd5c8ba1e9336417e564794e59abc46d39a6ab629a3e95a5e97d5310c9e944899f8b3cf53f4e5358391f41e474f) (k 7 15 0x48d391a4854359fab926436ca6ca1c6c9cc87a5643cdf4794e59abc9e93f4dd1743d5b368df4dd0f22f1f4fd5b448bd5949fa434d5f53d8389fa96a3c7d0791d3c2445b1a437ab8a72cd5e499b22ca9ea6aabc1d5b5452143c8fb1f3f23e83c8e9f8b)))))) (k 5 10 0x3166b434a117c892542fc7c25d6e879be8f19ea7)))))))
(br 135
(br 107
(br 75
(k 7 14 0x1065995ed1ab72524ac11259aa5aa09255054d9ec8c30d099ea8aa09412cc3b74daf68d73a5aa71b2322534d54447d25614644790a4cb1ea4a6b3d848774672a2528dcf459d8519a0859e7a3ba336314b54962c32cc63c8e4b2f1539288f56586a097330e8b3708f5e986668bd294c36a92948c919868f6085e98261cf52551541187378d89a91b91aa4c1284a52bd974f)
(br 60
(k 7 14 0x24aa5a328da2e30b4d335258fd1452652b6c852323665a9e2a65c98ebed351b91a2292d044951a369254e89d1b6da424c350525a699b2f17330eb2445492868a30e9f370a7b2e5292a822c48929aa5306922c4a988ccc91a66a4aa6594731666094aa93368a14b45c58adaa745c09112e461ac4a5bbadb2d)
(br 55
(k 7 15 0xb11365495e8916e579ec2651131d5e19aaf315964190e575813347b5b9864d9532330a2c50ab789b2be9626d9a51449ac6a9a475719657e0d9954b044985170c872685121c99aa8d5152b9c0899c6d371ccc629b4562d8156652b307348d6e0e6b718d6248d375791b1cd66cf)
(br 80 (k 7 13 0x1cc830a52d8f6419232a4e6b733c4793a9b89d2188939a6c8b0b1319963b8e614d5b1cd16304a54db1c998893984cb5646af0a53058e31d36931124d92542499aa84d934afcb84dc94994270246d37266d53194ab3) (br 50 (k 6 11 0xd530c91304c518649ac414d9e608f6b7112a91524497208b608e244aa49d619361235490a66b04511ed6e2c4bd32d9e83) (br 45 (k 5 12 0x2dccf0e691abc8b30c930a92e5826a8cd2a47b5b9624793a23ca52dd964999e83) (br 40 (k 5 11 0x9d254c5334a51c4c1204b12246188f22d0a3089d398b324ca5c0845b0ccfa599a83) (br 35 (k 5 10 0x731fc42a9666b045990e619369d22c679866296e5994a589822bd128d) (br 30 (k 5 10 0x9d1b447a96d5a36670b7305173390c5499a7f11e4e9cc5b99e8b15238ab260902589128d) (br 25 (k 5 9 0x23c4796f1b58c43152ae8c2668867f22c679cc33cc1578c133d6e274af5994a8d) (k 7 14 0x731fc852a4cd13a2cd523f8e645d045167ab68a63b9372d14a4c96667c6423d522ccb723cc32788f24c56274a92cc6e2ccc3314b10f6b716691a9e44aa4e61dd190db4f224fe0e6b730c934586ad745524649a055e8d1324d9625b88f54a3630ca5a6c8f2792353c6e13c862744346cfe2dc9b23ce633d1610920d845894a7714a60a6c60c642bd8236d3c893151a29)))))))))))
(br 132
(br 101 (br 80 (k 5 8 0x811a4a68da428fa66a9425cdf9e8faae98a990c725d3223f1ba6a4abd) (br 55 (k 4 10 0x3a8faa917469264d925236b1462ab2cd19ad5) (br 60 (k 5 8 0x59a643eaa44c98a40b64408fab91665cb544d53a5551f2cc6da6a948ca4acd) (br 153 (k 0 0 0x0) (br 50 (k 4 8 0x1235491ec331c4c93a18a9733d52bd2bcb9) (k 7 15 0x515491733d28aa49294d67b5504798e913652e33c3598a59a5c2a45c3e37cb3a365ba2e4098e97198974d529174691525caf453410bd3352f1916e6f99e2dcc722461aa4c518abd2bc6a97ab34b8f45290a63946579414657a12f4146532315b25c91c6793e5b8a3232a510227512bd334c54b9446f99e4f8c516e736cda364c62dcc3310d2328caf30d2e5b)))))) (k 7 12 0xb91b25785ca8b2f37d2550cac516529f8d591a4a9592b50c7c50ac247d7356e9a2e5be9b16e6f8a2cbd61494df95867c94df4d93f24b238fb1425d3a5c8d92e44b91abd23f4d478cf25d461dc25d86cfd9d8b5fd738d89592b5e99a972bdaa4bd251475712b4bd474cc8e1cc9b20f2e6cd5721c9b3bdcca49b25e8d5469437f27e94a4a95c7d6eb3))
(br 102
(br 177
(k 6 11 0x11737c4b8c12f4a55b9336fd3c4192e3e94f5053345c6116254982df5092916e831dd8a5ccac37ace3b85794b291aaa38fc5794a750fabd4b8a125c6f638419ec5112291886618de972956ecb)
(br 182
(k 6 13 0x69464895796e2dd7a60b2c609128ca6c354a53c8a53563246512ad0898d8a5a28972ddaa4eaccc51aa3a97ab9)
(br 167
(k 6 10 0x5192e61a0c61ae691a669b0a1b2aaf2b1414393e578a55b9413ba8f1f12e51d172dd864a5414f70651ee625d674f52b51e469fa66cb)
(br 187 (k 5 10 0x88da46ade4b90c1caa2252c6445cc3959064d97219f2530d335991165d64bd) (br 192 (k 6 10 0x284772e49b28e9fb2c4ad3d92986b32225c54d4a422ac5119289b2532b32dbe4dc6aaccc561a2f45) (br 197 (k 6 15 0x16555caf27f110a59ea7e88a82cb08f8ce5b92e9ba578341936c9ae664d693158624b1f2229ba9858a229bc949bb0d6745) (br 202 (k 6 10 0x2cca1484a3a8325554a0d9494a335d0a1958ee305192863e4d8609871f4ad8a142731871b15e9d35566295575c4d52848db05962c57345) (br 207 (k 5 6 0x1972517395a6f5d59445e5632cb3b389fc466e5054d33c5bca63f45) (br 212 (k 6 15 0x5e44dd4192aba9eacab32caa10c79b9625c966659876708c9523cab489284b98fa6e495335999622eb1234a54d84bacd1f5785baccad3158745) (br 217 (k 6 8 0x61a0c9bae695a6c6fa4aa09871f1719291ba08af61accb9a3eadb2c509724d9334f54165846aab255056759) (k 7 15 0x4dd232cccb5fd1f25641a3e354b9598a5e4c832cd7354d332569b967594d91f2cc999be8ba6cbe47c59aa699a469b39f1c45c7d509174b93732d1f37abc449063e92b4deb24a936304a52cd235698a4ad37e3b0c5c9662847d554b34d86f578a0b2d87bd)))))))))))
(br 97
(br 177 (k 6 12 0x16e6f073479e656ad16e4ba0c1b28f17d2ec509762a6c11e3ea94c514a44af49b14a9d09d628613eaa44a4faaa91eaf4b84e9526aa5c47a956ecb) (br 172 (k 6 11 0x15e8f20c9b15f371822b4d58889b4ac5120c6f6c9261bd5eb31662bca3275aa0fa4da32970da792354a11a9737d8256b2c2dd96505b2b9) (br 182 (k 5 9 0x97266cb26ca6dccb4a4296a6b1f29b2b246608bca5d172dd964d96f52cdf1bd722bb2325d8b4f) (br 187 (k 5 12 0x8f26c31a9a8da2eafb0699b2cafc7d571626aa9b2b0735754b479be52d5e26a95b2c9526d2f4f) (br 192 (k 6 10 0x4b4c1a57691798f9119ba574d2578519652ee64d88d4d52d8fe4c49a7a5e9172dc9ea8f235cd83658b94d94d48cb75698b4f) (k 7 12 0x65c39a8e4bd9ca3aae25ececb26c63859e0d73ab88321cc7a5a8f1f0a925caf5998a52d73372d219621947674dd6b55e9b2b14a2dca5918514b23ea5c4795f1714ab765860adca952c65b7d7225c43a8e5b92f2362d3c64ca92bd6637d8232c952cc9b4ad2e2a4c11be54a94554c51f5964a93697a7e545992f4aed232c9b47f262949726a56972c11493663688c8e9f8b))))))
(br 92 (br 167 (k 6 14 0x51c8b8fa8c609b29f0eea3a2ecb02c48f1fd0a832854a296de548b9996734fc4f28982b723eb9aae65b7c39952a5942af) (br 177 (k 5 7 0xbccacabd1441dcd67252c9b02b79be106df2a68acb) (k 7 15 0x32cb356424e3e9b966366b28716665ab25f07313cdf2a68b951168b8de329064d53d2754215acb366b22b4306de6f95345caa6c4b49318e6fc7c5bb2e8b9f25a42a9654abc9eb1a56b26b79be2a51737e8b8b19657b46c98a520ee62bd2637d6ba996626e59d342864a6fcf46fab6b3810df6aa6a0adc0c956b45d33167935bd4b37eb37729abe902528df6aa82326b79becb1beb7caca0aceb36d))) (k 7 13 0x6a8d5468aaa8eb99cd2ecb2f46a8a34dd82a10a5a3eaf60895a36a123c4ad42af47d8e2bd9e5989712ec12a4b1a66b72cc2b6bac094a608b35499329e7345d2eaf15257a4596304a918258abcb72cc9994652b2c2854ac74dd14c5))))))
(br 140
(br 75
(br 107 (k 7 12 0x53c48c91d0e9ec9a8e3548f5bd374a65e83d2c539525299a2a582619454bd4f57d8ca2aa69ba5241daa47aecb78de4fa6e2e2949344857a94a0537a789eaab4f42541979231cd2f67c6c3548f5e98230d4a4d8c344c935393ec7) (br 132 (k 6 14 0x18e6795ebd17aa5244a9334978cd63a2e6fb2c65a6c9513d529524e5255e99aa10c745d7a66b14b3) (k 7 15 0x14f0ad6c927171434118e8bb2ca70df4ae8a9b8c6b996364ce691926af2cc182549143988911504ba4a5593a9114697a5286fa24691c479166c16ab3425e47a6ec717a49c5d4e37d1b2dd1765966c325e4dc8115e61a3d76b18399029961c6f53ca2a6ea72bd2f15947a6e32cd9a2c5e7e0cb9aab288cfc65a0e6f14e8ba3c9f1438bb3c9fa5b2f30d8e18e9926a8d205116f8df5165313)))
(br 65
(br 111 (k 5 11 0x142d519729505591aa4699688a82cd0bb5866a5c902889aa94c4c3691267c243055a5b98ac3) (br 141 (k 6 8 0x26ea7adc5ba6f3f10958d4f5bcbc528f659a7ea72865de6eb3a46655095065e3046d2d2a51413fc8d77a7b5c14ea5504d5a28a932cb327dae2f59b07) (br 159 (k 6 12 0xa733cb71595c8b93559a33e12a316e4793e538dc334bb5b99e4f90c5399e4f93c5c8d584a265b19c889aa658b94263e97a2e2ee0e4f9cc538a52556e67a2e7f) (br 165 (k 6 15 0x61b5c7723ca733c5699a5e9b220f453670ebb0d75d9664d93f6f1ae4394e4f8dc33d76431862d291b5d0733d764f14e4998641d3e6796c335095d986670bb26dae6793e7309f5657227d0766a12a3) (k 6 15 0x45c4dd531fd4f6b94e54d376781ddae8ba0f451af5d5448bc852d426de53d2f29c5c9af6f28a899875d545094b70e6152327296a8b07b1aec9f)))))
(br 60
(br 150 (k 6 10 0x28a6b987112046ba3489ac6b6a8a61a6435d32b194e5c96361a2651652a51075cd2f4de265c98735) (br 102 (k 6 12 0xeacb2948d3545290b4114594c7cb8abaa0a84b0ab241cdf31ca1ae894d171ac2863a6745be8a9216eab68df31e4b11) (br 174 (k 5 9 0xad364c529cb328a9caca40856b1d3337e2294c4c4a5415498a50b5caca6a509b309) (k 7 15 0x28c71304958cad54a48dc44889aa354d9244c16d495316fa354d9316aa9aa4a35d092975a8d0b33049e14ad72e5766f8aca82a51a453a65113e8214faa5444c12b2b88eab91e941444c126891304d946db46a845e3ea7a7e5b94e28d1729d9e29d3f45528c148cb36193f4ccdf2426fd9626ad))))
(br 148
(k 0 0 0x0)
(br 55
(k 7 12 0x1b45c98a56a646915aae98b410ada0a5a810ad1f6262146d315af110df9e96f37efa56b5451537ca945be8cf228936aa82cd11e27e83d1461a3d379aa3640860a64952b4cd6a884b3d3f152b341e8237c83a266b95e871af5f15eb89d4304c56b95a57a66228d)
(br 50
(br 80 (k 7 14 0x305254e43e9722e65a5b4b94b4da628bb2bd5ab8a646ba1254c41d8256a734527f379aa348115a4e5252b51a9a8ad4cd041770748ccf305ae494c1669394fd338989ece433e6a9949612bd18e33cc72f62633c6908abea7c93234bd6689bc6caf12f60a47336bc442b265cf56d134bd5c891a0f551273d5659a225076b93f37c3066a91c8460cce26d5) (k 6 13 0x3555e48926668cf304895493ed71ae9b2548399a6aa9c2f532409b260b1467911a28af4ccdf89986ad))
(br 45
(br 80 (br 106 (k 4 10 0x6ba26a2cf58d1bf7d16e8d2b4bd1235c55ecd) (br 136 (k 4 6 0xc726e5d98ed726e6798eaf2a663a36cd) (br 94 (k 6 10 0x8da6ea59763058ed71654f67246d3292c2414f3948465c258e4597129cb94de7e99c4c65982b8a82cd) (br 154 (k 5 9 0x314af1f5090dab928a9b972a50c54c9a44b572a9a6e751074fccfa2a6e8d) (br 160 (k 3 6 0x1452da9ec24d72e4cd) (br 184 (k 0 0 0x0) (k 6 15 0xaf27ab94249e91a56adaaa82bcbb1e9833d1347d23489ab52db2a945165a56ab39509695b6552e24639768dab37d))))))) (k 6 10 0x2bcd515e61a26ad15e15e4fab62684a3c61a5467a0e2bcc3448e230d3248a9c29e2666986c514b4794b9b88929daa29cd529636d7))
(br 40
(br 80 (br 155 (k 5 9 0x15e489734522252ae26a97acd246a9a674f27a9aa5ad71119fa6713) (br 145 (k 4 5 0x6ab349aa4ad744c5ea6b09) (br 165 (k 5 9 0x2944f57263cd4bd1ae5c99b7128a8daa7591ae4959aa2b5511) (br 175 (k 7 13 0x2b5415c5952828d5f47527abea5aa5236424cd63913b8af4668816b95389c4429cb399a7e8d9be63b544cae20ab2a46afa3a94a888c72457a2bd3f46cc737daa0b1323491a3aafa528d754d1388884b1d7a46cdf31daa47) (k 7 13 0x5645e9aec728a8154ca0ae2a28eaaca231b17ab927e8d98e6fb5433d8e4ad7633dbe2966633e3650c63c6d634ccbb19ea3a3eaf22629a8699b7c8e17ab954c40a225eb1c639bed5047298c659c6c1656d0720e53a3ea7af5711d5172cccf093638c733d1f579766f91c3f73))))) (k 7 12 0x264d954c83912609b2d514a62a0429502a993337daa295098ddcc8f28aa98a540a36224d923e90a7f451bf256ad7ca094aaca229a9ab4b0d7a99024963635d076ac8c445413668a92a5a5151335e6b37))
(br 35
(br 80
(br 111 (k 4 4 0x2645ccd5110f644a0ed5) (br 155 (k 5 8 0x9f57973451aa5eb34a9a674f26663b5c9fa6713) (br 165 (k 4 6 0xa31cc5d9464f4fc6bb1c6399eaf) (br 145 (k 4 6 0x90b1d6319e63c6ca0a12a7cfd33) (br 185 (k 5 7 0x2a6bdac6c7172bb23e97c6c53d2f6b96e63a2f33) (br 205 (k 5 11 0xc75158b35499c6c15a991a5111aebd63885408752f5720eabd446364fd1b4cdab87) (br 215 (k 5 8 0x2222b532c717242a0467d4c99b5467c6c999534b67e4b6375f) (k 7 15 0x2ecd52c6c71aaa2aa73f1ae9f98e8bccc67c6c8f8cf15a991a51112f89a126baf58e0e6c72bc8b28da527f5d21502a99351347d4b4cd2f5722be3aaf5118d88bcfd1b1ae53a57336ae1c58d8e99884b1e7e2ce3631d7b1cc8b28caf58c839af1b22f332ef0fc3))))))))
(k 5 12 0x57936bd2b422ca35e98a56a649aabe8894a9baa647a366ab045e95a5298a8115ad9))
(br 30
(br 80 (br 155 (k 5 8 0xd557973451734f334a28bd5066663b5c639769fa6713) (k 7 15 0x60966ada0e991d463af51733c565111268a40972a98a747d074fcdf6aa3613f31d0d3354c5324d8e2bca733c84b1c3058e99b5c662bc8b9af3337cbb46c318a643926c705d7c2ccbb354c5a28bd4b5722f59a1ab6519f35565416b92537e1211ebb166af10a57b1c66a8c174b0bb25e8fb1caf6b9254f59a8994156407363916a5ce4bbb2af5254d61323)) (k 6 12 0x46c8113f2136f5151ea9959444bd40a362b4cd6ad7c6b8d78daa63668a35ce6445026ad2c41ea6408d78d9076ac8c3549ba298a61933515ae4fd338999b37))
(br 25
(br 70 (k 7 15 0x4ce834554c839be811ae839bed546c6b9aa33e8aa98d741ca5314c3408d7398df8dd2c478e6595aaa9a3635c73334d554d1ba5ebc41d8b1af6f4790241cd76aa363556f514cf204731af1ba5e6c6a99e1aad741ca737ccfafaa68d86d295038719e2dd0737daaa9917408549965994ad737e377315e19abd5b99f2328aac99a529864cdae22d3f4ce2737) (br 155 (k 5 9 0x1253555e5cd1429d175158e9fa671323663b5ccd) (br 145 (k 5 10 0x27e92af61266b1c5d9964d966d718eaf17a56adccf) (br 185 (k 5 13 0x23e278be4db1ccb2cc63aec63a9c63ae28badc6aa8a63abc60b7ccf) (k 7 15 0xbd2e45697ad546c639be57966679ae5387c6a9095eda46694b2d11f4cd4f4d8df2bccfd18d546cacb1e8633eb659d2c28339596865994745d0733eb641ccf17aa729699b5c66a12c746ebfc314f4d909a1ab65986fb55531ae84b1d1bafebca1946399269996667884b1caca83452e45697ad546cb3afe6c26517579be678a1a66c754c5eae4579bed546ebf87)))))
(br 20
(k 6 12 0x16f51449205532669f9bed546c6195a62966283455a4914cdaf4b2a68d9aa204599af1b54cd5a5e1c2068a52cdf6aaa635e37730bb30e8a6299a3169e4fd33899695ddaf370cf41e364d66e2ddab23)
(br 15
(br 70
(br 155 (k 5 9 0x41e823362235ccd6aa6b452de49636a8a669fd648da7e99d3c99a7f13) (br 145 (k 4 6 0x20f5315c8120f1b09b295ae5ba0ed5) (br 185 (k 4 8 0x999be40d14491be37e96d554c849af1b) (br 195 (k 5 7 0x2cb45125531bed546c8890241cd78d8d76aaa74b) (br 205 (k 5 8 0x2669fd8488ab34520e9fb551b0bb204571ce8a41daa35e374b) (k 6 15 0x2669fd8447e22caafa52acaac9034554c999be9fb54849871b186669415651115c81a28b32b4cd6a8d71ae61ace36a9d2cb19be2ce669fa3647d5b41e97c3296a99654d5aa35e37af))))))
(br 155 (k 4 6 0x27b453345699b592674f18e9fa6713) (br 185 (k 5 7 0xb9354b1a6649b1d5317284c6c4d9263189b399674b) (br 195 (k 5 10 0x204bd2231b1aec7355530c12b57a4cae2a0981ac91b888bd2b5ab5f) (k 7 15 0x889b55d0c76ba12bd4b4ad0bd6ab344f57d52a82ae852d151356a5a8899a334ad6a91b2ec84b1c735ed7cad8d783a3e5051135449612898e6bdaff0c668b36b8cd848bd13452a22cd2b565292b2cf488cb6bfaf2ca33682ac91b888ad2f5aa1aa26ca62bcc74319aa324c734cc39ace979b)))))
(br 145 (k 6 13 0x4793e5b93f58d8752d334db1c21aeca3132af0c72ecaf6b99a53e260cd34a4a4caf6120124a354c22f55d2b5328485441ea64094f19d2f4fccf41e362dd076a9654d66e8d) (br 155 (k 6 15 0x4cd5d89972ac99a6bb1d1b2ec4fe26b9a66af2cca3236acafab8a829a9aaae95a6697a1515e8d834902d52651127f352b69fa0f41a296f46d334feb25cd834fd3354cc3a793f4ce268d) (k 5 8 0x6b8d740d8440d155315a6bb54619af1b11e519aa6f8d523d5e514cd35d8ea1))))))))))))))))
(br 145
(br 65
(br 107 (k 7 13 0x4dd09484618bb41d255067241e5a84d5c9b08fab92155e5e354bb2929ec869f632424bd074b88f33c9f30cb621b2f47cce53d1f39d2c9b8b4971616af41484a0abb2952c52e834931a90ad33d122abcde9e65d3d2929ea234f14f566af41292a5a829cc265f1b) (k 6 14 0x66a1259c6cbb4fc30ca5336365d8cd9fcdc146b71cd6f84916a597661828d6e4391e2d8e65dcfd4ba7c7d1329e92a1a9b939494cb4be1289b3c1214f5731ba7a2707))
(br 70
(k 7 13 0x2668d966c3334659668494a668495aacb2cc59a750d4dd5f2f030e72af4fe26a78d5848629666ac254f5bc7c46d9a46e1289b3c3b912b195e4d89ca22d529f533265dc34bbcde66a585796e5db558b2675384a5a5cc89296b1cbd7759cc2d1d3714955622848973354ba098163e4b4f8db5ca78bf93ea7c6c505398da6b53355ae4b62707)
(br 60
(br 80 (k 6 15 0x31d0747c484fa2647d3693a294b996b5c18e4f99e54ab5025894a41daacd15d11f4bd8e5d902a9a1b2d4c95d45856a667e90a9f130da668b72c469a0a6a5293309) (k 4 8 0x31d3733d0706923711215625291b59952d7))
(br 55 (k 7 15 0x15f2f19acf31c186b127cb3274c53b9092655d44a7a4d91b2ed512bd4b4869e46e6ed716666a27070b727c8f4dcc741d1f5c9255055d2427d1aa9d31e6d107889632d6b9111a48388a67ac463b559a5741f6bb3f4854f8986799a36d3418f4d33d6234d04978d3350faaea6612a1) (br 50 (k 7 13 0x19709334c32dcaf41c9b2545493e57b462bd2152e9e2bce62bd768985495f093185893b2f1fc8f53c9f61b5c89ab45ba0e27e4bccb99abe9e25a5e8da99244319767d0a947976610b12e58e536b892a72bd0c34d5649fc44d52c59a574c3a1b5714c5e9955b559ae9b33948447eba90a2d4f898b126435e5e9284ca4ac78f92567af612a1) (br 45 (k 7 15 0x30d625293a489dca7a5617a0e41cd63b94661b2c30d4f425ae8915e15309184636ba3c9522695a0e3b986c52b44dc9f41cc747d7232d1f4cd9a4954f225332667d236a598e536b83ea7f5d09f4c94caea428b53e2623f7d33c448ee47d3f95b1c4ad8f8b54c2c4bd6bc6e12a1) (br 40 (k 7 13 0xcf28cc741c58a4a1dd8646d5152e9e1de122c49f2bd12d7212950ee83b144e9ae9ba7e5ba0eb322cad19e53d7247c65b1d076693353cc2a0ea7c946394dae15e8f99f391f456a569ecfd4f8986b8a60ed3c2766a8929a535254d57a3e9dc19f2f9acae12a1) (br 35 (k 7 13 0x30c8b4954f1130948435cb731d863e844cbd2b51d2984917694fc46d096b909599094fd97551ae5998a6695a589b3411af2d23e5054f47d724cc9eaba54d1b968bb5ea64398c67d14dae0c3251aa7d22d336693f534c5cb496a7f5d14caea428b53e260cb979ae9fb1c3ba9e4dae4a7c6e12a1) (br 30 (k 7 14 0x10930cb7196af2cc1dc89abaf61375753cfe4bccf53e4226d8ed729e8999b0727e20e8fd3d721ab33494999729ea4253cda4f55326e5a9923696a427d08f26d8e536b88b1f488c95336686392e6cce44f47d6399e29cfc4e58e8b53e261356392ebd17a4e8fab70e23d90a29a40af4b91f5332f12f6395e99b2c9ac949796e63c6e12a1) (br 80 (k 7 14 0x266c724ab741c4860e8f93357d3c58d1656563a0a9e99b344b6661026ab0a9ece52d4ce4a44452a8288c6c88cb5213e94f6353d1764baf4909f44dcb5321fc4ca4aa0a66c729b5c0b983a3f2d2daaca5b5d4c83ed767e31c732996d9088fd752145a9f1323644c89a573f22665cbd8e1dc29d3c4ca249b6b89fc6cc76784cd045185caa7654caf43b98552d3f9cd35494963f09) (k 6 12 0x1214944a5ae5998b091296ba6e6395ec322c6b99a4948b9c853dae5b98ec322e429f9474fe135514f6b99a5b67251c59a572f8494f9fd049495d495416b92f61a272d)))))))))))
(br 150
(br 80
(br 137 (br 153 (k 3 5 0xdf4fc9f8dec74dcd7) (k 7 15 0x10732c31c53cfe0e3b8cf959a34d873095cdd734cb1ca6514c2444de4d5113e93747d17792aea6a2231d3783d7467ac661c3e94f3719e6f107458e77363dac242b95153231ccf334bb2bcad2dea9a8a56d34254ada6df54a334b914a6695f5ca8b4d5895b47d3f4be6a54d3f4be22df)) (br 107 (k 7 14 0x52aba994953329c92a22b792f8daa76325e9ba2290a3fa911f4d897838a79f1474cd8e5caa68fa6f9527a839362370726ec78b12f8da3e5364b8126646ee624ab931cee595419e9376d0b1304a57253d4cb52b48b1295721828d54a9345) (br 177 (k 5 10 0x283795a549092b1d0d54e72295a95e4f254b34b9a863b91e5cd4e95abc52ae2a09629a99ab9) (br 162 (br 136 (k 3 5 0xaf725991e499) (k 7 15 0x6da6ae4ad0d9a6a6445282511a47523456a425344d5ccd44c9255ca924d95ab12446656b364b6de48fa3695d05354cb3a05a4aa64b911f4ae8299a42d95a69a195bc9b2a4a65331334d60a94468a2349725894acd)) (k 3 4 0x8dce4889e4b9)))))
(br 92
(k 0 0 0x0)
(br 65
(k 6 11 0x196539662a4794a59a489374520e335be4dd8c515be4bca7b1b0c29e7e2b4a76fc4c574c35d8531947741e3650d4b4dd1b41c529524bf2e9ea0e8f1cd2ed7)
(br 60
(k 7 10 0x2448d5a458a22949414cca725d4b4514e1229766d8c4be8a5392e639be31ec6c31764588f1cd0d6fa6618e67a9c8b19f5d14e54b7cc34bc4c4454d44c88906c23ba0e4d861936b129c9f2cca52a52ed7)
(br 55 (k 6 10 0x972cca72c46797631caf33c5895edf4bc4c23552588a9a08d294b3437cc74bb0c6299a2cd528391332d6350d4b46ca0a4b2f41d2ed7) (br 50 (k 7 11 0x2b4a925ca72c445a662a5be5748b19ea70991a55a1fd5258b7d2f13162249822c4bd0fa4aa35523486f99f134de52cd062b7caf29d3731d2e2b49560b0c2c4bd665a94ca7244c4792ac119e5f41d524a458a6457a4423d132d87d04e8a30d223faa52ed7) (br 45 (k 6 13 0x25c9529c6590d53862b7c8b0a54ca1a588ae48a9d2f13089b2d2e25d1eb192a53abc5492a5395a348df4de52cd0264a363a9c953152ec3023c5f2094a4aaa4594e6c2838ee1ccc723c7741d2ed7) (br 40 (k 6 12 0x2526192a2954e628b329d5f4514d4d5734369240a726c867d746598adf30d2f13139b08ee838b1494c14f5074bb5c9c8c120652cd) (br 35 (k 6 13 0x2bca731c6c8b3608a092a9729cb352962364974d8d95252961d14619b25e89f2ed8a2648d254c52c54e59c4c25e3f93ec71cd2e25d62d70813067220652cd) (br 30 (k 6 9 0x8115e6199a6bd7c2a5ae66d2c22d338994a6199a6bcdc5295d18e6098adf898df4dcc7618a91a59a264c12a5ae97) (br 25 (k 7 11 0x19f132bcc3334d717686aa640a37730d7a2a363661a2b903870992a5396b99b4b0a75796e529866696126daf3713253853aa5291a56d6689358d5e37cc76188399e33d8ea722d5d14e4096254b7cc389861aa689a3c3b9370d1cc4d94e97b1dae97) (k 7 14 0xaf30ccd35c37ccf41e8a21a99164692a5396b99b4b06b1dc8f4c94e4a4695b59a37ccf57811f53ab95f958c79fb7c6f94f0727ecf0c56fcbe2614eaf11e4a936df31d8623ca0b2a92cbd732834718a30d627726c8d91f076ba5c4ba7a23446aa4491646926b990d36936549a28619166b94eaf14ebb14ec714f3f4ce2737))))))))))))
(br 80
(br 165
(k 7 14 0x5155d435110cd2bcb99c84cd15ae4e6124369e53e7f1f13f8bcd53d1725159a6b8cd35e37254cc4bd1747d7224a88a6a97856a73431ce2f454fd33579172225ec942c4693564a5ee048bddd3366899a5e8fce5254f5ae5cd834ce9f37)
(br 170
(k 6 14 0x19e4b94ac2a0ea8d3c92a6b5923f3f1078f90797a2e9f8b341e4a88d1453d3f8fa2e9ea6b0927e59ccc8f9536391747ede5152f44eae1ab135154347d119f8cd2e4d753e3646d2553d1399cdd21)
(br 175
(k 6 15 0x14528b6f31c50e8a89d5c6b9458bccd3f0b350d336690d5ca9f1b099aa76d4fd1b6688da7ecdb18ad32cdf0ee83ae4912949fa6d632bd33a28a2c7d336b841d7266c6e9e5bd535153347c99c6e1341)
(br 180
(br 144 (k 0 0 0x0) (k 7 15 0x594d714d95d15114f42c511a2c942a6bb2be8a6ba9f1f575572235128a8ba5f3f27e5b5aeaca8a4894552c6caca8b3314597a7a99a570929ea9a26ae95944c5ed758ea889cc5d4153d5d546de4bd1353eae53cd727a3058f1345e6644ca6b0aa2c451f9f8b953c9eaeea7b5e3737))
(br 185 (k 7 14 0x8ba8eabac6cd53cd705dce63e9a8cf2726ca574d41e5e2e4af92a234510da7a86434b35265e8fa7a92c6c19e59c6d4597a8e9a859ce63e58e57091673312f45ede334d754d132876f28b5d5457b638a1abcd753d13ab8b9334a299ed0b5d7716e6b99f4f8d9135dd4f99cdd21) (br 190 (k 6 11 0x5368b2b0a3ce511a2c7d2513d6b99b1b14f9ca9b094cc2a31328d536392f1394d626c1c5ede50d5344eae14d5dd8f1345e66266cd2674f29ed78dcdd21) (br 195 (k 7 15 0x5190659b06a9d144ad2f51e8b6323e95d3d5935c8fa7a97c6c60e8aaca9ea9cfc8d89b8fa57091669fccca18e659a664fd2f27d1f5c851e8ca2a7f434cd5e2ef8309bc194c730cfa2acc4daef4354d336688926d3d6b93354e9e20f45342af55d3f4ce2737) (br 155 (br 141 (k 5 9 0x133106a196639a66cd0be39907bbae49eb5c35e674f) (br 153 (k 4 6 0x53d1122688a4ac735ca697b17) (k 6 15 0x18354c2d688a5e83d162659a876f0b350e8a66a9e5da8c28ea4a1abca8b6f11f9cd75518991fc1a86a9b1c23e9ad1706a1aa6a791f4ad0789d5ca2a6a59a86a985ecd99ca871789a2244e3f3f))) (k 6 12 0xa7a568f9af4d2368fcfc6bc1c8399651b3c2be9e8492b9f9ae3d99e35d664f4d7839bca794f9f87d2748da968a4bd3d27f2b46e1233d9a6ba0c50d079594597a1a6ba2229f2f8d94546e4a97)))))))))
(k 6 12 0xc3314d72cc45e8b6f28c619aea2aa235ef6c719a619ae4bd4f41e262e7256cd4344d3520e67cae8b5706bd164a9aa2e94d2c45e2688aa694cfc223596b911a2827c736b99b7330e9f1b))))))))
  · exact (br 106
(br 135
(br 89 (k 7 14 0x214cb4445a93260942306c24d44cd551f5872ec294c5548d1e45ead5974c942265627723e534bd94aa22c66a2f622890a14e99a5eafa52d1f50d214bd37baada4dd439296db28a5dde6b19121529325894e4e89922d5ed123694b26938792ada25a8736192ea58a132c94a4ebd2bcd1928495435924b694a6ba26a91a4ea12bacb12aaf296aea4f3b2f6673d) (br 101 (k 6 14 0x8956569124692051912eb9264a12f6574979eaea4f5434cece7914a2dcc7b792530d2e93a472f13d53eb6c293d5284ca14411e4a1a698553d3d91c845292e53942284f2408975c912cd) (br 97 (k 5 11 0x27abbb26a55a4c1534539165293a5ba4c31f774b921a6a4629d82bd16a52adaae97b110c71f) (br 85 (br 91 (k 4 6 0x56c2e4d1a98ef2313aa5) (k 7 15 0x48ca50a6224a749a5c9da225ec6c2d4bd9192e44a9b5d0af4458e9d9626884bcecaf5c96a244a12257a39087337124ecbd4463617c89ae92325e934b8046690e4ecbd44488c8e3648cb5226ba358934b83c589726896a2be57a5d7a2c49d96a8897b1b0fc44a5c66d74561d18e4a962688af4456a25e892857a6317a8d)) (k 7 14 0x5a95e63182add0c57ccc50916468a7294a1ae492b04991b52e122b12949d29cbd63919116972355e5ba4c5784897ab1274b912ea72bd265b9cc578a63995ba192750d350af92cf53b499ec5c89092d7a2b8de5796e14e528270fe3b1dd7260a5cb72bd2683)))))
(br 140
(br 102 (k 7 13 0x1563c8f6931091fd0a9712e3aa9c97a469d81fd56665563648d854467224733be892acc7b2949746eda52c52ccd1b9e8b31eca546c97a2a842f4b32e6662858e4ba9653e368491747d4fa2a24a7a6629e4be243ee85594a67a8b89dd65294464ac1) (br 158 (k 7 11 0x28e97d8ca2b1c92ad657a9e61cbec954f90d5d51157a7a2e92a8b4b09b5d8d1639172af4fc496b18ea5c5ecb390e62d4792ad7611757abea7e2571a58c12cd236b673331812474b2ec5d9fd39a78b8a5260d3cde2f9335ad4f25e5f1b) (br 94 (k 6 11 0x11b08fbfadeaf8ab57a3f4b22e9a96d1733599859a936524659cd612247554a6372f17741d232d502389072cd23194b54c8b348d421329a9f5a960c8499aaea5a728494b55d09b6acb13) (br 182 (k 7 13 0x55a2eb8abd3b47c4d52599a96525254d6122d2bab5accae3558dcbcb291b92aa284a6b5912f566369295552e66594b2a222d13445eca889b49d495759ca8a791554d66684a8a615179c975094b4aa284d643a2e4b520cab272a1168a52849a55c49666aba124ba372f14b4b5651a2949741d3a8728e999399aa968485bd8f83cd68b13) (k 7 14 0xf243a6481113a2a36c12845795507424c8d608f27d102688f45d182689b54a4ed1f4cc27abd7209743a262dcf27d50df448eb2566d2566aad0b12949595844854ac0a12acd56fa266acdf6ea2be57d6529a2855e8b0711250acc94c8e6a425452b2a2df4ce927751334273a91cd75a12facb0284d557520f355171a9d)))))
(br 145
(br 153 (k 7 11 0x166a12ac5fc6f5aee665a22abd7c2ac7632cbb2785f23cc62227355d1b126bb59b4608e2b8ce2851b31aacb9947205429323d8f2f20e3453d598839a2b3bd89b24cab63abc5db562ee222ec9552d575cd11196aba3627b391116e93d26a74f) (br 141 (k 6 11 0x22290d0d272fa508c3b496b3d09e93d1d37109484a7c34d1a48a79a2a4c8511aa8a4c254f3450da6909534d19c85ad3d6b9ecbc0ee9b30e9e7f) (br 147 (br 80 (k 4 5 0xaf3ed749aa234f166b5) (br 70 (k 5 8 0x86aab2f41ca4c449799b39272a5ca4265591765e2be2735) (k 7 13 0xc353d2f15e61a5e24521a787b2f47aab1865594442587575566196c4a45b99aabaa9bc61ad6a793914f0f5573557555848a7aacdf7d212618bd98eaf172cb2f5115599461a5ea792f23c90d3d56790bb2ad1e55e9e4f65e4a6ca4f4ab27b5f53d2f6585471ea396e8f1635f2534f2732f5e84f31c318e663a6c27b4663b2c4dacd5e44d47545394be22b5))) (br 132 (k 6 10 0x12f1495465e8fdec978b12d4b3aba5c51cc79672f0bb3bacf4f4bd2c49906137a320c93a59665d8b3346f6af1362c4bb2cd874b8b1cbd56c7) (k 7 11 0x44e6f7b2f72f135a7c858714f97a6aa3a8663ca523e97a5e724d54716a47d2f393fd5c2d44d9a339ab866d3cd12d44bd1f3bce449deec6af15e979254bd1f4dd879c91f23d5f565774deba10d90ad492a86ae484cda8b1cbfabe58e3e978d121b7915f8731eb3d3e434b)))))
(br 155
(br 80 (k 5 9 0x4d9133350c6095f131ec2bd3683112ab0a64bd1f4491f2bd36b3) (br 90 (k 6 12 0x47abea7a5e84af459976329a24dc7c16f3946d254cd5186b3a4e4790f45d1b47dbe97b1125e2ac6589962af) (br 70 (k 4 5 0x8f2bc31aa62228926d6697) (k 7 15 0x11e8911e57a67552cc8d84ab0d5350eaa9725e578af186a9a87554b91c598c350c94da52e3d24aa79862f5112143f13d4f23caf559449791e57817d3d978fe8fb0d2e5b1123d943222c34b99421569a4a22578338a697acd43222c34b9bc50cb33487e8890a4ed11559e48da8a998bd23d765794542497a7aa7c6d2e83))))
(br 90
(br 175
(k 6 10 0x2348f95e4870a47d134bf5e4f5214e457ccf42b314a88ab24bd5345d8e57ddc2c51393ade8fa5e57d6d0725e49d2fab87d4bd425ea760fc6f8f9132c55f4b)
(br 180 (k 6 12 0x41c83a8f6f12e8f63c41e3699d3c236c75dcb144ab659a0e2e5254bcbc2497284abc50a9251d2f5e94f51e7621a5e93b21253132c55f4b) (br 185 (k 7 14 0x13d2744ce1a9eca4a70f28d088b1d8d1bd35978fe57a3eb3236ab88fc6d67771138fb1eb784b8bc3f9792f2c51357d6d0720e22e99cecbd2865eb7848aaf2f2845e2cd07284de2ac9b25e94acd5e2fb394a63f4b) (br 190 (k 6 13 0x224b94249da3e6594257a942b284a24b9c29369e9a2c9acc3c97284d6d072e255aca8b9422d884a428f4bd7a4be762ac9b2265eacd5e2e2d0acd5b41e3f4b) (br 195 (k 5 8 0xb35bd8f2bd1f2aebbd3c4f53244b13070bda788344c83a26b357921575295c63f4b) (br 200 (k 6 10 0x16729497a4e4f52e41956b313d4b90655d6cc4c1cae8af53d2fabb024f55db29424d44b174815ea3f4b) (br 205 (k 6 10 0x2344ba3644a1289ddc8faccb7a1293d6cbcb1307182838bd2865e55c84af4a1478a137886c851749d1357a3f4b) (br 210 (k 5 10 0x485332cd5b15eab31aaeaee6f136972ef4f2430731a31b3551c815eadaaea1b4b) (k 7 11 0x2ed3346c3b8b1448874da7a2af77a7a0e970b3ddcb34ba0e6f1112bd4a23eb62660e17b2f59aac97a9e4beca23d2f50860a0e8f26aa38fc94cbd7a4be7621b211666b157132c55e5c5298fd2c9ea524696355d13bb92f49c9ea5cab59b262bc7f47c83ad8bd2354962579838b3284305074787e4a65ebd25f3b346c9a66b196289abc9ca4a94c7e97af)))))))))
(k 6 14 0xd153d2549a76a494225d4d51c8b90a50a953527cbc25c63a2492c1c4ba36b3978fc4994b5f0f2212a7dcd264d96941e922e5426f28e24292d1d273d95951c938394a4babc4b986469368f))))))
(br 97
(br 101
(br 135 (k 7 14 0xdd5956d4954d5742cc8118d1794932528a91ccc79669724a91c9c5ed74ba08f2b87ebb8df6718c93a4aa1a478f1831727cf45152593aba308e645d634a46e9832755d255367a6b0a95393a4f51947853acc89374e649c93218832d84f6ce3b63c2e4f2b32c6b7ae6a193d5cd65b39664f4bcbc2065226c6116d2725d4a535234c8b39664da5c348e24c9726093d7b21) (br 141 (k 7 14 0x6f24e4ba7ca69595049f5ed179e8a6a833dbad3c919ba96d9d6f167a7ade5beae8ba1d1f0a72ac4f5484f9ca4e5148109e5b102911b43b84e1d96648ece330b636904488da7921c3bad52e2ac5990e9739cbc4a5ba2f65a29ec7a5d934e6465663321) (k 7 15 0x91a3c3f27254adea79234b54122690b748d939fc2bf6f978de47a9e11e8fb74ab12597a3f2d5064e1ba60c9ec63f9ccb38763291e9392313e48f1e59d5c91a4fab21827aac3b18b172438ed3eb3b1f572d83ca7c4f13f5763c8f47f2631f9316d27c38e61baaac9d194b5211e513bd82e8f284a42dd2acc98e690cb497d0487b789194f65d1f93e3da35ec97a9e33291cbe4f6721ec697)))
(br 96
(br 135 (k 7 13 0x12f26a5ecf49ed644d92a1345297269172d92f49f6f166374bd2d58e218c726cb6294b52cc9b458bd364a7279352f4c34b1614792f5865217a8b9b8b51bcdd63a465cc9c538af8df430fc227468ca4a9ecbd1b63896a3eb12f4a7328bd294a7478995ca5c96a7a5eac2444bd8d88b99652515292494a1273d4b4bd2b972a9) (br 110 (k 7 12 0x5bd6b97a7ac72ec4bd4f39873b78c25dccc6ca764d50d4a4b196d2c162692f51f94894ac494a775944e224365e252bdb0c9c948bd63a1b211215e8b09232d13b9eaba86df562468b748e5225ab14be231b159588b1948d924d3345) (br 140 (k 6 12 0x13b96a6abea7aa52342db3b2354b5925a235268f89347d4b2907949a64b6913ae894cbd1396c449b88fa5e43a0c652d48d446364cd1b94817d293e922318e6971958ebd) (br 90 (k 7 14 0x14a94c34979b226c52d3d2f2257a8fd2c4a5375ecf42257a6c87d2f6237d24e9991fa5dcc9caa2aba66366976917b5f24a112c74a51b5e90d6ca3f230992c4bd6a4ca264954489a9634b485361367b2d) (br 139 (k 0 0 0x0) (br 145 (k 6 13 0x11e8f8f411e97449369e9a225cb72d0bd9e8c8d9c9fa79a25109e1daf625d3e639945d8754b9bc47a6e5c8b12952e7909f2ce529b892d3cd126e368d) (k 7 15 0x5493e5994b2f14a9517699a36b111f130ca3c91b49d1a172d4a244be6a2f54a49d849b4f65a17b1b5446cc9d4531e20d49585254f65e4dadf2dbe9574a55149c2e6ae33844b1c730d94cb424192a654f65f2db9888a931b545452765f493c5906a4cb6d20b1be89b52b1ea3cb6be971b28f8a92c4a52cc3291e4d89bbcb9a9a91f1bf0e23eba92a5e5b4b)))))))
(br 91
(br 89 (k 6 11 0x9d22cb93c86f398732387328c3c29632830b1274e63f897aa49b2649d2949545a3424d3a26511295b2dd) (k 7 13 0xa7edc6f23d2f47c2ed1e378fe1d4995365f670de3fa1f7b04393aae8d9a69f0b14bd214f49ecdc4ccb56a1dc4f2ce97a35a35ec9f91890aee322224ca9a8b45e1ea50a91cc9d1fe468c97669a2e5f11f4e88faec9d529115a846cee87a3eb534c9d24d321cc1a52a5298f45d36bb1261fd2ad327562564a524e5dcbc52c85b2dd))
(br 76
(br 146
(k 7 13 0x11e27a3ea793ed3222ab43c2eda6878bd5a9562ad4b4e4bb368c71dc3213ed343cb52ac831a8ab234be4cd1b17b4b4e4a32321e8c8d94b511558d95a88b46acc43d2721e5e3c9611dd4324f4f589199085daf4932833b4b67a56d232ec91d352956494cd696166add5c67123aba1e93cbc5dd0c4a57a499356ca7696d2c262f4a7a4c771e496c845e92696cf73297)
(br 136
(k 7 13 0x1b47d434dd2d4245815156a5494e598691f5452952b6716a6e8b5374f222d0f34cd621a6ead4bb29d0f5914f43d2e56d122d4b3a45596e91f43e4643d66b117a4b56d434bd598b519479234448ee8cb62a7a5eee25b1b31d3725b0d9189ba471b2e691c9eb646c4896a8798f2718f6f24e9d8bea8a3687a5dbb2f08f17efe25c8f13c5fb78a922c974f86ea47272ed339792334d275163f13)
(br 141
(br 108 (k 4 7 0x2acb32a49ca94bd0a597d041748da6a1b59) (br 94 (k 6 11 0x16a2ced65d2424b12956d2ea69ba8115d4b490e85954a54db392f4849253e1f2310f978614bdba5a9192d642a5) (br 31 (k 4 6 0x2cc3ba7759152629ba173573ba5b23) (br 143 (k 4 5 0x283470e49092aa51ba81) (k 7 15 0x1d45f59c8b6e4296ae53529297565042c64659d65292954d3b8459772f11d2415d43e7a86d2682ace3ca6919374ef8110d5298a04f17d4a5498a44cbc45acf4f242b38be45d5cef6509e2f8fe4f8878fea551cd33b0d1535655068e1c893d05654a54d9188f5054d1fd0f528a513c5f1fc472d)))))
(br 161 (k 6 11 0x31d332cd5b176a5c8c26f3524d5951e9a296c72ed33bb96f296b7c3cb7ccdba1a34b58eb662cbb4de472f) (br 166 (k 6 13 0xbfc8c47a3e4f91f4ba46d32ac0cad1cb50952d4f5052e4348d4de463652d4ec3f1dd5625d4b1cd336e929515374f4acd861f2f) (br 171 (k 6 9 0x135505592eea3abea523e4facca0b4ea8ab294a6f230b931d6652d332ed0fbb9414deb611e974cc93a96c743dba0ee971ba68a32c74de472f) (br 176 (k 5 12 0x4bd6ca52cc5e89743eee2ad0f52899a9652b64230fcbd43c936e8c737496c9eb72f) (br 181 (k 5 8 0xa88c74353797c8c5aa32878f2a508ccbce68f91663acc33ade93a1edd) (br 186 (k 6 11 0x2465994c672b691a3c86a52375261fb02b2886a5349605653b8dd435b22d53743cdd4a57a2ee3f2f) (br 191 (k 6 10 0x12921a24e5223edf2714a919270f14a5a8ca3c956c716aad8ca3ca3246a1e8b2ec1b2b52ad4a4cc792356617e4739) (k 7 15 0x1134de3f232cc6712dad9262ad4a57d294de468f1374b8f22f51f5a92d558c72ec87adeb1976a7a9697bb8a5266639dc3f4ed1f36494af441a4c31cbd5293bac9278559891484ab2d53343cbb13dcca268fb1c4ba1f8b2b30d4de464252d12996a47271129e8ca688f21632d36556c7ad92d29f4b27b0921a94a8a1187ea892996a765054f6c97b270bd93a96b794b63ccc5e9266cc3dbb2f)))))))))))
(br 141 (br 71 (k 7 15 0x91ac4b927ca5534d312356562a68559a6524a54d52d244097365162949295354b2d05d449ba51c154b8b1162ddc7ad60ee4fa24711254e541c7af663ac4b991813cbb9eaac872c446a6ca7408b9246a69126e85ab12585d2254abd14a449a24a8f231d671ba449245f2f663c3d631109da6845922ab26c9d6e9212554ad9) (k 5 9 0x9f29c4b9ba5a91a951e44ae0cb3b3e47d0fc1ac443d4a53da35dcb34bab66e8872f6472f)) (br 146 (k 6 12 0x9748cb3d3455a2296848972bd24d2d12dae9771191890af4b1162b91e4694b45366aa08f2d94446ca552e8f) (br 136 (br 51 (k 6 9 0x2ccb390f17f06b1252a2a461cc8b2ee6e49c874ce1a63cbc5ad33978be3fc4c2ac9329e5e3c90f1fcbb31c975890e8f) (br 46 (k 5 10 0x1450a6a1a5e589cc5717a5a962c72050d0bb34d56b892da690e224872c57a8f) (br 41 (k 5 9 0x162a69babb34c97cb491c9d0f17669a8a59d5193a1e8f) (k 7 13 0x952c48fc4c58a261588f93e2b63d5c4ce274328a4a537514ca25c91c9e1a2f58f2f0810b4452356a539a225cab534955289122469a5e6b21d7a31cbb12f0f17d628f0c725d271e6ce4dcc7978b529cc5346261cc1ccc61d96737434c758848ad4bd3444b9122fac51e3f12a3c94558a2628ab144c56a18b356d233765e16268c8c58b745e96268a251e49)))) (k 7 15 0xb92ec91ac49f0971d562344c52749f2acbb348691f8b12249b490974e54a6297623495344c52e4bb2ac9f3bd945291a2e4c52ecb1349291f8448cb854653d26cb45592e4e98a48ca51748d448e218aab112a518ea74089d31ca5a729758831a5cab5caf4244b927c9d9aa822ac3148d55a057a49cc729b0f1548d52b644e8dd6397693))))))))
(br 94
(br 137
(br 136 (k 6 10 0x16d4b463dac96e1cb59f48fa5b5d0a5606aaae93741c5aea2becbe5ab52c6a714926f354cb0e5453951d49ae841195075a86553c9c576326eabe50d5196a9a5366f33) (br 131 (k 7 15 0x8ca473952c2bd8eb7956c28c32d0a12367293a5a2e4819aa9a4b6ba49d21ca95f13cafc3a64b798ea985908289366fab52969785ab1ca6ae65b6b14b9c87f51ea6a194b9aa7697c5c2ad1e2acb5578b931cab4f84e972832acb53765f33) (br 96 (k 6 9 0x464bb2ae93d4c8cd845a9ba4f6468cca44b497a5aae93a665dcdc5aa6e8ca4648d1922d42285ba37526c7) (k 7 15 0xd32d48d24648c93ad967650eeb0a33956245ada651e4696d345e63e4788f93a2f3529a6e92e9186ec256b45d334c86ea4cb32ac7e48c9237523298ab25cba4cce255d274b4f62326ec25174cd0b2f212ba8d32ad662ac97529794a494ccc5aa672d485096e8dd57d552672da68aba4e90b0e995acaba8eafa5e8fad497a869ac2646cb))))
(br 102
(br 96
(k 6 10 0x99ca45753d94c6420e32a5c6c46cdc32a6e8dc8c4a4ae32a370f11948d0f8d8a59ba8448e5249636498e697)
(br 91 (k 5 9 0x41ca51564a51a418b2164d2911c45793e538a755ae421a0e5294ea9) (br 131 (k 5 10 0x8ca9696a3630d74918c34f24688a732518e18f2323463c64ab34d964e5194450b3312569a3317) (br 136 (k 4 5 0x4b4b125a58ca4428a538c644b94aa9) (br 101 (br 82 (k 2 3 0xa120c97) (br 145 (k 5 9 0x122409521486f25252a0a6692a9e7d1255c9125054353e52611675b59d6169aaea4b09) (br 64 (k 3 3 0x25d4d29b41) (k 6 15 0x244a91292e4c744909494a74b8da2e4ab5997d5954d23329e2a4c968971b52639069c7d0f4992c968a6a847124487a24a949e8414248a5c892cd278f112ad8da59dac999a6a09175063347)))) (k 6 10 0x45c91ad65294f0f246a38bc3f0969194a9f21246a324e4a3a9a2ac9d91ad6b91c49108b5ca064a85))))))
(br 88
(br 132 (k 6 15 0x5353d4d4498975590a59cbc0bba58e641a5d1e288bea68da11e9b3d9665a48d42c942ec834b97326d2529a97a1f3d3d9414292351d3248d671b) (br 92 (k 5 8 0x125298ab53a2e8513b53d332988b071214b89759a1e1672541d1b6987f1b5429911729d568f) (br 52 (k 5 8 0x23cc12729489712ea134ca7250532448740a8e22c5c2ccbbadb23137472589b2ecba99) (k 7 13 0x16690982991656908d8d91f39126a91662848d4c9371ccc734d6a4a62e29c8798e99222b545c8381272beaba2d09b07b4dc4507304d35aa2e4453330442aa64a34cdd24c46b14831ba9b23d32911223056a41cb5a094e1425a9ba4930491a6b2113a428646393a47a45324443929cb5b4888c1c8dafa88c8cc10d32ce36b09567245d136d))))
(br 144
(br 53
(k 7 13 0x1163f95e3997d4d5074b8b625cc132c64848bca5d664dc8ca5a66318e6276463d8b7419236589d3051b4a566b508fa58b341e3215f33424b5918b541e5aab09f49d2999af25a5794a5193662e8494edd11e2de9e23c99494b757896d54634a63ed3)
(br 46
(k 7 14 0x992fa32c244f5258d94f5e5094952e58555494cb1924a99a472d13d496d2aa8b33063296860a9ca52dcb32884e94a53a5cb629cc12dccb0f04ba4ecb2367b41c8f4488c9f50924502295b225cd9102855caac43d565d96e2e49124a4d2053a599271353ed318240922228c24a5554b4fa4b6f21b2ab2dc9f1b2a58b852a24815386c9234d2de12dd071275354a4654c8a72749924502495b226582b5)
(br 39
(br 145 (k 6 12 0x195139638e6c3d957d4a49ca5a9aae2bea53791658da9a94d3cab2362aa9ece575bea9a94ccc9a88532cb72669b09) (br 91 (k 5 8 0x10f0a16e98273156374c18794c142dd55cccb320e6e966d3) (br 82 (k 6 12 0x29659a6a2e4a7c6d062d933bec650f14e9708f44a521c9b231c9d4a53223cc760ad4a6a6a0d652dd07b8d996ab) (k 7 12 0x83d352549d3b595292325ace4ad9664c90f4659629ebbc64d34b60e197195e529365076e8a5a5a8f584c74a583352729eada839074beca928cb1a696c1cdd252c19ae3c60a0e29acb16a5cc1d021564fb2c713047232c40b0293c1d1b304977d05b5cc7b3189711c7ba1a663996646d2541da624a8524a97a3d5747))))
(br 25
(k 7 12 0x264c10994b8e69397681156391824092c5aa1e2d89b32d2e6e8f655a94979823dc8c8c9562eda66eadc6390730461a5ade1fd2329ed39c8b73052339889124611a471364993057623683a647b29ecb3052e87)
(br 18
(k 6 10 0x5844926abaa529913255ac3654b452902489324bd345ba6aa6c94194c74b87a93976c112530461a58b76054b494e62ac8334c4fa5f239c8d9264c15d9791834f4952e87)
(br 11
(br 32 (k 6 11 0xb916a8ba9492ea44a4fa5c94b9f15669a765de5434eee5de2c8baf25aa4b8116a5954d4a48a5352997929a4d3c214cb2dc99a69472d529b28b79a9691a74d92c24b0aca5baaa5865e83a4b27) (br 132 (k 3 4 0x4f491c6cb717725) (br 157 (k 3 4 0x9f1fcd316e979a70f) (br 167 (k 4 7 0x4cd392669ca524524d492672f) (br 192 (k 2 2 0x5e525) (k 6 15 0x2249b41eaa4cd3dd689a4791f5ddb4a525e4793e8fa1fbd2f21a64ba911e47ca55da539f16daa89ad694a47977952ae27da687ade4292e295778b))))))
(br 4 (br 67 (br 148 (k 4 7 0x23ecb23d394bc48adcc1) (k 7 15 0x6596e478e292a04c12462ed6e6914a5d91e9912540eb49c860aec733029dce497bee841c491d084eadd23349339527a9290756e6b8911b5852f11f074caea20cd3284e29c8bb60d9452da691a1e41ade6e9769c92f4d)) (k 6 13 0x1c4c14b5251074cac238a4a60cd440eb492a5abc925aaad2a4e84374c19aa5a92e5491a1e9689f5a9576525ab7a1e4b9bb4d19647a5e5b98329)) (br 67 (br 148 (k 4 8 0x9952a471b2de5dadc91ce496cbc52922c1) (br 178 (k 5 8 0x9743c42a9a9caac9cb4c8b94e84a844e6364091e4bd8e55ad45aaf32d) (br 184 (k 5 9 0x6a4b0aaa92e545088f5e5326c9136d135a796a92e04b7a9632c4d4b90ab90dda6a6b09) (k 7 13 0x125173072c2bc8bb47a646ea77d112d4cd349a902918bb46d6e691251bb09a6aefb9109495024ceb483a72645693752da6e8409ab9d088f1434d4c813cd5231768dadcd39512da396e5289d2b66eb1cab5866b891824897284883a24c12e491d08a5087122325ca129db2c1faef0723d021032522c479773316e92c24d37d)))) (k 6 14 0x12f4f52db2ae29a969304cb192660cb4d84c8c25d36295352dd165e5670f2c22dccba6883d546527b194b50a25d0792aac49e0e4ed338da5a2de4ad322e9994e84b74364e227b654d53260a4ab5)))))))))
(br 151
(br 46
(k 7 15 0x4ca969ca1292a6e23cb1a774196a5c2cd074591b32cb34bc641724193a934b9670f0e6a1a669189722d0614a992a4815d8734dc9d59ad45393e5492e224972957612e60ca4c7499274a566dd165445418c89234a524783aad50f14b332455211e69166a5245b24cd1744887a66e89f4914090f1527324a975c891c6d3530294b2c4b8935498a8f1ba45ade12ab)
(br 53
(k 7 15 0x25d23234dd11718e8b94f5518c53a950a2128b96aaf3148d46c974792320cf62bd1b1cd6eab156135554a58152ce62ac559ce4e46d1141cc14b9292e49757acc4e6662cd27399232cc7346d2e24d3363b2c60a0e3048941d6a20e6e599264686398c9f24d2e8b)
(br 32
(k 7 13 0x9731c918ee3198e8baec6392ecb22c5d92e538b72ee129dacc8796a20d2e26641a468f24725444889ec91add561021fae70f08124556c7246a6a5b1b106a1a5d9648d2d0ab52ccc91c25762525cccc5ca534116b6b6049a96f092225bced664f)
(br 25
(k 7 11 0x7314d434cd231762b8f6831764194e4bb2c3d9722b96eb304bb2d4a928ce4cc53a951e2b68f9a8a5246221ec73374b35baac156c725d265bc7325d962473346d0945c6316a4b956c75d87324c60ccd163053922c972ed6687)
(br 18
(k 6 11 0x8f0e64bb2c3ba2e3198ebb0e68b182459764bacc58cdd318e6999439187b0fc5718c4c93e8b4188348d0f286976584089f918632a54a8f24b1121e1dd8e3992ecb2dd564d51132cc11bab741d664f)
(br 11
(k 6 14 0x8b27c8491720f4152ad655d0f9a89f88a0da364c4ee1f431ba83ccc18f091a4a555c8c5ca76445a944ac24445b98391213ad8c8992dcc19ea0eb30ce4b976b788bab8bb22e6622e1e48c934cd8e87)
(br 4
(k 7 12 0x8332cb31766392e57916295667b1663f1969f0e64f91659adc1cd9692a22338c52351e2cd6eab0a5424b95988b4f884a9b1b27a44c3c5dadf33b3883d352d594a0a9e84a7683cf69243c55b1da322cb39a85da1e831cc87a4e2e87)
(br 39
(br 214 (k 7 14 0x132b194d4466691966a5604b59322cd6f092e4599b29196b48e1e639768d9114a6676711152925deb524972ac0ada5ca139918e5da362c691966a5604b94270b8f0d9d491936489b68a0a4a7dca94bc0a125cdc49994b17) (br 186 (k 6 10 0x59c8d0f12e4dd164257659ad448e3620d232a4c547854c8d9648cb35ba22ab23693a1e4cd0f9ea222ee12dd) (br 158 (k 5 11 0x99a865310c6598c732867b19683106a1a668b10999aaebb12ec99bab3) (br 132 (k 1 1 0x135) (br 167 (k 2 3 0x1234cd39) (br 187 (k 4 7 0x2cf6b494a69575466ac2acf3314b17) (br 192 (k 1 1 0x117) (k 6 15 0x27259e665396a3664ab5a2f6d18d9aa2ea526ab5a2eb92ce8b9619aa9a92ef48ba6ab5a4ba92d68b90f9ae7cb4892e157145ec795232b0a0f8b))))))))
(br 214 (k 6 11 0x18e8792ea56044fc2463ae45ad4f8d94d87a676725a4a6365ce1f99276a7adac097284dc4b594b17) (br 186 (k 5 8 0x14b5053748c8308b8da5c2167b0f1554f5118da1edd) (br 158 (k 4 8 0x272b192f1b31c9ad5c33aae63ccc4292f0f) (br 132 (k 1 1 0x165) (k 6 15 0xaacccb529cb3d052526687a3717266b3a2fb322e92ea44f98e8be7c99a3687e54b9ae28ba0f8b24a8be044598e536ce5ae2f632674f)))))))))))))
(br 67
(br 165 (k 6 11 0x2931f53c918be126995985da64674b89aa64f7250a7c8e4a8f13b4fa6e8b8a394a8fb7923a79231cc8b2ce1e54cbb20cb38fc6c91a663990649966234975db042ed1ebfabe2fa3e22d3f07) (br 186 (k 5 8 0x4949aa8294a2f3343d1b2469485aa834f1a77f8d85ac6d57494c187923545bb3d) (br 193 (k 5 10 0x1a76722e9e4fccca7a725bc249ec6c999828d95712e59c94c19ec3d1f) (br 200 (k 6 9 0x29ebbccc55ede9b93f2d1830f1968dc2499aae84ac622f6d4f9635453955d33a7909af91b535253061f3d) (br 207 (k 6 11 0x1372ded6abebbac6a7ccc53e4a65c2494a4aa693ea7c6c4de228da4b0f18e5d9096e9a630507af957545334e499a2d17a78bb34cc7478d34cc99c253e10b1b30496c961f3d) (br 214 (k 6 11 0xb6ccd514249da9b1b27c5a5339da834f57ca6a3660c3c84a66b1a9e34c4888b3fa674f23c9f8d852afa91c6c42b052587cf51f) (k 7 14 0x26e69ccc5d1174dedeab98e8f42491937b78ba4dd1f1b27684a7c8d955186674f12599d7ca7a36b5aaea694f929830f08e9ba462cc7569963545096e8b4c6c8d9a76355d514e49187f33a78be19d5731d1e4cd5725ca394a53e471b31d3e55d4d2672530507af8b314a67646bec6c4292f4d12eabb046270247c961f3d)))))))
(br 53
(br 179 (k 5 10 0x91a368ba1234cabbfa3c5592e31f1e9f236abaa299a134f08da4b274253b4f91bc7ade34e9f4b) (br 186 (k 6 12 0x4dd412528da5c2d31ba7ac6a8a7257a6723091acb4f5fd1e2f8fe41d5ed317f8da4648d3edd22e48cb32164aa688b9174f47c9f8d94f5bd1f83923375834b) (br 193 (k 6 9 0x13745c63a66d7a7cb9a46559a77f24e91a2eaf14193a474f091a667225e0e22d8241d25938998496f47e374b) (br 200 (k 6 9 0x4dd1748c84ac77f22e99a12af0dd84a7c8d95eabaa29aa1299d3c535323d88f53d1f266362df6d6057753e0e23d81295834b) (br 207 (k 6 10 0x2bcb0a32a7c943d90649966c118f0707322cc74fa9e31e3f1b1234cd274dd074788b45c6992e7fa78b5464c718e39b7483a5cab4f9234dd4f45d334255f3d) (k 7 13 0x91a4aa6a6448e4aa6a3c27d8ea991e58ede8fa9f070ba52896918f6418c749966c122e83a9eb796634e3e22cc74fc6ca3a9691a4e48cb5c9e0e9ba2e204a916a992dc63c1cc15793749d171a6af3f848e4e84e3d3e20e1ecb35aa7c5f2c6919268f20e59abc2dd5e47aac9296e4dd274789e2fa2e274fed3bf93354ccb24d2308b3193e49a5c8dac69395e99aac4b916259261f8fe57a2e5bb4e9f3d))))))
(br 135 (k 6 10 0x14f1ba52966b724743252a5a8699a474d2325494b2a49752869aa54b1eefa5de4613248e055d2a56f1b232848d216f2923d7255d0254c943298e5a92ec1) (br 167 (k 6 13 0x41d251125c91ba4dd493dec4964e5d9a763177692375d2c6a1aba3749334e4f5717358e36a1a4a60d2c34d6354e36a6a865b8a6a5e4b094cc2af072dcc1bea9b39) (k 7 14 0x16c474dd234644e966d3272a5a8e9ba2e24d23938d354c9350e1234cab2472758efe34d574cd63df9074956b45d090ab34e36a696e92dff5e34cab2729ba1224e4f8fcfa3c5ad573052593a96294c1998a52e672496125dd091f865a0e92c9c4964e8be2d774251f5f1a699844a445a9f4a52e64e16aaea4a8b8ddbfc9f0225d4d376129f))))))))))
(br 88
(br 85
(br 71 (k 5 9 0x972bc4a8874681e54aec9695eb51764355ed1244c08ea628bab9) (br 76 (br 110 (k 2 2 0x25cd3) (br 131 (k 5 10 0x5f27c4bcaf9696a3d1554f66aaca221723da69b41726f4bc9f96a7a5d2343b9069d) (br 89 (k 5 12 0x1e68284a4b2f0df5f17c44c3c1749d4f92587b4c9b276968d249b444b922b9) (k 6 15 0x46c25b2f43d1b15ea7a1f111e911ba93352e1aa0d3449a22314c72e52e4bd4346d11449113dd6c26684b1cb5314bb29ab94353797a864b64a25e87cb4852863621b594b446e056d2462323)))) (br 131 (k 7 13 0xd35051734448ad444493284de31d4f1a25acbc7e1bca5a8317344b5579414cc68cbd172f99c25c50926673783e1787e2d5174ce5ea793e530a39bc1f0bebe1f9412442f9ee5e1be9e4f9745566669a5a1226f236822766f2bc9f929332ed1b34e2e85) (br 136 (k 5 10 0x368d344967331664bd0525112a71232ccdd574de448915a91b43d4e46c66c3da27b) (k 6 15 0x12eceabc59cec91a9b2d02723d4369b3b526b24b4a1be99753c979ee8e21559138854b6461bb3b27685408879dc206768510642cb4ba1422052342cbc5f2770f53ccf1b)))))
(br 105
(br 131
(k 7 14 0x45caba93214b51b16e8898e5d9254b92d5251127dbc3fa2e5f16663a2f9f25a89a368be3ca9a2e24cc720492a829737925505172fd7c44532494832ecb7298933792549d35c392d67d8352cab98f27a096349da2505358b88badcc75ac7c3f893c7ca2d256e52557438b71fc6f4992f4f051264ee1389e2e4731a281318b95bf6e132b92049dc79252d44ea658e52d214ce2eaf)
(br 91 (br 110 (br 136 (k 2 2 0x19561) (br 141 (k 3 4 0x9dc3c50d3d1f) (k 5 15 0x22e91a3ea2a4296d359313a39a659d133892924cdfc49dd493a5b6b04c9dd21aba929692761))) (k 6 10 0x1bc5d2514c3bc24d10ee68d6c3b8a647d0f6890f9e88dad749494af13f5747e9f2323e8891f584a613e991bd093b842a7c996883b9430f25a50a7e7ab3)) (br 136 (k 7 12 0x12751c44832a14562ccdd24d5c5992e6e8fc27da25ac6c2a49127d6627e466e92e5311a5d92e49854922b324c6d25c89429746e9422250a4b99c929122bc892448d5a91b2350f689ec4496a2ccaf194972251a244a2db4da25cb348c894e65a2d5ba99) (br 141 (br 76 (k 5 11 0x53d0f282852937308c3f4ec87cb4969ba6913ea128f1f) (k 7 15 0x2d6a3d345dd4d37acd5b14e9720468c8c47e9a5aab6918d15998e439764b9ec2ecf64b8668e46f5984fdfd4f919ba532b691966639764b9414f53b47d2d42974285666392e5399c4491a4a98e439764b9421bc4b48c815050a71)) (k 6 13 0x13d147a692691b124b682ace4c5ca5b3b26a46a8438a1a0d7571766714e4627634a3e96ad633b4496a76565354b56b42d849da5b3d5984cd5c712bc9519d2e4e50f49d0913a4e65a46a64f725)))))
(br 93
(br 110 (k 6 12 0x23d116cc47037a6c93255824bd6e8391f3311e88a0f411895d56e8da0e6055988ad441d4f9da3f17) (k 7 13 0x12553c57a650911e889325b8a52cd07266822648393341a5a84446664e64a2cc894c85995441604a0a4b45334a546888819a0a655d223254bcb4968af13c8f11e8f9528d6891b8489d2353224c9d23c8693a9910e319328d378478be8fb45090a46f264f24948fa224995e994252e4244dd594251a9950c8c8891e4c96e2851f4449991850add115292d4ec43c7c4e94aa14460eb5))
(br 89 (br 110 (k 4 6 0xb71eca713a99069444934c94ec1) (br 75 (k 5 8 0x24a8490d1b49d4ca0ec724a53a1ec124a256362824ea660eb9) (k 7 15 0x2651113a5c98e39d048d98e5c8e72d22229cd15b9824c9e424c9b2e89a528c16689b4e8a4344bad383691912331235f5598da22608f41cd6e4b64a336226091c1dc413456e4c982510889ce5ec7abe3fa3e264b917239adcc187a0c46d094950a4e8f631c9d5060e0ef1b41d7207a4a89336b1d3241c7712587a756ea12969994226c8913ad13061e1dd07224d1304fe8d))) (br 65 (k 6 13 0xb727c6ea1e7f17266982970634a646af20e236dd4dc37a4a4cc8c1fa6e16d1710c7f8dc3c97608654351b25c735a86261e8d92e39b0499628996889f2bd6e9b) (br 61 (k 6 12 0x990475368c7727c27c7f43d6a4c9a28b90c5792e630cd18d2e532362de4e878379432748d4b4f95e8b9cc1dd5d264a74252e2648f4448d334c12de1e509ba93) (br 57 (k 6 11 0x4c92d47d82669a353123218b5335ba60adc22257b046d41d6a285115bd4b6ea7d17107304674b8268dac72e49d334b750862a648523cb78793343dba93) (br 53 (k 5 8 0x43c8d069a993e8b94c278ee4fc8c47a3e3495e4b98c264c141d2e469ba93) (k 7 15 0x83a2f3327c998cf5325c5b8670dc13e1e4325c669fea61dc4c93f1e4fc8c54d17338b5284fe0de1d90ec123d2e5315e17263a6496c45073052e06f1fd3247a82c7274b9334b75088f11262a6425d8e66c44c12de1e3354b25dba93033a6507304af4b89923cb93354228a1a8d32f879ba23c990ce23d2e57b0409f0f49c6725caf60a0ecd13257b453663)))))))))
(br 82
(br 91
(br 89
(k 7 12 0x3446f0bc5f12320c6f9792393a6e48d37bfccd1f14e68850dbd235fe667f11f8c9ba11999cbd8f5fd2755a2c13d0a5482691c7d458488fa4c9a253c6c6b3646c94e8b558338de218f645cbd3d3352129d3b0f)
(br 145 (k 6 12 0x2430f19caf23629906ab08f8d8ce9b1062d486bb0ab20e369984f20e1e5d8fe8fd4c0eeab1ec8317c8f8d8558f64f17d9f5fd763fd9c1dc3b55dec9f) (br 41 (k 6 12 0x4869e4f91e2d4ab20e5e8b136658cb668c2335530f21e458f64d90f6587f4198283c9c3f9b20a13b94e45ccd3720e5e1bc5f1fe7a07945cab40b75194b4d9908814659abb) (br 65 (br 93 (k 4 7 0xcd0ba4399a6f0ae7f17caf) (br 77 (k 2 2 0x1bc9f) (br 101 (k 2 2 0x10f1b2af) (br 69 (k 6 15 0x43d4108243cb568a323bd5c87a4eab8ee430ba4087c910d63906b2bc7647956489024d09399b3da08724895c93952669fcd910a66b5ea7) (k 1 1 0xaf))))) (k 7 14 0x8b0dd6f19d571fcaf34ac9ade374c266c3c21b4646caf10ee611e57a5f9341c879ba5a9564308f21a0fa3458a6b2683a2e8646c8b93eaf61c3b96f3362f0f6588b2a68b9170f19d3622d7607f27c8f6e8a95a91a87a2ccb2ec4733)))))
(br 71
(k 5 10 0x364af444338978d64f19c5ac861e09e8ba26630ac8d5792ecb04f878c618cd94592e25d52b9)
(br 101
(br 87 (k 5 10 0x13302798e439993345d06919ac21667211275aa668bc4ccd) (br 135 (k 6 15 0x14d11b20453e36c5ac26b428a6ac2a18ba4f0ac372668b96d5293cf413a4f2a527a094e056535529393e6624ebdccca72d89dcce2f2f1272769e5aa2f2122e53b3491877244c729d2697) (k 6 14 0x244a733891a834f2794f41d2e2f84f17d9f25c832ce5f1b08dd04358df3317399ab6a1c5e5e07715ca721c6b99a828bcbc9e2f86f45d074bebec706393c9797a9f27)))
(br 131 (k 6 13 0x10235b1cbb25c19c7b0ad8e669726f2de4b96f46cdf8f18e2d8ce8ddfc3344b902c737d7c37d3c4b99a339769797c6899a4456a4c90aaf) (br 76 (br 92 (k 4 8 0x8b1b4852d4972662f17d0f) (br 104 (k 4 8 0x93a372f24e278bec757d4f43c448fa4aa22af) (br 90 (k 3 5 0x4e9dc8926cbb) (k 6 15 0x1bc6c93c5f03b8ce3193c9104f3b8f23e93d4ad0449a9c499b317978be44499a8688a472faf8954bd1187b1c60c915065e5d8f62568688abc87821491278f24ad04338f649a9e5eb3)))) (k 6 10 0xb3214418de8b94145d0b2f1412ec8d9787c5f1174cd8e6888b25ca95c96b0f1768799b4f12f43d8e57a9e29caf5d85dd042058e3cad457b44f711))))))
(br 79
(br 91
(br 105 (k 5 10 0x11f94c8c94d345a9526c942dd2cc599ba4aa3459879255ba99243351ba2a59b11) (br 87 (k 4 6 0x26f2312a8d18283a464aad4a1) (br 141 (k 5 11 0xe653d4749d5721c8d071ec94a0ea68f68b07f41b2c46942b3) (br 171 (k 5 9 0x4cc88acc7b24e930dd4192619add6156964d4d998f68b) (br 69 (k 4 8 0x96935505116e89eb769b332829696a93c1c7b) (br 183 (k 2 3 0xb33347f) (k 6 15 0xc141c48d4397acea3a6e1bacc830f683a7a908dd234a159c9c93a0e8f967930c193a0e6686b484cd6bd678706e0fa4e9324610c83998f62772759927499fc2847f599977b)))))))
(br 71 (k 4 8 0x94c851362a2cb932c3756ad3) (br 101 (k 7 13 0x48ca3acf4d56d0718d431b2056dd4e83594e42a0511264a16292966b1c10a9aa1327919238da862e51b59a269728649e462532341e6689abcada2699aa644e8eb793d44d2123692c9ece44d21504a0c9ebe0fa2790e97224dda783dd3490b762ed3) (k 7 15 0xa120d291d41164bb14d134c4bacc4dad5b22ccb916a3d92a62b4cee5083eae4b557a645a9224494231ca2922b52bcd12ccd34cc449aa221dca12bd33070956c93a2264aa645544d44eb2b6a048492aa11baa962840952c55788142461464691e4916696685))))
(br 76
(br 91
(br 89 (k 7 14 0x374f2cbd64954849da5a1acee65926508734a4ab1ba6ca74f22e50e5349d908ab2e49b4ac3c5f246364a18daae46e66504d1247332cb935ec43878a94e5816dc54b039f1560fa6f9311999dbc247333cad77b1566e942418d937c9c4ddb254aaac0a530f3986caad374650f45cbc90a5f1f) (br 110 (k 7 11 0x20c9322d7f07f2d68286a2210a50b4cab24ece95182429114ec34c9e39ca5230cb94a8b273c894a470f5150f59157545274cd45a7933bf9234a53524694d361f3d2669185162ebdc3c41c9ce64a413d17aaa5273559272f) (br 96 (k 5 11 0x11b2bc91aec14f23c9e8f9e536731ac1428c8ed175da0c1748d878858ca2c93) (br 47 (k 4 5 0x20cab2ec3baa68f95f23) (k 7 15 0x9e88729346106ab97c6d0d127a789b87a3f5313d1d8ef7b1a634cbb4788324cbb3f8cb24cbb97d9c4853da994f23d2fb395e1a767278ab434af3b8d449539699428ca464b51b24759439594a92d536422e67a2d4579772d1771948e5e13c6f47c699267f29f3323ebb2bc5dcbc1634ca12d497a429ecb42795e5dc8c320ab97a429ecb491a3296a7a5a9746996a55a748707)))))
(br 136
(k 6 9 0xd11947d2d4a112d5b6462d4d1ad835a672d5b60e09eaaa52c76ecbc3458e5d94d434ddaca8a3ea5469a661bd4d56ede278c72d55e4cd1e4ce5f13)
(br 154
(k 7 15 0x32d072b623d379183198aa59cc972aac76e868a747d5345acb53d374ba4b48d1b44bb74b91b2659744a2cd0756cdd198cb2d4af2ccc7344b920cbc4cd0f2bc8795eb52ccb93465e32c658eeb525eb93467a6b0b54e8fa2cd2341d4d1f6da3467a41e5b21050dbe0e6585c8d70750ccb535234dd5e22c972ec84a2f271276ecce5f13)
(br 148
(k 6 11 0xdd1969d8d257d64a6a869d86ed659696974548da448b9599ba9333ab28da3d99d5969a6ea0427a90b2d2d8da4aa1a724e50f93a6f23)
(br 160
(k 7 12 0x344919661bd4f23e0ea69234354dc194dba8a7a1f4bb39e49991ea794d8789e578a92d4b9344d73d11b50d3991a9a2d60e599ba9509741c63b750241cdd4988350c9321ab341c24e4b9cd9663b76b2326adaccdd41e8e314d12ecb6a5a209bac72e50d4de472f)
(br 178 (k 5 10 0x28e87cbd214b487a2696ecc97a4cc5a1a9bc8c48e728ca7ac6aba46a1a4bd4341dbb59) (br 184 (k 6 10 0xb925e92a5ae2a4ca59ba96d1c89ada84973231459792fa692fa190d514a6a1ab92d4d18d8c5166b5344a14ee4a839bb59) (br 196 (k 6 11 0x284dd25a90a264aa4c50aaa6ea5b471132558e5c94f8daa686c8c4847d44edac6919284b59e919ae98b5bd912869a869bb59) (br 202 (k 5 7 0x11324289d1c8690d90ace4aa27232daae8d12345da6937869bb59) (br 208 (k 6 12 0xdd2b64492659a0e436466e9149e8faaea1a6e97436a1a21e9d1b45d3c8a4c850d4f539aa8d9c8942315ba96d3443525466b24e5194b6468d) (br 214 (k 6 10 0x10f2dabca724b5395e57284d1c8baf22d49cb652e56d122728dd2c6ccdd0fa68b5344850bad928493a1e93598d1839bb59) (br 220 (k 6 14 0x10d3749eada46ccb869ba7503c996509726d3144092687a750d376b246c5c98b4b34cdd4b68e2bc84a4b2f21b5f54d0f91d3418a689665a9975963e5e8795e8d) (k 7 15 0x43c9baaa4be966e9214be5a4952dafd1c43d8e5ca6e53e368690fa998b4dd0d46f0653f672327a869ba28a6d2750d374ea1a35532c65314b94f50d1b25c98b9118aa13769a314cb18b5518a5cc644f55d65a766cad483b74ba314af2ecb3344b524a86c8d1b59)))))))))))))
(br 73
(k 7 14 0x2fa9e5791b07063a4f2f17caf83cd4578a942c45290dea784eb1d2725e5e12e198d72f13a50cf44bb352187b2c5b57669a1e5797265a3c68d67918ab599821a6a96e84f6a6b38ee86a5323252dd24f074094d564458ab2557657cbc3d806842a96e96660b351a3043761e8497433059a34baa68dd8b8d23acbc699ba50c842061e69976879a857d6487a9e57b34459672f11669d9e22b7)
(br 70
(br 91 (br 102 (k 6 12 0x425364a956dd17d2341c14d191dc9b5989d1fcf683a4421eab1fd6683b44174494e52512b4d1a24ac4566579118383bd854d6eaa447d0f4d8d257952c1) (k 7 13 0x2faa4a12ac60d3c2ed33b7a3c84dfc284796c9a26296a26d823149d2d4c12e89d29cd657d6460906306b2918a969966951072ace61bc6eaacc1998434eeb3876ab919064cd1b43cbb2bd963047b4581ad525392a4e9828b04943c9154942609cd672f)) (k 7 13 0x9196a59a2292cbc66c3caf0bb25d3349c5f97a9e3355f07152489426689e59a1e57a1410a3c92e84b64a1629521b244aeca96884aa266cb14a9578a0a53394949a937115aa3c44e4e4b91ea7817d1799dbc39c9c979784b96691b344bcbe1e45c54b355ecb))
(br 136 (br 91 (k 7 15 0x5bd4f0873e9ba2d4c5868d759106a197b919662cece950a12ae0e60a46345661667dd68b3ce8b52071a2849a286da48cc12ce1a304b36ecbc15eab22cb34a9072cc454d94e0eaab26ca74898222c9520552cd) (k 7 15 0x21ab52841bc8f43d6a6294254a1c25cd91ba40a25963391e5d98a509072bcb52ccbb548a968cbca0922314a13450f3d854b1454aed1e314a931c912cd0a951523754d2ce66c3af22be57ad4a1ae94e68c4c1063e8c253b2c7b21483acd224a8659a4458fa81509a212e4193650b2d52cd)) (br 148 (br 91 (k 7 14 0x34cb5534a9b4653ecf2317c5494e4d93a4a8912aca72557268acc2d51634b0427b4d1c4c15496add0b33052a2ccc1488c12cd164d8e427495345666e9825114f47e462749b2543caa4d159887255ba609744da9a090ccd962ba768fa74cd0e6c5254b56e8772bd1f165a7d9e4681) (br 71 (k 4 6 0x1a53949462952cb2bc21ab53759681) (k 7 15 0x97a1f3b4b4599ba25c893754d4088937453d3742314ddac90f4e527918a6a430f9a8a9224b916a911c8b5374892e44ba9a919126ea048a19a91274892e4dd0b940b14a22a4b912f5498e6ea244ee1e2a65e812e8a921c8326cc5244b9224d2cb))) (br 64 (br 91 (k 7 12 0xd323e1cd43978d955d3b99b742326cac238a74a9285bb351214bd3d8c8a16e86ed64952da6ecbc99cf6830709b3a967438af365565ed6754eca4d487a1d71acc8c48c99b750f22e5e3759a43d099eace26f2341c54b766b4d) (k 7 13 0x46c92a375b09225ecb2e90a9c91e1b38f92c8c25f5518d962d4a132d1edd27a32cde2f95e47c1c25d1e43d9656d1213365cbd254e64622635aca4790aaf1725ab2ca14ee0e12eb0a86cb0a925d276591e9dc1dbb351378d88323e5e99a0e53cd991a4a32d0723efa084b655baaa26cb0cb57a77070dd65a3e6b4d)) (k 6 10 0x5c96a8f04792e4f9784d18c8f359238990ecb0dea78be1ad5e47c1c99a1243c6722c412be5e2749b358a2a5a9eb4c6ec3d0e1a68f0859734642b7)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.main
