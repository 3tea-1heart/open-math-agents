import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 115 238 (0x200040800000000000000000000000000, 0xfffb2482000000000000000000000000) := by
  exact (br 94
(br 133
(br 130
(br 140 (br 96 (k 5 9 0x91272abd4d6f27295a46b7a3c366a2a0aaea1a733729e9ba76918df9aa731b19653a6f29) (k 6 13 0x810dd05f59e466ee0502246df4e6a237682991be2dc93275329113a5292646d66584afaaf392b62a46d3937e46a114248d6e5689923e48e9e8362e365051765ae4b5ac25054f424b58d8b757e72d9)) (br 108 (k 3 4 0x4ad1f25c8da56dd) (k 6 11 0xa1a36505969b94f0fea2aaf379cae411337b08516c29aadb375c939455852ccb4c7e7a27b3910248d42a0b2c91ade5709252c1095a6ebea46cb26e93a8691a3f1b37e1258972dd)))
(br 102
(br 140 (k 6 12 0x659296f9012ec579366b5764a4dd29888a3a7cdf8dc8c5de022dd1b32cd35c91124d4244acc4ea36a51522a5a646a1250c54919061e44d2eca59b88319444a353b4765253d1f37e36c1) (k 6 11 0x143254749291234d2d24b0f5cca43054d46c94c964617254adccb3061e152cb46da630543010a114325405a653515a090191c244dc54d1529928a6ac269ca60311))
(br 88
(br 128 (k 6 11 0x124a14ec9b849a5d232cd32408a7c8c51246a58f65da5d1f2509951e3eb78994fa9e4286ea6c9729cbb47c6c2d50fc085a25cd223d22b6b04497021696748adb11) (br 136 (k 6 14 0x4fa1ead1a6c513e2529b994a1c289b994c5d493bcb92d286c2425292048f27d5b250a2c8d6f1533792912bc98ab0d3c4796d59d759bb744b64ab098a879bb430bb2be6e47a532b) (br 132 (k 6 13 0x509329b2cc7920c8d15a8d9be12edf9589320cc5284ad535152ce4ad31321369f2bc33a365690b4f37e4a1729924a94a6e5cab4df8f92537e57231be9ed04479254c912b5) (br 108 (k 5 11 0x1954f4ac9ba3647ab447ae6821452e5ba69d06c22d673251452464a5cca42a34f26e4a959731d) (k 6 12 0x1a691c95354b492c741e4a9265952d36d2445ace64a4952b4f4898eb042ce2e61e97234568ad1673d4ae8ad34dc87a969bddd3b136a2922b59289ea86934ae3b29)))))
(br 158
(br 60
(br 132 (k 6 12 0xb2a44611024b8c251d4d4a66f6123a9295a408d24c83a5c8d310249b7519c48dd074d34de9aa122a2452e5aa3341) (k 6 12 0x4b5654745864a9ca5a8ab0456a3630523a9a8a9b8a164451245412829ba3ac18f89bafac12a4b22448eb05ba133412da52a3ac142c64b09226088123ac11663329))
(br 46
(br 96 (k 4 8 0x9bc6561505390b1e0633292731512ea5) (br 128 (k 6 12 0x3755712e91967251bb61535434e425c8334c8befc2ef1ea3a2faf1379f4782590e2bd3cfe53cd3bf82b5f53f1b166b7) (k 6 10 0xca5aca515089488ca456821737d534a6abe816045ca366fd05ba5ac2446ccb4ba468a8972cca526add24a52c8d154889b8a381092a471e2bae6e2294b94268319)))
(br 39 (k 6 10 0x48912a8903194e4a3903090cb478dd2d53e2d4d3a7891c955f0116a238a22d8ca0ed2e6eb0424aa121e81246322ec895853960a5251d1f37cb7848d7a8f4f43e0287) (br 32 (k 6 12 0x4954d50ca7c6cb710e328d319682418816e9425a96f092366f827d32cec6cdf3585069eafc8d1592c648c8bec6636b0b048ca1e2bcdf45c87a1da729) (br 25 (k 6 12 0x2ba2ed316c405a66596613c8c5799653ad460a02dd11e3d8c6169264e87b37d1f13a5c608f665a468b8fe3046eae5558f91e4e4ad32e9e14319305be3061e87) (br 18 (k 6 11 0x42456a73192132940450a021d3042734f808394d6129f21e6fcec80a52a0a5a848b32bc60a5e3215148a8240c650915f016987d2251911ea793e57c05095a89bb04b94248dc05ba6b) (br 11 (k 6 11 0x26e4096b09505291965c57da8881a0c64204b59289f8d94f65c044b96a6eb043746ea6ea12d6122d6822859135245dc551506329488ccdd1b585394a5824ec21a8f4f43e0287) (br 67 (k 6 12 0x9ca5a8ab048793547487dc5425f6a2a092537c59ad35725b1b489574953946d3760c642463260ca45a93524d425b8dd308852b4b70ce8f47d030913baf8c10ce48aae8fa7a1f01) (k 6 11 0x29f0118252966c284cd3d1f59e4627e2b190963d92613901244c14fa5c8490248a8294891a44818c8af80b4c1f582489125492532e0220612b51022061227cdfa097251d3746d616093746e02dd)))))))))
(br 60
(br 165 (k 6 11 0xa0982ad585b253c99284c19ca132524add24a969826ca533714260923584b0a4446e5a9cb06ca123c0a45a158496a2aaeacac1948aeca51d4b539b890f2949cabac12cf232c6aec568319) (k 5 8 0x37ca3dbd0f24aa3a669dd3cdd14784a232b19688abe47a1f37))
(br 161
(k 0 0 0x0)
(br 186
(k 6 14 0x12345e8299a7725224ad276dd22287cdca7a36a3a67012520ad6cd055158529141545616ca52a92c2c14246c972b0a125d929099b8a790b25534b6b0494c6e034b)
(br 165
(br 46
(k 6 12 0x10e2d8cb1924a972330f1526cab6a7a124e6aab524ab0a5a8aa12dd2329485118613371728c94184a9f1f06543cb58c9bac1123534b39289f47e362444d2958301)
(br 39
(k 6 14 0x2dcdf46d2513eb79bf5728f7f59d0f56c45d0f8c9bb5510992a726f9834f119375829296f3725a94a3a2e64a609bf1f29e4784ba3c85929376091f53e3701)
(br 32 (k 5 7 0xa0c94c14a48498296a53370dd48dbe48cdd4564a237354743292f2960c6429f239294f47e3701) (br 25 (k 5 9 0x5dd172bcafa1eaaab68715e465be8dd3c84a5292a5b1f11b9a94a5bcdca7a4a60a3701) (br 18 (br 128 (k 4 5 0x9747c9447a9e8fc6c8d966c1) (br 155 (k 3 4 0x23d8129529) (k 6 16 0x1972b423eae57a6d7f22e5857759d1b4a5176f85fb7afeaf95f1943c8ba1f5b08f19e4a56a36465be609bb4f24a9694a306531f))) (br 200 (k 6 14 0xdf27d7343cb6982b9ac2bf91ba38df5fd6f17ece6b0df46e325851b609bb4f56d552365b9099291b60c7c8ca5284cdca694d9298227e3701) (br 214 (k 6 13 0xa0db4479196fa1f675fd732d2a693b4b5bb612529cd6c94a735524620523929bb4f2129294594a5b1f119a396e52cdc6094f47e3701) (k 5 14 0x37d3946d255fd6757d0f56d551b260a369cd3ca0c7c8ca72aaa533724a4dd8247e3701))))))))
(k 6 11 0x5dcdc8334c6586747d7c284dd2d66e6993745ebe7f2468da8e9991b9d91195d3c4792328b11c9b124ced64deae4ae9a23d6b55d4d5693760c3c4ce32a78971eca723c84b2e56df)))))))))
(br 130
(br 108
(br 92 (k 4 9 0x9f0711456648a4648d3a1e4834f94ab7) (br 110 (k 5 8 0x4092744d1e48d179bb049da7249d179ba4689a571109b4ed0e91a2f1b) (k 6 12 0x4fa2e91c6c9ba72b7304ceb12b09354ed374ad232d62056b29888a3a6ea2c46722d471224656087b2fc5391e4893a52adc389129f54c529652354127f434748e3719)))
(br 136
(br 140 (k 6 9 0x54d410bba895f269a1264a9aed122258249d1c910fe305765147d29498b051220c49c4c7f4dd2329) (br 148 (k 4 7 0x16b4254544c32d3e2d6769196e6855b31) (k 6 11 0x11375113a12bcc12641428fbc884872a1c69321a6479ed1b12512bb069a865099a9dcc49cb768eb10bbb0939aa9bb511091e539142c0923559b88f27cb76653b0b755e129ccde6315)))
(br 132
(br 91 (k 5 9 0x2b4b327c8ba9c98a74455232477b5d9614e53a2751f48d6aa10b94a5265845d4ea4499) (br 101 (k 4 5 0x47d5f1768ac5c5ae3e8aa5323) (k 6 15 0x5d2f35326e5cc5c9a97ba3a7c50d7f3f8b64a68a276ae2e88ac5cce0bf5f13a9f2bd3f3d90a5151e5ace44d4d32da8ca7e8eb585db762e91c6c48e2a2471f49889194a12353a4c6525393128562df)))
(br 140 (br 92 (k 5 9 0x9f45ca72824c93a8b95753adc4494f1b22b391128aa2ecb) (br 96 (br 93 (k 4 7 0x4594f571655ad32539378b9b45b) (k 6 14 0x9f48c224a9a3b3d594da1133d2056a23b472d96916ea20f2419b45b2d652a72764fa466b24616ab754c9f45d4e35c7c4594f150b0c7d029ea2a4551e1be4cc4ca72b65293)) (br 72 (k 3 4 0x9d16e8d93a99) (br 80 (k 6 11 0x2721349d389329e939a8a9cad11eafa7eb7939a8aec48d965b9454ddbe4ea371f27227f3ab095b15) (k 6 11 0x2ed2924cdf274a182c9029d4a5be9c84eb7d4312483511264e8818fa536127e599ba2096b4113a5a86f86f511e4b55063e71))))) (br 92 (k 6 10 0xa7226a7a2e9ba56b122f1516120491459612453250c40add4f2908d9971f4de534113e8b841d5c22eae50906a745d6e9c99731) (k 6 11 0x139272349a652e869ab7c6e8e25691b103575a4b59c89c8f2476765b89f2dd1f6128e9e8891e63e5dd4c48d129cab33798b04b0853ab4475125bb067a0a72d4df448ca48d5ac1988fb29))))))
(br 136
(br 102
(br 128 (k 6 11 0x46d372a640a6eb0a3646f12a9040a9aa9a9afa136a99bac3695e42364aaea5ab097f2931296ac23058d94afa586da8d8915851b4a6bb19) (k 6 11 0x2ed15091a6f335894e205768a8d32fe53250bb4cd152668ac24a95085da2b792444dd1b8a962a938cc426f792449a3a85998254a9ea21f459949512651b4a57719))
(br 137
(br 139 (br 95 (k 3 3 0x34c24d3e8b) (k 6 11 0x162ad5cc9997694cb445a765386b578796584789637e6ca2a538954d77191374a5761ec6f5395e404b14fad42bccb478bb408bb27d3b32e6edd0f69d8509ed772c5374a576659010f7291cd3ed3)) (br 73 (k 5 9 0x57d074fe324fe5a5fd4ca2a533b08f4a54554e3347) (br 79 (k 6 10 0x53adeada2cabc6ccb1a625cd366d1b8c9ba9bd1ccb8c5ada8e999534de0258d7c58947948ae9ba373b) (k 6 12 0x16f0978c9ba69cfd5f14794a6e12e6f95e539ed0237e36236bb2ccbf258df29caf2fcae34c6b22c7b29cc637c5d92e539ecdf3b))))
(br 95
(br 91 (k 6 13 0x8d54cb52943ea7e523163291424790432cd361229b22d3b46d3e23c8d27d5ad920262a842d8e68da5641d16a9) (br 79 (k 6 12 0x2448b2d6458a6a19cc4599448d434deb6b7c6c246914d844a02dd45516699268f08b24d1f0711e11293a2e8f458ca48e6e4dcb69da368508f45a768d8caad) (br 139 (k 6 13 0x9daa454ad46f112a52bc8d85709d234795348c7e5160e2588f439412350a9b0838d8872bc839d91b50d074db4ca091a43a2c6f84dac502478b1495513668a2965293) (br 145 (k 6 14 0x15140458ca4236025898a6caa221e6e3668a94a6c21c8541d36699664a5275b26e2b6533b10e59926a0a3b2b2029ba331b) (k 5 11 0x52a6cdf22c5885aa6c830568db4c8b3888b5160e6f95a284ad5146fca5273b)))))
(br 88
(br 79
(br 200 (k 4 7 0xc52b450c04dd08f50cc5070a14d929c5ad725) (br 207 (k 4 8 0x20eacd1456536358f7374a44da3d1b) (br 214 (k 5 9 0xa89429b1361992c6b09b3991e4def67b11f6b26e94ced1b) (k 6 13 0x21c9b8b5949593991e43a6d7b0dd4d9ac56cca3991e1cd37bd9ec1cc8f3d8dd2ccd76b1591e4499b959126533b18ab695a80c6c48d0723d360d856358b334ed616b2926ea39cc8f3d9299da37bb))))
(br 139 (br 131 (k 3 4 0x69d15531235d9368f) (br 155 (k 5 12 0xa910ead2a69d83648c4e1f90e3da6c438f65d91e831364190e1fa1e6fb4c5d8832ecf6af136a7) (k 6 12 0x87dfc91db4a71294d92956c9469dcc4b662a0d845aa4687d6cdd2c2a2a374f1a65a9ba87d0c496a6b08d343e5248cd329e3701))) (br 145 (k 6 16 0xcda6d5b24a839ecbb24a95a63290a39bc1b09c4b4d9a65988f5d8a8c95471e4ad3d90e2ed474ceda4262b370c89438525262ea487e5c87ab64a3169e2b6c54960e4ccbb365474a663452031b) (k 6 10 0x107143312b4adc045092e94925405074ada654dba50cad2254f41e1e931a68784499c531127b9ba8a2d50f4b652405438d9454a5273b))))
(br 53
(br 67 (br 186 (k 4 5 0x1a7252249192e4fc044deb2dd) (br 193 (k 5 12 0x9bacf3f6bc9fe7c5f25c7f1bc69ad6a99269ddbc4bd3cdf) (br 200 (k 4 6 0x1a71724c6fc8c45d1cb5926a9a4767) (k 6 12 0x4bd3d3f37c17d3bb78fe1076f4f89492280c64a95467e2d4974de9e6fd649f8c1204918c96f699be5484bd3d3f37ecfad28e91a2e10248c64479bed32a6b39f)))) (k 3 5 0x8937428f7754e5319))
(br 46
(k 6 10 0x6cd049daa6571ec365156e84faa63dca4a2cce320f64553ed313e449ba3fd7c94875244899992580c64a94398b59)
(br 186
(k 6 10 0x1b28ac948926646e2aa12666ca2add0811964a449155089ba62d92ed156e92923747655618089bac28dc5491a369b91d98b644de63334a43daa6a0c06ce87)
(br 193
(br 39 (k 5 10 0x2dd190a7a6c972cdb28a8cb5390f53e02404dd4944cc653124687ccd07476b287) (br 32 (k 5 10 0x22a6cadc8a8b76ca025385b9a64dd0457176539128d17baaa8b53476b287) (br 67 (br 172 (k 6 13 0x57d0f2c25556d4ce6e8da8b411365ba0e7b0e6a2a36516828d0d343e2eaf926b5a77bf236a2e2492a6283a66b69074cebaa2d4c91a371d) (k 5 10 0x14e599364ef7e8d10fbb9ec43e5240a378912bb09339b933a2d049da375328e9da471d)) (k 4 5 0x12522499a2aa11a68ab74bca5319))))
(br 67
(br 200 (k 6 11 0x2528ac948922aa1252a3b2ab0c04a9b744492594a031909bd1cf6af86651ed6a98a73656e4a5339197b5ac8b4ad2767) (br 207 (k 6 11 0x9729cf6b5d1d530f6a9adc8aa5299c8c4da4c365294564a34d12508c5a0ecbb4d8926f5f2736d809534ddba2ed294063359) (br 214 (k 6 10 0x948bb8ca12891f4195b25da2b251376c9768ab745853799a2aa109dc5ede9ba0e3128cd555d4567ea7a1f0108f225379989bcfd4f26f6f43db23648924e524a51b8a89bcfc9ddbd4f43e0367) (br 221 (br 172 (k 5 9 0xada4a53ccc54632929babb24ad92369bac292a9b0123692c542bb538c901495a64f9194aea329) (k 6 10 0x28b4129e6fd4c8ac749da1e69a0e5168234ea64563a251376c8b332e664de2a949e48c91965d3637d6ebd9a641)) (br 228 (k 6 10 0x26ea2d05230df43eee7b0d929c79bba34465b2635515352580d4ca9a37892666ca2b1d14e17719448a74dcfa9288caa2a7455424a53929e98d757d253254554d809bb59) (br 172 (k 6 11 0x5853798a4b330998ca62449ba8daec92a6e44a62d92369bac25864a5de9b011894751e8dc545555b4dd2b49531bb89da3719546a729) (k 6 9 0x34d0726ea2d04539275322b1d08cde55b5388b46db24de2a23553949e48a8b325db28089b2dd4e41)))))))
(k 6 11 0x2de9989ad92ed294544552944cc45d8bb2266623d1b8aa844ddb223d7699a2add2664cef25e48946d762ee89194595865319))))))))))
(br 145
(br 142
(br 141 (k 3 3 0x6fcc45067b25) (br 162 (k 5 9 0x14218a99c95630954541302a0aa31924a5c4b1272718396ed9) (br 197 (k 5 7 0x6ca128ca6c23e4a839826b32c839079c849ccc83c7cc58c9b2b9) (k 6 13 0x4e52521e6ca662dd2c6f94f929ac929333b19acb0838face398ad99a933d8ada327b698698f647af6adc9447c1cc13592504d2953a47c1cb711ec14d9252dc24b05764f4cd4c4b93059753))))
(br 140 (k 6 13 0xb747cbb1969d97e4f51fb5b7c1c4812a4a14e97662849d2e02a88bb6cc944c541a294132ea61ed3b32d730709b4ed7e4d6961836554e7b39) (br 132 (k 5 9 0x17d4d4b9314dd53c659414a6369cc0459e721736d34e829ac1c46d3937d625f90746d9b31) (br 138 (k 5 9 0x13d0d3316365b8b965c04c12369bb642fe4ac0ab329) (br 150 (k 0 0 0x0) (br 148 (k 5 10 0x32cb727b391a69fc6cbf16211e62ac4a93053609f58b4d5a26c5f5f9455067b25) (br 128 (k 6 13 0x9ece4d914b4fe4a2fe725054d9e9254e53d249314f492a0f41534ca4f531273411b34d4e925304b739d4c3d8d665ae426e4a60a733709f9e88f27d625ed9a23cb6cfc6591f974396e21cb734d7f1b) (k 5 6 0x1628fcc53d1768db044f8b75f9414c55149976d9))))))))
(br 148
(br 139 (br 140 (k 6 10 0x52c5dc4ca88712b54a988a72ed8252d69b0b2ca5ace52d699e89eb06263059a5fd0c368f6225525ae6227c992d4ad2bc9360b7c66a7a5f94b2f9594f5133358325) (br 150 (k 0 0 0x0) (br 135 (k 4 7 0x405312b4a5b166f4b5adc956b32cdf) (k 6 12 0x16492982aa8c180a626518258a6c2c53780a3a891963898a568b72c7254767e37ccb989312f9014494a365258ab4c1726d17ca526d6e494d38d8b92a4a524cb16f845927152955abf)))) (br 91 (k 6 12 0x296329898b4b13c87dd5591a65aa333d262a8a824097252a1254afc0d50f4b5724ca32cd2329e88ca4a17a5679105753899ac1) (k 6 13 0x11e9cc94c137c938d34b4bfb58659836b139313047249f4249eb2498c152a7c98838a264bb0443b2e325a91996d1c2c44fae5be496728d89e99a89c6531495833b)))
(br 139
(br 132
(br 95
(k 5 10 0x13a5092658b7c839168f11669ab441d4d4c516b715b459071b16e9b)
(br 110 (br 137 (k 3 4 0x5354514280ce531) (br 67 (k 3 5 0x465014dd1f1bf31) (br 60 (k 4 8 0x1370de49a845114e65926c0a04914c45092359) (br 172 (k 3 6 0x475374e54341cdf) (k 6 14 0x1334dc258724dcde40926405312048fa626fe2498d349b9bf412e89b9bc53a049320298a9a604bba09742e2449bc0531129422fa5d0e4489426f17653a046f9769319cf41bd6b2067a410d64f8de4f))))) (br 140 (k 5 8 0x9fb2d612b4df4e4b2a82514a0d96663363e8e889dbcb9514cd9ac1c273659ea269a99b31) (br 90 (k 5 8 0x20e898ea58a84659328920e9c96f4de6b01101a0ad244a6f31) (k 6 12 0x65e3d7d29a6fd1d59236659bf352dc6042ed6e54a4e799eab25899b412022de6f4b13546e0e8094d8f8589b280d349a93d4069b159b94d20f459ca4e5345cd045bcde62d3)))))
(br 128
(br 141
(k 6 14 0xd329626ccb2dc9f69a6f3d09daa627a6cbb29c7b9eb74a11ba9b837a6cacafaa3a7da65ba1c2047f1bd3626d1e5393eb13346991620c8b26c9f1bca5428438de9b22d1e20c9b2956ebf)
(br 92
(k 4 8 0x1131325b996d31a73743c32d0e66962a116ebf)
(br 155
(k 5 7 0x26cbb1ed7b22a3d93325276578874d976c127a5f99ab7)
(br 78 (k 6 12 0x41d3d4c539263252824694287d341b2999a46c9536d564cd838bf5293343c918adf4879314564a5b8b7a687b1226cb4c8d2846cad60f6f0415b49169a96a0889215392dd7e5663361) (br 169 (br 57 (k 3 5 0x49543304b729acb) (br 50 (k 4 6 0x1254c53d159839ba98d049ca634d) (br 43 (k 4 6 0x16acb106afa968797e8f) (br 36 (k 4 6 0x505514e460c954d2733d) (br 29 (k 4 8 0x13147a1c2f24a98914a0aca71183632634d) (k 6 10 0x29b254cc92c9d3124a12643afe0e5b8b565a042dc663491a58860c953324b274c51e1111e359255d8b56587c5f8692c498a3d0e32c5e4953122965389072dd25306c62d)))))) (k 6 12 0x13143c87a332509b99a63071bb4d2964fe821599ea7293a3dba56460c4e3232cb7698712728f2dd7e564c11058129a364b7b6b02551f4ca182b5374d32fce761))))))
(br 140
(br 96 (k 5 9 0x11f13ed91766ca3c24a8744d631c6a6811b2a58d9898bbacd844e4df9ea664d5128f9b337) (br 108 (k 5 11 0x504911399894ab713d5ba264ec911acd324cad5f94b4f53e5dc1c488bfa09419eaa325) (br 92 (k 5 10 0x2dd4327a9894ab2aa22868e9d10e6689da58d63d9971f0d332e2632cd63cb1456a4aa7) (br 80 (k 5 11 0xcd4d4b7c755950427cc565a765f1966f95a895dcaccc45d9131c5254e91f0711ea5) (br 72 (k 4 8 0x9f358825f932c5132b0a6f1f14a9d) (k 6 12 0x4ec1ca5374b0b22539768f9c4a094b5113b32cbb4f469b2a3aa0937586b3310ad9889d12699b160e4953d6e94a4747b5dd69374a5505514ca042ecc547ec2566a2475355666289))))))
(br 108 (br 138 (k 5 11 0x22cb91cc8146cbb172d3235370735b9a65895a49afc2e64a98a6f0f) (k 6 15 0xc111b6ed05512e4c5191488dd1ed075882a53550d2747b746996a7b17e6e9a707a09824dcc120ea68f64d52734dba60d06c216240de4589033d3067234cbfa8c94565359b8bfa0a1e1734143e3b31)) (br 92 (k 6 12 0x162dd28ad34dd2d0ddaca1e2866a23665b4cbf4ccdd43e3b312735123e9ba5a32d0746e634113a6287f1b62aa8841eb3153166325) (k 6 10 0xa724cbba0cf51f54450922a8a1f1528240a364f51f92aa31d11f315514e562163611414b5631b13958cdc9d8a90737c96c6c5aa5a87b063b31))))))
(br 91
(br 102 (k 4 8 0x38a0e0c662b92049930509) (br 95 (k 5 8 0x45ae4c52a42a4592e66210c29314e217d1540b645098b09) (br 158 (k 5 8 0x424a130460ad4a0aa250a6260c643094260a630f0f25a8d969a1e4f) (br 179 (k 4 6 0x494b28bb43ab3191b2afa96b51832d) (br 186 (k 3 4 0xd34c46989eb92630f) (br 39 (k 4 6 0x22a62a2cd32ec83a4a87) (br 67 (k 5 7 0x21eb924a5cb650917627492b6697192628f94b4ce4a8ce7c6ca12989723054391) (k 6 11 0xb54b50f28f19266ad8758f9334eaca1c5312e5b28a98b4b1826ca1218b4b16ca59ecbb8ce7c52e32464c54c9422051b60a1391))))))))
(br 157
(k 6 11 0x1b298c944f6328aa825885cd04b8c65b214745a4ab954e630714127d7220462ae632df262a09416cc6c1e53d8c96a87a36c1)
(br 163
(br 73 (k 5 11 0x44c84a32989b24c44a898d658c1c8c98a9ea6258b7c57c1e4bb8cd85991bf5347902c1) (br 61 (k 5 9 0x4dc1cdf32cc146c2ec9b1729716c6fb4c9637ccb3051b1394a87) (br 55 (k 4 7 0x43a3c3ca049d20f6f1be849626cd151b) (br 49 (k 4 7 0xc145a7c4fa6cbb10e5cb2c6ea5b1b) (br 43 (k 5 12 0xb53646f91e4d95e3996665d2d9b2364e972a2b365b236659be46d3ed32de47e8b5f) (br 37 (k 5 8 0x236bb1ccd311e60a369b32cb30e64291e6f99660a369f) (k 6 13 0xc146cdf11f37c8f27ec2232cba2ade5063783237b309f83a866f996609138ddac4d8561da36358e6182872e5965d88769d4c478e64e93e27d092c4d9a29728d84ba6ccb2eea63f)))))))
(br 169 (br 67 (k 5 8 0x32cd31b3591333672e158bf3529455e4a4798244d1f839be93) (br 61 (k 5 8 0xb118313334629b3590cdcb8bf3529443d1992887ac46b44e0e609be93) (k 6 12 0xbf52d5b0c1259ad1b34ccb26c1accb26f2e158c12fcd46ca946ea9a4ba6233919389193653247cbf2c55b2d2a5ab66b26e0e23d0f205826fa4c89a96698d64d9968d84eac4bf1ac8b2ed266f))) (k 4 7 0x12d2fc83a3f0923e62c6423c9d92a0e5cb64c1)))))))))))
(br 91
(br 130
(br 134
(br 108 (br 96 (k 5 9 0x27d4e46529689114ca4494a739516a689331d29a8ca3a5adb4b9) (br 145 (k 5 8 0x58a22992224c92958ad4588bf565692d69a88a36d1) (k 6 12 0x9f276afa8c6320c932ecb58fa245a224cb54c8b134499a69b4a8a2248972589a22c488ad48db467e28f295153b4e53fbb8b52e6d222c95a3ed1a69ec42c9f475322453a345624e572b3))) (br 92 (k 6 13 0xa3c6559524adb0ab4ab2a4a3250499344b19f8d191868ca48b4f6635708353957858aec109f20d4e3e9325fce4cb) (br 96 (k 6 12 0x9509ba1f3b94aa2bb91d5d499a3a9c4c8a78c88ea4e531f1194a63e479be5b5234ad474ed2749c2c264d1248d1264da2d89951aec8883292aa7222b59485fad5419c932b1) (br 88 (k 6 10 0x29c9ead4a3aa3112a298ce42629f94b574e54e5bcbf4448e92b395aca488a6498a224c82fea2d8d5e52d1) (k 6 15 0xa527e9ba468f8fe8585de528fcfc5dc8d311592661620d1d2654ea5ab87b0f26fcc4b3b08475a910491296a2b0a656956531a690b2ed1f8db4417568d1c9928f51538ad28246a657711)))))
(br 140
(br 92
(br 101 (k 4 8 0x2944ea2d5d0b32b4f2699430926517) (br 141 (k 5 10 0x7f0c2459329d0f68f91e4553d5bc8f22aca4fa9c9eb1a4eb6455d6f51d3e3063f0b) (br 156 (k 4 7 0x277472fac4a8256c553d2febba6e8b95f0b) (k 6 13 0x11d19134c8311cf647cbfb293f4dd17a589d24d175af164fd272d347959279d91585d0c2793748e96c59231329f9d8509ecd3958a534e162824caba84a7c9889e5f91d1757))))
(br 96 (br 148 (k 5 8 0x65104499345dcdc5a89932a9c48a625294e36afa2d63a71) (k 6 14 0x164336c28f27a8f8479375758539858a55f46d1056d4f5b2595773705dd239ba0cb351ca737e1624ea78f8a38a91f4fc495a4a35d8aaa836d14a8d105b31b)) (br 108 (br 90 (k 5 11 0xa14441eebac68dab6a3a9ecfc6986a219363689d52ddc5193652da440ae294a3668a2323) (k 6 11 0x2cc9c87332d398aa461f55d4f51d59a841f539a0ae2a8a224888f46d422365d445a2a514e9b9969c89f2828ece67e2370945e462454a9d)) (br 104 (br 136 (k 3 5 0x4ee52b2a9cbb) (br 141 (k 4 7 0xa10f6a08a546a9d0b0f6309fcbb) (k 6 12 0x10b08ad5e924190b5398b2ed0bbfca44994e5dd14539764c95a2b6ff370b555e6e2d49929652a2dd420d49594b513f53a935794923a2dac2cc5f1ed3148c7f4550b94a6edf))) (k 6 10 0x13a4994ead109334919196a504a8c747d2b54a59a64264a52d54e5dc44499155d89d29d7742c4e95a8ea7b315a83f96a811231b23d4aa1)))))
(br 152
(br 92 (br 101 (k 3 5 0x1154a51f42517) (k 6 14 0x11d22a8ed1d3749c8aab622ed70f45c3390a69a92b693a5190f5949da129f45a7a29ca314652b444f94a8b48e3a1753d41d5c43d1f45a2e19a835d4174f25290a50c754ec114e93a4684a2f39)) (br 96 (k 5 9 0x8f177592b33711a50d3d16a439671d4a8ca1be5ac74e32926f39) (br 104 (br 148 (k 5 10 0x475474dd2723a474b10c74e5a8adb2d5d231224094a5aa3a56b7c6695b11) (k 6 10 0x8f07b15c8d1cec3092f22ed1f4f6134522a8f91f28ebbc548b16a91aed4b84cdc5348b52ca1a5aa695c8f9ba8b4913db0a6f59)) (br 80 (k 5 8 0x11d2ed3d28b494e45d91a27b452965fcdd624f56b0928ab7ac25d92651d2b53a2b11) (k 6 12 0x4a447a8a514a8a2a5da97379c96f4dcf26751109dcea3a719484768ec4a2a29e527128a9bce4ca0939d8964db7c1ca9c9cc5d5ab109523d3d3349d27a66ca53711e26d4b2ee6e5acbb94ab56309)))))
(br 143
(br 132 (br 145 (k 4 7 0x2765632e6e346535737d4d) (br 138 (k 5 9 0x9d2e51b0afa3a2eafcdc5c91b55d3751d5f9ed042e4b641a6e5fcfcafacab5a8eab93a65a372b) (k 6 10 0x11b50d5d1625696568cf51d5154115a68c9c499064d97620d172fcfc506565de16a39474fca0dde364a4a5906b9276d62b5be15a735149d5969a2b596b3))) (br 148 (br 96 (k 5 8 0x52a5a668bb24e4e8eb4432cf46cac6366ee3463ab9) (k 6 11 0x56d253d2d6a38afd151d3d891264ad2c51b598124fe53974b5529575ae46d10fa20d4e6890b2d34332d661e49d27c8b32d4a50e7e91ae450d6146da258572d9)) (br 96 (k 5 8 0x27a5093d5b66eb49b21b29fc9c53db4184a7346c2abc757341) (k 6 12 0x5e5895a49f91b5994ab929aa2aae50cbf5c9458dd249ea3ab6a8a26e8da8aa11c69246da23453d2b68aa7f4146ccb5c8a0ae6d25142ceda9ea9a8ad06c2d90a1b0a92247451b337525a351))))
(br 158
(br 155 (br 132 (k 5 11 0x11742d3549c588a3ded6355d514d68285c5495a5285acd3f) (k 6 10 0x26682d105db0460d5e835912342e9aabd2455d82bf996b91175cce43e9724e4b958aca46d1555cb6d3682d90add5e1665a72a3abe6fa4729)) (k 6 11 0x5951d10baba9a8dd24c107d345798ea1e91a172916187a9a2df472fe37414e4a38abd7d8351e7e8593f4e4bf42d6709))
(br 161
(br 149 (k 6 11 0x2829aa9b0f49d3f5942e49dafad69da1f150f69db26b49820e253972d15267f2905994a47b4d73b78b957894ab3155a567536bf4721f0b) (br 104 (k 5 9 0x5bcdf2de6fd1cb79bf3b42c2c4ad8a88f85a132910fa4a224ed0b94cb484a22a2c5d27) (k 6 14 0x13f295b25898287a228aa4e96a842fe3694a5b4922a46c9fc5d2784a52ad19a305154fca6365293295a22d7eb9)))
(br 164 (br 155 (k 6 13 0x272aba6b1543c29d358aaa31110b32d5155e126c9a2456226fc8c2ee4626b6f37e8e1a256dbe171b223292732d) (k 6 10 0x4549311585dbc44515c4b4acbadb3f0b94a6af5f2de4eafa4465227f575c869cfdaf8dd1c17329366aea6a230f)) (br 170 (br 149 (k 5 11 0x849734727433612b4982ac9729cc546897260a83292730b2124c8a0a8a8d5754d6896d3e972d9) (k 6 12 0xd133612609729cc5449d4f29172535a30b15a9499a4a5a260aec2fd7250a7485a1e8aa465355d1f5a234572d9)) (br 104 (br 173 (k 5 10 0x2372950494c448aa8a42d15a0aa242eb24451542d41575516c9724465337) (k 6 13 0x13f49c94d5c94c454d06ca2b4d37d57a0a5a0faa2b646ca5b158885def3156146cabf45849093657555ea232357446533723685aae4752d60a2aa695136485acc94aa2a6a5ac125284c54afcfe6f61)) (k 6 12 0x2a28ac24589329ca121398da1e8ba2ad92c5111b25ac2543611b24ae46b492b59a2a6095f43c9bc55692573f272c113a60b66c22ae9bca4aea3b392fa8eb66b63648ac26dab9))))))))))
(br 133
(br 88
(br 105
(br 82
(k 3 4 0x8fc745cc3456a1b11)
(br 138 (k 5 10 0x9d895276de4f95e87cdc9b9be87cf487ace9bcad0d) (br 89 (k 6 11 0x4dd2351c4052b51cdf6f2aebf909b787b9ba8e9f282b4929a58b94a57791a4e958d1ad87f27e6ea3c7c49e4a8e8a29ce230f) (br 145 (k 5 10 0x4950d4dc8f9be87b4486a033d17f43d6792a7a9ba2286ab48795f2b) (br 180 (k 4 6 0x849c4d924a9e8df34511476b67b) (br 187 (k 3 4 0x1a3014352b) (br 40 (k 4 10 0xd14b4688d1ad86c95b5b68c8314e4a869ed09) (br 166 (k 6 11 0x129544d921b1129292c241ce9256a7a1964a2d4d19b927869ec4b47b8fade279be445018795e2710d949b288a121a256ca468d24d9424f6350652764aa4a7a51d373460249e1a43) (k 3 5 0x2d4d137c6fcec87)))))))))
(br 90
(br 93 (k 3 4 0x1b52d2949ba3f23) (br 61 (k 6 14 0x23d0f22e3ba7c32abc4fa3e5b1b247c4364641c9c8fa570f09e2195e23f4737948af37d0f9d89b9069190c3749d0f47c1babcdf3a925405098b90e9b) (br 40 (k 0 0 0x0) (br 57 (k 5 9 0x1363fcdd0f37c6d21a2356d4352d8083691a9b9290d9ea56c1) (k 6 11 0x1062bc7fb7a77374ad2d43c4184a6ae9f51caf37c9ec3c872309b86a7a50840a0e02a50693288216ca620292ca421c6c57c344c90e37a3d36c1)))))
(br 135 (br 73 (k 5 11 0x2969ddfc5164a96a4e9dd6ccb85e56d2543202609433d24659a0260c7c4394e4c9432b) (br 89 (k 5 11 0xd3b2291ca44a52792a2a8ea22a19cc80d146ca74b9) (br 57 (k 4 6 0x6d14426e4a9ea57150651e6523aa2e7b) (k 6 12 0x5d1b443304a50461953d21c8c2048f608b94dd3d8a94a172a2c95735253d47e468308e2e9064b14a60a4613a6d304a52026097468c8d365b0792872237a8d2ea463648bade9da04b923d067b)))) (br 80 (k 6 15 0x4fa3eb34541365dc269a88a022ee2a5289f47c9d59cdc36ab652a228edcc8a836d349e91b1529447d0ab39bda4929159bd2c9293e26c8349d5e425018f9bf2310a579772d) (br 70 (k 6 12 0x8f2bcdf129c8c7d1724a18325253093463e4795e6fc8c8fa2e32ea3c7cdf59d2791d0491a9286a874b15e4a50db790a9d91f23c9b2be4737) (k 5 8 0x49c3fb5ec384de7d4bab99f93a7c3b9369ec7c9ba4eaf))))))
(br 102
(br 105 (k 6 10 0x86a4ad124a91264496524cae494a3a52838c8d33191a2b6a322664a2b4a986c44549330913e88868a351159a4701) (br 135 (k 6 10 0x11529494b048eae4d10b348cc146a8245d2748d0252c042b4c59ba86535292664a95c44809a25ca2a4c9732e5916094b19) (br 140 (br 65 (k 5 8 0x2956f11d5c9329f2bd6722adf0c1684a550523948c1295331f) (k 6 13 0x5d926c11ec4facd1523e6f95f4b23e6fc8c235823da2a5991c8897346d1a510ad235474fa2e6f85da95238f96c608c1468b388a3a650f622d828a8a947cc127d666f)) (k 5 10 0xd14043466e6fa2e8fca440416eae8349d474f901212838f92751d5e47d2b51dbf23))))
(br 74
(br 136 (k 6 12 0xbf9bf2325a182b5b78b5c79bf5911eae8aa475030f2dab0868adb37a4a8626d6155d2792a1b9f15937d0fa6b4e2972a4392d94e4460a46508b387e0cad137525434050dbf8b5b79bf67) (br 128 (k 5 11 0x5aa1f291d45d9362fa648d1ed4d2cc5651ac1142a5) (k 6 10 0xa689b4ae3a8aa1ac1115a0949a8ac223e93c8d0f2d5821070f132d35cca415c6548cb98f87b16ac121f23929414a51d8ab4469a825991f4ae461b56b09)))
(br 67
(br 143 (k 6 13 0x4e454e329196a87c754558d0909ec3c55e73192b7234b4b58e86cc754db6919b1894c8e134b21268549266978326e37d6a87860c64b543e7b75) (br 135 (k 5 9 0x555494955b1663d94aa6cdcaecacb1a669da32aba56455255366f3d282a29299ba7a8cae74b) (br 71 (k 4 6 0x177371bc5da0ca3b4c4d9274b) (br 111 (k 5 11 0x4ad23203472528ea12a3b46b9a334b2324668f3d256998d3a3d9d17) (br 165 (k 3 4 0x4dd251849d) (br 186 (k 4 6 0xb39bc8345cd314a3d982b5) (k 6 11 0x26e49a8452ad49da8e8bb4c5aaaa6991920c65936a1182b59b82ceb3372ceb1c6d53cf8b3294c1c8919284b534e8e8b9bc17c598f64da866e2947b3056a4ed5369a2f83)))))))
(br 158
(br 39 (k 5 8 0x60a12b5194b914ad3129bf8de528c1424b94f90122b193461e34dbe79) (br 32 (k 6 8 0xc12cd1548c294c141c3c40a3a4c8d12e4a92454ad304ea960260a12b50759493b4a4818e8b321a3eb05323046fc054a79) (br 25 (k 5 9 0x1232cd328e94ad31826294a8314a60ad48e845b04b34c9015354a79) (br 60 (k 6 11 0x48d0f47c1d57280952464b5608c12a50142503292024347d608be369664369a84a642531943d8243d668aa471d182489192e54237e02a5) (k 6 12 0x94ace9ba2e9db04b3455231a2608c13145ca950620ccb0f1664f8b34c8b34e95256a2a272d12454ad31a28e8f636847b4451404912654aa69194dd0160a12b5)))))
(br 179
(k 6 11 0x5766e8ba8ea1dfd4b1828a8c11a74d454de277574dd47a58b31a68f17859a9a8a9bcd31a659d2c9e1a68f2fdbc48efe4555bb79fc69a96df)
(br 186
(k 6 13 0x4e4b090d4758329182b4a468ad054d1198ea9469a96a0a6e22a9f5dd6f5fcdf45e320fb372e45766ea6a969cdfd7751d2737e465b51d5361f59)
(br 193
(k 6 11 0x2ba86ca4992944a66e87d345991a3688d3e8a9286225297f24f494aebab689f49cdf43c87c052ba689f5fd775bcdf49e1b59)
(br 200
(k 6 11 0x22aadc5ca525a86ca44de534d0b31b48eb04a54c90127cdf43e9a27c4b66f7f5dd6f37d0f49e52202c156ca54562f59)
(br 207
(br 172 (k 6 12 0xba28b0f4b6c24a511425365351768c949bd243464a94d0c918a15352343d825994b012466f92d93a8f0d09f9bafeb79be87ae2295155dd6f37d0f94896b062f19) (k 5 9 0x4b448d1543e528bc644753248d0f9490943e9a535158bc9448e3aa2aeea3c3452a5337))
(br 214 (br 165 (k 5 11 0x4956d2d2a6d8573157a0a5a9cd6d5550c94a1248e331f2de6f9458fc344ccdca5) (br 25 (k 3 4 0x21f4d0b987ca517) (k 6 10 0x17f5bd774ad0d21f3721f2706f17c8aa3ede49ca3a6f6f4f9434ad195dd37878b4a5b3b26f47bf9014ad0d6feec1fefe379191949b4f9370de2f91c52b4ede304a5344b94761e34dbe4f))) (br 221 (k 6 12 0x3793ebf9be8bc95431618ec7d3712d5b5825b68291a2a52c6492a6f091828a93726e6f0fe5f22a8fb793751d2726e8cdbd3e2466094b372333b4b6fe5756d4b54d2871d87880c3d4745dbf59) (br 165 (k 6 12 0x4b4b78de535298f9be284b9304d1879398bc9447c9db04a548e3a8b95a5c517b6a5b19232919394b5458f941a3c345dd099494b37) (br 25 (k 5 7 0x479be87a646fa1f4d2fe93a1e6fca480a3260a2b17) (k 6 11 0x43d8f2e76f4ad77434b796f4fafe87cdcc7c9c24f2334c699fefe3786526d3e233372528ba9b7312d464de2fe1c378be4714ad3b78a55756d4b54d4761e43d2334dbe4f)))))))))))))))
(br 142
(br 139
(br 140 (br 96 (k 4 6 0xe3531768f24a53977290f23da765097eb9) (br 82 (k 4 6 0x4fd934c45dce4cb08f6c97707) (k 6 16 0xcd2e44f53a4985b4eccb6c97662c1c1a74b258b66597c4fd6552cf2286eab3ab2314d12e5462850e344d9d0b26284c53470a669ec9c9be142d924cbb838b5334f7690f68396f9d9365d99731))) (br 135 (k 5 7 0x172535b27b0f6d12525cb042a53bb0ade9fa5331) (br 150 (k 4 8 0x1392c24ed5b32d728dcc5292529ca631f) (br 152 (k 6 10 0x304d90bacf5158dac25ca849f97b1be9fc6c8b32ee6d311ba0afcbaac25ad7b46d534eda6304a1364589b2d35a91b34d7f69) (br 146 (k 6 13 0x9f983294e4285b29c9a25ca7e08d9967364542d92e60e172d92d5834116a8d0a5abed93460e13cda5044f60afc9fad25a4da282d93460ed3) (k 6 11 0x4fc9b4ec7f56c30515a5c7d6905fc7da217f1f5c8bf0b932d4260c1e7b4118a8d14b505079eada688c12fd0762ad49e858cf6dab09a29a884a533d196b93463ed3))))))
(br 141 (k 3 7 0x14959d2751d434b52b) (br 134 (k 5 10 0x18a6c976378bb3c96b23079b3ab266c642d5b24ecd162962bf0a92fdb2d3) (k 6 14 0x1314642fd679989ba893b32cbb8cac2ada86a4a6223298b64c551e0f531a650d2b466be26cd12fc5fc653141ea631533455194c547b0a3c17662d6da2b0891b64c554453cce4aa1a92564cd2fe3345))))
(br 145
(br 136
(br 95
(br 149 (k 3 5 0xa32cc9b2ae87a4d0d) (br 141 (k 5 12 0x26ea9efd97418e642546698b12cc431cc567f22e9b9bf5b2ceadaa657) (br 77 (br 73 (k 3 3 0x3048699a43) (k 6 11 0xa6a2e43507c597359d57ddccc1667328e677b28a9bcec998bcbda762c480b6460b161a47a8a4dd3b15e524ec5f830d99ba8a948b13659786a5a1d4c56690c80a8a2bf3762891589b35b)) (k 3 5 0x4696329252a8c3537))))
(br 102
(br 135 (k 4 7 0x3144ee62a4a4a95ca456c934da0f53) (br 105 (k 4 9 0x15ab1119495324694a58aec83c0515) (br 65 (k 5 11 0x2ee4eaba3c6f1767f24e9f2bc1f93ecb9963d9769da373f41cdf) (k 6 16 0x1365494b0123226d2b3451994876197293293f4a4e64ad3119737409254652b19737479194ad37c5868cdd494ad07466fa18a49a6cbb32ea624ca92c68a4649f56cdf4c6368d))))
(br 88
(br 141 (k 2 2 0x4fcdf) (br 134 (k 5 11 0x11f5f2763f8f69597647cfc4c96aaf1594cd369f0d12d8f64d9768327e5793ed3) (br 169 (k 4 10 0x41cad66c5053f92a92a3a0298a6e9b15abb) (k 6 13 0x4956d5cd4930651cd93d9773104ecf660a346d2b64a2b6924ee622765994a8d80a5b2904fa84da3c93b5a9a629a8ab45013147a366fa20cb32146fcecd3468d327d5b37))))
(br 81 (k 6 12 0x37d0f27c628fe499b28aa527b26e504b259d37bb90b3b17362a526ca1b2b28e3a83ab155e87a6c1fd479fc6c4ae7ebb) (br 74 (br 179 (k 3 4 0x20c8d2bc3d936b5) (br 193 (k 4 7 0x60936579be8d13680ad50f) (k 6 12 0x2d4a1176c58bb95a36658cc5987f2bd764f08d5d8fe49a1e6fa1c43537bfa7e879bfbb0a9499294258a2bd77ad20e5dd091bc5d95e9b4689b4056a87e7c5d8a9204ad3f8996294550a1f91))) (k 6 13 0x15328e3fa6649cfc8f13f57caf5d95d5b54d09b2ec995a9a30d8093f27d0f6ca2a2be57aec7f09f294faa6a1ad9454821d4875350d27e57aec7f13e87b65152798b59))))))
(br 140
(k 5 10 0x8f528bfa093b52e6b073044e97247a829ace43668246a6b250bb32d5992ca4df)
(br 132 (k 6 9 0x46ccb176659472ee373737c27e9a9ca365f9bf312963349d5dad66f9971f0bfa08b946d624ca6b07) (br 138 (k 5 9 0x56d554f51f237015448d972a8a6e172b168db55904da365dc96c729) (br 150 (k 3 4 0x3047346cb9) (br 148 (br 146 (br 152 (k 4 8 0x2eaacace5fd6d6b46ccb) (k 6 13 0xd310fada6d6b2ed1b0bce5ec6af95f4ff46b5ab656c9b2eeff452d6bf88334cbfb1e5449ad6282b1404c14d9a68d9978b141c28576c68dac5014d97e9ee0446d6246f5a52ea759)) (k 4 7 0xbf244d3acd345d9973927f1b)) (br 152 (k 5 11 0x282a6a6b1f54446d62d90a3a3e9b5ad5b2eccba98bf4e66e2fe3701) (k 6 11 0xa8a3e62b44adace9e89ba76a6ac535506b2a8b64a8a7b3911fa0a7a92a6a162aca73250a5aca82a6cf6a61a74d4ee6e14a7b32d7228e5da6f3f2fe3701))))))))
(br 148
(br 139
(br 138 (k 5 10 0x5049f2fd3946c2fec73724b8124a5fd0d5927e9b841d6d6b878aad6d7f31) (br 132 (k 4 7 0x4f5010cb69a829bcc4bf2833f) (br 140 (k 5 9 0xbb176a59ed412965f159a5ad693976c11822f8f6a2da4b2982a0a22a51764d99731) (br 136 (k 5 8 0xd324aaa9970f4b4ad97665cdc32c8b2eda69b97e24ec4d6e1f31) (br 150 (k 0 0 0x0) (br 128 (k 5 9 0x98d04ad9164db1665c3c5a97698cdc29536b58c1459418dafc658bb32e624c4bed3) (k 6 12 0x8dac4d90aca8ab1244d15a959469a67b0bb514da2c6d319aa2b44b93dcfc2fe829b9a687cc46c962a088d1f5595aa622d61ec1)))))))
(br 163
(k 5 8 0x4dd5f2c486879ac99b2d0aeabe79ac95f519452ba8d66c64345016687b4393140562d3)
(br 157
(k 6 9 0xbf35aa9d645893fbe931ae9379695ab52b2565498caaa59d59969519bc345f91934eea26ecaeb49b9bf53aca7c69a5b39)
(br 175
(k 6 15 0xd346430515b78ae3f8b73743c49cfd4309cade96aa3779ba669fa8a4dd3393a1f5b26e69a3296aec34b3f55d7e177912c59a2aeaeddd89baace125bba04d921a69a335daca132b1013159a4392acb)
(br 193
(k 5 9 0x32d9a37d471926e93ab695a36bf17665a3693b4ca8aae8dd5465aa70f)
(br 199 (k 6 14 0x15b58c96aaa69a325fd0c9fcad1b59cdf2ab5727f0f25a8c97e4e545465554b686b7ace6faae232bb32e4e8da1f53) (br 211 (k 5 8 0x2ed5b4cd2b196579bebf97f3725a8cc9c565574de5665aa70f) (br 217 (k 5 10 0x13687ccd43425270d39fb5e5793387caccb2ec5fa5b1b) (br 223 (k 5 8 0x8ccdd0f55cada868da56aba1e7b17f2fe6e6f858b4e7eaba1f53) (br 229 (k 6 10 0x4652d2fc69a6a8c97f3737caad5c24e564592b55d4d4deb665c3c9ba869997e6fa3634d192fe4eaba1f53) (br 235 (k 5 8 0x2326997f3737c959970f25a8c97f2fe6e6f91b9fa1f5321e93) (br 169 (k 6 11 0x464335598c97e56d4396cfc8cd9cdf14e3f9af4d4df546b634d555fd7665cdc5da3757127546b70f) (k 6 9 0x58cdc4399ad32b6bf37c8cd5cd59164deb665c3c65ab6a1a3695aae879ec1a6d7cae32aaa5a4ae1e93)))))))))))))
(br 136
(br 95
(br 141
(k 4 5 0x364b1314454fe37caf3b1626c88d3360317)
(br 149
(k 5 7 0x5f18252a3c56962534ad6c8c162cdc6c98b0d21b3b)
(br 157
(k 6 10 0x2c4b30b18394a3649b22ea611a6686b0717ec2812de5a93f3709bb64ae404fe4996262aa24652d57e670d)
(br 69 (k 5 10 0x404d918a3a92545db249b04868d2431444b4adadcc46ca02b309f9b91f15) (br 77 (br 139 (k 2 3 0xc1454a5) (br 169 (k 4 7 0x2c431ae24b69a43b0443a0f31162a5) (br 193 (k 5 8 0x1828ac95194c50718b4566ed5af6afccc10d825994b27) (br 199 (k 0 0 0x0) (br 205 (k 3 5 0x10d53460a0e52a2b5f) (k 5 16 0x6927d8a6c962178afccd432bb76d5b2e1f4cd0deb6e5b4e632f7b321a93)))))) (k 3 4 0x11724d830ad4b66f77))))))
(br 102
(br 135 (k 5 11 0x8d15c934d9969dc04a7159524994d8f69da56b1292c513b2a5499b91f15) (br 140 (k 6 10 0x3422ccc1c68d32949920ef2a75448395246d8252c044072265a1abb0c1468d26895a20c6f41d32c5) (k 6 13 0x39b128d9e447a36690e647a36a92644dd6150d491f53141c93a3852a6576244d120eb120ea98088f46e2ad3)))
(br 88
(br 135 (k 5 11 0x4dc2ce4aa1a9283a629ba6c2352d80aa26c9ed2b28b3b) (br 105 (k 6 12 0x14356c1ee6293a04194d12b6ad3dcdc4b62c27cad9b9033b102bb1252b66f2b22a6c8ada3a0295c6c29db2a8a030d) (br 150 (br 200 (k 5 10 0x14d2848323459a655315b2ed1b9895a68ac283a4b17) (k 6 12 0x11c9f4e499176434b29c9328d1bc4c9424950dac9e421a59ac9524c87350eec9c8bb26539468f3ad047965392651a8da0caca724ca664349c95331a3a025dad426e8d4d8f68d9071ed6b9f)) (br 90 (k 5 14 0x60d757d20299c34106ad9766d3047bb7a7628d3e1e8c12951a234c1be8c1294a49ed2b2ee1b37) (k 6 12 0x1093d96652a343d0854ec9f3684293e4ca766dd683ca124c9b73a11c7327f1a2c2815cd1bbe87b454b32953b46cdcad)))))
(br 74
(br 135 (k 3 5 0x96c0493454c5) (k 6 13 0x5b47d256329a2be8d1194da3ecdc5957610923d3f9baed5f9984693247d34811f50d62898c3602b510124cbb5498a6898246d424dd0d46d462359521d17c88c1264a164506314991a56b2d))
(br 81
(br 135 (k 3 6 0x53a770124d150e6c5) (br 150 (k 5 13 0x1474c59f6458a9995380a2a5dcdc56cf629d36959cca39599dabf0d13f1b) (br 140 (k 5 12 0xbb46c17737468e640ac28de3440a377d2568dd745dada6d1766295f4196b0d) (k 6 12 0x8e399020cac51d49da9cbb368fb3727f1b102a289f8d92b5061a4c47b304a50f57d1766d1f50d9b92545d332eebeb5))))
(br 172 (br 39 (k 5 10 0x9b2baa6a1b015443694a68ccc294c13caec2349b2949f2656a54e1ed9454c5) (br 32 (k 4 7 0x5a8db7d2a6a29158dd754d2026cc34c5) (br 25 (k 5 8 0x266a8a9c436caa8aec5a94aa6a1b012829ba1ed9454c5) (br 18 (k 5 9 0x27649ccd5121a99942bb2faaea9a86c04a0a1ed9454c5) (br 11 (k 5 7 0x86d0450d4c8a9a47b14e595335d8b52950d8087d5350d6ca2a79) (k 6 11 0x9a30a9c3ea1b652f225b799990db2aec50ada52a9a86c049ba825361ed911e8dc544c95d1354d4360229e662a5260df6f1fc9bcfd5f5d898b4c98c3db246e2a87)))))) (k 5 8 0x4dc9d907ad9970119637d4f330fe9fabe8cb6469c54419a693)))))))
(br 140
(br 82 (k 5 8 0x9f5d4a1b0b6528735504c10b923e0228db25dc1ca58832e5465fa6b39) (br 76 (k 5 9 0x18334e0f595a56517c28d3b52e0e66d0408b53ac93e46a82c1) (k 6 11 0x15a4e6ba4967b071ed3127ac1131d0ae2ac9313071209b5f9469f409075a4c1b2865976a5c1c7b30531a08b94dd694c4d3350c151a964c57e668bb32d3b2765f296669ed31306828d)))
(br 132
(br 95 (k 4 7 0x46c4daf6a5a37414d4b1) (br 105 (k 5 8 0x4f5151633149d350f62fa2a32e633713751cfe4c53ec79316fc6c4c962b9) (k 6 15 0x1351312b443946269363e95aa1172834088395aa1589074c9151445f46d042e483a2a8dcf6829a91b4b0a695ab11d5353d91a2f94d4d4cd9888d101a6ac456cd62b37)))
(br 128 (br 105 (k 6 11 0x5fcfd1517f3141c4a99a5fa349e97f352725c91bb487b0ad6b16d1b2ee625a50f8a8a3c6cbb83ac499) (br 135 (k 5 10 0x2767b26d350f6454694dac43da3499172c10625a93a47972a519acb) (br 95 (k 5 7 0x8b46c9b1168d9368d11a9d937351073053649ac4275361fd46a5) (k 6 13 0xa54d42e67a3e8b14e883a7e98a04b12649ea956a4f58d5b55d2c44d1754d418b116783a6252ad51a66d044d9459e8a526ac14c56b37)))) (br 150 (k 5 7 0x505390b9a88b1334b98fa833118246d372e6622725cac5a315) (br 152 (k 6 10 0xc52ec54e6eaaa9b1f504aca9a878ba98283906b1a0b6446da65057e11b650b9ae93a66d05359baaa2f26ccdc58ae61f15) (br 154 (k 3 5 0x1413064ad924b39) (k 6 12 0x159a0cccd3152bc9722c54d9c9555846c9733ba0cdd1f11f4f51522a8f976c1a097205dbeb1a1d6daa693a41cc14cd0443d37ac89d2b51530682b16c89ba96b113258aa28a91a60d067325)))))))))))))
(br 130
(br 79
(br 88 (br 92 (k 4 6 0x84a2ea329c51a2e53932ad1471b) (br 95 (k 4 7 0x1824295b3b1ad1b117225829b) (k 6 13 0x1495a48928ca48d2a8b12b49328ac4498a1b29226a486f91e94a6d4b98c2488ad211e86cc5124453228331436524c50d55e721c50d6c946c10e251a6ab523e48e6286911223313750d6696ad3))) (k 6 13 0x129139519974120465cc456a8491534df2324648b16a6b85845c348f11651a2eb9498569431921a569027910645ae54ec11378ac4428d7228ca1535115a93d46485ae582d9))
(br 76
(br 88 (br 96 (k 4 6 0xa0a229cb746ea545a90a3663a4899b0d) (br 92 (k 5 9 0x4251742c434b33752621cd342c969aa47392168ba471b) (br 132 (k 3 5 0x5693abb2d4cd) (br 102 (k 4 9 0x434a495a919ba86aa31150456a1b29) (k 6 14 0x272a1a5288acc12a91c6d392b50d94a22bb0df50d1b505494450d10e8b9068a21c9342f2a2b4949b53d434d233ac2cb41d1b53d2a844ce6df4a52b23d1b4363ad1))))) (br 133 (k 5 12 0xa89519c8b5ab95a5a6865063648c64273415c9bf290b58c92a508a12d50f5cb0459972d1182d9) (br 139 (k 4 9 0xc12e44de3260a365caec9d47cd9) (k 6 13 0x2225c982bb16a60b649d14e10d15cf711284c12e5764e8b56ccec5d9724e9b225c88d046fc768e2ec9d2e6a6932226c8d1367122ed1f274d9a986897289182bb27460b66ee3663b23))))
(br 73
(br 88 (br 111 (k 6 11 0x27656e2e84a228795391a2a4ed2394cc4a2902514818493a24685b46525989b5f9831f1825f850d129aa732927676344c12fe2f13) (br 96 (k 5 9 0x2730d23c6c89594d0486aa61066ed4d3609ba8ada93c367685a9c2728123e62b7a3f17) (k 6 11 0x45c4ec8e4b8b6a5b443f91ebb13548d3184893a570922729117baa9331a1ab4a094e51ce49498766c5b1a29734e8e34541426be4354f50d4937494cc6a62b6a7a9295b4509918a3a2b313762f11))) (k 6 14 0x2cda2df2b4deb05393644a56f6097e8f042d275e531abad7292aeb49473960822ca7abb06321362c8e23c91248ca4bb88c34389a24c4d15694224e85b44688c6a745c8b1173960ae49d))
(br 70
(br 88 (br 133 (k 4 15 0x26e9dd25a2a0ac2b49b2949ba86c6d39304df) (br 139 (k 4 7 0xd13751f1112b4c1b49112b612277475467331) (k 6 13 0x5aaecc1344d337c2227b214ad46da234d4e444a35a8a3ad5822927b50dbe0d13dc44852b4c137cdf3b0949b2d125a5f91e51ad495c262260a723750d8d9bf23))) (k 6 11 0x11e2ec8f2631588a844796651a226697e56b4443d364b88b45d76c108528ccb4a57612ed14645d91ea160b649d))
(br 67
(br 88 (k 6 12 0xbb20cb31464794e5f8d1599c49c8d12d4bf2ee228d9be7f16a849a26152d46c672825a9a2bf37e760df9de146b17668cb68e4c53747e2e9b1829c9bf0b06745e2243cf61364b94f3144dbed3) (br 133 (k 5 12 0x1392849111b8c8b543d72466d2466b2466a246e529cb0442a9a9c91e60b64d1182df) (br 142 (k 4 8 0x11f2e4df344c103791ea7d1d1765a7319) (br 160 (k 6 12 0xad1be88d249c95c3666aa89a7750ad445398cadaa89a66fcec4ea3f5f236a3d4c479be4e9729ca3717) (br 61 (br 196 (k 2 3 0x12337d1f) (k 6 16 0x68a468bcfd5f22f1f43cdf19666982569775311f43d5f54d6a308a64594e689be4451b8bf449fa3e879beaf86fceea646e2fbf119b88d136571d0a23ad29a8d9bf9b)) (k 6 13 0xbb1a73b292bad1c888bb608c145e3617c8f659be51d5f28f530c15a8a63e9be68c8fa21466fced5f1bea3a3f532228dc5f7e5351b37c6c97e5da2b11d695ca6a366fe6c6fa1ea7a3e1b25dceea789))))))
(br 133
(br 88 (k 5 9 0x2ae95c24b94a46c96f0ad9ec7e1294c6d391393661a4495a504a76eb04345365392e609badf) (br 111 (k 2 2 0x21ac1) (br 104 (k 4 7 0x1bd0ab3334b9172ad0a74d95ec1) (k 6 15 0x23256b22a10ad8cd05511968dca4910a726ab527aba9b57b246323482ba9ccb2ed7226b19b484de9eaf95e1651f19254b9ac8a1c6559a88b54365223d7f57caf2ee72c10bb2e4b35459647982d9))))
(br 139
(br 88 (br 55 (k 5 12 0x13d84a726ccdc304a38d6df4d91e41856cdcdd26c9d23c83305773115a479bf131be6c9831f) (br 61 (k 5 13 0x2bca7a9976b78df4e68a4793a5ccc45791e6fc4c2ed3d3c8a2aa2d14f6129c9733715a6f9831f) (br 31 (k 5 9 0x344cd4e4b92b4df09b4091e9bb051b28a8da6f11) (br 25 (k 4 7 0x16d1b1ac1fcaf20cc693aecd3) (br 19 (k 4 9 0xc669aec23d61276628fa6e9b52d1b) (br 13 (k 5 10 0x2da9635a36a32fcaf15ed315a60946bb0b0b04ae9b) (k 6 15 0x1466f8dfa28e64793a1365da25894e6c2b7973310d615a7f2fcaf23d76425394dcdc5797e69977130d326d5a6f9831f13747d3626da61a3515180c15a8d9fc9d23d765794e4c51f519a6425360f))))))) (k 5 12 0x1768fa2ac10a15da2b1122ad114660b64689b34522a6ca3c3666f1b1159ca36b9172379229d))
(br 61 (br 163 (k 6 10 0x1a2b79fc699a33f2bd5f474df1a621b112b51b6893f5bc6f2bd4e4f5beb11726096246da234d196fa1323) (br 169 (k 5 10 0x94aa26cc45350a32bd625393a5d8df46e7a6ca94609a26f8d137d6323) (br 175 (k 5 7 0xc11768ac45392529ea32df1115a982689be4e4c137d6323) (br 181 (k 4 6 0x1a70f59c87c9c95cfc5a982689be49d6323) (br 187 (k 5 9 0x16f15152a6b3f129b78b5bfcdcdf1b30f0b54267e57a1e6fc8d1f) (br 193 (k 5 8 0x2bd0f0af3f37c6ca3e3e8de689bf2330a43cdf2b90f37f4e37cde23f09344df1be46b1) (k 6 12 0x13f2bcdf43d371a26fc8c7310f37d4a37cb191e9c9b9a657888a728db0e69efe7e53511879be1b28fad4d137c87a3e6fac6465706fc7d623446991659dbc56abc2c5830f0feb7b7e766f))))))) (k 6 10 0x10d2748aa3e6c9764eddcbb9a26fe6c6c9764ed4c8a93b1d2228d8c15a91146d2b47e1223c69c44a30d3889475746da2236b328dbeb1)))))))))
(br 139
(br 133
(k 6 12 0x46cad0b534dbe504d38d90f60c052d14227caf69a1e60c551d052b4dbe569831f2526c9291a6ada1f01504d9a69298a84d92694c3cd926a40ad5832523696a3e9ba2a306025c85dc951d47db2dd)
(br 141
(br 128 (k 5 8 0xb4a82d32fcb514d98ab723143a699b3717b2d67244932dd) (k 6 15 0x534a548e8e8ab445a9b28aa533109f6996a96a825fd8427cdf91b0e5fae6b4a6a9fa82315359bd6c5d8c598b74628c56cd7b9bd3c2fe6eb9a822fdbb43))
(br 157
(br 64 (k 5 10 0x14528a2ea9ab07693662aa8cdc98aeb0f1519babb23) (k 6 14 0x10f48c8098a58e8ea89998a9b2568339be56a6ca320c6b28651aec2228cd32ec3e2ec60a8c830cc3f21c7b169592b479264d91d8c52b296ac74754454913153649337))
(br 93
(k 6 11 0xbf2d498b4cdd1314968b230a89a7933387f2fc299bc83bfa86254892b4f6284b551cdc9187e272dd28a91c1cc1a089b545432792d4dd233d92d0f7378aa3c4955d334ad699314de465aa5b29)
(br 181
(k 6 9 0x80afd0f18a66adedd14e43d267b21eaf94591a8c498fe4190e495135397e54c9320c87226408e69f3db4c496524a4d3c5892c3d2d48e8a5b)
(br 61
(br 189 (k 6 13 0x286a3a7296d4ca1a5aa08d95452591d156128e0ca399fc39a7c6715d364396f37c7f43d1e5790637c9f2bd4737) (k 6 11 0x5868e80a2a94cc54328ab098a8aa532525284cdc47c1c5194e4db12a1896c8ca12d4dd629232847943cdd66856cdd835b))
(br 53 (k 6 11 0x1ba80a4a8f262a7a4a9b94c670c649a6292b7ca3247070639b92634d0f98a4a83eac18d0921d1e339be838bf43cdd49868a3d9341c67418832d5475b) (br 77 (br 205 (k 6 11 0x2863764a83a6f530a32ba0e1b262a2ab651a0283a6f230a61ca123f14524729989bab096f56ca792a862d4c12fe6e2fe0e6318226edd6697e9f) (br 197 (k 5 14 0x69cdf04fa05732b51e339bf3759d610aea3c6780d3c49d0c40a46609434a62a6ec9496a4707) (br 213 (k 4 7 0x1a687a5b5325a87d14a98bf27cc73712729) (br 221 (k 6 12 0x51d15306b7cdd610c648d0f47afe6fd6cb0a729bb742463fcdd1e158a651d3d431a687ae64de4694c0494c9507) (k 6 12 0x98a0ea1a4b5311f612474528e31b06b7cdc4051e33923519be6e96f51529928df9b89f3356724e8648e0f5b137a392541ca3b7b064392553d43498bf1068797e9321eb7cb))))) (k 4 8 0x969a39b93ea2ac2a32fc4b65293)))))))))
(br 142
(br 133
(br 143 (k 6 11 0xb9c9aa25085cc8d353764a48d47a68dda1a64a50b94b94e34526294974d9badf21ab09029ca52c1) (br 134 (k 5 9 0x1412ec25cb5889726c9a32329252559889726cb7457caf88a52d3) (br 149 (k 4 6 0xd348cdd0d384a52df30511) (br 150 (k 0 0 0x0) (br 146 (br 135 (k 4 7 0x334d3364b9166d12a69eac2c12665998329) (k 6 16 0x14b4ed8b060d2d3348d3f9750c21c60dc54d60e465a9116e91b69d3c919a66edfca79bb7714f698d92e5116edbc6ea47671ba69a4627b2334e9f5f14f5bd4d375a64db7c445bb27)) (k 1 1 0x11b))))))
(br 145 (k 6 11 0x14715f2ee669fc95494c498927a398aad8d1b2832a6525506a22a45fb66670d21aa49513653392d14adaca98c6d15) (br 157 (k 5 9 0x13ebf2d4d31126cb750f28692a934514957dba1b35f545a6a0c351b) (k 6 9 0x21f4d21d832629b11e86aec96a1e7b15346dba2a56a46da696d1c534874d95b21cd93da362f6dd4b4d3a384091ed5af67b26ebe9f))))
(br 145
(br 136
(br 148
(br 150 (k 3 4 0x2caa8c34df) (br 134 (k 6 8 0x3349d976bf08dabaa2535519fc9448ab23c97666a64be91ad12baba898dd692314d32ec9928eb223d7eb5) (br 128 (k 4 7 0x1252b6c0a635d334566be69b16c0a634d) (k 6 11 0x34453575575519f9776457f4fd57a28ad334afd75599dc945a866a347992d24a6a2a5464aa485e549a6acb594258a4ec9f34cbf568d1524ad66cdc92b3a568848bf5a9a3276969a2ce66c9ebb31))))
(br 141
(k 6 11 0xb2a8f49314d10d13169a56de4a793e9fa76a093b9697f0d25add0b334cbb4c88f4fcbf689654e52d5ac043150137e9ac1a7731)
(br 169
(br 175 (k 5 7 0x25b5b107ad933bda6ca7a6e4e722545454e6eab3c2c34e6ebb) (br 166 (k 6 11 0x133544bd8b6e2d575fc83a1f7b99a6cb689f93d6c809ec1bd36579a6439274fc2c425319ba4ea7a7ebb) (k 6 10 0x9fc954941d014dc49eb65d9745ed5b2ecdf4994785885d3cbf43cdf4393756d0b2ec5da1cc7a728aaea5a1bcbb42f4e75)))
(br 134
(br 76 (k 5 11 0x2d1045669ec7a7e57aec4795ed1304628f2689a44788d60d8a5a966911063c95acd) (br 157 (k 6 12 0x29254abc629b36715fbb27e57eb4aba0eb398a569b2a8afc9f181a6aba92a92a8a8b7510641cada4b34a096b59) (br 67 (k 6 12 0x2d7074f1fc306bba89a64da56bf2a269cfc9f17e4fa7fb90d12d69e5457b378fe699015fe9c5a9a66897f5f) (br 58 (k 5 9 0x2a2344bfafd642d69b753343d947672ceafa17a707f3890a1cd1e3d94783) (k 6 14 0x1ed4763cb542c6c97534468e455915e20e495fe0f265352dbe9575dd3753d3f9286e9a6a0e0d59a899a494bea4ab53477209328f074f5fc5497685abc80aff4e6316a17f251a6b525ad14ccc75f)))))
(br 155 (br 157 (k 4 7 0x345412a34d1026ca2b25514ad22a65) (br 76 (br 178 (k 3 7 0x9b1ad8b56d2b2ec8f) (k 5 16 0x2d480a4a8d0b4808f6b22ab0248a134d14d689b424f4d6098add24acd2b4a49a345)) (br 67 (k 4 8 0x1a69f99c32d5c3590a4f8e641a3c4f9eca3) (br 49 (k 6 15 0x4b96a5f9ac9f21485a0c4fb4cab946bb06b214d346b3a564ba236fa236da1ccda34dba7515719d3669977cb1272e9256e95bb90532eca337cd6429a7a71be4293e37da75f) (k 5 8 0xdfa3aee1fcdf23ebe7b27e6fabe571366f2163d9369f))))) (k 5 11 0x276d120e4ce1eaba7ebfc944ee0f6d5cc544d992d3ca8a0e9dd24aeada34d0e4e5093669b31))))))
(br 111 (k 5 13 0x56ebe87aaeacb4e52608d368c9468a9e8fc244b8fe43cacdd) (br 141 (k 5 9 0x994a49b28ec7a3c4f4ad5cd7f9b90d93a8e9f1b28aa124f55d425414954d80b4f4f) (br 96 (k 6 12 0x139056877812ee6e4e5025253947c952d0ad3357711a66a7b5992ca49bc5455d4d4f652a885ad3d6da09b30d) (br 86 (k 5 8 0xbb23f455de4b293449a98519e6e11b295063e95c2492a9a9aa5296a2b39) (k 6 10 0x12d285510b9334dd4c89f2bc4f9c45625c8324c9b2984eaeccd159605a266a64ce4dd0f1098fabeb3a1e9ba64f6424419bab92d45a95243c9357b44a78de43aed1f25))))))
(br 148
(br 133 (br 135 (k 5 10 0x4ccb51594ed334d94e69b7ca692e59983252669da6f152c2569a2a48d1959335164b11) (br 105 (k 6 10 0x21a8aab48fa6e8ac945bcaf9b90193c44b78814d4a58fc6cada76b3a4aa4a7a95a3625c892963edf) (k 6 12 0x264b323e9d95ebb2124cb14b90d125e6e3350d8f9bf2d1826f9098f89ac452515d4f60286a4ac19b90d96a8226f1146cdf6888929576b5))) (br 163 (k 5 12 0x8098a56a86a4a56334712b66227ee69bb4ca6a1aaead42ee6ea1a1b2d) (br 79 (k 5 8 0x27644d0dafae6d310d295a6b528689cb45f9a656d332d8d625cf634cb52fe7737) (k 6 10 0x57c59ebf3f10d69ad52716a5fcdc434ad9ba4e59e7f2d1124dc96ad50f0f25649d0d44cba98d5f50d2b57f3baf93b87899c354344e5a93))))
(br 133
(br 136
(br 134 (k 6 9 0x2ecc528aa494160941688a55dad4a08bb4966e4966657e5650636dd1374c86ed65679d90e59ebf2d26e9589da7d5f9395ed3) (br 149 (k 5 10 0xbb34c2047b34e1eb7a9e578e7370f63590a2d4bb2bedeb09268f) (br 146 (k 6 15 0x10f34c419811e54f2b5825a98a2b5a668879364d1249773712e34d665dd1415ac1314d18789b9e561365ba5aa046e89bb750f4b4ad608c15a843b752d5d9a28f) (br 161 (k 4 6 0x4ee6ea291f2d2de4fa9f1b) (k 6 13 0x1274ed3346ca082edbab08b5629a34d939152a5019a88795e4fdfcc8ab2671a25a9ec5da3e5a5bc5aa7d7f8dcdc0cd3469aa297659c9e6e2d4dd8dd3c0d12ed4593a3e6e2fe4f95b373763749)))))
(br 132 (k 6 13 0x4542ed0a479254c89756cdc2e64a24a37d3d6f2831f27c7112e4f9ee364552b46d5a4adbed313d8da6a99a4e9589925e4a2754d2251eb5) (br 128 (br 111 (k 5 11 0x816293a6097296a731f4cc3d8b54b983250dda7adeb3a3f1b) (k 6 11 0x49d334b45a94e6894d283594c93925ca14b50a47c6ca687b13569a1e50acc5c8f2974294d25c49acd3224cbb5351f2511b47d2d16d2e49d1f46dba24a6ed65355a896a3e1ec1)) (br 134 (k 5 8 0xd34b4245335b5ba283495ab04609725a9a6d90ad6996ad1) (br 150 (k 4 5 0x2d32529a599418ab4423d1b92a72c1) (br 104 (k 5 7 0x34cb543c52e365c8a19b8336b29d2e61eb31a687a5715) (k 6 13 0x2b2a0a5cad2064b3713a56a2ad30237571269116dba23e1e5ac9682c113711eacb7413a8dd06d69a899216b25db4c69ad450447d65ba2ce1e5ab0456ae64ad9)))))))
(br 157
(br 73 (k 5 8 0xbf1254c6a6dd34d0f24a89d14569ba69869d9cbf56513969514ce830d) (br 79 (k 5 10 0x264a9137628409ec9937da660d6460afc49e6ea9a8a4c61a506377525a9ba3713) (br 55 (k 6 10 0xb7abf0d0cf3746c608e256a0421a0ca3a1ed326e40a36bb0b534d0f515022ed491e4892d66e5bd473661a5be3646d327b) (br 49 (k 5 9 0xce44cb5174893dcdc9b96a44a72374ad3350e810ad5f89e28eaf57d3f3dc3443a7ea79bf1b) (br 43 (k 6 14 0x34c47194b54d966519fc2f27e4f14edf26e40abd0f11b69ade2d66eaf8b5166d33f83f9c4c12157e879be87) (br 37 (k 5 8 0x1a6872274517e3dcdc374d39f8d33f8a341d5e5fc34439069fa9e51d4f6f97f1b) (br 31 (k 5 7 0x43cd31ec92a4f4521e5f8893dcdcaf9a65f8a3d7c96cfcf70d27e51dbea797f1b) (k 6 10 0x15a870a3cb50f43d14afd4cafa1e5f84ca24b5112813dcdc57a7ea38599fc2faf8699fc2a58256afd0f0d27e6f8df43896a9e7f4fcdfa3c6c34d0ea28891ee6e51d5f0d33f97e87868df21e3633))))))))
(br 79 (br 175 (k 5 10 0x69cdd0d33e5a9a63750d5f90e23e2a2a486d64bf96a6c86dac93a269ba2a26f5944e5a7b) (br 181 (k 5 9 0xb5504d346c21cd61591b2591b4c92669896d34f753) (k 6 14 0x12d0d634d36752648707b9badf7b0ad69c6c0a62e8e2bf34ccd5d53634d0e14d1c57e629be66ab29b3a89694220d9a9b28cd34c86cab74d21cf62fe3753))) (br 73 (k 6 10 0x6e9a76116d5665a98a27451ba2a32d5052f0d113a690e1596ec9486cb4a6cc53624e87a274d21a99b58d34352d23d764b4dd43d8310f3991e86a64f753) (k 6 11 0x1a25d99b2d19a5194e4b966a12be54a6a5dad495a36358f65392e5a9662d576dd2a68dade37abe25dbed3))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, true), (106, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2.main
