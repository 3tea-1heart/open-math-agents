import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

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
    ClosedState 115 238 (0x30040000000100000000000000000000, 0x10ffa4024004000000000000000000000) ∧
    ClosedState 115 238 (0x30040000100000000000000000000000, 0x10ffa4024004100000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 158
(br 99
(br 106
(br 78 (k 6 11 0x2468ccc4988ab2dd22244d226cfa43c9c8b9174ec674391921c9b42d5621d7a36cab2f54e59c4c51916648de439314557a28d6e28c915386f59bfc43c8f36e164d8fed7) (br 94 (k 4 7 0x1a6aca33151fe44a470b1fe6ba9cb7) (br 30 (k 6 13 0x13e6d956a74551f42c691665195698a1cb7115598c92649f17d4e5bbfc3fa628f8ab2ccd36c86b1048cb6cbf53a9428d4ed7) (br 150 (k 6 14 0x10a3ac2c7f94aa714ad91ae21459204d92254a2a8d2a2999aca624d2163fd4e6c9594c49a0d14e6c99126a621d) (br 22 (k 6 13 0x2cc4f90e519325296626d56d91d436cb39393149d0743d25a1a6a38a325189169a9c2dcb3132a7d0925464a4a3f39b893952d3f43f230b) (br 14 (k 5 9 0x1590ea109546910a2a8b2388d2a55148f9134ee2a26cb7829699a9418c9f531) (br 6 (k 5 9 0x44e16ab1571547c85a2a449b2b31b28c87d6a62abf10b464a33e9ae42dfe48a9cb7) (k 7 15 0x66565186b3270b32a90f1316eff35c3a8c26c8643a91269117465153fa3e2fd126ca94529b3454c41acbf06b55b6d4a7f8a56ba9c47cfe448618a9b245455d0ed95f87547cd96088990e518d687c2d3155887aac8334c419a66b4144f2fc8fa32db1a6a35396e7d))))))))
(br 96 (k 7 13 0x2beab194a32cc712269da468b96e32445a94b74b4991f62a7f0734f95e44d56518ab5991313264a6c632ac8b2ccfe1f4bd0fa414da7f308af0e6c1a67270fa33a871335c2c4c90b18c3f528a54ed13475560c6078563f8e28b1ae834fa9c20cb323e4e194991b47d4d8db27c995954da18e2d9) (br 111 (k 6 10 0x216ab146418feb72eca70c98a8ada92ab859374488f9e5052fd7610cb353a943886b2aca385a325baf45e9094c492a725ed65fe5b8ab28d0e5c53b41487528ab28daeb1) (br 91 (k 6 11 0x1acd326885b591e53d235ea7485a3e59906b591e7f1361c49b5e84faf612bb13927d2385a2a2b6a49e46b41576a509d23d2743a121348f578812147710ed32e2db2cd4ab1) (br 131 (k 7 13 0x24655a74bb2470b29c0fa2fa153a464d31c4af23ca3538ff5da16c90e2909b63589923c7136cd32cd4e29c9944853a645e9c5762cca78fa942cebe2648523e4e2968669b640aa98a1499262717f949474554c509264a36b8a334d0b23d5e25a9da0a8b9ae8523d4ab1) (br 146 (k 7 15 0x57a3ac9154858feb12746d0874d9a6bd0699b49d58816a12489129d475923e9195ed9148d7aa308334d7a5d8bd21d625784ea3ac93647d0e691af5465311e439026c9564f99c4f848a3d7a23d62710da3e88929d7a3a857a126d47484a3abd58a6409a91475929693245d2d4551d4856285) (k 6 11 0x599f5450ab414871e4fa216ab22cb334c7a26cd38e8539e50536a943a8da8e86d50c6568612b10ff589926d8b14247d85936246bd2048c97aab264db3647fa3a8486d98cd36bac686a3)))))))
(br 95
(br 106
(br 138 (k 6 11 0x16dafa92556a4bd274c58a1aaf1324f3fafa927d0b749d4992a5a5ea9a3068691286ab94387922a50c22c8f24483f9d4a51952375) (br 108 (k 7 14 0x415172550f049d4132a1c5a24e872a9074d9fe2e27f954c1a287f22dc24d28a98a0e7f91741dc23d11393a468f9fe8b9458292357d0545e7222f1381a1e7d09b438e221d054989b55927504ff4d5029d) (br 143 (k 5 11 0x81a7e7f274c11fe81a264e9835724e5e92e6faaea5a5a81a450f1fe9da32a3) (br 73 (k 5 11 0xb0a72d8ae3456a48c9fe87db4c8ae2691b683a733122692a0a911227f94682a7289a1ea7) (br 68 (k 4 7 0x488de7d2f4186620c253cc68a349229d) (k 7 15 0x4650f2628990c899fe6b9235b16e4089b43d1c5191643cff49d3a297322752260a72a71164b9822e2b0d14a296d0f4e9344b9825192225cdf16e8cc3c6bc0c5bce53a570d322c732d9358792221ca53fc91539844889b2453a6b18248863244928be89a6c712f69ca3248b4d3a7514a4e5c248927665694e5a91369da4eb8d144eed29c9a435a0a911239ccc53a7f))))))
(br 96 (k 5 12 0x8bd1515649b24f9ae6d9ccb7075584df8aa8a5d9b28f07f2dcdf539766d9b2ab) (br 111 (k 6 11 0x1232622c5ae23e83ac2a59d9c3532dc588e1425763854eab11e4da325b92735d095e8559fd6943d520da879570958a7424ce6558b7324bd4e97745) (br 91 (k 6 9 0x24e48aa4a72c44e9225e9274256b5894ad31627f95647a3ee11523f9467094a1369d58b5c879273f946c9) (br 81 (k 6 13 0x9d212454692a5fe488369fc715789d1ec754db24245927f8fa93152d734c5392a6cb8422c7b4da3238926549a6539c2bd) (br 131 (br 71 (k 5 8 0xd91ae54e9a919459cd24699b2366b67113a6484224cd32ec9d388e134e9a951276c8d92edaf25) (br 61 (k 5 10 0x24cd32428790f2b90f32d4c24d5b645496c8d95894eff12d27c7d6cd14ab) (k 7 15 0x24659b24e1364d32c6819a61957758cc9364af3853ba984856248b4c24caad38ded9325fe29c933fc70b64bda28691d491212b12f53a710e26b8698872c46f6c97a649c5fe43ea6364d72f4dba29563f1b25d93a0e19292a8106f6c8ea49976ff5149d3895653))) (k 7 15 0xc9364548fe699c21fcd33876ad192740d0fc89093fd0545d1d43eb6274c9a4d8448c93649c2699b671123589525593e49cbb1fcaf649c21feb16d9a61957d1566d27489a124ecd5b32526a939a6708318fec936cd3364e192d3436ce2384a5b090f49d03a68d725d5751d1749cff92d0c6b9b6549c26984d1b458a129d0b14e8db1d1d64b39)))))))
(br 93
(br 108 (k 6 13 0x1053049b2949288f328d73fce151869952ff35caf839820d383bfcd74284c90b073054a3d082a5ea6b854325ea1a9532429593864a839826d09f3fd1e528a5839824d) (br 96 (k 6 11 0xdf15e8f057c14791ae4e8ea2651aac4daa65599437a461bd1e0f4bd1a52620a908ca4aa3c855b94ad7) (br 105 (k 7 13 0x2c49f12f7fa8a40a8647672992743fd7a4993e8f0498ce4c9fc4c97a972bdfe45cbd2a68a4e91f0728a4793a97909495157f893bfd3edf13e2c4bd6ba121528112c5727c9957903465097091718c9f2724f9c2810e17f95d4ab7) (br 111 (k 5 9 0x2dc28e122aeb298ac482a32e10ea499c25eaa482a2aa50712a44b7f8e62dd5e1fc7152936c9) (br 112 (k 6 11 0x1452c45b2c206881c74ff425179ca9ab708fb7b13251125bc9ca9a51368aa3aa8c2268b9ff6f368929b5333294a01b1299) (br 100 (k 6 15 0x15234ada1fc8f20c855b90785a4e23c54a8c418ca5eadc822dc96ff44c28dfe8ba0e730855b842adc6f7f8fe2dc854fa6c1b49d4790b2ac9f838414619ca0c712149d5babca5) (k 6 13 0x14685274951d49306d2764a18c9b155094c453838632749b51832d4c1b5021e8cb610a29d3fd6e475094cac48387348c63929073fd325baf41b42d134ab9ca86978b1428792c4ab255452060ea5)))))))
(br 107
(br 96 (k 7 14 0x27c6aa94b72f4529165787b5b8654f8df10639a5caf3ac2c0f36127c6f14a5b8de83478836a8ca0727b3989f2f4a545946a70db5f56128d1e17a7315e8a2947d4b44ca9a3d20abd6aa4c4984da3d4ad9) (br 108 (k 0 0 0x0) (br 87 (k 5 9 0x952143d58a0440c547d2ac2691e65c8f709529d) (br 88 (k 6 11 0x26e5593adf12e2aa3c991024293a146ff10a811369db5841a149a20687ad643d473754cc63fca324a9dcb841936ff0db29d0a815286d9fd0f2151eb7) (br 105 (k 5 9 0x9313b2541c9913a119328faa722e8ca75c25e94ab7) (br 91 (k 7 15 0x29c519369d24c21c5b26cdb4e90a548833f891415264d10f65d3a30a2a858e12a4a320cfe1464195649b849f539e428d262a49f2454e6305189e6f9b7034e92f27d2640d4e85dac2a41ed3a548c64d90649b852327e0687a3c4290b36cfea5) (k 6 11 0x24c4b93e22d0f55936d51ecaea8e4b87e29887484ce3dc944954d3541d8584121dc22a89354b7c496164153b070554b93699)))))))
(br 109 (k 7 14 0x7315213562ff2747f95e1a6ff15255cbd1e2a4a527ca72ccab8389b244b32a50f21ca713a36abd460834da7485abc3e95ea729453aac52936b16fb242693a53922214a30978594e4eb4d6641d56d514e3f8e14e89d589aab7089b563e9b8a526e47abd138592750db2c1) (br 105 (br 91 (k 7 15 0x23d0eb1c75314244eabc7fa6293a123e84d13a8a8dc8f5790b1027fac54b39212292aba5aff4c527426739110b7fa4e848fa2d6b1579172f4a70aeb152d94474909f53a8aa1698a4e849225790b52840a94af0ec65275634f0a55388f499629f0549226529457232d523d4e47493a971725e6ac653a2546527562e1) (br 94 (k 6 15 0x3fc7723c9f092b7d2f7f9aa53c658391e23cd54b8ff324935196611edf2653f0b1be6a947150a343d1e384b36f92e9d14649ce121dbe37c7b45d3eb1) (k 7 14 0x28c931aa47946a737c9f04393ed528e1e4b8398ae6aa1d0b839be37ca30776a992529322652e4fc2c8aae64ba62897f93ab30df2329d3642053a6cbfd3b226af90252925b8a770b14717649c24f932af20e879374bdbe1be838f4a54b44d7f93a10b0726e4eb7c2755e5390e4da8d92b1))) (br 96 (k 5 11 0x10526e6a9454dcd52acb7528fb2714b3b2168f96e2947d49a6c1ac8f8594eaf) (k 7 15 0x22c9327ca326c65d6b23ca53f90b1ca3213c9f1f536ab09ca4a2b858e22747d4dabc53a3e4988322c9b24c8f29d3aa91fe3fcafcb8ab194ffb5adc4d9fe5288f926539fe92a32e1232b5cc5272956ed51c24d94ab30a72dcb39390b455fe42d0347c917085bc9d3b3fc5bc24a564962bd))))))))
(br 146
(br 108
(br 78
(k 6 13 0x1d49326c9121daa26ca955962bf0d523ca35f9525395657b246a94e4296655962c714e5496a5995e3d87b6492658b4c588f6d7)
(br 62
(br 107 (k 3 5 0xbf2bcd327cc7) (br 99 (k 5 10 0x21cdb27c1b6bf42cb36a94660db42662684df52d) (br 105 (k 4 12 0x4393e499b651afca72a49917e9ba0eb3324af) (br 87 (k 0 0 0x0) (br 96 (k 3 4 0x9389936bf) (br 76 (k 0 0 0x0) (br 100 (k 1 1 0xbf) (k 6 15 0x338a39038fa0e9b384839b7bd6b44d9c39d1c38d13670df5aa1aa8db849351afc4f9b6a9070b547b46ca35f94eb3))))))))
(br 54 (br 150 (k 4 6 0x5b5592dad74c449a44e1) (br 190 (k 4 8 0xe131c63b5cdb34cb50932acdb4795383afcc1) (k 7 15 0xdb34caf2d4c709b6396a9918f1b1ae6397e67132711ec35ceac11ae708b16396a13e579b670a3c1c281b0aa68d98f075f9834d2da55a365b58e6d9a65a91b31c63c1d7e60eb44c9822a68d98e9bad39918e81a6e748398e5a8559b68f18f075f9838d))) (k 7 15 0x57b1cd70bf6a9825a81b1748485c7c264b12d55e182992c4c76b923071222fd1f4ddc31b4542d51e5a4e23d982228acc9d31385aa15664a3c711ec5da12489ae851926db04e11a63047270a544797660ad4283272aab25068a988bf29cab2d50b70b569a1626d956649c28f304709766d982b511f4da6270b5435cb534cc736d1e609ab2db69072d42c50a609c25ad36ba4d))))
(br 138
(br 107 (k 7 13 0x2e4d32fc468fa4e9821b49d13b2327d72b715d5c93663aac1f49d51a968990e5598e57d491465718424692932bed0a929d5f8ac9f572d5146388f62e4ff5b90a2ba3152461302ac864bd8e691b2a4142440b2a848aa8185531d09b6ce51a154412e65a4eac46f98e539625d9132fcb1ae92b48c523fd2e52c4898ebf44cb1162a6e768ebd) (br 111 (k 7 14 0xab8dc8f2ec589925ccecaf13b24d472430b3990bbd8a6c84952c53e325212c5132717a31d75438bd518c72ecb734c3d2e47d1b4bd908c92f49d588774abfc565695255d5349d5892742cd35e89d5e55d5a4bd5359309) (br 106 (k 6 11 0x89946549925cbfd1752c54e7e9d972aca2e34dfe292afa447f55e4ebf24eb735ac88ff5185f946ffac91ea594752d3313b3955c2a9233f47e262cd4b2fc85c4e4ec7) (br 105 (k 6 14 0x2f6b225a4eac4a9b6896ac4a92a8d23ebfc589925b93b23eb2af0b12fd8e2de4299c9c4ed437f8fe47abe5395e5f8c99f90b93c4c4e5fe9b8c793c2426d612fdfe84a262fce6b9) (k 7 12 0x478feff29cb908f4251a5e93abf2ac4693aaf0bd5facc93add3716e44d27424398bb91a8c992dd7a2da2dc8248a128d16ebd17284a759249caf0822a89720cfa5789f2f522750fa5fa5a7f17aa72e5822fc635fe1dc328497e8d4b4bd27562c7)))))
(br 133
(br 78
(k 7 13 0xb7146478e24296e55962c705eaec8f4ed92df10a3d8ff5e91a439263fcb95b962d30b726cb331e4e4bd334e5fe2acb389b544256248cb75c858dec7348d7a31daa9db5c28d6a549235c884a3c211351318d922a4b32dd136a9aedb)
(br 88
(br 94 (k 3 4 0x7f972d32425ca12c7) (k 7 15 0x7f972d3172d70b983882246853b8d72e4ca5ab1c3fda61af4d302838b59d6342a90509638c7b693469d74c903995e3b913133fc55b5d09638c75d8c72dcbb698635758d1fe4ddb44d8c69dc259270a34898715d96e3fc7f9c25bae5a66d830bfcb6abcacadad729a99a5ab914644c258e6d))
(br 68
(k 6 11 0x176e12d4c717653956598c74c8f631d236faf45e8ff6754d4b44d2f58e2f5bed50faae89a5eb2414eb56995e478af63992db)
(br 58 (br 218 (k 6 11 0x514e1424b4b628cb5a5649cc9f22908d734e822ecd7355c32d145b8b22b0a127099138479268e196d74518d337cbb97991a594589a42bd) (br 198 (k 7 15 0xc12d4914242d4a9505213068a488b55c941524b970cb43b8d74da568cdb55d24218264952731923148c31d829fa28c1356da48a1270a34609aa354c1146c735ed6108d731a267d2266b9221b69f5c9a65a9c26d) (k 6 14 0xd542451509386ba8d109aeeb446a8b9d2336d4841b690b5c91609aa599a65a84da3c635c8a35dcb48c8c734cb5968b6b051a2d4ab3069a6d1464391747d2789a42bd))) (br 48 (br 198 (k 6 9 0x134452149557460992e2a6a585aa7d21224cbb39873d3825513a2adac14fa468d0d7a2841b68fa5c96a6d) (br 208 (k 6 15 0xa2a9699a72d524dc51a59d4d41ad731b75d609928d0c6898ab21d1b7d14555d4b426da3e9b4609a66acb4638bba5a26bd) (k 6 13 0xd64890e4aaae516965849199a128d484255825c96a5dcb418db68992a5c96a6d0d6a1c9a3197690a26bd))) (br 38 (k 7 15 0xdba2a962264ab04e193a134d4848990e5ad746d12136cab6096a35dab2d0d65397631ce12ccd71ecd33562690af43556a558d52ad6e3553b44d822bcd36b8b7354b529d8e6486d2d4e15de34909b618264a1270a34d52d71a234fa368c1324e12d52dae9134857bb50a2b04e1296999c2d5254852d71a324e12d535ae8d52d4e1968da44d7ba1) (k 5 8 0x36c6d9a65a98c212ec326265da341dc87328b9384e2488d2bd)))))))
(br 143
(br 111 (k 6 9 0x1352669cb842e67663c9c479724ed4d648b92ddb663c24a985b976e1a3c6c13a96a1c75534bd98ac703) (br 93 (k 6 12 0x13558a2651bfd2345cb70449a4557f92722d414d87557972c9049a3d923386f24d46bf23a8db04e1) (br 109 (k 6 15 0x3fd2d63936b125aaf2a4b338463ae4b52dc63889b1d1e1f87fa3ca63d9035bafc29e4e9caae9989d29d8e09f5a94e5c97e63c9dfe49cc7838b72e606d50ff4748ec1cfec1) (br 112 (k 3 4 0x17a755e489) (k 7 15 0xf7070c63fa4649a3cb7246275a19c912a316623d6d1fe9927cbd4689d1fd3644d1b0bf58bfe6a21c8523e4e28cb314659ac47f5bb1c5f96e49b042f6266094e51a961a1b6a72a4a6aafc4cb91394da5aff4ec49c9d7e24e9d92d24dfebf2e5661fe81afc9b17f272e56ed5)))))
(br 153
(br 93 (k 6 13 0x58a26d737ce134cc1131565fe8d9c22f49d384c784a27490b783a1289abc608d26b8c935cd35797270d5c5b883d355d4759241d7a709be26cb96391d2e583730d3839c24be332d1af03) (br 88 (k 6 10 0x1b52d274839fea4a5ab71fe8d93a37ce15cb4c37da6bd0a32de1250c7128c8f898b98d8d383b1c44d314269a426fa5c9094eaba31e3ac9) (br 73 (k 6 14 0x26c5492146dbe4f94ed3324b9304ab08c985791fe9d69982b72ccdb09d5c88ed1d9f2775d6094b4bd2144d7ad7) (k 7 14 0x2f52d1bf1941c8e91346d07ae97a968bd4b44a2f49fa34722f49ba116996a6a41ebaa6a3a468c1368e123a70c652b41c9b8d1a66b946639b6908ff35e27792328d91e2dcab4e4b548d8e31daa0d57fa5e5bdec4756e6aad5396986394ec92e4df2ccb52dcd3355b634d3b31caf2e5ae9d15e4f9c2549665e8bd3543c946a76389d698c7355b689))))
(br 93
(br 183 (k 6 10 0x908fe51b2427dfe49aa65bb4c5cb1c2dda68bb845f92d399097096b9cb5c4796e1fd923257e608ff45cb76391b465be10a4796ed37089fa12311625e9cc7fa2684b844ece5af47) (br 188 (k 7 13 0x206a2ad2ab8fe51b24c11fe8492d27572c71fea996ed3384b0a0e3b97e918bf615c2d71621268b96ed31fed717a4c96ec730702384b7ab91348d074651db985ca3ac098270c6c70cfc63c269231d1b4665b47) (br 193 (k 6 13 0xa99265b8ff1a5535148f274b92de8ed31397f89d57972424b9a3b2491a7270884ac475275492f68ed71926bb1ac1) (br 198 (k 6 8 0x8ebfc69c246093269abcb9246d70ff44da66bb841a69fa68ff2c49faf96e35cc14c85bb4c96b5dc347) (br 203 (k 6 13 0x11d2bb2d1c2179be64e8454cff6b8b92dd8e69992b115e70a24649a62f5ae639729d0ace757a969a517adf327420e2b1a9ad7212e12fcd337cc95884fb4cc73251231cc92dd3b47) (br 208 (k 6 12 0x182579ae70a34448f48e934a0af43a9126f9b42dd92639ae69a752d09f2debe44cd75e9574b62e2f52d304d74c849a2e5bb4c6fb5dc347) (k 7 15 0xb9af4af525031b4ae8e12668f2d18f1d0ff24c9f698bd6489b63a2447549424bd4b44d103476c23ba0e5fd6dae1371b1474c9be4296eff2e5a626aff4245fa0ed72e4b76388d648639a68d23a6d1355d4b463af76a35cc934c6fafc6b89318cb7699922dd8f47d5ac42a4632dd926998e41cbf6b8d318c932aec92de8e9d)))))))
(br 78 (k 6 10 0xc735cbd17eb3a5e51848972d3318f659adc83a122d5135c9aedb23649cc755c9cd2d1b8e889913cece527988c92f4b531e121467348d72b1) (br 73 (k 6 12 0x1b557244b51be599b6699ae75212218dfc90db44e4e34e7e8da5b79149265075f4fa46d5396a3a2cd1a36e346d9a6892126b84dc6cff699b664972b1) (br 68 (k 4 8 0x46952d5324245aac72d4bd17e31d7a4e592b1) (br 88 (k 7 13 0x2d46bb1cab96a5198e31e9631c9923e4e09ad331e371d0b326ca7699b65b9ae27228dae39d857322f856397e8d0a72fcb92dda66d8bf2ddae22e8dd85732fd8e6d17e2fd8e2e4c78d8b92de0f2d06fa8da6639aebd) (br 188 (k 6 11 0x2346d166bd18e698f6598e135db64d0da5e88d5b55d2d52d1b4bd2689496a3a5e91a390d34f96a254e661) (br 198 (k 6 15 0x24f193fd0941d1b4754d2372d2346d0d5324c7698f639a265993426a5a468da252368ea5a468e434cb34f8952646d398db2dd6a61) (k 5 12 0x59a7d391327316eb52f4b997a4665a5150946c84a0f5d2346d4752d2f7424243bb1c6f2179275)))))))))))))
(br 140
(br 138
(br 141 (k 5 9 0xc72dc5f92adf47d631821fd576a94b2fc6b50d8e698aca97475acab96c9c9398e55ad6a9a6b13) (br 111 (k 6 10 0x2ac9d20a908bd43c9c911214d6daae97a9693ab9182af09d4b57e1f55d4b49d5c896b559d48490d857a48582d7) (br 106 (k 5 12 0xb59f5b561495aea35c9fa932747ec20f27d9adb43d2661ea6aa0df431eb2a0af4a1cb49aa829d) (k 5 15 0x42ad6b95d561295ae5d97a5f99269adc991720faa19fd2d2f4a763992c1))))
(br 133
(br 150 (k 6 11 0x2ecaf0ea30acab8ae450ca36397a979aa599a73b2b250e422dcc74389f68489978af31db6d71726a97a599761e4876b9b6e1) (br 174 (k 4 8 0x11f2e2709c48511399a96a0a7e97a3ec1) (k 7 15 0x99a436522443dae6da7e8f98e1ae611d4b28ea7d6f8b5aaec12694555d4b296a0c856e2569ad154b4fdaa97db45ad57a2890d16da2666abe9128d1c23890a385aa9d16599a7e4ed13908df2dd0713343dae639bec1246d52668abd)))
(br 143
(br 109 (br 68 (k 1 1 0xd5) (br 83 (k 4 8 0xc7388f6bf2dd2f354e1) (br 58 (k 3 5 0x17247b04c925ad5) (k 5 15 0x18242e356583ae48131c8f264a32dc96926df135b6afa96b552f)))) (k 6 10 0x28d2f46c85304274bb5b98249d3127e36c72624d95e93a76df1315252d9394a31b2d5f4bd5cb54918b35f52d2e48d2f45e91abf6a976e1))
(br 153 (br 78 (k 6 11 0xb74ec8eb24bd17ad731c6397b9d0b76997a4858e6be248e8d335d7270a1428d6e4bd3b6998e712262f5ae348b52f4d770a62d5) (k 7 15 0x474468da2d4c131e5a2dcd331d055ea3a4b4bd477424d0ae9925e935be1aa42935a6639ac5e8d331c9a368855d4c1ae8a523c609365a8e83cb7cc735d948291aae8d7968d331e3a611724d96623a5ca4da664982578a76d92d1b51d2f4c12bdae752ca37cdb304d731e5a2c27dae893468c78e9fc5e8d336d6a59854b54992154e890c7468713049914689d15055e9474be5a2f2d731e3abb)) (br 93 (k 7 14 0x1836d4752d1c2698df2f4bf304c9a39d437ca3b090a4ca242de8e28ee13890a9d1c25251318ed72e45fb868f8d13a52a267092d2266b9c25ce3437d262b93e8b9d48910a9da3e0c52982699be579c225489d85892149925ac1a3de49392d3891d4b50a31d3237d8223ac14b4d337ce1addbc91aa68b8c149d4b24e95a6b1b17eaccb68f65) (br 96 (k 4 10 0x82a2697946d7324b72ccdf25a51966c7) (k 7 15 0x16546c63af57d5746d16f1d14a5b9c2598bf4bd6744da640d276d8bd6b98e7131a4eafa8d883af489ae6af9b72746d2b4ee8a2b3274ec9d5245eb4b3143d1bb289d2366a2e4d7082e133a3891a44a949596b546396e5e9123aa646d9aa28c7b27d6e5998e85)))))))
(br 152
(br 108
(br 106 (k 7 14 0x2ccab25c44d56a5966c7145b6917aea6aa68db28d172265a59ad42349fa2e93a568dd16da26c87b286753b131134fd225f21ce126eba41d391fe70c3c438b5db5852551b1b45c8da2e879365a92a1a8b69a12a9aa3513574e11947a11a911545f21ca4b848da6c708f65a27e97a4e95a2e87db51f22693a468fa2e83d74fabf) (br 131 (k 6 9 0xbf35cc931eca9d09a3286a4e4853ed744dc3a324db268b51b69dc28bf2d4bb3252a2fcd770d344ed4719672ce8c75169b2d) (br 141 (k 6 14 0x2fca928ca7294ab2c4a6956c931ca687a5194d46a5abb1624394e4f9526998e649c4b317e4d94a2fca52a4b14f94653956649667b14d639525984dd356545d7685) (br 151 (k 6 15 0xa32ac11a1e8ea32a3c35ae851ee46740c7ba694d368fabf15e529466dad4b3117a68dabb0819474d575764e96685) (k 4 8 0x2155d0b5b6acaaece48fa134d1f52d)))))
(br 143
(br 109 (br 106 (k 5 9 0x59487a0f5d2ba8d2caaba96bcc142ce4eababaa5a669cd34bc87f0f6ca3a94f2d) (k 6 15 0x1b51f54d5c92a53a921f8a647c1ca993a968fadf246a9adc5189d2c56ec715d4e54d83a5e535bec9)) (br 106 (k 6 13 0x113414a529ca31273852613a44a34b94d5461274e9263fc4d2d1c4b94dafc51a1e21d2363952b313a4147f1848363adc4b4bd82a1e8da5edf) (k 7 14 0xb08ff5d95f072be54a6b2f176a9a6eb31ff1b16226caf5dadcb689b2dd752760a595053e93bae826ade9a4e54d969762dd275eb7c4b4f21895291a72e113628c8e93e8ba475f4d52783842a8cb314a34ab6bb10651ab6b10d65d9fd6e146ff21d530fe58ade3648dbec7)))
(br 153
(br 106 (k 5 11 0x5e8ca22493a6d3a49c4d2b4150714689c6caec8c8392a91a966da0b2d) (br 109 (k 4 6 0x18e6994eb71274b61e90a06df) (br 107 (k 5 9 0x29aff8ea1257d6187adc84a2663ce496aa65764687a4f0721e91a42df) (br 99 (k 6 12 0x2428eadd5f49d430df7fa769188ec8459977055b9569d286939d47f1468911d288762f51dac8aba1a5ab12be939a6a7) (br 111 (k 4 10 0x48d1b4848da0eba94695a4ea592d90a76d3) (k 6 15 0xb741d3f49c0bb274b18ebfd4749d2b29ab0c3d6e162b70b75da72ff29d3f4de3629a951a54509d24e9aff5055351e0e9db4c55d4f57d5327d3f4de3683a4e8ea26e1))))))
(br 93
(br 178
(k 5 7 0x8da2e82adca314d7fa0adf16e474c942523839bf47)
(br 183 (k 5 10 0x34c8ba06b746c6b98ea314d4b4bf8db7c45d2331d4648d095b8b7294bd2fcc942523839bf47) (br 188 (k 4 7 0xd31aea7ae6b728c82b7c839bf47) (br 193 (k 5 6 0x34d0324284adc8b9fe63a8c5b9a670c6c8ea5a84a4707) (br 198 (k 5 7 0x97d34710e18da0adf28c8dadc42a468e96e6fa0f47) (br 203 (k 5 9 0x246a341cb737c324e135cc747881b5cc931d6e28ad731cb75192d415bf5b) (br 208 (k 4 5 0x23b2f41cdf14653d6e425bf5b) (br 213 (k 5 8 0x11b22e5398ea32ba96a0adf0892c4e12f546639bf47) (k 7 15 0x10719263adca337c5ba9c6b98e208ee23cdfa7837cca3ba9e9d2575237ca35f84693ab713a8f28cdfb08b737d61268d737cc235cdf3ad6c8991b14c6713adf28eb6890d2a978140ec237e9e28cdf5f9394bc852dd0737e8fb5)))))))))
(br 78 (k 5 9 0x10f415074ac5fc5c388ce3d90a47c4c81ac663a1f1d087adda65e9925f98e48dbeb1) (k 7 14 0xbd22e89a3b650d5699b66b98e6f984878ca83a264d10f2dca36997a28dae648b76385ec9d2d41d2b415236fac4639ae6f8c931d62750d731e2e34c96afe1e146d32fcd731e3a354a32fe2644d6d1a663cb49c98e818c987c7463a35627f0e1a68fa96a3a5e88531ca337d62890b1699c2599b66b8d751847b4cbd35d6e4b50541d236f9134adaa93))))))
(br 176
(br 142
(br 138
(k 7 14 0x236995891e50d46c71a62bc5b5a6a526d62b72a44d88326d6e45cb769946b922e294b963aec5d94695af49c94663afca1a66939365b94ec10c734cb9589522f7435954f27c3297b4d26e81a67395b8932669f11e3e9727fadd82d7)
(br 143 (k 5 11 0x1071ec852cca32dc839465bb6c49cb76d94e5db049916e16e4dce546a693b4d60e60b1ce1) (br 153 (k 6 11 0x31caf5350f1a65997a709b66bcbc2eca72c5fe87a06b716e448ff5d97a63a645d8d37fa6e879c24e5ab5755763c6c24d656b99263976c1) (br 93 (br 178 (k 4 9 0x2268bce54d50d4548493a36a1a273528b2b) (br 183 (k 5 9 0x51c41e8f3950d210a3ad9476b97e7086d2d545699832f28b2b) (br 188 (k 2 3 0x1274852b) (k 7 15 0x9928cc73042de8e51da65e97e709275348ba0693a9b5b6b98eb1127639c2890a36b95e5f8a3709a663a74b69a6709076b98e60e84ab86bd1d4d3f96aa2a8663a42264c1939132fcc73266b971463fcab6b9c22c49d699356398383132838b72bcbf304e135e5e90a578d)))) (br 78 (k 4 8 0x28ca72dc58b84b314e5fb6c49d62d716ec7) (k 7 15 0x384699b6639826bd947096ab2de46398412e7b2149910e5cadc87a8da66d859c6c8f272a32dd8e4e5276bac42fc5fac5a65e9ae272a363982750b76997e609ae6382de72aea064bd3b87b4d272fc93b5c4c9b64796ec7589fc28d8e8917a5b97e649666d98293))))))
(br 94
(k 7 14 0x11b4525e95c2c6fa4c89065a2a7489a3695aed1f5654911347eca23f65b690b47ebaac9322268fd269a44e8b092c4a1a5e18e60933455f4608993067e958999dd945acb7b29124ed361658a6e37e3e41ca30fab746c993041346584972acd357599c8442484d1d5399a568f9479385cc9d0935e826351b5f52bac86f982a19f450cfa5ce744d90826ae42439d5cb5235155095669b15)
(br 62
(br 198
(k 6 14 0x46d132b63049928cb746cd92166cdf49db2c84b2d2446ecb41282859b2a2d7493a5646aba2fe824aeb215695a6ec12de4315)
(br 174
(k 7 14 0x85a2e8dce48dd248dd0493a2e8dc1485a2687a37350c7324ea44e723253a2fcc944a0a8493b42505a489cc9d09a0c7c306268fa3644d1ba2a9247d1ba0ccc44d071ae5fc5c5fc7e7284b642fd1328d1b3566a20b475ae9315)
(br 190 (br 138 (k 6 12 0x30289a0a31185692a45197e14e55b1caf2fcc189a0b392575916b5b9565290a51932609b3211ae5197f41) (k 7 15 0x35c8fc4d2724e5c9aec5b02bba272111f9cc2485a8651d0b9cc148fa4284a0b6d04851385d967269d83424e1999173846ac15096c947b6d646f95351e7282d248d8bf47e734116556e26959338d913908931aa70a74afa0a610c3a10db63a263e121308724e91287654ab4161735)) (br 70 (k 4 7 0x6851f031185aa56521609531518264a0ad9) (br 214 (k 6 15 0x105425212673522e0b790a829ca6a9ba268bd96164d7424d51346d094853a11390d9505424324c137ecb395046aa75a18f89928ac125687a3eacb55b36d) (br 182 (br 138 (k 6 10 0x13f4e49cd2d91212a344d052569fa369cd64699ae2fcafd6459c4daa54cd45c94631cb94c8b735d82264c12fdb321) (br 108 (k 5 10 0x11b24295a2e8dce489a36b896546e43455254142417e63a7685a2e95d15ab05) (k 7 15 0x59517135192598d7609465bc8451c4d17b28b7354c130c2c2ccc185a4ccca929aa13a126a46f2284a429d1274fd1b1be8dc8489992709bf392734950509b28c9355414d60a1933552541425214e86acd7431f))) (k 5 8 0x51549614d527290b0b091b2a4b0a90c1499acaada4235617351aa9ca4315)))))))
(br 78
(br 112 (k 5 12 0x23689a2e59a82d31a66dadcd72268fae48ba266baec6cc1509) (k 7 14 0x8daca42d1b9ac9c6a8bf43c4c5b9beaf35c8995e6bd2493a374d5048dc8435caf85a068792f1c4d589a3645c6ac4d1b9c82fcc746c9ad942cbb6d46c9ae65828c92dcbb35e434508dd74aedb50553499d1521648bf2bcb331cd76c96b092168b8c647cf636d0e36d262430b47ca6a43335b86b46d755b489a36a19262dd7f35525055886badd1b16edf24e2ab9))
(br 54
(br 70 (k 6 12 0x53575514a5385094e4d0b1a236a68e335485055889c904a58a91b31c7098e996c91b1d5455346cc853960db4208aa4d915534c16ba8a849c265) (br 190 (k 6 12 0x5ca126cc5458a128a99451d0b1b664c7c11b288f14e579ae6d98e99305b246d2742d215656541549217395889aa72acb1c415be51b5c46d6252b4c8db662b6d) (br 198 (k 5 9 0x999b3214542dd1b4be4247cd984a924251b484bba28df2569bc6e2b6d) (br 182 (br 138 (k 6 13 0x15944caf5894a9cb1c288a34c857adca35894ad3052a04653fcab5b8f647a122dd722e546d7236d9) (k 7 15 0x5949091b45d13b2aec4d5054850f1a72744d17b28bb31cb2b04b72692144d05304c30b03ab7d7e37cb763882d9582648c72ec2230641949a9a27652686f96ec7324c130c7c43d659a9494d61617e63cd63e49d1b47e13a10c78da268585d9930b44d1b5951f908c78290b5969246d0b9cac42bca529cd734c9ca42bb2d45d9b699978ff45d0f29cab2c4c70e6bf1ee36176539ae5fc85494e582d9)) (k 6 12 0x20acb21654b93854542444cc72fd726ca1315121b29121c28f21507305b24850558a2a4d042ed23cac458984899a91f90a82848699aeb94262a65)))))
(br 70 (br 182 (br 138 (k 6 11 0x22c558bf2fbfc60921565fe7317e5996e4da1c609beaf1824c855639a62ccc117ed36ac4c2fca72a4b76a982d716e4158244cbf6aa943fd139ca9a548c76091326ca56a90509) (k 7 14 0x10b47d054d4648d72fe7236cc93898e272bf3d8ab31e361c24d886bb1b6ab2bd3224e95a2e87afcc7415aa4e42668a4dc5a2a94552c8582d912b85a3eaca921b2d51d4999aa13a12568da3e84ab2a4860c16438d1214c8e270a9247d1346c35cc7859b2a3a06366362dcbf144938fcd672b1)) (br 50 (k 6 11 0x4555b525211fea79361ab35899ae555650938444cd71aa6bd65098a9134151526cd7385634d22a4e515588354b120cd549c09394168a5e515366135d) (k 7 13 0x3660b45294e12bb3942420a1321082aca8abaafa529215260a25e99a361563f5d9ce140c77dacabb1505db04d54ce8a51612a0a922fd0544d81565094862a4d4639923a9c2589b3392829aa14529b3152728ab06ba226366b3055047fa2715424e10c190e169a4d))) (k 7 15 0x10b2ec6db64388e15650a2c5b10c4793a96a449aa2d4d56ccd442f03491b3411b238864b6582324c13650a2c56a32c846485d9b6d95e50a2256a32c241d47b609265b9a6305b229682db482e055918253966209a7132e5ab15)))))))
(br 182
(br 164
(br 133
(k 7 13 0x70ce515415091be8796e454b1c8c60a732744ca616284a732725b0f20b151792f355393054d20dccb1a4e89a1e8a9434bc97a9739624d520b4dc29dc2732d8aa262273993943918d537cc18fa6cb5b12a6a5e456724e505455aa60d3c4e5096d9624d541426b2354c15353997a0b2b)
(br 143 (k 7 12 0xdb4753b4246dc9ce11393058e5796e305764ece1425be9b1fe3051b63966578db18eb124d6e38576275152c4932edbf4f1096d9772b29a978c78d870cb54d477124d515ba8b737ce19c84e5573ec555d1419aa728d24e829c32d26aa0a74bd6a9650fb15475414b582bf) (br 108 (k 6 15 0x1765997e63cb56528eb2cd54517e5db842ed354ed377f97e17e5596669b564e579af1540d052366b9359393597c4c4de362fe5f092368a9830f) (br 93 (k 6 12 0x16ed72fce11325196ebfb1c8da4682b7cc930428e9a37ce246e7231d32104a5326e2d09831529e37d7e60de48d92789dbcb3a26aca0a2762b65) (br 88 (br 178 (k 4 6 0x29b094d45fae6c2ae33914d2657315) (br 183 (k 4 9 0x97a570940d0537cd0c5513099535a67097b1b) (br 188 (k 3 4 0x8dcad4f1bebf) (k 7 15 0x34cbf35cc71fc95a9c63efc4c946324d349cc75b915415be1be82afcbd17ec78d959475054d52de880d26aa6b127126a82a3a8aa6782416e217e5ec6dc3470df1e62a4cb13a121296a0a8ea262fd2b8d8715343293ab8ce45c9be998ae0c31e364ca2ac4aeb8d)))) (k 7 15 0x9c92d415aa60afc3557e599b6639dc81a0a87e152b1b5b89324d49adfd0515793a5b716a94d2550547493dc592535055c90555c63c6c2440d06441605691e4fa0c4914693ad52674211a96b546a9723f94ec71aa3a94ed717e4ab7d8315))))))
(br 143 (k 5 9 0xc129e209365fb1c5f91d60b6ce1324505792f65a3ea9a9aa2ad5) (br 133 (k 6 14 0x4ad4f26c638bfcb47d2f55b6f8d71f4bda192d684b197a644bd59a79379d1434be5b891214d5276f8bd5b89d97d3455eca4be5aa6a2a31e0ac112b26e5a9aa2a3e97ad5) (br 138 (br 106 (k 2 2 0x7d2b32d) (k 6 15 0x46c26a42df574559fe4393e5887a4e94351d354dd6e1cd4631e3637d1b10d344b56eaba366fb42909c43ea9a8ea5a992423ea3ac1)) (k 6 9 0x17926b6561484a2f2b1174757ec2d6d371328d9466f982bb1769d14646d052b31d2e241532c4cb68eb1)))))
(br 164
(br 142
(br 143 (k 4 8 0x49c4160ea6b1c9c98ebf3049aa4e60b6ce1) (br 138 (k 5 8 0x42d0c4ad6f4d0d35bce45e9395fa6e16252ce4a797f4d63c6c5eae299192c1) (br 93 (k 6 12 0x24c9f2dc3fcab58972d7296bd2fce10b7a39fe2c4bf93b2430a9a9cade64a96c7304a394351e4e89a46163399aa5765) (br 78 (k 4 8 0x40d27644e11625a9c33962464a145f97a71) (br 73 (k 4 8 0x16f5f5533fc699c31b1ff3916e59a64c1) (br 68 (k 2 3 0xc721499) (br 96 (k 0 0 0x0) (k 7 15 0x10f27cff6997a3257e28dae2fd8eb1087e758525563650b1699b66b8a72fd8e4d07fac5a66d98e6b05bac5a16997a6b8b726d8e6117a6b98e75107264a325c9f0a55cadc838eea725e6dcada65f8b92fdae2c49b2fd8e7f))))))))
(br 150
(br 138 (k 6 10 0x24e99127a18ff8d8699ced442b3a17f9d2f469a569a4c982b918eac8c7609b22dd22304d35c99432852afc795654b4149a3fc9135ca54697ad5) (br 143 (k 6 11 0xb91ab352361b658b1cbb8583eafcbb9a8c71856eff2964d51b3fd47c1926c994752ec681c9c4e4ff5f9b25e9aae1) (br 133 (br 135 (k 5 8 0x53463b7c55db6b392a51b05431b2364ca3b9132f) (br 149 (k 5 10 0x13243a9a70b6c0b13996a951969a70d6493e0d05) (k 6 15 0x25eacb5c97ab2b3bfc9fd14e12721624496a9cb4c73326a5acc2e6b659a4c97acf231fe5c9aab796b638394b21c95177671aa609b32f2c539b98db4bd4bc2891c1d4d4e53727))) (br 135 (k 5 13 0x31c6dccc890c23c829cb75ca4e529c2d32fcc7a3947adac48d982d9) (k 6 15 0x63aed331aa83b64ff40c31d623fd76b184cca53fcbd6998eb12ee9ea29c2514e1ad85dbfce16cc6c1774718eb108f2ed7e63b6636282a694dada5e5054db7b660f27)))))
(br 154
(br 166 (k 6 11 0x6ae44e1139c8893a5e95d1cb1a72b5c2c89a0b15c089d70e7470870a74d51d4709b26dce8d4414aca0b1524e958c91ee2b8324f7912f6498e6d9ab1f1a6639ab0bc09c265) (k 7 15 0x41d0bb55146cb54991aa389f442b120f27d6aaea302cab22386eb396245c8fa851c27110bc090bc89c2d5ce842f02cab22c6b12ba8e138e777a9d085b42b1504ca16270b233962575214d54e88490a6aa747a168ab2649d36975675893546a15682c2c594df38672b4c7c185695294f89cccfb7d))
(br 138
(br 198 (k 6 11 0x2f45f8bf4ad734a97b4d0bd37d573e957c2aea605592e49a1fe6faae7d6151aa6b54234af937699346d2b2b89f4a0d7637b5) (br 166 (k 7 14 0x1373fc89a0b3349c93a72bf4ac16e608b96ac9d394ad1f5f8d3354c1898b94260aac9342c5a663837e4f8164ae2416820f713504b90f5aa44cbf2ecdf0f582650ca34d7335cc12fd7216e30ae4914253a95) (k 7 14 0x7d304990e2245aa4c982354711aa38a44b10df3890ab94253a1c4bd368b2b5460af4fb9d2345d56b1475964f4324e81d05aa5d5575af16b7860c9e7648e6e5d45bd5ca3d0e6649d5f8f82c646182bf2c68f27105a3acaafd3d0944e375d)))
(br 130 (k 6 15 0x1aaba8e3454253a0e19c90a9dde8bb2fc5bb551a368c7364b14ccbb1b6fa4257b231434ce12709b31b18e6bc4c5355d2f6131f) (br 160 (k 3 4 0x574998d98fa374d) (br 162 (k 5 9 0x6c5751c215f93a570b1c333596fa21681a1289a37a1386bb39) (br 166 (br 132 (k 6 15 0x5fe068e859b3274fd3b4e53724f331471305bac5a65d98e998bb6cc6c6d9b31f286a9a7e9da729ba668985d9664eb66362f63ee1) (k 6 11 0x35cd91aa32982e091f4ad1b44f025508fa17816f5954eaca6910b4ad13699ae8f9aa5f86db288fafcd72edb2e1)) (k 6 12 0xe115f4ece270c24d51c249d133ea1260b22e0df58d0d942aea09d6f742657226930a6d51b26a94195850d4ab93563092268db8485a36848d546e2659582709f6735d132bd)))))))))
(br 142 (k 6 11 0x1152ee868513356d152ee867112b56d1f12b915c4e15bd3447d6e8aa6429d3743d17699c2454e15f85dd3c9b2fd8f1b1374b5a6649ae3fd47324d31fec75d8c93863f07) (br 78 (k 5 10 0xbd226918e199a2a10a8fe04e132833952856276b350bd8aa6b4120a5da134528b21) (br 94 (k 4 8 0xc2cb45362b41515054244cc84b1) (br 54 (k 6 13 0x42d1fc09959d2264a9322572315514c15050914a36cbf16234a540e6855c56265a68694d5a52973a2acb70b4691a8a6ac42d294e20d465255321d5832d132a69837d) (br 174 (k 5 11 0x46d175897614b8109aace462a49e3f2d0c736cd596c15090b4b034d385a126cd545) (br 38 (k 7 15 0x14516e82ab2856246f8b71d58e20a31c2d1f6db049192b859054ce2a8fb54999762870b24c8dac4bb4cc85a4f1f9691f41682182752142eabf44d05c0905a09945b982958a907214b53545b9ab813866a84d342e62c60e57c2c85a47339692d9aa12095c8b034d6862a306439d33a4551f6ab121bf0b2a4b7608852d442e5a3062a84a5484e169b8d) (k 6 12 0x484ca528c12dd2ad72fc428655b94ad30ea8a8655890e4f8655b94ac717e4ab543292a18e6b9aa391ae6a9d4611ae161945fe154e35d7610a1d0d7a6ab265255622d))))))))))))))
  · exact (br 143
(br 111
(br 133 (k 6 13 0x1366d95e5d9094ed27c99cd8317657d8cb714954d4e4792e5792b22d535bb465d8872f4c94d4cdb1a0cc9b06b1a762a612a312b31d7741c893865b23) (br 109 (br 96 (k 2 3 0x5f9667f) (br 99 (k 4 7 0x519069b22a87cd4b749c5194f19) (br 95 (k 5 8 0x26c8ac8c4303f9198d8311539d4d4b08cdc5954a6624bd1d84a9f03) (k 7 15 0x20d364790e5b9467f0fe611ac93a9c3e89a36a9a8906f96a82264b78c8b11bc5224684a9e93a654d4ec661125896c7a29c9b238539123a9625b2884ca9cb32dd061364ea4e872c4812dccacd2329384199cd54d9164cc8347a46578d54d546c9)))) (br 91 (k 7 15 0x384a710e5197e324bf53d94a693223b7b594e153d445fa425e98263ca45392e599364d2425194e5f95c669163d90e5f84db352f484bf53984a68a317d322fd2153c54418f6b9a469985f51936639acaf1464d8a326d9228d8e22ca35fa745993626d926383fc0d7eb1) (k 7 15 0x17e554bd58a42731aa5ea8cb34cc5a8c73368ec1aee2c4a52ecbd31cc95184b916355766399b4728ce6998bd3549781906870bf31a061ec631bd332ce775321228cbb2fd0e2b8872ecbf318c12ccf72f17e55d07668bdbaa5e4566a1464b98e59b346aafd754be32549c323))))
(br 109
(br 106 (k 7 14 0x10f28d3340c5b3f8be9747d4994d44a7c40c488fe81a4d232253eab87f27d6707015acc9f30e4eff1123f922bf093a6681a549127ca528cbf3fadc31a262cc3fd867f17e4dc4e4e232969367f99898cfc98d5d46a7) (br 96 (k 6 13 0x4be9e4bc5190b61328a6994831bd254d88f3fe560e46d4be3249d3f83897c4d232dd7e7f1214952da699b0b28e958af27c8f55c833389f494bf93897a7692c745d1f60e93) (br 151 (k 4 4 0x2dcaf26681b248195ebf) (k 7 14 0x81b0cc7083638a9baad61954b61d3ca79041fd4d1a59b2b26c618aacc5275060691a9abf464384caa7a5640d9a6393366d6fa6847917035fd844f91e7f96e10a650ce418a2aa96a8926d8e1049b648c707f81a4eb75fc9412242ace4e16ab327e1e29c9f8184ea4d6f5184d4e69fdcc6360c4ee7f53127a09254fd41a9abf0348d7e4c81fd0ea32c48f11e9b24e6549981a9c93add9a28c831075348d8f07))))
(br 99
(br 96 (k 5 10 0x829fca71d43f8ea388752bd229f2f294a2a308d63aa16a50fe99032c14feb7) (br 146 (k 6 11 0xb8b0e42ca34d44eadeb63f9942648f2152d939214b6161f66a892de4cd414fe42b3946a5c1c3fa3651afc2f52d90a265f96e51a969b) (br 131 (k 6 13 0xa32c44ca965197e528a35897aff106518a39dad620ca37fa7c58935504b8d465a506132325a46642afc5c7fa4e9dc2c51891c14cd3fa1625a8ba144d0fd62b7) (k 7 13 0xb10875985b588d621c6b2c5162c5060b6b120c3b4f2ae5c47f32d84288ce85ae68b904529334ea171926c2c2c329eb0d1cff939494c5730fb619a8418d64b59b58d3c32dcc415b882946c3146a3a7c66c674eade322dc9f2d652dfe4f96f2d4d97f1b))))
(br 97
(br 106 (br 94 (k 3 5 0x82a5ca9244a3) (k 7 15 0x2928a994954955521e2256a4d24a26a0a1d24aaa8b5268b42d6528aa4a3d11b55d254c50e27d0f4a8894ad194c546294952d49aa4e9128d7e42d2782cb45449524b2d368bb7d2d65f85f9fcbb29e369296752c952fcda4989516abf4149a1369b6d17e24f31505054b49dcd42a5123ac94ba1e83da6d7444e6a82a2a92931525414153545525b6935495154a71a17505292afafd7353c9aa26ba7d)) (k 7 14 0x4854b0fe4ea965493e95c3c2763295c0c2c4a996840a653e5f8b6ac4a6a6a82a74a95bc6d3b121a6a323e9134163a1ad4996b045397e5bc94215613f8b0a7485818712154d5854616e42a751d1f64a214b515fa6a4a16f4d49692429069d0f492a0a49e9a5d1b49889d5fade49d74ae9f636c9))
(br 155
(k 0 0 0x0)
(br 91
(k 6 13 0x7f0fe45a4c33a063f98d2328c818fe2747d2049529d26918a740c4994eff08d631fd46244935349520536cd30410297255265193653b54e1)
(br 89 (k 6 12 0x7fa5e929474d5b42c5318394692c749794698a0a414256ae9996b4d26929414a7a6282cb482df4bad505d52d0596b844b45d6ab049d1924a89514e479464d92ad5439264e962cd) (br 87 (k 5 13 0x12e9941c27e0e92b2407149b2473838ce3d94649e4a58afce10ff24d764f8fac1) (br 112 (k 6 13 0x1aa6d27ca725a3d0d59694e4d1aa5d20a89df427c9729dab4d47454d2324e5aa68971fcfa23aa6a4d1348d82bf2f49d) (br 102 (k 6 12 0x414acaa92a894c9924e962ff0a326c9543843a0d3221d626a8994b91f070ea42897a5aa4e751920642d556d4c837a2592a7091af47383a3645cff2051b519266087fa8c49a6daabf) (br 96 (k 4 5 0x12725a4d1b494a5a8c9747d) (br 95 (k 7 15 0x9aa4f251471b1264ecff518f7072627fa329aa4e0a5254dabb0d22d9fca724c4d8f62053e539263a92a5a936da16a4d9463f9b4369a43d24caba1e5a9369a282a89294ee6a46c7f1a503af93b3fe4e5d534528f6ba16a3f9229328cfa28d7ad5) (br 106 (k 6 15 0x55cb509f4ce96979314a946899b4254a344cda1d22a8cdf4254da2d2163d17443b22b8a8293a6252d334a8ff518a8a52a0a9b4f97a0b2d15f49d35146a5d45412e95f545271ea9b5d) (k 5 10 0x13b250a34393e5392742cba4cd234786d1d4a538c1c979fe49c6c45d23439fe85))))))))))))))
(br 133
(br 94
(br 97 (k 4 6 0x654acab0ab4793e7fc9428e1ed5) (br 99 (k 6 11 0x12e9b195190b14851e28d3e3252357913485ff251473fe4b4d09722cd39094682963070a76690e3588b324a539894d851941d46df14a1c48f214872453ab7) (br 107 (br 131 (k 5 7 0x24f055343a9132d25e90c941b49196a6690a0ab1) (k 7 15 0x10924f0546444cb4548a64be56486323fccb2550c15f6b49893c7a8e4b5fe52a461ff614ad199292551d6ba6a869912e25d0647852a0d4e578a545945245212bca56993310a92c8ca555b7c5784ca2c6d23c9f2ac3eaa485294d60f42941433505389231920a5120a654e88324d4eb71227084bd85513854e558932456ed5)) (br 91 (k 6 13 0x1c4128728a89a30b34c92949d244a8872268ae52ae2127389ae822a4a21f4a5909222bca9294933088b28c9724c872447b2153ad3) (k 7 12 0x41ca31468f1aa5187b10a9d224b183a5c20e52cbd4f4bc5d0f10e58a263253743c933fd1e126c7cbc4b3fd32518a7a4c870e44b5acc93fe0eaf242b3a96518a314e8314e8b21c20d4e9712e64abc91aad9a3352f28cab6a887115a381f92ed67f94a971468f10749c872e9fe64abda6df12e324ff57a1eb3)))))
(br 150
(br 140
(br 112 (k 5 10 0x1be5d90a4bcd54971a7525c3ab8a2e9aabe98497a4225f59527928925f292ae57a2f65) (br 96 (k 5 8 0xdf36d1731cc318649cec50e5e264a5909b6d717ba8a2acd) (br 144 (k 5 10 0x15913b3e93bce9534c90b5125fb513b97e3444aaf2520f65) (br 64 (k 4 9 0x1074946dd45590a5639ab3b22e92b0c91644ab) (br 82 (k 0 0 0x0) (br 72 (k 4 7 0x63c1c2dd6d6ba7666cbd25) (br 56 (k 5 9 0x6da5ed72a2cd2a36d28e9aced452a24490bb10db52dae66adb91) (k 6 15 0xaba2e83a5e991323112f4c9044a9325a9120a8d72dc46008221b6611f8750449b268b7498991889916c82d52ca85))))))))
(br 131
(br 146 (k 5 9 0x1b64ce4379051b0541484eb8d1a66f9b6609aa6122442885699766f83f51dae6d926b1) (br 164 (k 5 6 0x36cd53046a8c7355fea2c8c3052a31d622dcdf4393f295b727) (br 194 (k 5 8 0x10bd931f5b50c36d82d8b12a6cad372ca4871a264bb606a2588b124b136d) (br 200 (k 6 12 0x18327282a5ab6a1ed4a6a6ea1e745296a4a94e48569244ea1d4a72ed5e49855b04713549a1d4931371a6551722eca9c4a0b2a99a89896749924d636d) (br 206 (k 4 7 0x60c9d2348490aa258db4a2a434324f37) (k 7 15 0x19ac1624d516282a4259efee3855b05893576a536b64153ba1a6e4d09fa832b45e9a2dcab609674af1260535535515c5aa650fa66941528bb18e6059a5b0c2a887108321184ea691b6934c81e8fa9937cdb33442294cd2cabc8ea3342da8a646a24fb137cc733492156752bc559349395c6b984a72ec9360971607125a45ad44916048bdc5ab6d0c1b8b32c0a8248581dab1a5045a9aa66db6f3a9))))))
(br 77 (k 6 9 0x63adca4853b1cbba1b047f96e8bb546ab1249e9a43d4764585a18c131e9231cd5aab7c5b9b6588ff6185b2bd8f25) (br 149 (br 146 (k 5 9 0x302565ae619b6b1304224610dab1acb84c19b6c6d0436dff21) (k 7 15 0x2ed44b148487a9247afe7faca3feab4d48c36d7fbc8db60e92c11b65dd0c33541484c14a989328b119a5d9ae996246db06da60ce15fd891b743da84cb136dd4860a55b528660b136dc89576254d31a58b136dc28db60e9248470d34699596be26aadf06fd64a3334db555b56456d526a229b7929b59544a6e454960949415c2d5)) (br 68 (k 7 15 0x99b1cbb3342144d2beaa146c7ada9214b5514b49698215335550d9adf1711c373aaab69bb52a4b544c9c2429665d9466f99a6aa9255722d49492c47b214a337caaacea1aeca6b370b2f0a73fda66f8b15c5216386f52dab25) (br 203 (k 5 13 0x309628ac956d554a3a1e102b5adc26b7cd5106aa356b6c895524eda2149392dccaf) (br 50 (k 7 14 0x43c979ab4925f5b157a1e745892faddb4a6951455be979ab55075bc8c224d628ac94ab90fa195155e6e30497d454138692151387125d65494d36aa626da52490de4613025d926b14564b8521e31cdfa4b3ab68d54bcdfaa8939281d54d7fa8a93d2567182c4db4b6cdc624bacaa9b5522a58c970bbb2929f8bb5545db02aae16f2614c2556526162ba9) (k 6 10 0x13b182a69be37cdb979ab490c1356936d1b6534935b885534bb6f9172edab5518e589275b16e63a2e3492725))))))))
(br 102
(br 157 (k 6 11 0x22a55b54c141caaa3250d330c6a335cb64cca3578a34fcd2df2cc24d8f3fd322c5be64a6e455aad30692ccaf64a0ec7) (br 87 (k 7 13 0x15524634cdb95a33571239583a415124d6321072b4656f2f2324d8894665ea300ad54c95064248451a68c9a2864cfd418a92b0744126e6a22545455358cb7c8aa8a506428cb0425e95d84b6d3537828a91f5799a9454d63307) (k 6 13 0x2aaa0c8450eab3524e9fa2e044a332f4c9aad362d330c16b90ebb36ee69308b6b94e6d9aaa19466088cb4d6e1414beab2153505105356ab1912148d2baa8891d49d8ccd50b57)))
(br 166
(br 73 (k 7 15 0x2d64ad31ae51aec9f06569adc92a52a1976e12ccdb16ec33042d5aa214d52545326cb5608d330cc13556e20a5ac9d49505174860e4d12569986615ae608d330cc12dc9a6a8746a8536096e36cd58392527cb32dce136cc3304ba3d20e4793e5195e0ca83b4d6e5992528c9f5d9c235db64d8b74949b385869d) (br 87 (k 7 15 0x16e5893e5d384bb05daaa8228b7cc115942b6cc7282751a663ad42e96e2dd25565b66098e838f426d07b79072898167557526b28b8d736cc754cacaded344d17b98359063db4c7344d2e6d20eb7a2e44889415b6639369d) (k 7 14 0x282d2d846ad558512f41682415c2608d5495094d5b94549a9ab6955497909a1d050542d2449495d55796155945cd542d5cacbaee28d731f6634cc77f8b4aaa82a166a4e8d54bcc141c9a35c53b4c83962c730cb73b)))
(br 182
(br 54
(k 6 13 0xb1639ae6998629555274d24fc6965ca78d3551f8c126ced090358feb72c5a670858b4dbe5d88ca4ad36d8df28cb741d92638a349582af)
(br 38 (k 5 6 0xc31a4609b62dc60b6e0e9320e6f982af20e5b9be9d) (br 73 (br 30 (k 5 10 0x12528c48519495a6599ae5dc1c4e9256999261adcc1) (br 78 (k 4 7 0x11f2528c2c5a6709b664c1c45da661992b7) (br 97 (k 3 4 0x354c150d25) (br 107 (k 4 7 0x34d5743d4b1b6828cb2745497) (br 91 (k 2 2 0x54515) (k 5 15 0x4b8c23d91e519aa92a2ad31a6c927cc104cc1d2569982af2acb3)))))) (k 6 9 0x135184308c74fca53a8c735cc32dcec324df35cc39da74325be608754564a5465e2dcdf3069e324a7838149377318e4d9ac69a5d3aaf))))
(br 190 (br 54 (k 5 8 0x4b8a34bd07494c13eabcaaa4a8a8953091941c655391285) (br 46 (k 6 10 0x1c4c1182306ca852929d1294293a5b1651c35122470a750b570e1c6a9228d12a8aca948b728cb32ecc336ce14ea4c25e4ab2a6a828df10569b6cc722ec93e982af) (br 73 (k 6 12 0xb71b72f41c6d993251b65193e5589f28d5e5987f5b99222eb728c9ac1cb89c2d51c325698c135525619f4214c16b9aa6496522525455a6495736192f41c90c953a3d) (k 7 12 0x612246094183a32416928514942dcc0fa71494829c285a4a74449195250a5253a5b09aa336563484a6b5112a8294f151c2894289790eafa2e5260a70a153a112153053853a852dd5c3063214660c64d62acc995a0e2ad125392f26b0709b358524bc953aaf)))) (k 7 12 0x10737d2f20e97b224a70a4ac15350c92d52616b731ac975790b250d2498692bd6e4a4b0d14b0cd65e214af6f836cc782ad264c860e2430737c9acbe322c5215153592e7483a86978c9928ce8747d254358b11492f255788ccbd07253250c78386b25e4aaf2d92f50d0737c9a20ab11c5413850a4852534ef441d2f4992f26b0757887cd50bad)))))))
(br 138
(br 146
(br 150 (k 6 11 0x2d90a3eb1cacb545fb064aa4449cd3b98932f4a92bd7e0e6d331cbd4dd0429c75355024c9521762d4a8db13c95428753eb0451d3bac85fd67129f89dd6702a497ab1) (k 7 15 0x1592b2a3d841a5031a693226fa6a8ea5a541c6b3a7d52460ac35d0899d8b12dc9f2255e34d3463969524c916969693a1588e2103216fab4ac6c290881df6829d03d146c214569464e26485baeaacad23d555192d2aab264217f271173a926bed653b48e8214649ab66bb4c2926d2714562bd))
(br 111
(br 150
(br 160 (k 4 7 0x2b25dd3c5fae75b12b4936a4ae4585) (k 7 15 0x12a5f9b7571b70f19a2550a5443d335592a3196a8cd59d59a68d510a6ad4433532acb136d67585d8a04a6aae53502410db564818ca9251146264b72f59a5f9576d9c45350221d292f4e39124e38a3229499232db136cd2fcfe53976c114d328a54a8bd546aa254668db55c8949c289d93ba89c58107566a66dab1))
(br 94 (k 5 7 0x4ac42c64bf0e2489193264289119ceb0a464293e9d45859a21d235f9469d0bf3888769a4eb1) (br 129 (k 7 14 0x2769ac643d195552324ed434fd37a88b19a89529e822c260d96aacd14e3e8a7b69637d2c260d7424475224b16686acd549556da6d0ca6d92e2957e36da664a745256da88429334958855cad33b09831d) (br 87 (k 6 9 0x7d4746756d64c9c2a992a0cd4b68ab3259aae93b190bf6d9567f93e9b12729b376d887324997fb4c4292a25d3ab7) (br 66 (k 6 10 0x9aceb22484909b6aab0d3414f191823d19573226fa7d1695cc7a9da92328b16152164c7438864d25629d) (br 157 (br 38 (k 3 7 0x91484c1505554649d) (k 6 15 0x232b6b3a465355075a354c1c08429faaacd1495559b8d33a3243d5a6daaad34b6b1aaa9f55d30aa49494a4ca288a564c749d)) (k 3 5 0xcd10461504c1)))))))
(br 106
(br 176 (k 6 13 0x15d134cd2fcb745c9a93350535beb3a505494a71a52535b6aba20acd26a9a93159414fa52426d969a8525694ad2224da99946bd) (br 140 (k 5 8 0x157a8cb47d24ecd2da36cbf28e5a2659ac107d2659b410e2bd) (br 182 (k 6 12 0x15d534269574ec93574cd535024c8653ed441fe5a1d6061f5269119162581564a59692d26a92a68fac1) (br 194 (k 3 7 0x60aa2ceb1a2697b49) (br 200 (k 5 8 0x24c452f43699a5ee74a892da094136860f34895269a5e9347d) (k 7 15 0x2826d282c0aa2305415454f1cc895259a132d4cb47a08110471bc922d4a832d206d0df4cd3699452575195b5a094960979a894110260a938154489a697a4d31a7d19aae97a4d6a2d083e97a9117a71a484d1f5839d))))))
(br 141 (k 7 14 0x17a2f50364afcc125a81adcb34dc36a3ac31615057717f6719c3f946977f8bf5b94e40d2d8b8a7ade6e93b4c2fd6260a82268aa89b4d1f458a7460c74a098258cb50a25b410fec13495b464b48c36130a3e94e8caab411a693ac57ac7) (br 96 (k 7 10 0x10555c3f9265b9f490a931d0fa5293f6109f26a3b4d0ea8e83fd5d6b9687f4769a55c2149b26d34a4c748ca867d49b6c13485a1ac22a8a53892d4747d3f8c32949f53b1c54a86baac2a696e2ddb614eb76b8951c576cd) (br 166 (k 7 13 0xa4a156d1fe8ba3a932daaaceca0962c8aab2d33a34ab655af4488e2a0aa2ce9214a52d30258a432b2feaa53c50551bccb4ca26cbf1624ab52aa9554a6565fe4457d2949e9e53e565fe0541a488509b4910a8286d216aa26abcaa89abdb089b94f95abedab7) (br 76 (k 5 11 0x31cdb1fe56c694658e29ed35b834a32c72dd8631c69936b7669563fcb76d97743) (br 176 (k 7 14 0xa39474d5414dd27b2b5cc336cc722f7b21e8b91c61a2f4f1058e93a1f44d2756e668ff6d86b98eb75e825299d1d374fa2e414b121e832fd6ed72ec57c8f6b97edb34e0628c5ba744d1b55d2f4be8db82c750b43) (br 91 (br 186 (k 5 10 0x30aaa94ebd5950314f48d7d3fdae649866d91951d8f57) (k 7 15 0x4126cabc64958ca4d9218c8a194a94d2490de46364eb6c64e25454961493c656d090962714794a49c982f26d85464a49278cada71bfec450d495b519d8dac40a42588207434b5355f9368cd44b1484e22c5212494f26d19b5e74aa90ab587d274950714e8fe53a4485c890227485554cd58b0389)) (k 6 13 0xc7544b10ff47526484d28197b752822747d334c91fedb499419686d99351484d2282d7324bb2fe06324d35e9c4275ae8792d5d4bdaa84dae6c71bc7f25ca743cd74ae9243e3285))))))))))
(br 148
(br 78
(br 111 (k 7 15 0x23b5121e515258c90f24b19c7941474a29c319a4af419d2e932bd495358c9fe84e045ed942f63a92a467fa133b21e5498e43d656da12850d348cbf8ca12af1465892e41828952871acb1698b74ed235f91d4950948db703) (br 141 (k 6 14 0x10f1453853132a32938932f5fe40e2e5261e53b4c69946bb12e7f8bd40d6e51afc18569484b142922414894657ac7) (br 151 (k 7 14 0xa7126087a1da6934c89351b5c0f69921cff072932c5a6af2cc4995e5197b4ad1964446666a69fe8ba8a90d3da6b715e8190a51aec81891484a35e93e58892a92d328d035bafcaea9aa2976e114e5b93b6b97edb) (k 7 14 0x17b0f4851d424c8a3b490b72ecbf16ed336d261a663add7a22e5bb5cbf2ecd381a7624291a12b74289320b4940cbd47985464890745b9947d4cd0c4aca397b196b9373fd095b9665d8b12dcff5f9372328bcfcff425864dcff5a4b5505b613258abd49282bd2158f25))))
(br 93
(k 7 12 0x6bc0caf0af6997e608b0a62a4cbd256b9be63c742e66097e4f9c25d49a9237d5f4d11da48b657a066d3129a9826a9bea185398f1b40c31e37234169246d03aa8a590b2f0d535e5e8da1c6a94a5aafca3256332d)
(br 73
(br 109 (k 6 11 0x232a36b97f2f10a51d2735c7db087d3fe861af0f62d2144e9ac121c0f61e0e260c650596a9ad51ff25) (br 105 (k 7 13 0x46c5fb54494b54ca6657aca356934d24a6a843cb54ca67732bd49a68f4a6a86b2df4908a4c6532194955356e50d464c5035263616b2f45cff92c742cf0f3fc2669f178da862aa870992950f192aa8cdc65e17f0f6acb421e7f95e84a64852428f978ff43c8f2fe3621e851434ace2329c230aa48c97e915b93f45caabfe4a2fd0f265aabd) (k 7 12 0x4752d534a184d4fe9a92b0c2fe3692af4b312d8796e6849697aa6d24a697b755fb544868697a4a2dc82b5525ae92f305251aa60a4b5d1e89a286a30cab707db0a5ea492ac1207258e92f2dcc124682b565a25a6095f4b26a730cb2725e9a12e48b552515e54adc54a3d7ad7)))
(br 88
(br 150 (k 7 12 0x5c54d087d3da66d97f49286aeae2a6882a374f29abfa4e7437ef2c48df4757945e9a37cdb30d0a4d11b50da6979ae9510a22f4d2f285268d34bcd74ae44a194948543a69034165f8505fcbe1e90a9a91a862fd4f58e3755) (k 7 15 0xdf50d252644aafa528970c4a32446b97e18974ca828bea0a65294951ec0c195915a50531e3a8ba144aabc5a5058e934b493b28892a63030c44d21549329b444d1731cbf578ca0ca85a4d344285fa2ea6c3d1baa88dd5470da47a1bed32fcd732a0abd))
(br 63
(k 7 13 0x6d1f51d20a8789a2144d8e8db3b10536d36d4b2e36d2f28e321567334c9fd0cc328d7f2d1b6494df6b8a35f98703182af23a31d0a1fedf2fc9510aa3287214145fcbe5a354b541497c7497a0b2d9d905232829743d13482a5f2d4760634cc735d5e89)
(br 58
(br 68 (k 6 11 0xaf2147d322bd4b45790a96a9a5eb424b5752bcbdc8a441bc85979321a65ec65236f9196ad445ec2521) (br 94 (k 2 2 0x35cc7) (k 6 15 0x11d1bcc71ee748185bb91b47d13565524304c74163a36a14495b64cabd4d17e4d94331a578d53050b2f46e332d)))
(br 53 (k 7 14 0x296063490a578af2fcd731e5abe9754d18e61c742155510a652565a214afa69b46b9866a9f46fa2e579fe37caf6987b264d56b98646cdf63af436a3a3e91d9d8aaa92bf2929b1b61be5e51c644d92f8ca165a1c252a2ed3304d730e06264e157854b5c9b2fcc331d7aa7) (br 48 (br 83 (k 6 15 0x10520b651052d63b3b0356ee37c64899791b45d7e6da42828d3304c336d054850b2d1862d5058e91bae92f96c0c6f92e4c90a6198ebd0bd4c8ff6f982af) (k 6 10 0x15e559669936c851a69098e5f9b6df23a5ec945f8bf6f919144b563c6c10f554157aa68e125e48b52b8d55794165ad5)) (br 43 (k 7 11 0x7d2931d082a143f1363b3b17e4bd258e8b52947daec0c2ee3790b2f8c8875f9372d132439c2af1ae5297e3eaf4818a32fcdb485be1327094ad31164894b51a12d736e5e1c248cb54d122bd6a85ea445ec264a89) (br 38 (k 6 12 0xab384db25a7fa068ea4690a12df214709564f98663c6c5e8e1968fad523a4bd433567646c82c76062426dd545fa5e6da0b490d55f9771bc85979b71996949a695e062709f461aa57aa7) (br 33 (k 6 10 0x8517e295096397a90b7c489c32517e6f98f1b0da3e9055eb5469982b991d9d8bf36d214146da0a85969132fe0635c6fb1d7a21ce12f54d3055ea7) (br 83 (k 7 14 0x1f505594464fa82e346d2aac285da4d343051b416931d21287a0a3052524e3f8ecec9b85fc3d17aa90f4169221c214b745da6609af2f36cbf8ccb437dae1827d262a882aa4994b5294858e836c892e994a52146ba0a7dae91b4be5b031462a57e354a53fd862a5ae2fd054858ebd1be439c25e982af) (k 7 14 0x6fa5e90a0abd4ec4857a63cb48b9af0318e851beaf0ff36e962f6129a90a37d8e4757d2f52d17ad51288bd2d09214c7b7842cbc5ea5aa6b7c9ab56a21beff0366aa952329adb25b3503d6c354b54151d9d86ad4481604e12a491968c74292d476061527110442b848ca5a914157b470df1beaf6988db7c9f6a881a12a334cab2bdae2bd8f33)))))))))))))
(br 153
(br 93
(br 99 (k 5 7 0x29498887204a5969a52510e418ff6494a83a8685) (k 7 13 0x40c92a4284a3a4845b476ae384d53049f4986099a53c6e5aff10e538979fe99699c249592384a760abc495fe91905ae892cb482d75aa609473fd9a21c8f25a24d5f2f25a92a42338934795eff69c1c5565e559fe918ae93b1927e27acf1341eae306ca13b194269224b07157199684ccbc8f24d23305075788781b5c57a5a13f1d2744f9572d8c92327cab247478389d4744bdaa60cb636df))
(br 73
(br 109 (k 6 11 0x53a4eaf0ca5752d496328e925848d530606d71258e89b2be26ff1aea3a4e276cd5754d63d034b5aa4d91d4b5830f) (br 89 (k 0 0 0x0) (br 91 (k 6 15 0x7f0fe7fb4c2c4ca4bd0f3fda79703f9972e1fc7f9ae53e5da64d10e1fca25583fecaa783a1793c2718da35ec87cada68f25e7f92f43cff40d096bd549b) (br 87 (k 5 10 0x11e4c94628c9953cb16988cb4d4f14d9a64cbc9f85e963534fcff699c264c1cc1) (k 7 15 0x23c53aa69dc3c7f054d650528d214788754e7e2c50554d4e5756f3f935534bd484acc65255252d29c7f97c1c518a54fe0e4d893a4a90a2493c1c9b4795d5bccd3fbfc4bd5719daa4c8a9479823544ab048f4f8631d48721ee107d2753e439624c9944fa1e3f91c32945462327fa4e90a3a84cbc97a8e7fc1c9fa5e7fa772569b5c26516879073991e1f546ab)))))
(br 88
(br 99 (k 5 11 0x23a69aa248525476b244f0a2dede544b79684c96eff36e86850871ed3b69af423e0eaf) (br 109 (k 4 8 0x1091ae84a4e92993031be97c3d13) (k 7 15 0x852bc2963aa4a6a92c0c23a96a0e91a6b032bf2e3251e9faaacd2f46f99a21ca714aaaadd0a1232d22c96a9c9b26a765553f44d5e20eaf37d7ad30ff50cb74295e1954f22507418a74ec4d2f4af699072648f28d56d7)))
(br 68
(k 7 14 0x7b26d7a439325a94ac71362158e57b24e110f37e5e9d925485fed324a87a5e40d23495bedb13128b4a27e3228ccad703dd1d2f3fc8197a57b2428cab2197ad523281b6c3360657a6c856f896b54a337dae2f481324a536c9f6392f4ecaf21282b6c4ca15a6a7)
(br 63 (k 7 13 0x26d0719a2dda66d9ae63cb4aa91e529b66086f866874ec0cd0e2f896b736da636dae63a14979b6599af031b66babc544a8b3254cc541385213486399a6ba7721504713850a1345ba3d13578d737c832d44895e5bb26069d) (br 58 (k 6 10 0xbd214518ded717aab1aeaf2cc5199a649aadb10ac72763850a4bd5e318df31db6d317a2f4a5698a725e7f9beaf648df6d93e28caf36dae13669af4852bd8e9d) (br 53 (br 78 (k 6 15 0x28dae6498f19424ffab86bc64af43ec2a6adc2ddae649a62158f2509f6b94e5784857b1949549384af5b9926dcbc3fc8563c6c46d7a57a064650346cc648cdb47897c64ff46e7edf) (k 6 11 0x6496b1d494428b65e95e81cac639a69b23a215032bd7b1cd9a13c83414b72f71a13c8354cb7a8847b7d27b2c64185131cd0a818854b5032f49a27edf2dcd331ea265)) (br 48 (k 7 14 0x3549b09b324babdaca39b342be332f48437d9a6ab6c27e32958ca378e615f1919506226852f556d719a90a0a979b63350544c70cbcdb428df9d840cbcdb57b4c5eb1c4958e23ce127c99578c7254cd5982a5a68198c57a068f2956e1325ea62cd255be4bcdf6d88b1ccdb20dae9d) (br 78 (br 107 (k 5 13 0x289bcdb27c9947a2652a2c7328c2a68f294a35ba767f90ed3091aea6283) (k 7 15 0xbd12228adc11e3d836d3ce145adc875e87fb84529c50a21d353fce112b47add5e49676d327c122df5194e2453e34c9b57a421ec9b10ad35bb24979be9288564b6ca888f26c8b09b919ec871fe89a0d7a9d9072dd5e0fa33a8721504529c50ac7)) (k 7 12 0x1be2dda6638d56dc64829b72b1a69b41c1cce142a065797a242df304d546d07268a9204389524093469c1c2240caf2f44b79081b7d3640d1b958c746c47b7e322960e25aa4934bd40caf089032f4af12d943349d96ea325adb4be328482f6aa47a8e1e90857e5c979824d0ab9363295a3e3a3062751))))))))))
(br 93
(br 163
(br 129 (k 6 11 0x46cc13552f10e9794e4788bc755d274a7649094d52f6a98212a479326aa1ca766c1c529176a9821fd1757e86d7) (br 150 (br 131 (k 6 12 0x24a39a1c398d34390b1750d230a88e2cd439fe8b8c14150a991ae6092b4945d415236aa4c4652f48d1724eda34a0aa50369c48f1749a42ac450d2324d056a8d29f) (br 130 (k 2 2 0x45cc7) (br 139 (k 4 6 0xbfabb554d0d5b6ab6aac6c3492725) (br 127 (k 4 9 0x4bc34e92a7aab1b49d254c53f) (br 142 (k 2 2 0x12f1c31b) (k 5 15 0x126bf564cd1c260ae227ea32f1872b01a48569ac687305be4b869a1d7e6393e31d8649c6d23)))))) (k 7 15 0x3848ca4b41474c14c55116a63c9c4649a4ab0aaa9311c260c6d5111930aa260c9c51a0b09a4889a2e82c9c8ca4a60c6c51ad309ce90731d2330d17c789297463a74cd1b702426e68523a9aa0a839354750541d0a44e9609d336c2c2a5683a32858dd5d4529245d25a6ada23c51b5cc3324e14e88f24e92b5cbf30d31304e13263a264b12fcff45d9a93)))
(br 178
(k 7 15 0x2bd2d7f92343932498938b84ab24bf335563253f0723a8cb044b60e146cd5361215752edaaacb62e22ea9a872d8cb544852d8391d5249f2ae128cb7d131170c942926ff8d9354652d1fe8bb3491a2e7fb1cd38394d1ae83cb5aa4b51d4851960896aac96c8d533fdbf5b)
(br 183
(k 7 11 0x1431097f9864fd24838ce7f9ae4fa2e932368ba0e41d26429a68ccb43855637d9269abc5f9ae83c0c838c137d5ec092750d4153441d2745ab884a2693a631d46553a486aa9a97c5d43246264c1356da48cab98a930725ea9c665a1af0750cc13560751)
(br 188
(k 7 12 0x9fc1ca0a8a9fd5c8da964c64e84a7e37d3f42d2445e0e4c9be60abc9391d8ba0f03286494c1354df919868bcb43fc4ca1cc9192930c7589932313566992ab18e9f83891c1c96c85096f92d608334a352c8596c5d034fd35425ab51)
(br 193
(br 168 (k 6 11 0x23a93a82a69075566aa2d5c50e3a9aa62a28d52aa8584d244854183955534e135d326f982af256a6a6218e6ad253183a42aa9318b92f54e332d192262a0a6ac934cd78391935d176a98303) (br 129 (k 3 4 0x29caf35d07) (k 7 15 0x13552d451be8b860a63496064ea5943908a3848c7b9a1441cb593ad2a5a36a28d741eae49d1b51490a8b57ceb1e274cdc0907b9a4c4d64e90a82a2a62af22ea7a0e5c5314486fcbcc754cc345f1a45d632d)))
(br 198
(k 7 11 0x7fc1c9aa9693a8a2dd5c8c92f3fd5349d2434d1e4c8d3839be60abc474d741d0597986a98d531e2f2d1318baa661c0c83a7e41e0625b2f30e322daaaa9b2d2db1d25b318b93549e1224f734b64240c853062751)
(br 203
(k 7 14 0x264a6c1c3352630d3a20e9358d5c98a4e49ee6c7aaeaf22e93a0f03121b6abac2b228ca62247315c51241cbf37cc734d632d23a8391944eae29698c1d175548baa719968d313e55c1c2aad3154972ae5e7092f6ba64c137d5e1af072129aabad53060751)
(br 208
(k 6 11 0x141304be8ff45d9a36a3a851076b53abe86bd5eda5163a66a4c2c4e14793234e0e6f982af1868ba630328a90921be8ba84a6a4e9414d6ba263755845d1c48525ea31c2df3063b51)
(br 213
(k 7 12 0x9ab346d4756d2b2c8a9298a332d192828c74d65abe9234d4da2be9a324c78e8ff66a2433526c09274fe924bcc345e5a37d5e50e06b11c218d0a2fc9f4989f5790781a74839455351d4d6aec09193fd1347449c2535a494d1744f9c469a0e8508ccbcff699c29930490b7d5e48d21554a6a0e60a5f1714b97c665a2ac649a670cbc8bb55433060751)
(br 218 (br 168 (k 6 11 0x41c63a8a9fa134921466b122e8e242932609beaf09acbef625e60c7541d8a8ab4c0c265854c44c64293aae0e819074ad278c9c223307304aacbe2f2d) (br 78 (k 4 7 0x3843251783a4c41692851beaf20f03) (k 6 15 0x5655d6458549531968b4a495e42a5a5d25a6d132cd0c78e92d368d566a246148996aba2ad9a3063a4d23ab68da6695d9691d2632d4498457925818994965ab1))) (br 168 (br 129 (k 4 9 0x64cbc55898c7535649a66bc1c84a6aaeb54c1) (br 150 (br 140 (k 3 4 0x316a5cbd53) (k 5 15 0x12f5345cdfe97a96a1a5693a8a476dac2a63072db21554b19aab6a5e60aab17)) (k 6 11 0x10719aa2a9a5b5194c5458ea6b5713583a2649e3242a7e5546aa4e134919a5b531a68b124c9f384ba389555350a47535554e135d4d4c89d6f94d47582af))) (k 6 11 0x9699a8ecc498b0a8cb228123ae110545e5a8e91957c844bd1e4b52f4c8c78d94d4b4cd31cd38390745c9f31d464b5beb1504708c33fd1742869c1cd72fc9f4989941cdf27d5e41e069d))))))))))))
(br 163
(br 78
(br 88 (k 7 15 0x14d13b536f28489dd76c218c3744db5134956456da88516957d34ac2afa89994a6b26931d29284c1464aeab6a3a3290731e0b310c941606262656750a26cd7334c92ccdb192c34997f3517a45d0a34cdb498bd144522159325) (k 6 11 0x5b8354966210a8226cb7308c32fce270af4334a34bd9211e4ca1cb1adda637dae24f1d4bd136d9870310530aa231d0fa08a51d4e22dcdf36cbd30dc285))
(br 73
(br 88 (k 7 15 0x34cb7384b330cbf36c6d9a6928d71c2649666d97e6344ccb1d0f61a71d429169507a96a9410f5ba0ed3324db35d0a4b916489340feb7699665f92d6b8d36d97425da65f9666baf447a360fed326d6e599b6cd) (k 7 14 0x7d2948c9361234993b54c91aa60b349fa1e51a4a1128cc9d2b97843aef2f414a383a2e09783aeaa4b54a35fb4c8791e2448128d7eb70c18796e939fe23aa31ecb75fb0cb30979394625e7e2332f1bd3f45da616d3f27e06d727e89889b549993a06db))
(br 68
(br 88 (br 129 (k 4 7 0x195314d445da661cb4244b330e3a9ab2505) (k 6 15 0x66afa496aa1e9354959282a1431c53b4cd730d0a34cbf4bcc307b2569236932aac6d2548d1d2d8a4ab31b61523475174c525a9a0b2d20e45d0792a3a989914953184a0abd)) (k 6 13 0x1253352b49d0f28a9ac646fa4a4cc75074146b8d541cdf5f89913d469799a828d71fcb43853236d4a3da1441cdf64a2e599a66b9870308490a7b6f9666b98637d8ebd))
(br 63
(br 52 (k 0 0 0x0) (br 129 (k 6 12 0x36dbec945cb7384b30df4bd1b2650e4b5134bdb621d6ed31bed730c23a8744d0f20f1710eb76985bc753141535648d325e93b25b641c8ea6e9aa6296b7dae46d86b1) (br 66 (k 7 13 0x1052828292b41e5b791c33b0c336d7b2688e70d5cbca77a108e50531385a64bd945b913709b64cd44194438de5b94a5b699363d8db6187b21d666107a45cff1ec8e379d49a8a4c9d3b5450f24b098e865554c936925616ba2ab094d59a45d1b4146f8e18da5f4f1a682c1e5ab1) (k 7 13 0x1a6319c25ba8661afd594152f334db10f44e3aa699a2649f94a751b68ede48ca1e83d465a19a9125a7d267024651b44eca232d54acdf305071326da0f2dab90f4fd270873e9323a90743cd7a8cb69221e92a462fd2b8d89982cb5625b))))
(br 58
(br 52 (k 0 0 0x0) (br 83 (br 66 (k 5 8 0x4b42da4b1941429232c2a4a3d11c49e5e619826b98e6f) (br 94 (k 4 8 0x22cb335cc327cc726c8f) (br 129 (k 5 12 0xd33051727c9893e47a7e96a6e97a2693b6c6fb5cc3) (br 31 (k 4 8 0x22ed32cc4d9a61994659927a4a265b) (k 7 15 0x11d5355d3346093460a32c296230e62bc8c141e76122631363ddac82cfca52d91b3045b0a91916c9b0e64fc1c472d29a66907465174965b7323241d174c51996d94488871ec8b264b7571826a8a55ad13334b749))))) (k 5 7 0x31c911b46f9325b1224d8cabd11f03107ceb0a26a4a85)))
(br 53
(k 7 13 0x872f2128fa46eca23cff476a216ed31ccc336c9a2368bb4c6328c7f2d14a4caf45963211cc225ed335cc73792e34c6f25e56304e11c3511c261329368512f27dbe93a2e6b8df35db661c0c20b4d11b28cda669c45d2652596864c758d4157d57487a5692a468ba3631e0b2d3350a30cbf35cdf5e91736cd730e06b1)
(br 48
(br 52 (k 0 0 0x0) (br 83 (br 94 (k 4 8 0x18cbf44c7331c9b2ccc3) (br 66 (k 5 8 0x3792e1c9365d119459b6599364706f25cda466ae63d9444cdb26cc32d86e26e1ee1) (br 129 (k 5 15 0x97b24232df1bf1b21eb723c9943a2ed327ea1a5a4f91e4c96e9ba5e93a26db30460a7e6fb5cc3) (k 6 15 0x119232df494993050721e304da5a92234cc335cbf1af2f132cd36c8dac5052d8398de9122c810a83e9024c97473594e1118a91824f92e7d2046236c2d4b645936d32cc7f2d)))) (k 6 9 0xdf4144886d154a54599b2d0c39687b3299282a148eaba9a8d730e5a64a0b0308722d321950a38936bd)))
(br 88 (br 129 (k 6 15 0x1c49dad2b2de4a1a36c3822ccdd8b1271b6cb48ed74acaa2b6e1495a76acd845299d4ec47a26992d68991f618ed240cb495b63aaec24324918e94396cc5050ca66992828cd288655b65b35) (k 7 14 0x37c99495050c722cd89b4e24a92222cc7244711be6da68a5254912e83891e4c94697c3ca797e95c6d230e24cc14b692cb44c53b49d1b8ea0a5f55d535552ab318491343c87d0e6a4758d5f5555746d9285ba5f0f4ad2548ca7a4b17117a79c31b18e98c1421e4f69a0b0796a145193e4d82a9ed2e25a929c5161c51e18e6b8471ec6d4bb4d0a0b2d326d22bd)) (br 168 (k 7 12 0x4643189b1d44c304d52652f8c8d32de0e4bcbf879073362f2d13214660c652b3e8d330cca22eb71ec653242da659b030bf45936618f6144e10c4fa368714caf466a266d8c336c40983651cc519b689b847285) (br 178 (k 5 12 0x60afcdb21c8b302b08a2a09c2609f460ad43e872a9264829b681a041c4b62393f698de85) (br 208 (k 5 7 0x2a4811821f55d192cd819343e932bd11d2f6f285) (k 7 15 0xc107d2a4812457eb3a5e6da0b2d0fa529924b96a1ecc966c0c1ecb6238d731cde4ba1425cfa70952bd15214a5a8ca36d0248cb49a1be638f4d720f5b3050a1c31d5752d08f5b8f664932cd818852657a2a42465a4d19a5ac0cbd08de410e458c14096a3e9232d268cd20e35ccd4ece16f9824d8197a25))))))))))))
(br 131 (k 7 13 0xa188192f2ba4a465265e3256d695499dc7491a2ea6818dad64c0da58e91d32cc4194c949aca30ab6b255f210cabea9a1345d53526ac99b350d34287a3a8da5344d9a65be749a1c499063639ae69a1437e9a26f3a4d09a5fa4cca2152a48d3b29b792670a33ad8c7523a486323c9326449676db2d) (br 111 (k 6 13 0x19723caa87525555579554297b092921a64d61447d249ad565a4e9555ec3c978b589acb91f1d95a7e9ba62335599aa5a4ed374d52b4b61f03) (br 151 (br 95 (k 3 4 0xa6cb5030976b9928f) (k 6 15 0x26a989446523a9ada5554b4475a651af4aa97ae12d2aaa5a8f2cc81aaa96adc96aaa479664250348d6ecd16ec92fab4992aaa5adb)) (k 6 12 0x4c52121f1d4b40bf8ba1f2d556625566a9b90940d17a1935b0adc9694324e90a3b2d4d5374256f4d)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 0 := hmem (81, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 1 := hmem (81, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3.main
