import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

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
    ClosedState 115 238 (0x40040100000000000000000000000000, 0x13ffb0882000000000000000000000000) ∧
    ClosedState 115 238 (0x20040040000000000000000000000000000, 0x493ffb4920000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 111
(br 106
(br 133
(k 7 15 0x25b5b25b3f5350f13f648895093f534515aa0b1310628cbb8991f2325a9092d9fa9a91d5487923416274f25a4fd4d89d2444e474321e9da4e4b50548e273d07b2260a24c7b28d5540d9249e5a4b53f66d73bb92d52eb687909446471f0a32ae469fa9a22455ab33f53672224ab4b523888ffa8c34828b996a1a31cab9093f4cc55c853bac8ab4748ea2693cb49da26b2c169307)
(br 93
(br 137
(br 143 (k 4 8 0x97aee9321c7b4ed1727298a1323) (br 158 (k 4 6 0x10545d935245f9068b126919933b) (br 178 (k 4 7 0xff41d4d0fa54ef23fece59893a1a1b5b) (br 183 (k 5 7 0x59d2b45d0725e3d9fe31cff919238b85ac8e775b) (br 188 (k 3 5 0xff45c3fe46a9a2f5b) (br 193 (k 4 5 0x9321c82bfca1c5c9da2f33) (k 6 15 0x4749893b0972f48cff45eb689262286c914531464b5234bfada7464a0a5f8deb10af919057fa2fab22e20f2321d2f246ff45eb7a11fe97a2e54c7b48cff45eb79720e8ba9a48d173feb78d)))))))
(br 127 (k 5 7 0x934ec91a6e9e91186b2488926b51174760e91a7b05) (br 131 (br 153 (k 4 5 0x26a2ae768babc91a2eb9) (k 6 15 0x4756549d1713153d5e938bf5ca12263059dacb2310591c7c9da4e5cd6c578b953d27aba5ab289515e93c15659dab68fd0c5cd2c870af91a3e0c957c8c5750d35a3a764ed418b90f2b)) (k 5 14 0xa693b91cac4ee471923a61d73234b5465379d94da5a869585acee625985fabd092e6471f))))
(br 83 (k 6 12 0x27a86bfd0747c2cc9b20a64cf67622c937f93d978b9ccd0f4bcffad8c3a62d7a96b9a6e87cee3f1351cab) (k 7 15 0x45d192e2a4a32ac852b98b5466631340c4d952558a326d135f897bfcab26d6640c6721c81c1cb749ccc81d1c5362e45cff24e463fd3d59828445a3d5e5cc8d332ce0e3fd1d4450f41e0645d2f22e28c9b988b990cf626b121257931489312c5195c821c935a95e5c87b58a8cbf31e262249d9589fab7174ed361632354c95a966f05f91a4c5ccbcb75989158cb326c4d966b92474f44e071f))))
(br 100
(br 143
(br 147 (k 3 4 0x932dc49c2d13) (br 132 (k 7 14 0x54d2f0b631cb79d8b735c8c499525f8bf29e267b062a8e468b4ac12647a56af20b1d3164622282abd8b6e8a5c8d3b83aec9b1774b8f691905ada0ed309d24e461a51d8bb2c66d4b9f98347505918b91b5bb0b) (br 142 (k 6 13 0x4ec4c97c0c8f137a4af240d379ca2232e333f13b2dd3643972bca92b0865316a288d344e90b4ed726390521d3bb08874ee728cc1c5ca9a4396e9d8c8ae4cb676a292893274c58c9455e55d5362323) (br 92 (br 145 (k 5 9 0x2dcbb5449aa4a21d17266a31308bd46276353d3b13b19) (k 5 15 0x12f9ca6a9ecec9dc849f9bb1304f5454b57da8a4a891b4dd8989bb193d4e67690a3317)) (k 7 15 0x83c2d234149ca5a9ea5e9aa1a2eccb82ac28ca921472332c5ba5f3388d149796e415611971146549a2d8c9789148d3a26e6e4e50263cec24a9d4dcc79198129b4597a7620465274c78ba1618e9bc8d4d28b354ec91cbd0b9c91754d0bb08a9a5e9dd1561267350d34d8889d42e9231c85c364313)))))
(br 153
(br 145 (k 5 11 0x24a9ba4286a32b920687d1483a1e85c9c83cec14292b4e0ea7bfd1d) (k 7 13 0x226ff4144ee26958d37f92b859134348e97297a5689c64da42cff474b928cfc4952d0f31148482d6d39899398695b95a2488a7e81a4220a8724c9f14262ced2f28650946265061a18a9bc4c97c34f74d096d1527243134ee2e2e53b44e1644e2240d137fb744ed7257a262329dae48c93a9bc4e2e44e0a0a190a8295a2e86a4abb2970b44c5264286a4a89b4dff07))
(br 133
(br 131 (k 7 14 0x44d5953c9dc7491c145c853ae6272d11d9aa5b252568e91396a0b4909111e62abcc78e99f2bd8b604a3ddca1a9292a569fdb54f5c9355252b93a264fdff2107d8992708f29d63594844ec4d5e23d0d5c8a11ddff392422be3a9da4e1623ca76ab2edff41) (br 110 (k 6 12 0x20c99212939fea724e9d9ff491fe4951149d05265374f27a84b2c9da12495237fd0c264b3ae47d246764f511848b19393d7fcac7f9730d0b926c9d5d9465895313) (br 146 (k 6 10 0x22759624beb2ab90bad68ea46b2a1ff21be8ff0ab53936699973b2ceabc4cf75b1fe89a3a44ccb84a8323) (k 7 15 0x2e54f18e3da2f5b0b95392b2e49ea5688a92692232f14e639a75b44c4c31d27c1aceba94390a5e49e7a44549485174d52b52d5f4b496abe84a050589cfc5b98e5dc6749c518bec789c8c93a56968c4a8f214f52d9f92f49d134b62244d2f4ac95bfcf632d89446463fe830d))))
(br 98
(br 129 (k 4 7 0xa396f1d23b2f136a3c5c2fd5e48c8c92a1aff) (k 7 15 0x1232dd4b10d899ac539473b246889cc21ca789cac91a3a26f13839ec4bd174762683051a6f23476268b3fc7fa3a8ba6c95a464451d10e55cbfada7abba6e93c8e2628f4d27693a127fc8e2e48d134ec89c5c89bfe0ebb043abc8b28c9f5dc974de464de3a48d2b51e2e878a9c750944d17838a4a23131768896b0d41dfed3))
(br 93
(br 131 (br 173 (k 5 12 0x2568698e9bc24b94ed27172a1c4c5891aa0c5c4855991a969d9a689bfd05) (br 178 (k 4 7 0x9dd1c5c98e9ba1b2323aa3bfc91a5a90a4f05) (br 183 (k 5 9 0x57a2643c8c930af24e3a24e12ab23a89c5d0528eff) (br 188 (k 4 8 0x12b5053549d1323a89c5c93c14ff) (br 193 (k 4 8 0x12b48d053fc89a76a091d9a93791a0a4edff51) (k 7 15 0x3fc91ac49d25645c7b89a76a0a6a4760a2e5379192b4edff511054667669a569193b504a0bfc7fc14b3c76a3b525691a0a7f93b1678bc4c9bc8d052569dbfea3ab25a5566ea08ff34d2b48e8fa11238e95e32e1248e26939ff972769aa0a919fe1ff3b34d4348e8f8d)))))) (k 7 14 0x95ae6bc9575dcd650a872314391c740d686a1d4391a0a9d92325f0549d6c50d0d1ae473d13b49d092e435a0b3d2a69e8d6462329ec8ca2465411451f909514d682cf5ba27a9bc8539475122132322495a7665b749ba3882ab7134ad1d2569ba269da1323226a1a7a9bd36a31713789844c4e7644c88a3a8ba265626f13bb8a8a7b1351c95a22a3c369a22e8ecad3743450af286c4e46ff))
(br 158 (k 6 12 0x2832b41469bfc8ba1e51c8c8baee5a8852849d589164f8a12469d1424ea2505519371309f54d418b94d4ed3589b2c51458b1d0d8995644ca9659a682a4ca7) (br 88 (k 7 15 0x1074dc6e9fe87a4a2bca183847abd2da18a79daac173234160e7f9ec8b24c9b12b4dc778b9fe424b94151d3fe0ed308ec452354656a19234764a474b983c0c234a122c9f29da615c399ad5b29d4650ca1499054753713) (k 4 8 0x23a97a1b034ac50c8f8ec1d27206ff))))))))
(br 91
(br 133 (k 6 13 0xff2e4969a68fa7a86d340ce3d8a25496b4124f2d34e5621ad38fcfc5064aa78b986927266ff2e50995a3edd1352c5fe4897284a3a31c6b434b98fa4f23) (k 7 15 0x424af5d936598398fb092bda71f18a499455892b8e8b124d5f031728fa469582e54b8fa4a2e4af1ccd62e6565fac493699564751f4dc9b5dc5c1ba99ab6a5aec5d967231092be8ad38fa1e136a74f53715f1f2c6070509ec0d62122b326e666288bc0d2608b2e566b124e4624ab329d562629b137a696a98cac95c8d76172b31acbb24da6ff))
(br 88
(br 127 (br 149 (k 7 14 0x5cd6339a46998919ac8f579239d898cce22ab44c21d4e4f53351c974dca755c0c88898c44af999114951d818dd2be1689a6c22f234c511133415082f866a12bc8f14d6344533558a14456abb0972e50a21e6edbd7d66d4126d4350a068ea22b3) (br 137 (k 7 15 0x375459ea3a9aa65892e45450b4f6466ea6f392ca9aa0b691379cd846e96a374b59ea6a8e8b54dc9bacd679cd642845aed2bc9530513b56e1e9196b5915f359e9594758a2d4dd2851d0852551305a88dd4dd05476673112e2ed6a26234cecaf6982a8d3654c543210dd2ce6662a1711) (br 131 (br 89 (k 2 2 0x4ecb9) (k 6 15 0xaf24c05fada848d2d6462d6c62992349923a5a8e414b523666bb0ab2ecc5918bb2ae669894b5acab2ee2e54e4a8eb4c5cd26428d32d55e1546950a770b)) (k 7 14 0x5048ba4f394442768bb4cab42cbb4cd362069da6685a6e862669b40c999de6e1bb0b538999430f27b094851d59c942428ea864766ed32ed362ed1e2ec93a76abccc90cf49997cb95982bc875e56f56cc588a4a8ec0d4f31)))) (br 130 (k 7 15 0x11313b2ac8f98ac244c55c7454d373992743d5647cc498d86f241d1f4de42113989e52188a2427685c1d1f57a4e545378e91f90a22515892a3370932cea2c789a6454d218fa6223f454f45b647315793127a4cd1498d84c744627690ab98a6e88aa411eabdfc950f6bb42ca1aa640b4e3e47e6e45d7729d27262c2a168117d4d6a29ecdc1b48d4997659b1e2709) (br 133 (k 7 13 0x53cad2547c495075593aac959b098f2715283a4a8f9371d23a26ca3a989b4e8208aa34a854b2d58f132a69196a2daa1264a94e91e2848eab692d0c4963a8f2869b55abc4b57d0f555698892649d6e9562b49daac4eeb2a6b76422b4a720eab9cae422647a868fa4aa143e466989fcad5709) (k 7 14 0x8e9278ba1f2b1232ce660ab4ad4fa3aee51e7649a6cc512691d6e07310c19ccbf2be4649e669593613b4514e95a6e40c25314748ba6da626d2f24d671f0e64098e2a48724c31ce6578a343c8ca6ac2a2a6b170dd5790f2f8f91f17e69d15611369dad88ea629d5145153f8bcde6713))))
(br 127 (br 76 (k 5 12 0x2cc5093751d3d82aecd32169182252a4ed4982c1ca713b83cdd3d4357629d7227566ab) (k 7 12 0xbb3145d8a72ed021d4d33510b2ecab57a9281c74999a64cd76a3a1629cb32bcc71314194ebb16a5dc2d57110b3424c75589d9a70726cb31072cd3e40a47374f45096a54c4d770510b29d5611ea14ed1129c4cd0b44e0e44e469f5d95a21691aac95d1d8e59a345a86ead6165695e62863c2e4626d662cd7669845c8b5d98f0726ca72cd5693)) (k 7 15 0x10323a84a4e83a9c0d2449424d53254abca1a629ba76439a71d83aec93a6a5ca122833f57cd38e9214be460cba9b1663c9c9112b3eb16b38af2451f1d296919024ecaf4cae60e05aabcc729e3a488af4ed73074268626d432e5096ea7a2bcb94248d16783c764a2bc57a47115061b0b))))))
(br 101
(br 106
(br 129 (k 5 9 0x10705fc8e3289cf44747b44e2e8391d5baec1053fc756e2e48944e2e2e53991c7c93a3aaca1b0b) (br 135 (k 4 5 0x99a9c91a128cc7c9eab30b) (br 131 (k 7 15 0x11321caf246246bf4fc8727c6749889cd4fe1fd124d5172bd4f3310e5c95e2dcaf4d52345e6615f47bc94745ede45d47b29234ac4e9124ac24b917e64972afa891d2e44babd0dadaec2e6a657827e9398f4b49d4ca9a7e3aa384b97663d2c951729395f059d9219a89dcce2e31caf4251991c7c82a5a474b99093b2e6a30b) (k 6 10 0x8948c2cd5f131123d8da5990557a471f0da2b6af2ecf644c5c8b9238f93b86adc9395e4e63aac8a4c161223e57ad428cb39fa3e57c8d0589a1ac7))))
(br 100
(br 133 (br 137 (k 5 11 0x892cc156af13f3f448dabb9bb17055a24752ec9d57c1c4fd232cd5f1f21a9b93a29956a7) (k 6 15 0xa72ddba3e95e91d064e5ca125d2824d93d848b741c9f5c9e48f96e4fd1f8b91d15f2783c844f95e5388ea3e95a262e2e2559335d676af13eb983a8c49d66ada46425ba485272e60f05)) (br 129 (k 6 11 0x6b5591abf1fc871ed0712751e461472383889abc9710e99afe2e45cde3d96ebb09bd1e2e998f65596ea720a5b9054e42e5125393b1d4662e46452d05a8c749bce6471f) (k 7 15 0x5d93a9f29c225235d84e94e9f8f85d94e9f9ea67170af56d762a70915f134ee664acb3cee3e2fcaf16727c4f9f4b35c95b61e6e86a36bb2129dc7e46544a724f1f828872bc15e89274fa2049d508d65988dd1ef21729bd1eca5843e94659ae6a2bb2c28294b2fd055c9194ec7e3b0714e23f1d48e0f0f)))
(br 130 (k 7 13 0x17e87c0c136c73f889c5d2724e54c1d5e8791f0b2268ea122fd36a7047662af2e48c8b254aec8e9525cb6459a9e060a121db253c74285b2af1b2b983923172b311f8e8a9579730705492b3d486124db7616b7099a16b92ae0e42e269310743e160a2b6573075b9a69f) (br 136 (k 6 14 0x24f2b1399fa8e4dd235ce4f1313657c358e47849e2686b1d3e21d4e8791f1ba9556521242579530d5bc2c21d4b254bf474af5ba2703) (br 133 (br 79 (k 5 11 0x20e89a4327574a922651a433955cd418e8726d212564e5b8a989a3414654c1c8b95283c4d571d) (br 70 (k 5 8 0x29c8f2726cadd0f2712193a449594690a3f1d08eb1d2745e7e3f94f13) (k 7 15 0x127244af1234b53389a421d60e27a3aabe2e06989a7a90a84a309e9d6391e23d4e49d2b28e1e1029cc9caf2e509166839bb594856e2dd273509ccfd5f63a4e8b92b4dd250d92a5491a62690a848bd0d5e4794e304b387896d9d594856e49d1729c8f2dd271d))) (k 5 10 0x11d5342fe3b1f0c78ea6a998549431d1e48d6c97653c1d0f))))))
(br 99
(br 127
(br 93
(br 137
(br 145 (k 6 11 0x24cd9565210933651f9c8d5988c53667757157649563f11f9ca62366779324a28672b9aaeaca7690a626cc1ca8a6228672324a1599072f) (br 130 (k 3 5 0x41cd95651117331) (br 100 (br 185 (k 3 5 0x121545111b507) (k 7 15 0x22211c83428a64ca5c88a3ebf2ac9ea56bb92eada0f4b2228fab64b96683ebc8fa7a92a5fa512f46c511b6d2ad96683e6c8fa2246d6683e4423f3952511b4ab65251146d6683e1c5152543511546d37d)) (k 5 9 0xb12d4a12644ee0e9889c927073395a2641e85aac36a0ed5))))
(br 133 (k 5 8 0x8394e59ad46f20e4d94e59a8491a9683a5e58b2424e0eab) (br 141 (k 6 11 0x14fa49b22dcab2d6635b212a49b2356633d141515274d49ac8eb659c1c5cc94414bfa99262d4bf59c7c2fd2747) (br 145 (br 143 (k 6 14 0x15b1c52532464962b91625fa5e4a97259e4a9ece452cbf2c672868b99aa0a9ede44f5259cdc4a5a5e5f962a6a0b69364415625b9ab31131b3b2282a5f09) (br 108 (k 4 9 0x5cac4954144c48d2856282a5f071424fafc9b) (k 7 15 0x7326c1f50620b072f9665f936a1056d5698a0cbf50936690c950a1441d42a7a1b8f17ea796624c2feb64aa860e868a192d5c4aeb65995b83cec4ca3ac52cec2aaa5c89328450afc9b2ceb6a798a56cc586d944ee565fa9e4eca186a0b3d))) (br 165 (k 5 14 0x107090a1a6ca22ab08c5360c33b995b41ec62fc8ba0ea620f0547cbf0e27321cb926d272b) (k 7 15 0x2c48fb2483d7cab20e98d0424e3e45e0f0516e55a764eede41d319395f5cc44583b9a776f15f3db07ab1b39f2e79349d062b67b4bc5322464a0a5fc1ec620a43972831725347c21d624e94255afc9b498b12640fe3e3db25672b10557e3e0b3364b958c149932464add6349e5753))))))
(br 133
(br 85 (k 7 13 0x1494ec2fdcc43a3a84a4d66a189353c9449c9344566b3a8653c34399434d926918be4bd43444935987317d4f2b246b9a86598b3a48a0aa2a495491966a1c74a49ba4a9a43c92a7d50a765651d1ba691ba4a9f5262428e876951ad5f0709789e33b26d24f5434fd57574ab9655087726d5e56ce4d9918a1ce4299829fa0f211b2abc8e9643525445bb13) (br 105 (k 6 11 0x13a9eac4579124a93b1f24c2c4af928b18fa644c93ac91028e8d94c89fa729960c75139a5a7f5f5889d64c1c5992341caf2cd63130589ba5694e269f) (br 73 (k 5 8 0x282a112a8995b44ca76a9625bad44f55952d6edd) (br 89 (k 6 10 0x10f1134d9214bd1325e8d5082a8fa7525e8ea2289a2532c90c93748e9192587adca182dce643a851f919254461e5c8a12e592b1) (k 6 15 0x107137431358f9ba92a1a9ea869592121d37230d591891a2d926ec4c5395e29d3e839aa630c9298c6376266b07717e4637a1e27cd524a8fadd36730ee5392350d367b)))))
(br 105
(br 98 (k 5 10 0x23f1147425d5a4a93eb103995e5145d3b21d629307321d6299067266261ae863b9662660eab) (br 108 (k 6 12 0x254a12b49889dc8c9dcc51b8989dc8d5b277318f9235053f4bd1f46d3183ac42231f58a6425cbe298d63b906b721a174ad26626ab) (br 143 (br 91 (k 5 9 0x4ed1b24626323486b64c6962ce768dac43b8d693) (k 7 15 0x9d17c992bcad0999caa24ed1b849354450598939424998e850c25795a449164992094b4ed1b2585093f095a44916489264aa56c7144c953483b8be8b16c6b2fc42a4cb35c8a99ed3b57ac44f9725a8b54e897274af27d62c9)) (k 7 14 0x226c92265fa0e8d8855ccaf444d620b1341cfe41d262771315e49cf50d41f06284932bd11bc87b166ab52d111673bb784851da8c4c5797307b2892a62b353cbf2422bc97ced73a8c4cabae707adac456d3f4c436a6253588b15f93747))))
(br 89 (br 98 (k 5 8 0x12e49ac44990aa4a1e88a3e9909326cab91a1eb7) (k 7 15 0x2ad0750ae62a2b9a865649907aba224f5574ad07496764ad112e6862a249c8cbf43d05446268dac4429262ac939e8a1cf50f89a36a72764af0eb99434f6be24e5b0cc14e55636569754c8dcee0a5a9ba24c9d10e8dac5253757e14ec924c99354dd8988ea725cac48e962c935482a9a6a993091626acc6471f)) (br 85 (br 145 (br 108 (k 6 15 0x15b3757eb9cc441cad0d26286a574315b6163a86a7a9aad29c8b12351d98c4c0bd3189a1bab073276df9717f8311d4e53189a565fa4c2c495376622c61a43) (k 5 11 0xa88a8abd655cc9c92f574eeb62bc5b21926b107b58a9a55d325963ac5)) (br 141 (k 5 7 0x23a88b14a72c492a57472562f93d9888e9625f1a626d9) (br 157 (k 5 9 0x13683d0ca1d8c6c98a8314e83a4c9e9b26289aa7f4b41cdd4155a3158313) (k 7 14 0x6b11ca72fd07136578fa192b1222c521aa6b64e77314e3d8be5fd8c509736c8b9b662241cb719c7b57883d2c8390c5bd8d26830a3a7a23d2d0543d622225092697d1d3d5392b0ad98a7a8ba6a95d2cbf12f9aa2298b744bc15b2262a2a569ed2d8b1313187a723153da59ba2cac50952c4e658caa578954db6493d1ca6cf65743)))) (k 6 13 0x5267aada9cc5256d90c125e0a5f992a1c7c48e3e20a6e89391c7c83274c54f84acaf21c4b419172993b3bc8cbf23a98a2305588448be82a471f1124ba9d9313))))))
(br 131 (br 106 (k 6 10 0x12723579cc9752cb309f9d94925f3b84a26bb1662ce4657a371f041692aca471d434fa24f21578af226a30b) (br 100 (br 133 (k 7 13 0x5255b17d3709d51962828909cc3d16290ce55d8eabc24d5e20a91a6eaf59977271265d85194e299bce6348be2789328d3e4b5054d65e28c8927c4493293aac3e94e9314e49acd5f1311b9fa8644d212278928c5546d05a492d525214d53b3131da8858a4d2f44c47932b334c58a278928c518a45aa3e4ee863ea0672b9) (k 7 12 0x23a7329e9da2655abc8bae4ad8962e4be474e617323a78b99da4e27cab4bca8a9e97adf1789856c7d50c8d2f5953b45e12bb09f45c935ca1257a9c2ecc5cae3a14b5da56b946cb39d92f45e129392b4ed272cd5f1f)) (br 130 (k 6 9 0x1330b0754ca32bb06d61532d9123b28c28589727c81215b2b90b949e16af1b209aa64d939d462615b1f42cd95cac49da62938a4c4d278594e58893c2d5eab) (k 7 13 0x44aac9316f49d5653966499fc5665a9da933f06955a7c2f2a4cd53224d1a409352043fa4c2551b4dcde4fc8e3a7d1460ee9c8d6aec74c7a5eab9359b87396c4c89a4660c9d5624ca4912ab27d6a2c458c75a6af0b3aca3ab92568ea362c5a65588fb4cc52ad5e5c85258558696acaea9092157c749195f2709969ae616b7)))) (br 137 (k 7 13 0x45d3b15f2f09f3986b4392357d1c3995f1f04aae44e90a31abd620faab40851cfcaf1672f4389f94633a5eab29d1a2cc3fa5e57aad321447d27e5f224dd29d3f0b0692bc9ac256144455cc5624fc1415d6f13f8b9ad5b0d7475894e45d2f27e3e225770739fd6c3b8bf2325e9bace16c9) (k 7 13 0x27e3e47e22b123ec90b18fadc2c64a29c938685babc5796e46956b307d2de3e771126e8be4f95639a9c879d851c453523e95ac453a4d0523e53a7c5994eab246c9849171092e562a5a0a4f94b64c7c52e3f492573716691c963b0b))))
(br 105
(br 100
(br 127
(br 131 (k 7 13 0x972429c8892751e2c49d2ed2e26689aed0b4c922af12e691339082fd6c83494d60d699ade962dd6251d334393989a8497a2e9292584a0a8514b46d764854b2432f44e1749296a9a3615597963394150d91a4aa38b14154b99a871f) (br 137 (k 7 15 0x1029f0c69b93e572b69f8db471628e93f1722e5f14d0cd1744a46225234f99c2b8ce8b8be36aee9f9666f11f4cc42ac50b579dc214a11ecaf26446a7d760fc855997255899214b92ad3a2226d0da552748d11a53222710b99cabe9ea0a88a15624f5594750d4844be8a8ea42a6c458a9712f4dd3d51d76998672145990b5948511589254750d484a6c458a87) (br 134 (k 6 13 0x25e4bd764e84da4635966bb58d6d792b76f242a5a5f3313790a8691a2f3d1669bc2c4e562b094b536226553b536431f) (br 155 (k 5 7 0x216af21ea1d5c85a8f3b40d1d14d4ee5e1d53b45d622976956cb390a7b1f) (br 143 (k 7 15 0x14340d392922129093a975c971928a2276972f8b93684e64a4fa5cf76912e3b93b4d8be3689718d135b15b578655c8af27d6a1dcb95bd3465672a2a4a8ea0a5152584c8c8186b1e44cc144d972b14852eb3905484ee2c56eb3) (k 5 8 0xada7e4f64656d3fb3a6c59d0e3b92e4845093eb15bacc22f5158a5e5067aa3a6743))))))
(br 131
(br 132 (k 6 13 0x4ad3747c126af57c5f43d625958a2bd655da3f230bb91cd48f8c509e50a4d8147e472f0ab46d626297699a3f17) (br 137 (k 6 9 0x629771d5dd5f0b98ea6f2f1622bd7662a671718b4ea6e2bca155e8e4dd8b2306f399722e5372749c976ab13b494855f0b) (br 142 (k 7 11 0xb92bc308a14eaf24152fb294b4bd05a8aec4868e204a11749d236a22cd72b1092aaca750a5a20471579223eb1418522274a13e95d5d5212c50557c2c2bf2258a0a54c9da4af2416c24bd3f4b632162b91f6731f) (br 92 (k 7 15 0x42c8f48d0512185a2e82abc5f24682a1c5da368b93985d3c24d2d176af47e4242e9245e339f21682e548b92185a0b8b0b147e465261682e0458a3e48491a375985919828878bddc589334ae2e4b52152616485192c60b6d21697890ab30b2ed2b8ba0b63) (k 5 9 0x40d53176cd8962db16b5c8c92a1a99a468fa5e90c2d05)))))
(br 135 (k 6 11 0x362488c228e4c559365bc0d5d2167b11f8e91f828af2131f4ae16b323e5895985a2e88a24a38ee8b89b4352b4391e5bab2a0a2323) (br 137 (br 139 (k 7 12 0x23e48a244317c58a5e8e837956b10ae17d3355a232f1570b44abc51a964d95643cfc34922216d2bb8a32267e9f08d215624e9252844e957515d8ab4358a1628eabd5f53c9f4fe8e26c2750d37aee3e9718a5da3e2c49d162bb24243cf51f27d5f23) (k 6 12 0x137156c52741ae46bb4f455d6c4eb2e11a9e9b87623d1c9fccc9ba8f0b12f4dd4742d3b3d9474ecc642cde26d4d26e4ea1b234fc9bacd3e48c6321a2b93a9f4bc7c42c9b27e3ea7)) (k 6 11 0xa8a8f2f24b171054bd5e5396f1f16ea394e166ad94f09476564ee1a166af15f3b27c5ca9c9120b1d13791c263e5647d27c8fa6e8ecfe2f0b)))))
(br 91
(br 127
(br 89 (k 6 10 0x2e4475425c95a0fa754cc2c4292e4f83ca848b0f29710a9f1114863e83a64e620e9925d0e26572b1) (br 95 (k 6 10 0x40c4de9645a363a8d7330a12547558a9a82cf48ea0a8890545d62358952c4913ac7c21497588fa4691e4893e2351d2c542d9) (br 131 (k 7 11 0x12346c2eee6416ca49693332962be468d96599ac48da72b792e57935415763f95b266bb22d1b58c7c579334dd2fb991db2925476928fc2c509725795a10aa12348b22ead23e975892347c97c753248e0ad9) (br 143 (br 71 (k 5 8 0x4148ea239b2a29e93d859b3851b27d0d2928be399723f95e93) (br 53 (k 5 14 0x498f65d95e3f90aa12e4ad1175095a8d2548b1396e8bb3664690a64319172290545e4246e9a97) (k 7 14 0x3745c9b33125c1ecc68190b4cc8b53cef5b2365da16216b19deb7a308b97caf2e5622c4995367a8295b4ae2c42d3b6e90b918a6a549f25cbe23262a686324c3d8c6499deb617cdd118bc13e8bac5424152a25d722af4b56d7b0f68da17a322d173b8ec2544a9dc7640c69257164c46d26497b991c4a93e4b84c95eb120ad91fcee53))) (k 5 8 0x9192e6ea62b122e8ea5ed929a4caec4357623b25436164dd3d435b28f)))))
(br 133 (k 7 15 0x20e9ea568fd4d6126a9ea4b3743420e9ea4b594c9394844c95a4992b595895982ae5112561bab12cc6ea65055ccec2d4a116f47aa655a1c5869630a44a48b16cae43e89547942af8382ceb2a5aeb079ba1e11e50c1d2320eb39285c9234b5d45256147973058fc74978b927a979b49b91e48972b38f9379191d9289ec1525292a6c45bb09) (k 7 15 0x13b4cd238495f1f4ac58cc446db28f9622431f23aa7051a4ab22a8ba42b64b15c97929d514ccbb1335cac662584b92ad5f07095aa64e667451b253a3ea7ae48f873485372e51b589339ac2452e8a9b92b1ed725598b47caba9a371d83c5c98a322928ca62b0c751b262b98f95e2e48fa9b1d4ee2f03087848fa57a0711)))
(br 88
(br 127
(br 67
(br 131 (k 6 12 0xb311699a1655966a11dc216ae932a685885164972eeaeaf17689a678f11d425423b9263890b6512342e7284a8298a1a8b92f4dca14c63ad9) (br 137 (br 51 (k 5 13 0x9b17d3717657d9c4c56f4cdb28895fb7263a363c4ddec4de6292a3b031369f1bb17) (br 56 (k 3 7 0x4ce737d4750544521) (br 76 (k 4 8 0x11a828a26b11a59206888aa42acc4aa84c5) (br 41 (k 4 7 0x27caf24225caf27eb225e2e27d7e7b) (k 6 15 0x176d91a4b927216c7740c852bc97366b21acb31df36234dd2d505c28d912a4fa8e4bd66de27cb35f89748cdd8b9ec9c8d2449726ca422cc4a9ed7e0e67b8b84a49))))) (k 6 11 0x81c943dc34888cf3126226267615174d84d99c712f90a56455945173bcdc4450f40c8194c85988bb5bd5b51d3340e4a23523214531ecdd86afc889422e50a13981a762a98a429432544532b3)))
(br 87
(br 131 (k 6 10 0x28e97274274993d8c1c8c9699dac1ec934c8b89eceb5b23ebda4a45c9311c2791a26bb13a498a11dd330b12342ce6159391e9761dd2eab) (br 143 (k 6 10 0xc52244b9ac4b90a77126bf18b4e6464152e98a6ca9ac689a661ad1326e4698aec13a753dabe445214c9275b08be4d5d29b4ebfa8697ced0b) (k 7 12 0x11710f475174864a45d334861a0ceab0fd0598a6c27d7b0ed3fab842d5cee4fc82cc481b768e40c4c60690dfc9f0d6774b86ea46999dc2ad3b9f9bb9759e2f130f62d9565d89dd1c7f0af5b4cd0b3b877238ada66ab60d3b2642987e3db2f174d95b4c5073717660d713a8bbaf9770f6dd8ba0abf)))
(br 95
(k 7 14 0x1395644e8dad912b090dc5092a4b1044a954a0a626912ab90f622cd20f6734b8734a87121469498854e89710a93224955c8692cc9712e95274a3a0e930484192e9518a4a90aa1274aba4c3625c8d0e2429729d0d2a116d7c3645a1b89620912284aa224dd12f835c5365c583349d426b1f496d226cbb46e4647dba25c6f0be5ca365da4c8383c5c0e23dd1531445214493d505116c91f8497305)
(br 79
(k 7 13 0x8525c7734c4c3b88da166e9dce71f0971768dc15372466e92e754ec4bc5e3e4cd1d316265f0e698a6e2588b42d1b2fa0c4b8bb9dc5725ce6b3044a131f9185f2267e0fe44aad0598911495176e9669b)
(br 59
(br 75 (br 73 (k 4 9 0x236712646717c4b1a44eae483) (br 63 (k 3 4 0x4b26c6b132ab) (k 6 15 0x10752c38c4c4d81d9363f50d1b9d84e918a3a96532146741d1b2586946c8ba6c9d3dc7c0f68bcee3f6f05526cf69dd6c88931a38869eeb6430694c8561a84b298ce428f66b))) (k 5 10 0x10b4ec8d8ce226861ce0eab20c41d568b13346dba988be9b1362994256acc85))
(br 55
(k 6 11 0x9fa626ea6c33aac9341cb323e1aefea78762a8e61b37f2765de2e3ac7c9093a38d3d360fd1b0e24ea14530a69b2f8359168d9565f8390344484a725ca156697)
(br 51 (k 6 11 0x6e91298a6c4da4c26f0356d3635a0eab0f6259165584b2aca614c7622c4b4dcab44cbe1145f1c52141cd6544a122c7317d062424b15c7b0ae3dc5d71243052ad3697) (br 47 (k 6 14 0x26c4b2ac931570745c1a4561090a22cbb26d1b1f86641c3f46c965586921483498486268fa6e59cec1b10b230cc459664b2aca616f8f8fcb7c44d91a4512371720a348a28b8cc9da365da4ce297) (br 43 (k 6 14 0x41c7312c6922f1f298461d8851cc6941cd620e731a5069701587e298e29ba5d0739acc41a4c23b5e8f87526505b38892646e9d66e8b86920c8d1058fa6e7123e9b9ed2e9b) (br 39 (k 5 9 0x26c1143d9c5369712f3722e39a0c4bacc4b91635896419263996707) (br 77 (k 5 7 0x277371bb1709d48455a2f373d883091c5e3e9b9ece297) (br 89 (k 4 10 0x1cc4ec22d1b20d32848fcab3990a97) (br 73 (k 4 6 0x5c9ac4b0da691fc4b89683) (k 6 15 0xd227e9ba2e7b09d1b0ace6258415727b35a5c47d5b2ed2e35a2c1cc4b54c3b1ad2e08e1da5c6b45c1c12c7b4ba0c4ba0eab))))))))))))))
(br 133 (k 7 14 0x1cc4b51d5ca12a70b9224dd53a3a84c5c849730f28e41a6e0a13150da68739fc4d254ae2e4ae1e0f6519dc9fc5c4766ea9a1a6711c8b8ce6b8f86d21a8953abc4e937434aca7413273a9a6e5593b1d57859d6496a1caf12b1d5c857aad3727457ae45ca9e2707) (br 136 (k 7 15 0x5dce6579369f13f4713a86c8ca70ab17c9d1c46b20ca757cbc20b238f9374fc9da389d4165ebf0a72fcaf989238fa570f0399371f51d3e9795687c6c049424fe34b0e97cdc6c8c5a696d918929fd1430976579b24b94eab1b28fc3416a8a4da74c2a469f886d163e23e972fca76c9ce27170af97a1e44e2f03) (k 6 11 0x8ec7cb911f84ac2a09bb0f0ab15ab987cc440a36559458ba9a9a84a95ab92ae62b0827e56c5ce74522eaba8c4c5151d5855e55a4298951584ab89a3610a56a67313657307))))
(br 127 (br 76 (k 6 11 0x9744a7c2144f25d3e9d1ac4ba7a928de3fa6e4783ea24972cc59a6c4492a919668f12f254faec4f91d92a3e83b1441d76b9) (br 73 (k 6 12 0x5f23c83125a392e4e9b29eafc88902c507326cce2ba2e4baecad2bc21c5a8c68f2b4972bc9d2ecc5838c52e536ab) (br 70 (k 5 8 0x47936bb1075da864daacad13a5d843a0f0b55acc4b8a16c9122ed3abf) (br 67 (k 5 12 0x4e97e5d9b240cd46c8771ac9b23d072cd571d1765f9662165d96662c4d55435315a9431117705) (k 7 14 0x1e4d91225a9a5170952858a5d93a6caac226a1175764256a365561671f4942d58a59a665d93a6caae3a42cc541cdd436827526e34a762246989844c4c69908224eaa12d49d5f8b5284ad0ea85accf22249d2e81367f25e26c50972b62635aecb355c440b325d2257a968904bc7d134aaed3e22d1b2ecaf2ad076cc141131323c9b5d95e568896283f92e578ef1350c6b1ba8f18a9b18a50c1d5681))))) (br 136 (k 2 3 0x10b43d17) (k 7 15 0x44c8f42c23c4a972af5d94e17c7329c99040a3ca72ce3a82932b9244264b98eabc629663b9421aca13155e53c4e17071b2474af4ae170f05793e53c4d075d8b96c8a743c89a1aaf4ac5790d5cc1e1717))))))
(br 129
(br 106
(k 5 10 0x4e5515da7a536672b093999629ec4c5c89b1ac7324cb39cae24e6c2475054f6931f)
(br 100
(k 6 13 0x28b2353d4946d172468dcad3744c5993655891a2e89c95374ad764753a53d44a689d6ea462ac9159ccc16655d453392a2286b145b92f2bf499294b5863a868554747d2e4a69129b2ce731f)
(br 91
(br 98 (k 3 6 0x149495591746cc44b1) (br 83 (k 3 3 0x13d1626d222c1) (br 88 (k 5 8 0x82a2d1b0e6419444590a6d0738f8862b9062e5269708554936b3) (br 143 (k 1 1 0x105) (br 158 (k 0 0 0x0) (k 5 15 0x4452b022eb641ada5ccc63a2a62282aaa4e505a4b653743525))))))
(br 88
(br 89
(k 5 8 0x23cab11e8714c850ee2b97421d0a468ba479565520a558ba9b)
(br 110
(br 56 (k 3 6 0xb2ce49cdf50550511) (k 6 15 0x2466722c5c8d23390e4d92c5b1ac4590e732be8291a4a82bac33d5453347a0c458579d4d92a48d47aac9320a8892423c87459064994c2089b2a925444d2ca97298aa25d))
(br 152
(br 46 (k 3 4 0x266a8aac44a5e75) (br 66 (k 4 7 0x7521ca123499d05112a305) (br 41 (k 2 2 0x21d05) (br 36 (k 3 4 0x8294489106228f267) (br 31 (k 4 5 0x8fcbc451e41dca29b92e8f) (br 26 (k 3 4 0x414ab2ec93) (br 21 (k 2 3 0x8914505) (k 6 15 0xbb4bd954454111637dc423d36358e6cba5e5d916872ac979730508a55a0a0d1368d8e6559761724c5c88a21))))))))
(k 6 9 0x47c932149c8c55be4a8fda4506569b9395064a8f8a2504db5b2a28ea0aa0933544b3d04a13164a5061a2e28ece63f23))))
(k 6 12 0x296919424ce82a8cc419e96afc4d251515d91b5252b44db22e54f051394151d21a5d23db2448a4a8333595514e94e5da3411ac12a5b2262b29665d4e94e5d98b11)))))
(br 93
(br 106
(br 137 (k 5 10 0x7d4353115e88a72a4ccc4ad53a3dbd650fa989675b292c9cf4909492e6629ca471f) (br 141 (k 5 7 0x24d474f52b13398a2ea3c4441ca7c9afab38eb1f) (br 145 (k 5 9 0x4e92aaf55c4c47d3049557aae6915b83a9e9ea1a95a4c9b92a5c9454361245e724de631f) (k 7 15 0x282afae6932cc8349c2af7328b37555419887d5048d60895c9d3759882c9d2145d1f83ccc4c507304b320e5714e5895e599ec9f99dac9ba7a869735251f24e57632aaa4a9ea0a6e83a7a267110f6af2c659c7ca3a4ea0a4e575b15fb7a4e4dd275351d4f51724e9baab1f43667532228f92647d5744483a4d2f526674b))))
(br 100
(br 145 (k 6 11 0x4dd3d44c496a2496b69e89d25c9bb7a4e99abc92a9e9ba2686d5c4b92544cce2487d4292547a849e99592a3a0cf454be722e537496131f) (k 7 13 0x10716f58cf67325d532228f942b316f57a4ea4a228327a86a4a1c4add268a52485aca224f5379088fa7aa3da673132a6419374ad0789d2c4bcab44895a1a653d8a0aaeb2b06af2854947e0e49444c7d4922f5753eb626caf28567330a941c85a492b49452e9242c4d424263e4ad3347e231b))
(br 79
(br 137 (k 7 14 0x52e22444d258a842ae968d27254972b51639b0b1449525ce449b9737d08d0b69ab8b0655dcc9aa2258da45356941cb3a4ab21736aef2b4a6f575edb14f4abcce6214349566a3050a1216a29e8a5c763f23) (br 141 (k 4 6 0x4cd0751d3d20aa5c7d25) (br 165 (k 4 7 0xa49273109358a9a9ac1cd1afea7a1a9ea3f23) (br 169 (k 4 7 0x31482a6ea793748e3e86a4b33) (k 7 15 0x22ea2b3a5e93c1d1f11faba4f1d4f4c510590a468e905305312cd238fa9e1571148d1d4851f45e6e9e85254d2e6428fdcc82b775751e0e86a4b3308fc8d62a088fc8e3a88dacaaa9ea4a6e9e849c8d49928b15361b63)))))
(br 73 (k 6 12 0x46d130b383a8e938711a47b4bd7c49ce6579724dc5c4c4b34291a2991f05089364da2cd0a4e91e5aa1c08f2b04c3b22e0e8b90e1f43ea34b96091b2992b2bc41e568b96c5c93d1eab) (br 70 (k 6 15 0x1d5830b4509525141413cf7170e24787123db28890a871426ca6c99a3689806d23dbd3745c4f3d8a6304ce7312a339f54224e8ba6e7321db24cd0d46c44c4e22ab) (br 67 (k 6 11 0x48d5ea0c7489c14d91314366689c4441841c1c894c66659828a0aaf55c86b651f2ae462549d21471899332271f48d6ab1) (br 88 (br 85 (k 3 4 0xa12243aa3c9d) (k 7 15 0x4c60f2353d1d46d3d47d0d44c4b8ae138b3378d9258b3089365424e967134cc7e0a29512eb5274122545d222b5274362145d2d49d16d7c91ad28da96284a9152731545997c91a62afaf8b346cacc8d41d39594e4a9b88a93654109b89d2d1bca9d4b196616b09486465ed47998b341d238d8b491659d451189c142b85344d2e1729515ea10ac973d8df17)) (k 6 9 0x2464ce6e4ce826cc74145122992a47a8425447912a15063a691526092a268b66c8348928923d430513199a1a8d9474dca745e2711))))))))
(br 89 (k 7 15 0x8d91620eaf22cf6318dec921c8d27c2dc859991f8da7a4b95e932664fa7a4cd569d10513e4e956731549b09b2ad162155287998a155d118795744d2e4444dc7e36b1021d2247936af49d0f2568993e9746d924996e5588da5d62c5) (br 85 (br 141 (k 6 11 0x89a0ea927420f6f4e98245891ae953331423b926aba2347142a49273d0f6449414458264c932b649c8c5396f830b7399232468333dbd3398967222b7a67316e89acc52b4167a22d4755e26d9) (br 137 (k 6 14 0x32e83dbc838dc29d07c386e8b2664f09327907c396c29c1ee62369826ecdd07998d9c3ade6727a364936758399d5c58933305124ac6345d8a2c53a45d26af1b25898a9994f0f) (k 7 14 0xdd286c141c24db262adc8390631a8667131435b249c8c5b27a6ca8e8b55ca184753598a1ad991c3c49d0687ac623d26151b7926b12569ba1ad925658992c59196f1ac9d24c8e992c54f4b7a4e49a2e83cac93d1e86af09aabca1588af2853a1cd26435b21bad908923db2538b6c110d6ca4450d0760a4c494ce9d1072dd266ca2c445b241cdd4c5622c53a41c8f49abc98c3e5733))) (k 7 15 0x8fa34d509e9314e8fb249f05bb64d54f533989ba928a1d2e3e751121ccf64b982919bb0524b171230f6972a5176293a5382768d8f4ac8b15f2141499c5d6213a14c7158a5d3343d0e1b28894282a2eb14681ce666713d6f55d0f46d3e2bd1b6a8bda2c62a5c82c6ca58d243a0a5bce64e4855794b5bc4b4ac7b2bd2e1b2349735f41636b115f99a3e4163648d3957b552713)))))))))
  · exact (br 92
(br 111
(br 133
(br 132 (k 6 12 0x534892941375b3d8bd52b245e94a29cc727c834fcc317aa326d929714a2743dd6d774fca564a84649aa324d5aa8852f70a4858a2e2c94d64b23) (br 144 (k 7 15 0x1ccc520c9b32662962c312d10d622c53245d7a6a8bd3d8bd4494ad308bb4cc75889fa2ed35e94a6aa846a98a4b8a752912b514e4891e4c936419a6519bd685855a4319325ea9c42ac52e2929eb0a28cd330eee9736839a5c810d28330c9b0a3ad9a6349ee7e1a645c3d266d387292694fc8b9325eacb5b448bd5253d52b246a89adcd4f4aeaa1926ad57525cf3a5e7225cd2d2bf0a22d932858a4b67b23) (br 156 (br 90 (k 4 7 0x13b49445d92638a561d44d513ea1) (k 7 15 0x2c4a52f49b162c317ac51464d986aa89b30c6d1ed7352eb62fa4098a4c8fa4ea5cb092558a26d22c261cec495467e4b4411c5692c54ac914b9f8c527c4faee51b248326d2e52a841dd2b0ee7f97a6191f7710e4c987694b858a5e9a2a2979f94e2644b91ebd355122848f29d4ad32fa5dc2ab574bd1f4595747c6647e4a97325625c5254095717664ddc5197637b1ea21ab3d1573baff2b06f63dcd4323)) (k 5 9 0x26a9ea5a36d6c58421104a14bda4b4a253f13da8942a5))))
(br 127 (br 156 (k 6 11 0xd3294a131cc90a569906649862bca1adaec648a15da74a709d225926a8d522f6520657dc46a942995894f3d26f33) (k 7 15 0x16a508c3b42d3589125389aac6622ecd330c69a62b1b0ab33d1324c50f29cbb6a97a61cccad8b130d3b534bdb28995667ac514a6198a4b4c75f555285625388eac4a530c968ca50aaabd98d442658a5da7b4925e4de66545332ee4a5465a545618e8c1adeadb1462a9b3d4cc62a24449559194abb27a99ab6528a55da9e42c9)) (br 106 (k 7 14 0x18445d238fde49192f48d7765121585315dcf42ed198ba5f331178fa7a99a249aaaa2771f4cc97cf672b88509931747464c8ef22733db489cc5d3b476c2ac95b4ce6247e12b11494c53d9a93e21e5ea7) (br 139 (k 7 13 0x5552316abb3149d12e52a46289233cac44e5628e93abf0892c63e584a55d8891b58a2bd596254d49452a867a998245466994a4dac444a4652aec4b8da44b1642c91629a97e14b3d1631f12e91b1452aed9309062a5d5b48c62a25332ed9211299b2502b28c95a4bb8ec6458450d456223ed34491f4eab699829dcc894ad8a3149d648c5848ad8a1486469fb1632bd) (br 100 (k 7 14 0x13f144895a54da896290b14536a2bb243331619daa62453997c7c1465094b511429d49450de53d5d82ab19a8a42bb449252733d588bb28cc327d975dc319164195e4f9869713e5dcdd27628c5555655344497e5c56560d4d9ece63f23) (k 7 14 0x4b50f46559204cbaeeab98f23a8b15332469dc7c4e4978de5fa6351589254f45897a9acc46b2629d8f9764c58a0b12953f5f95b1f274bb316122ec96cf45eb16422ee324942d64226e6248d318cb1462a741eca5a8aec9c8bb8cccc26cbf98931a4c7e3ac3))))))
(br 129
(br 105 (br 140 (k 3 5 0x3248bb0cd5414bf) (k 7 15 0x117515054752527e51cd97fa6e1433d51e5e478bd354c34bc8f8f95b2cd5e5391d4152f4fcc3354a55fce44b94a578bca7a92aab397f84bab73929586495618ed4452932829ab491397f8ee8f9774fca58ba1e2c51743d0e45d4ec91863fd56225251fec3588c35e861cf54747e0b31)) (k 6 12 0x98af498ac4d51768fab69994ac912747d49828329571d2928ec161e8c82c60a978912c63a8ba5d315f8a7274b1266bf14e4ea663fd77494659212e4c5670f25a4f8b5989b2ff2326cc5d8a2fdaac3))
(br 147
(k 0 0 0x0)
(br 133
(br 105
(br 127 (br 108 (k 3 5 0x14a91b0d4f27f33) (br 144 (k 5 7 0x5296691ce44398f4b29eb588b6197d4d4bd92a5c20d2e43966bb) (k 6 15 0x11d4940a292e154f58452cf44970aa7a7a11186a38c441a88bd294e222d3b4096129b3d53cbb2754217a55a769751d371663ba7e87186c72bd6339))) (br 99 (br 144 (k 4 6 0x1865ecfcaf47c8f95f17) (br 108 (k 4 7 0x13f24a84a7e8bac4a514ac3) (k 6 15 0x16b4943158b2bd6234a3a40859ac53245d0e829052c54a11e9914b174957a23e97a5c5148d873923eaba5e9bb0a3ea2f09))) (k 7 14 0x11ec930c52b54caa4b2d19240890b2532829624957a20a559ab3d13f649aa5ed242ae7a62c24d997abc979124e67e25ea15292f4d4409623894a295433914f4bd3f6154d9cd45590de97abe4be3e9fb249f87b28e3e4fe9f2127e58447bbb0a62a4ad94b87b2acd512f9ca433f1565eac2acaa290d355f17)))
(br 108 (k 3 6 0x55d3f4bcb49cc8cc7) (k 7 15 0x4fd2e3b94ec91254b96a4fca52cd925ad579192124aa1a4b1cd51765389db24a148cb512564d258f513044f8eea38bb5393b27e55d775353f4bcb42f592a6d549fa9a4751f5853d64d2c4ca4aaa8a7a5a84618c92c64a378f2495432326a52a3a4094256ad58e6aa6f39)))
(br 105
(br 127 (br 108 (k 7 14 0x2c4aaad33541458cb46a8972943d4b5622889bd8445cf5022f4e22947d53d3350ce45eaca40ab252979267559a82ea6ab12967b5104eac4a1143515a559bcc746a94b4926661956528aea67715e85eb0cd5ac84d97ec31175d1f4a8ccca18e8c32866b31) (br 156 (k 7 14 0x1795944d4f44c92f5e9aa891335ea0a3d932438a7c7d924c54a2967a9d2ac9aac248e4a326aa988a8a4b2d2bca19e88bcf45b5e55d30d1db295552c5095f3dad94b296bd2aa9ea64bdb16a5c5caaac298cee3e276a556d3f6153d4c525a38a52ce66b1061f2d2e379373f97e43937c788fa669b90e5fa2ef64dc872bece23e3dda54d142a517e9ec8e2e15e874dc58a5d66bb) (k 7 14 0x1230c75893a62d2c2774756c57b429acf56230ca797bbb966adac4898f8b1564bd4758a970874ec91c5d33588a12fc875288f558b192986bb17a6a88b6187f56d4728ec35745652da8889a3c9442abaa5ccd6247d3d1f5332d45eb0c5aa953a47ca159c45e8c6a9877b2cd7630d3d24a9e986b162cc44e9769e98b49044c958a4e9512857618f4b18a8f912494c358a5c30d254b90e57aee42c9))) (br 106 (k 7 13 0x30c142b397abc908da8c9b29f850a428fa949d9564dcfc40962389228ca254f170a6ce521365190a750a944dcfe2e4c4a52851797852cf4bb47e46364a761afc53a66474a3a769aa4731585b28f9923653347d45848d94cd3d226330f) (br 130 (k 7 12 0x262851dcaf14a61a9c98ccc4bcb34e67a29c4250aaf43d9299ac242455a9cc34ce62b10c3b88c2b0902559615291707b2962f7943d6158b645791758a625faec22e61ac4919eac248cbd30e62649b24c6931f) (br 100 (k 7 14 0x48e5eaf43c8fa46c70bd2858a314694486f58885285764fe8e2ec6b0ae61a6d098f853c9b4ba7e529131f27e55a854e23e973b8218d6449625da8e97438972253f12158c8d5e15f3d242a3ac45891284c7d8f17) (br 139 (k 7 15 0x14d1ec5148c6913a11339bba468484da0471244a115f214258a99856c8caf2773f6caf42151f4b8ee5384bb144da249d2bd335ea648f92e6c8d94854e5f856c7d193657aa525e0d697315335eaacac817c7c7f4bcbf21cc729e722fcc790851556121479f8a244ce45451f4b98f770af2fd1f51e7323364bcc257ab1) (k 6 12 0x629b2c747d0f11f91afc364b147c1fd098fa4226ca56c87758c8d8e27f1f2946c962539494c4a78fc7491cd44ad629a94a8fa3b2f5f91913a629b32387b0cab))))))
(br 99
(br 108 (k 5 10 0xa3585594fd311446d24682a1ea51468b8714c536bd0e22f51791a1e3060ac3) (br 144 (k 6 10 0xa54742c4b52c6bba89318fa7b2d0a35297a58afc58a3e5c67aad91f29c89a6a7e6143e9433d528bb2c566c91625d98b23) (br 100 (k 6 15 0x4e5765272210aa1c08c2b09033d5644b5654ec9dd2577511395dd1cad8bb5296691c7c29351645764953d5263eb0a24289429d14747e2e9294e59986b1) (k 7 15 0x17eb1aac7c23b1f9196a96c945c5624c897162b32960aa6cf5470bd2c45fb2f1d4d5058f8b5a38c3186b19ecc4c526261851e73052fd0f5897b611319ea8e62d642845191afa5a891de5614f458acb855365a17eb130c9925abdaa8b10e2bd98d444c60a2f57e87d2430e3e4498ac1))))
(br 93 (br 97 (k 5 10 0x4e52e968971be3e09ba8a4a97a493e53b2491a62c509b91a0ad9) (br 108 (k 4 6 0x4c44b9175664698ac4ab) (k 5 15 0x91c85490aba6eb0c7d474f62e4769e99a4a2854f142a8ccd25a49174cd2590b2429d1731262c1))) (br 89 (k 3 4 0x1922bb14d5) (k 7 15 0x12e4ce6222d1791af443d31458ce8da464bac414e1b8ee43a4d1614e8b2854624e1ed512e8da1e51a6628d4e58956c923e4fc2d88aaaaac9f94a60c145188bac5352f50528d2ebf17d0e28b4b8b6339463fa7f231835bc931fd2eb3a8e4ad4f0f6c8b548c8f92365c9b4ad7a58cc5491235e8d240b658a23f21062852444852d47d2e4fb148b956b123ea711f5894f3964b0c589aa608b12ad92af)))))))))
(br 98
(br 100
(br 111
(br 127
(k 7 15 0x4ac50aa3250fa9e8f2aca9b2d2a31d1429e8aca3b51142c8a93652569dc2d3dc3a9a15f67a46a6ced494952b4f5332989dd349fa6759ad84124a9ea849ee46e32116d96a3aa4a8a4b676243659b91721ca75253799829a5cb9cfd5b9793f2935b206add365711)
(br 155
(k 7 15 0x4bab2db0916dcbcb4a3e99c75172d61ee22acaa68ba3a476961ae7623ca76d93d4db3c4cd1f45d79a2a5a45c7b33cd29da3a5465e9ea934d19e5dd1d54d59535b647559534d640a2f3f32ec196b4eede0aebf27db615f511c4a15cc814857667a7a2ee3f23)
(br 169
(k 7 13 0x88aa248a9284954c35cd270bb8bace3392755c5192717b989b17c7d2bd2e4e5791c4db4451d525868f17e4d90bb3881a5c57bb90e4fd4d48d2f939cc2852e29311245869d112c8a4a30290a2591284b2d567281)
(br 162
(br 64
(k 4 7 0x225812b691e444ddc491aaaa146551)
(br 57
(k 5 9 0x2bca326cbf2c4858cf5365ea71b653a1c97a176724727)
(br 71
(k 5 10 0x42d230dbc4b6a4b9871749c91a4ea6d0c85a9d0f)
(br 88
(k 0 0 0x0)
(br 43 (k 4 7 0xa72125511184a3e3f1acc30d64b9869d) (br 36 (k 4 5 0x67c5d57122a72228cab327) (br 29 (k 5 7 0x2ec359864ea1c9c93a61c5cb98aa61c9c368823094297) (br 22 (k 4 6 0x1b4cf14946622489429d) (br 15 (k 5 9 0x539ac3e922548ceab94f8930c8b8ce5389b2852e939869d) (br 8 (k 4 9 0x312918aa61c5d571872729c97) (br 1 (k 5 9 0x4245492224f6724e5f4ed3b1122371062309235129aa1) (k 7 15 0x2333f5a488a128cb3c93c8cb4a471d2a34d0aa8fa592aa8925e9cab68fa6693d2491c66222bcbf2f4a74891742d429d01ed3a449237d59c4d94f3b22c7588ae256d235354238f0ca5841184a12ca121acc325d3b8b))))))))))))
(br 64 (k 4 6 0x14d474acc2c9c919a8a9a92a3a9d) (br 78 (br 197 (k 4 8 0x23a85a2e919aca89422930c97) (k 7 15 0xa31d0cf8ca731748c311815b4d25a4cf8ea125cc29da649936973224756da4b0ede554b6d27a2474aab234d2db49e18a4d6d395a44bb3d23da8b6d2539213552674d0d233e3a84df74f1114d56d23cf91749ca7b9892b3f6a61a445373e91923daae61052ea121220a7242d424ce2399)) (k 5 9 0x25cbbae2cf12e61d7c61d654d312b99864ba57172aebb8bb4ae2e43c8cab8ce47559b3a2f0b)))))))
(br 109
(br 135 (k 5 10 0x1659e93da6a8e92a3a9dd24a89422863a286771928a9289721d2751e7a5164709) (br 127 (br 108 (k 3 4 0x13d2ab1114f1cd2f2d) (br 144 (k 5 7 0x8f1ec9da6f5728e9ec6c39ccc4bb4c4ba9aad966bb) (br 172 (k 0 0 0x0) (k 6 15 0x475250bc850de752aaadb2d46d2b4beca4ae16ad94d5154999c4417669cb53f4bd334ae225263a92a7b51)))) (br 139 (k 5 11 0x9b93a55a5c8708e9169b1f50b30cbb4ba3c274c32449b4ba9c2449b4ba6693a06cf) (k 7 15 0x97cfd5b5654d51d0b2ee274ab46d539f8a74ce6e2ee46e4e5129d3726e752f4ab979274dd2fa694da393f51d194de3a4dd3f91afc43a6e2045b5354748c2a8b711938b1484438cf114744313c58a228e96e365153703a92c9c39e7d933262de1c5adec84a9e5396a444bd2149393dbc589211c4812c6768e93b88c6d2e53d4716a53cdda625ca71458896240c9d4717c6924606cf))))
(br 105
(br 135 (k 3 4 0x212cf0a1a4bfd23) (br 127 (k 6 11 0x27b510875993a5198657a44a112d4dd3d4b925399591f51d5d8bd286972125a45e7ad916a45cb544899a2e5aa272e45cc34cd3633d1725ee711) (br 139 (k 6 12 0xa733c1959e44a7e919034be9a2bccf1dcdc67a46492328ea8a6ca4281030a3b19a89b2b8939535458892250a429d2464395e26d9e33d4eab) (k 7 15 0x42c4b8ae9d2d692a6684aac99a13454dca38ce9b831a3d3746d2f1f0a2a6f0b8fa9c232b9937655366eaf921a3a3e26e7b16284aad5b22258a131b979372d699a13119d9811368cc44a2957512c5218e9454de4625c55a9c88cde16cf))))
(br 97 (k 7 12 0x11f2fcb117f1114b9fab6a68db1725a8eb024752d4f6a25244f533c88b28527a92a8e99c7c4b976af9093f4f49ec8d2d6c8a69b4539ec2eca79689b4be7e546569712eb388bfc36495c452ead89729d335992159e470b) (br 93 (k 4 6 0x289434926653a2f115648ba4b21) (br 129 (k 6 10 0x29d17494d925a274819ca322c54b53c9d17e2f8d257aac9da5ea3c6e2228cab8b896a7711495fecf) (br 133 (k 6 11 0x49c972bc47ad63d8a64287b05c5323c5b93a6650d7f1ed5e9b08f2754e8ba6e224534f488a6d2ea315e9ba4eb3) (k 7 15 0x47438ae3494ec92c252326687897225469189994e38a8c45d1f4cd3b51a3645d2f1104b90b8714d7151c84215464ba0d9e2469b12152536cf57814e9b3345ca748c578a745e22a4b3d5627aa74dcbf25d66ff))))))))
(br 136
(br 105
(br 108
(k 5 9 0x84a668baf4ff264a71238bb6c5151b5fa3e8b8972bcbf45dfec3)
(br 88
(br 152
(k 5 7 0x2d4c337c63a8b390ad34d644dd1f6fa665aa241ea56c296a51eab09)
(br 188
(k 5 8 0x2fccf51c348fe819cc26d998ba56ab10e0a6a1cfce657b1c63c6c52d3f96a3a8d99990a66ff)
(br 194
(br 150 (k 4 5 0x264896245598edea3b39) (br 90 (k 3 5 0x712448131cff) (br 180 (k 4 5 0x56a5671109a8923a2a3a29) (br 20 (k 1 1 0x109) (br 200 (k 3 5 0x31c8fab699d151d) (k 6 15 0x139625091c44c9372ac5598f39565816252144863a646d2c90927290b1cff388f40e23d37ea2c095155672ccb13cd12227355389095b55960512a6ee5a50e201))))))
(br 200 (k 5 8 0x4b55915b50ad296ce51d272b4d344bf525697f55) (br 206 (k 5 11 0x4e5693832d0df91a844da564095a2fcadb287a3688a4e5095646dbe97b55) (br 212 (k 4 6 0x139246a6a846fa13690e64258e45d568d9ff55) (k 7 15 0x139145aab4a1beaca1355159be8aaa2ee5a51e9174ce5a2056a890348936d9c86fa67392d5215a51266532156add4455ab7392b74584a84a28d22d5122252b4cb32555215151b849c4b4a72c4945848b4db5456e4914258944f34246adcb555ac92d2d4a14871255613c105f67290b72a2b12d28f52d4496a56c5697f234fd4242783b5)))))))
(br 80 (k 6 12 0x52421d373fdbe999198b8a8a42a2c8d3156e12bd0873fc9b5ea64a70974ddbe4de5e2d5fe2d48b4258e4bd2328b3f535338b94edb15e265177f94eab) (br 72 (k 7 12 0x8b96a2d6122bcad2d4d25f4b54b5193ab3c21d9e8103289f8ca9cb52b59e9922c26d6a4b8995989723d5a2d54edb051265194e90240c6db7e8a8d91725c59265fec3112a69594ce92226aa2676f45c8ecdd4546e32103174ce5abd) (br 64 (k 6 12 0xcf1ec972244d91256e457d0521515a5e99456944b5082224aa5a68a194fa276cf25c89acd5433d4e8b98f19) (br 76 (k 7 13 0xdf29d172324650e4d897212731a48ba6d5a518a731c9b21d6611e599cca38d6875ab3c13ce6598536389ba8ecf55d360fa47b3cb35389b8baac6f8df45d0e21c551461247d1731d36bd09751d1f67842a8e8fb3d4e28a9d2ae2e5149b6fb0c2d4ab679492892e5986921c7d448cf2cd3625b674ed5aff) (k 6 10 0x691e85d114b3328653a95148422acb49243914c4a25ab3cdb0e613f7d579365274a26c5227ca2bd)))))))
(br 127
(br 90 (k 7 11 0x2fa90d55311574d1822fcdb2aab14489f50da45e5222090218e40ac51231c4116240a25835926e8e95996825e5aa3a57794de9a567220e25d5f4416a46924496a5f59aaa6452d8157d756149bd34acb02b4cb662a9) (br 95 (br 97 (k 2 3 0xd92c4a9) (k 6 15 0x2cccf05998267962373666e23937438a6a3ccc4f92d999f45a4b2cb4a1549b2a712119f2dbc8912c6b2549b317)) (k 7 14 0x15ac34acbb31c1cc9f4c9b2549122445e4716f9768912b22579556a21d53b85a641d6ca85aa461b652e2a463a244c912549b29741cb415b335d55655d034cdb625d76545bf3709b4f92d5891729d335950b4b5b6169306dab2cb5315258ea1)))
(br 111 (br 97 (k 5 10 0x2048f11e152489954fa28a953c812453b2311e4ead4488d22a46fa2c64515522a6a647962bf) (br 103 (k 5 9 0x1f4af26c478a6498b341c8c2247d26caf2a52f2d14e5993754c6436cb39b98eb5) (br 88 (k 6 13 0xaf26c224e6579372d2622249b1a545425319ba8423c6f5198e499b659c8c1b7371b77749d2324ca721ce636d1721c9347839b6cb363afc478db9b9021a53117d8eb5) (k 7 15 0xb2a663aaa43494e2fc972d4392eca73d89731ca2a11764792e539524d922810a2c65222b72f2b699b6d2321c51a4542bd0915f95231e3296931424a92457a9323284942488b525c91d4c26d6a32906a991463cbc5a93a4d952696da645096a4b8915e8b599a7c5e850a4e63af646a596b0b)))) (br 129 (k 6 12 0x13648a5ea727c25e2e9796ac32ccbb133988a2608be348ab3e86725ce629d2745c69244b161afc58abc2453aa298246d2e464812b489304b155858aac9d24ea3c6d6a2ac60963275dc9745d7ecf) (br 109 (br 99 (k 7 15 0x42d82b522c4fa169945c2656a53a2e9b09f4ca2e33d366ca165f182679234fc6d33cb1b29b2859a42d67e5fe4e9788f4be9e21737b59cc12fa88979cb22a4a656a5e94e589b25a5312f298c8d42264a1a5f2319d56594b13657f09) (k 7 15 0x2ac9d1573709719ca74e91e55a6625e36398b2a74ab25a8cc6c4e9563ab653393899c9d7715c4ea8a8da5ca79787d2d48b54460a9a988732a5519fcce6ebf24e5d93a9b8a6d149d2ac2c67f374b88f274ab4dd4f17156b1842556a2c9ce69b84dd7e559cc7f9989d2ad450a7478f6a1cdc50e6e4ec9d2e49c49ca75fae76f4b53716b192123e90e9da5cab0b59bcce36cf)) (k 5 9 0x13696986970a39b98eb51454b9096394e4b523938afaf86b25c8126d732b66e425494ce5eab))))))
(br 88
(br 132
(k 7 12 0x37c57ab25e9239d8d36fb3c4c61e284b527a92ae298c3e5e43ccf12edf49c4b9322aa90d958950a76c791b6c4dd3d514c7698ab2aa9eb1db6b8c5c69a6ec094b4dcab9c8919a64798e619beaf24d3bac863b4ee30b)
(br 96
(k 5 8 0xff2ccbf12693b6c2fdfe33e06598ff638bcb12a6ad5254cdb731)
(br 156
(k 6 8 0x1b71726ec4c8c63c2cb6dc42d513590932bef25a942c2c748e98628a69956c391881cbd3b30db731)
(br 152
(br 127 (br 184 (k 5 9 0x15b47d3d51c28ebf2b53d3cd64654f389096a6d3d3cde48797e91a5a4cca751e7aa9) (k 7 15 0x96de4a11e5916a430e8f69112daabb511262d58f57a061d6764eeaa27abc8ab2fe6675323512a31d96d64102750b51dac8b52046fc745d44ee429d335e444d46b2a28acab687b7ca7b4943ad05465a750b496c75ad556b3a11122b489ac953950cc90279ac952bd296aa951113ad9697b89)) (k 6 9 0x2075913bac9374bd79a6b6c6f8a16d9255e88f564ab61c8c4d8bf2252b26c916d991284a95e895a3cab46d871d))
(br 142 (k 6 11 0x448e32d535691135915196ab216de4bcb72a8ed416b6dacea44caca25a4996579ace745a57996ab385) (br 22 (k 5 9 0xb6a85695e4b6d9450d347fe549108334cad2fcb359) (br 72 (k 5 8 0x29a59085cb4933cde411f655aa5a48d0baaa9a892f299) (br 172 (br 188 (k 2 2 0x12d1a619) (br 212 (k 3 4 0x5b5252d555) (k 6 15 0xaf13316adf2fdfe6997a34cb58b8df34e166d88502a244b4b55a49bd573211285cb56955493c125aaa9262055f9d09222502e0c9416b655351385))) (k 6 12 0x99bfd1736d95091b3cdb54d17b6de49db2a995a4625fe6262f81155b6899c0b52b4d34b6896b6b6dbcb52b4b0371)))))))))
(br 166 (k 5 11 0xa4af416adb2a88236d0b2572a5597a8ea6433cb37f9765f9b6292cf98b04a9) (br 142 (br 144 (k 5 9 0xa495eff36c34dfe57a2e5fa1662571144816da84df) (br 96 (k 6 10 0x55902599773126421f3398aa2a490f45cc78cb6c465176dc0c4b51f5fb0a1a439449362e83ab6d038cb3d0b) (k 7 14 0x695c4c310f6da06619bf3121e5d95e6fa04619665d9376f98e558559444793a9ba459e9922e4c52325c8514e409edb681a84878bf14e87a36d36190f4993243d372ecbf558d38b8bf2640454e9525d9893159e46c37fa160a750a62ff42d8e2cca9284ab1364ea6e55942bf29c508fa53b1c4de666194eff2329bb0a3d912adc5db6d9))) (br 94 (br 144 (k 5 6 0x425232131742cff09f9189ca13238584cdc5fea1) (br 140 (k 7 13 0x2a4489429884095273285311319ba44c397898cbe8edb13726edf1714bd4298b1db62e291204a94c59f230cf549b226481366a21be6da3c812744eec4ade058948828cd24893edf2ec6da124db1d032469fb4d896054317) (k 6 13 0x644af3fd2243cffa8cb442e5b492a339036e1e9bcbd23bea2e33c44c5cca6c86d9e549112a4d45254884bdb69c81edb7a1546f3230d0de6470b4954950c2414e87a5a9db6d030a751d8699bfdb331))) (k 6 14 0x4657151cab30d2318133c699b6918cc5c9182d5b7198b9035590337d875142d390a9ced2d6d926939be61a2e85c8463b646da06c10ab968969128118491305b2ff)))))))
(br 86
(br 95
(br 111 (k 4 7 0x919351130598ac45897a61c24a918719) (br 109 (br 108 (k 7 12 0x15514f3109197aa6a39317fa468baf44c57a3e9a4478fa598b2d3c8b29eaa2cb55c8b0a0df2f624a89ed5359437aaa3e9a6da11e8db088b3373398c442c942988988b247a9e8b26f334951739925349354f52d1648f2cc91cc522b1) (k 7 14 0x5f71ab2aa2cf0979443916a989a4bd67916892a245a74a7082aec898c97a22e8291a55aee229e93aa1043aec99a9c2fb3e22a9030aed5122444aa2cf8894ac12623c8ff4d52317a96cc6b24c479225036087330c691e599187698893548d312a299a6261c4672b1)) (br 99 (k 5 8 0x117162bd22f05053cc562a49172d4a7889821a6b12f5b2ff) (br 108 (k 6 11 0x1563489743c99a2ebb2ba37a5653a2eab5893123ca312b98a46ab5ebfc5ea2e0d29797a58b3e230322248d1758845a2eb17f8ff45d7ad3) (br 97 (k 4 9 0xd315122c7988a442c5a721465091fea9) (k 7 15 0x1ed2252c453512252c1433e128d19e8ba7c97a468ba422370967af48b85da56b5a6653917119b82fc45058d93ab10e61cca58bac28d93a11739ac57aa1105565352c4a93051948d9f0f01e52254c44b14e4306231967c0c4c453d259e459311a433e6249d6469a6295ce429d1714e5f67c456222eb127cbd50952113112c582ff))))))
(br 111
(k 5 9 0x4bbfda6919054d46992f5922662b10b1678cf6397a61c24a911a33c50aed7b19)
(br 99 (k 6 12 0x2953f85ac505034e2290c2d3242d4a468445324a94ad358a0a4161ecf12530c61cc56282932a491f88982ff) (br 97 (k 3 5 0x466062a51987b3cff) (br 103 (br 147 (k 5 8 0x16b1148d051564b4b588a426cc2c27e330320b0f) (br 155 (k 6 9 0x2ded32bc829a74f07d6c9528cd74162d32ae2285a0b331594d51111a7d0dda687c24be921b2a6a46a0ab5) (br 67 (k 4 6 0x731b68f46c88952ff65c8d91f77) (br 43 (k 3 6 0x97b4c91c7d4f36cff) (k 6 15 0x20b1b1629d2ac54bfc222d341519a2ac287899244d932aa621e99414b14e87f40c8ca0b0f559fe5151f54d0f21eab3fc2e21f4523cab3fc4f67))))) (k 6 11 0x88ac4af4163e24a99a62b116a99c45fe87b4c6da062bc9721dfebb3040915ea5cc12844bd325eb4ca557a06d9))))))
(br 83
(br 95
(br 111
(k 5 10 0x4898e92864b548ecdc9d998a55d9059eb6c2669eb55b64ea1c6a850a7ad5545b636d8e93)
(br 105
(k 6 13 0x295352d479084a256a2454a8cc446a90e0e3314688bb548d4ab6418f115c4d5474894146d98659988cf30cdb45d1d4aa4ab10a51d5112c5b611f889b258a244fa2e6da95aaa1)
(br 129 (k 6 11 0x2c4bd286558ab50aaa92b246c8daa692e52b0c8e96225b3325d512c4d9888a14959246e32db2fa52dfe444934647328e362c5196d8c9254a50fa52b04850731751261ac556cf) (br 127 (br 146 (k 4 7 0x272449494852e67b2531192c1) (br 152 (k 6 12 0x5297a47d3d6aa8436ccf449394a942b1162184bb56569525aa67b046daa4acae233cc1888236be95304a10c77121e8733daa21cab16443a85621469797ccf2257ad9) (k 7 14 0x11153496d453948455622c0ac2489526c8d960a4223ec9365212a4c150c593885449164a24a9304d9484fb4916208b27cf6bb1c4a364921554852c5116d8a56a851b24d5608649aa8925cc16ca842a2449c4312444595651aa26ca2ea164850b65622c4355173eb26433d))) (br 109 (br 80 (br 61 (k 4 5 0x9719422d0e52c6c21cfe57916d5) (k 6 15 0x17b2f45d05528be57a22c71951b274294b1559168511b514ab5294c44a62438c94895e464b13254ad5)) (k 7 12 0x13ac92a4d9484484b2239439e909445213e9114846ca433daaa241228bb55b2549628e8225b2a899f5588a5425ccf2f4a5648f22aa3eb24bd6c8b548953190fa8ec94414d5444bd84899ab711549114b56225e1b8be45c445497a58dc55951ca8a4b35475b331)) (k 5 7 0x4aa6305131559472f131495b2589931d1562ae5f19))))))
(br 111 (k 6 11 0x89679b66a97b09111484bd47daa36da663a847fa22848cf52ac42d48d2659e58a441f4912bd9e3fd76a9) (br 109 (k 7 12 0xc94b54298d146ca9a98cdc50a2298b549d11b64a5a8ca6ea6884a84914c60a26f332c42f63298b66224de17270fa2a8be5296f57539215a61194167e52c6cce4f45593a6793897cdc9d57b3c5489ba5e47aed1b2369764962ff) (br 105 (k 7 13 0x1114c4b11114c5aa4161e8711d11297c463e9f25e87a3a82a22ab2128ca621c484a32914c4b197a9a233514c4b19d8912c5214c5259a88cb25212c63a2649d2d4d51633125e46d3b9bc6622cf125648c93553215ec9274a54884bd8e8fa12c95096231ccf9088fa86230b) (k 7 13 0xc911f49457a3e9da933d649312870b47c98cf65a0b164cf60a87b1c97a3a829312556216298cbd2584925648a312298cbc245312a65f3b8c82ae629292ab1242c9263117f8992a45195292a44b1484951931185b3c46d9288aec64a22156b0c3d0525a87ac455a36c917753e3a9dc64c1a4eb3aee4ed1ba7a5f116785562264b3cc17f97703)))))
(br 80
(br 95
(br 111
(k 7 15 0x978aec935436d454dc8b9370584aa292ac236cc9354112db2cc933267b23908d54d4a6af44252659937059894558622b113a588932762e2766a97ccc325091a649c462e1928b162649ee5e17a52c4505222d532464a2e471f12f2232345d620f72f1373dc8c9194b1764898a121ed925a9cc56d6964952af1927d295b6bb)
(br 105
(k 7 13 0x2d2a4aab112233142452c974c4f245d12a893d49499cc6722c2b52ab174ce222ab1145e12b11334f5aa4cd7a263394446a87188da41e6628558a329d16252921445497faec8e91a4950921317589354bcff48c91c5daad9)
(br 129 (k 6 15 0x1168ba4ab7ab688a6625d3a58b24c14f44b982d94c4177194c6661177f95647aeea24e9629e88927a8cb045891e974c5b2db) (br 99 (k 7 13 0x3242cd12399165191149c7c49956b11118ba62325319296abb1628f8b1a7a2ed913d495613fca5545314449ec25621122c6ba8b0de588eb4f08d8cc5c8e96325425b245d4d0e63e94a8514c39a3d76db) (br 109 (br 108 (k 7 12 0x4c498aaa8d262a4a4ac48929d4731d07d45e3a4d51a5111b3da3aa98de49919425915e5615251a0c23ec6539524eb0512e1d46fa78b34753f9992f9288d8b88d84b245256114c614e69e4c6664dd16303454752d4e62ed527a92ac24966245e12b1) (br 88 (k 6 15 0x4f42967ac9030e9ca9ab552cf56d90da4998ff4d6432526629b6d47643611554f52564d446a947544531846fb5951ae9395a55192a673113fa8a6698c448793598aaa4964688a2f09) (br 93 (br 90 (k 2 3 0x399eca5) (k 6 15 0x26e8bc45090a392e859785621469a1a361f892298974783ac94f6c912722ce6929118b846a2d5e4c519444fac113946666ae9198ba12a5)) (k 5 9 0x10902bd1d9739897b54ab93931aea72354854c4b31b53b33)))) (k 7 13 0x9d4442752659ac46a8f631966518971f4534b39ba8f330ea55c9490a4a9ec5d7622cbb1f49ec5d2510a8e9769748c5269b334e8bb1ec5da2cab12eb32671158b24495491847544592c128e8f8c123b319988724cb1a7a2ed9))))))
(k 7 14 0x5153726ebb1325ab549d084cdd925a9b26a93a16ad51aa8da7c978fb4c6dc3d0304bc845aa67116995204ece47369c84a9445aa25c8b12e4fc2c69ac59242d8225cc105f26d2ec95dbfc355234395688852c7c9ecbd3f858b1274ab1124997658a7a990bb6496260a234f14964a3a9aa6260c94b57fb1c5894a1ff1148509465762c49d2224ebfda6274b112388a431f6a8d516288bfd8edf))
(br 77
(br 95 (br 140 (k 5 12 0x22e184c118f1d26f2324e9b98f116c87f49c9743d9edb11d6ca7b032ec244956cb4cdf) (br 146 (k 6 13 0x34cc719e2636154cab49cc79ab6c1c592b896a5e922566629a8b154982ff04692b31588b1649831d0e2485624a9225e96a5498317) (br 152 (k 7 15 0x48c998bd24d3544562267274dd0f51d1d4d5b24cc974259edb1b2c7042b651f2ed162c4c12a4cf28e9b90aaab666631d6a2224a91a6a97ad92c586ff212424790b657a24590b657a556221c891f4956cb4c475b269c0c474d5619b6df) (k 7 14 0x67a3ea3c446ca5b511626a96a54ce46fc25211822a7055648d6c890952609b34f1aa6c99e87a0669ccc2f49f7f9a66da2cb51b70937d13492c21c5b2524d92d6a2364d52d4a948962608c11925599e60a264236cd333d1716289848d94252b3d)))) (br 140 (k 5 10 0xeec39099bb4c4ba472730cc740c2a59edf0d927463b3e3b0f) (k 7 15 0x44521304d908988a423c9225484cb3d926c982364c110f49d9e639be893886db25112a4d9245213046ca54fb4905ad84678635112767a44b11b667c85925490b848309f5b2609213fd2b3d1be2f5220ab48d9f112ed5219f09564a91e4458976f9646f916895898219f0f36d036ccc409558b4dfe858ff6d94f1f447a36871577767a4e1a63fcd34d642c9364c1638b12d5bf25)))
(br 74
(br 95 (br 108 (k 7 14 0x98b6ccf45d592632d5557d10e318ea61a4624663266ab1574721db667a0630460a8c9d2c5fe8bb544c5fe97a2e232c128c612adaa8d1563a8916a88ca4552308b3608348d3a8cf50958c142a5513044264e97a6f550be3a91697a6f316d98e5559e30c850ab45a9e61d55ff11) (br 96 (k 5 11 0x2628ba247952481a1ecf08ea0b195d88caecb24499e544cf8891158b6cc7) (br 84 (k 5 10 0xea4493aaab3cc310313357a0688b6e62b1186df1116d888b3e064e9866fc64445b709) (k 7 15 0x28b3c7f224d537ca547c36d126996b0906fc746f9866796b0535431dfe6a99ea6a8e3fcd533d0397892cb49355e475998899a4a5a8db6fcc5121aa234b5554934b5b667a06151aba5a57b7d0333e0a55467c1571355ff319c93347d4733c545b66199e47d596fd5437d8144aaab4d86224455530c2a3239893388b6cd30bb34e0aac9b73d49612b1)))) (k 7 13 0x61a0b193546f93a5ac244153d082594ac8998867a25594c62284ac484a324e82eb3d0b47d0934d6a9111f42cff6197616a5588927633111059891ab167aa448daa4c8cf5885892ed32ee0a618b14961688858a0acf6d888b3c9781b6487a3e7f98ec1))
(br 95
(br 140
(br 111 (k 3 5 0x4cc275925496abb) (br 105 (k 5 8 0x52a12cf4f4bb09d28caf5e89d1f4af46d866d85e9669d2bdaad9) (k 7 14 0x2ac55c74d519260893a1f3709f2cce74509788c6c4fa364ba3cab678af27cab29296a94b522298aa4086a89f51a44ac22c94ac15d84697a48abc3997a63a5c5792e42aec48982ab11b2ac8f55622b88aac455351ec230e62a96cb6c5da7a4c4c125db257d3f1653549f938ee4baef1154c5dd0e4bc7435696499766d88f55c5d9e17a4756655b644f636a93258703)))
(br 146
(br 88 (k 7 13 0x23a850977f9545d23469ac2d9304a3a5e1e51b1a4a93663a3666b31272a3a6b2126b090c748cdb474df9888b37d9218e69992ff37d179093584a244d53923a89989925a5554b4c95f5b2224c98490426a89909822261247561425b24d) (k 7 15 0x1fe8b96d28a9ad26a22a4e251d3537d2213a67bfd3537e42c94c4b528ebea6a3fd1747cc733e4233cc798b0509152618226a260b6d0364b6454956619220e351104916496a0b56798f31365831d2a238871584616c95248867cd4c8c766290a12bd))
(br 152
(br 62
(k 6 13 0xd337c2d622910bb37cc347d470eacf88aa5211335d881aba8fcd5714cc99abb1d0eb11678db6a98ec10ea2350311acf54982275aad9)
(br 50
(k 6 10 0x2d4bd484212cf30d4747e226faa461a668489d2bd7a22d09449aa489031873514681af4cf1168954b649996ac1)
(br 44
(k 7 13 0xb6a7a4d46196a69b486fa67052ba33f0b1d53672266db37d52b1424911b6489525b51127a2ecd4d561846a8f114766684b645ab045295e4ea42549b22a4c20bd6da0669ac5212a56a36cd33551623a979b6b12a5216f8bd1a70527b351be45c461289)
(br 32 (k 7 15 0xdf2d53a5292e25c9d16aa53496d12e5293a69bc8d384ac47948433cdf58aa430d794cd091e53a214cf1631d4b94648952d93042a4de1aa47ac4a3484c12a56a13a90b6c5eb1cd3458d931cd38485e9ab1f4cdbe89) (br 26 (k 7 13 0x15d1749f2d4a6861b8a0a1cce434e0a355054d6d21cde4878beb49e48899e6faa4222b16d9056f9a7091529111b5ad62519222d2296c5794e89abfcdb33d11548b128c912a6ba4766684b64c10bd274d9354c734d160db46d6333484d937869a06b1484c12a56a36d11364c716a5eb4e1218eb1485092a5be89) (br 20 (k 7 13 0x1db489237d5220b8584ac4889529123a8891d4d43ad916ac10791bea942562489822c4bd355116cdb46ca0669836d62549b26f1146d9aa69a2e6612eb1304a95a9051b66399e6cc4488db6125445e9ab1f6fa245347930e37aba999be8958a1260899a6a9d35489565b33d) (br 14 (k 7 13 0x5552d2d4458be879e43cda4b49a42f562679bea90d330ccf36d63092449a93d228c2d8af2ae896c44d551d1d998d384b645ab04364de64cd4a5ac9e16228e899b6cd931d0334d1611675364c1354a5ae81d5aa4b8e247ac5211aac12a56a17a88b6cd931c82b4e122463565e6dac5212a45e9aa88c25be89) (br 8 (k 6 12 0xaace4795e4a90df33d630923a8899533d35356aa267555e95554b644d51d6cb4291304aa8c740cd3458c12a56a1a755849be890a6b0eb5574df20ac34cd62225358498227484cd489565b33d) (br 68 (k 7 15 0x11f0f35d0db58a42549b2304d9308ff40cd31b88a36cd534d173319e8f869db46aa3bb55896d90a2254ad44450516b6d6998e415114d5b70906dac6a224cbd3563e99b7c1a6b1304a95aaba34e1247d516f86fab30599d5436c6aad467e1d5d4ccdf589826c869c16133d) (br 96 (k 2 2 0x22cb5) (k 7 15 0x67b0d3337cb516b6d2675520aa6cf4d493d458be879e4b6a7aaa91e6927a3c9053570a5a48f614d379116619bea90aab4caab6ccf1b6679a76d58a7b0921254a44888c2ae888a6a6ab0db126b871535daa911998889a755849111d497af423a7239c74d5b69353567ad9)))))))))))
(br 158 (br 56 (k 5 11 0x2ec8933cdf64d24c12c46c963390b0c148bcd5130907fa6ab13051321) (k 7 15 0x4d6a34909da8bfccf0ff31ccf36d49a8a24325129a8c2d92a41f5521b6c0ac223a247fd24cf37d929110544a2e9a889366a24d46fa4592c090529489b0c242aa5ab6ccf84ac44ea3e4cd766f845956ff2666794d28ca58b9bec91816d9a7354484d5b68984c84365b681b041b6d0a24df585920fad92d6a21126db24d52d4a99ca12112679bec92d64236cc740d8265)) (br 111 (k 4 8 0xd52a42d4bd2a482953093565f1f24333) (k 7 15 0x2a2c0ac309324c14742959e1274dd9f1154a426099243c88c166654561305b2db31c6494a5a95260935475b30305bd4b88a5ac928eb0ce46497b21304a93666622c611c5815846497a52a4521304a93669eaebfc19f115854a5e8a527522909b2d3))))))
(br 140
(br 111 (k 5 10 0x67d451130d7a909aa991110e2bd679269ea444f66e4793a6a867b549d4f586a9) (k 7 12 0x2a66a93d4ce4e9bb6c46d0e46cbb2be6e1564fc45531572f48e4e2bf114ec2773fb394fcb90f1d14546cab88911265ab2781b3c4896723b4f10f2f09988909918998ecdd9e15d9bb3d3e4bb4c29571156aed45316798612ed913797b3db61376db649d34c56cdb2aece43a6ecf8ec3c4459e2249d445b2192cf3661e60976c7))
(br 146
(br 88 (k 5 9 0x21eb0dc4c94ad354753d262608c936e428492289) (k 7 15 0x2f5612925e8c7156cf308628491d5f50938ae2c917ab888e8b8d1428c769351424526a28498592990b3a4ecf30d926fa441c47fa4592a921e8f9452ac9d678712758e24ecf30d03488c9274bdb0b64615616ccc45e836cc38599e5dbfd3564c843fd2743db68198ec1))
(br 152
(br 62 (k 5 8 0x415112d447cc388a452105aa0acf88986a919e69986889aad9206c1) (br 50 (k 5 9 0xbd274889125daa5210cf88a126d93a69a4454b64c1) (k 7 15 0x27284ac467aa4c1186d9162609522a672849b3610829dca942562489826cdb46cd5458952609b2162489dca94e509366c24ceaba90619b65d9dc84ccd622752260aa21ddb3851b32b0cf1b66a976a94e56248a12609b33d19e8f810a9eb4d4a48b7c8b5890543c87b54679765e9aadb0795357a6ab7cc784888a12cf37cd55491d4248b6c98289)))
(br 158
(br 96 (k 3 6 0x21e9393e90b6cc7) (br 108 (k 5 11 0x137a8ac238962cf0e258aecc730c25e1e938849f5515c5611c59e58b6d03) (br 132 (k 5 15 0x7164d4461484699be91122a91595458158471274a5265212c59e6f93742cdb414b56998e89) (k 5 11 0x24429581566a25890f36cff2ecc331c49d2238b3e921568da95812446d976499f642c919ea9))))
(br 96 (k 4 8 0x2166ca665596a87b6d03) (br 108 (k 4 6 0xdb43d030fa84922b0b3cc7) (br 84 (k 4 8 0xb08e288b02cf3fc33c9788b7cd5) (br 132 (k 5 10 0xaf14a4c93a5eb3c5859f0f093b3cbd87b6c829b6df19ec70db88b02d5) (k 7 15 0x2b2d341482a948e94ab510b9686dd14a59aa0a8e89aa0aa54744228b332d4622ee9ba3693b3ca2a3adb29ec788863d145519eb5c74a8adaa538b248ee0447d0b22e9e5a8db99d8440d6a1a6c9274fa4587d6d91f295be9119e5594a638cf2ad3361d9321)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, true), (97, false), (107, false), (103, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, false), (131, false), (110, false), (134, false), (137, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3.main
