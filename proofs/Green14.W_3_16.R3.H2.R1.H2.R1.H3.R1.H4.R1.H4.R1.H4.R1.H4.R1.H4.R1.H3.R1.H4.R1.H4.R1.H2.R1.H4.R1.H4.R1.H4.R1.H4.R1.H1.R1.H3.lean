import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x2400040000000000000000000000000000, 0xafffba800000000000000000000000000) ∧
    ClosedState 115 238 (0x40800000000000000000000000000, 0x2efffba000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 101
(br 135
(k 7 14 0x2a484a3b4929e44863c854195ae444a925c952ad14e23d8e409272e4cd4c91a2aa53a94b348d6e6496709514d5b61d4b6118e9f32484c6e3ed10a52ccbd2c32b2c2898488fc2572213615257154592425414a4b4ab757169b0a3691c7da33d236ab8a531e565e8226c3090a72a48952b467add1235b9665497a449aa2ad4e2f491966b731d723549f12b91add5f01)
(br 139
(br 138 (k 3 5 0x68cad7154521) (br 110 (k 5 11 0x8ca1a9ea02a79454863eb712f47d6e56b1c2a49d4354a9f226869b28c91b80a42ab202bd) (br 166 (k 5 8 0x34444caf3588f014ac4bcd584a4296c7c809a23694b0d) (br 187 (k 6 11 0x2fa40ad6545924694f2bd5115f01559015ea5c4052e55a9cc7232a8897a1a27a67195395f4bd8e584d13644d5334bcd7194355e27a8ca5e53d84b9040d852f849093254f454b63ea5) (k 7 15 0x2bc435719c89ed857184a5aa8a8225689ce51f546028d90190a5c688b3ae4ad34656584d1545419e8a7a5e6b25e47166323261a4f52f2e48ca82bad152d8fa4223341236d14877a1b28ca3e86d8486d44d14875e344569a32b1a2a8a833d0d6516ab19172a2c7d0dd0886abd5f27c4ee1290919a2afebac7f26a5)))))
(br 143 (br 91 (k 7 13 0x688d154893a7697b45196ca9449eee2a69a91abc405528ca4268932cd2925153b47527a095b534b348e9e68ae45ca324a8d12546c9a3852768de4d4a13d53d2e569a367061b09a32bbb88f14a39ca51b6e8b90ecc71b24c99a9fa68bdb273b1a36f53cc9cad2759a4709) (br 94 (k 3 5 0x1092a4c94045ca02c7) (br 100 (k 4 8 0x2a453cb5a2a1290a4eaf14a2ccd54bd5ea7) (k 7 15 0x5aaba848b52b4b328da22cc8f25db2a523290a023e84658e5d95a2d5130908525284c9d8e599275ab454aa70f659a4655d27094d5cc784a8e90a4ed1127225a28cb6493aa54a468b348c28aa731c978495293a5a6c9a233642a54cabc2bda23c8af31cbb6c9529f)))) (br 99 (k 7 15 0x46541167394848cb645297a89ae42bc8f27cbd89973010a388e438935bcad0d40513354bd478d12b53d2e50d4055e4fc9c25a8ac4d27688dd345491673d466121ab134650d6c90951468c351944ca0a668caf5732f) (br 91 (k 7 13 0xb39724bab62cd8f4793e13ec5c8d5f011726e95a68a021787e2e4d14f5014794d57cac529724f95f0d212344375238494da2a2b67252a0a2a2e4c9909a35515784a8ab7a3c90a8268adeb39589f172668d984acc6b13e57a3e321733b283452529cc9e1b2f) (k 6 13 0xfa8751caaa5c3ea9c471ac17c491d6568f0a7899a2b309faa8d53249f59c644b94f0d172568b0cad419e82ad5e64cada229c97869ba013acd236aabc93808c94fc9cbd))))))
(br 110
(br 141
(br 143 (br 103 (k 4 5 0x8cb3527122449b3090de52a6ac3) (br 99 (k 4 6 0x14a5e9873b12f0920327) (br 135 (k 5 10 0xc32ccb11013467ec78d659adc335095b97a771867f21261a6a8f) (k 7 15 0x17d4d41fc672cda24092290a942529319d0156932b104fe82b2a8e97868a4ca95be5290d3d72484d12de4bae6761a3194052166a4e344909a36763c9ea76939dca09a290ace122b6770ec6ca423656256d2768cfd86b7)))) (k 6 12 0xcf49d0f1096c89a9e97a9398e465016790187acc97a1e8ba0c344b12a65256e8259c5599f4f2ce124eda34fcc733e328692730e02a7))
(br 151
(br 137 (k 4 7 0x94af458b3c8691e4cb653b21268c7d17) (k 7 14 0x9eadc5c97a212b731c5bceccd8c86cadccf86acc54529465494294f18e47c65554988f2161aa71555384989a5e90ab733d0f2e628a26adcc79d93b4c90aa7b3890d14b914551ecf093585ec24b90b15b98e53ceca299f4f335665161b2b18629f41525516c840ae2a0d14644d9a0985a89a32914120459b456e4794eb908f25ca761b3eb1a76c7848b91a231d72ad18e67296669c47b17266a8ca7a3e431f))
(br 91 (br 176 (k 5 12 0x6893fc5ace4a5214feaa23a9a86cad5b0abd547d95a3286d3c4669e8f202b3) (br 181 (k 5 11 0x29221e679dc2fab88e0ef57524bd2990f33d072b10faba9249a9cb3) (br 186 (k 6 12 0x1212122e6431f213494350113f33d2743e56ad90da7901435064051e51549545015054b43d2142484c9e3f57) (br 191 (k 5 11 0x21f8b59d0d1724ea1b1f56c832ce4fa7e8f11f4f18b5c95686a9ca0ab2a8a4284a034d) (br 196 (k 6 10 0x28b41565494849ec250110d46501a7854d143ec9d1d28286a8acd282a2a9687a4eb94263e21e93b45214065757) (br 201 (k 7 14 0x1572c693ba627d17c588bd8d27959711fd452569a186ad2547d29c7c21abdc7eae2431f49cbf7318b58d4d12b278fd9c8fa4ea6d6c2b45ca654d8f89a3450d465014291f27d0f49a9c132c35dc5f17327212a3d363e8f1b2b3) (k 7 15 0xa0a469e8a95767f1f4ac9ea32ada024fd0949e3e3450195a14172589b34552d0f49c49e83098f8d12c6561f6029905cd15271730923290a12cd17258a963e8096727ab2c7c90d5656232b9424a547ab450549172b4a93214263e2e4a4ab2d9346569e90f336034d11f94a8aa691f90ab234571486924a5498693b4750923ed11c571486325346cb0e039d))))))) (k 4 8 0x13d51541525134ac424b98fc8461a2701))))
(br 104
(br 141
(br 143 (k 7 15 0x24ead97e7e84a4c7b0f6b319a5c8b92d54a1275c94b3f2cd6e648ada4f3f68c6361a9c2e509132b31ed6e1b489619dc9d92261859ade127f19a849870f2764ed865349ea52b356e1255cb593a7c5b9924064e61861cf5214a52784a3cae9294064e61a12c7) (k 4 5 0x202a7202b3524479662cd8f19))
(br 151 (k 7 11 0x15e66acc94a2f4f0d65555e598b3538849acb36382be7a1a6930953d1f2b094c9c93d3d4e1b2b731caf59890ceccd53e570d19aa78b7a3c5699a8ca7ab914a59ab72915b30a465989ec784863a2ec396c7c0a74c95ac727caf5985395ac745ece29cb9212c78fa1b13) (br 68 (k 0 0 0x0) (br 166 (br 81 (k 4 9 0x214a93354b5ba4284c7c95a2717) (k 7 15 0xa714f272b2294952457284b1c5250d52abc49e5659857cad8e80842952489169194a53966b92768ea4e84b1c93c363eb70b72832795893a9ea4a42a8add098fa028f0b790a828b961484addbd532e63e2431fa4a7a80a2699)) (br 83 (k 4 6 0xa95ca3b1f43c5c95686a32a5) (br 149 (k 6 12 0x4751f4ec2e4ab434c745d27358af16c852a4adc9d1e49d0d45d06a5276a398e93a7eb4927ad9b48fa6a63a8f23) (k 6 15 0x29e53d726690d2e63a28c2b9025c8b9a796a869ac4714c5c90a578639acb68f528c753d1d42646294b952d0f2bd093dc7c83)))))))
(br 128
(br 89 (k 6 11 0x2269397928ebed76c2526fe48533a68af22658b1ccfb5b546c88fae69ab70cf47c5b96ab929e4eaca7629d3366c6c264b12e58e0992e5ab2727d5e49d3f3356e15f2744d9f39) (br 83 (k 7 15 0x1595e4a91124b956b90b9224535ae7e224b12059e1735764c3f14d2e22549a6b54534976a93e5599e8f29a448d54ba644fc8923e6198e9733daaa324e44caf49d2e6386aabd49226774b59f3911f44a4e31d2747e7e30d1753d2e2fb1f67c6c9da2e9391f23e42a5acd67986b7) (br 137 (k 5 9 0x31c5362e10d8ba7ea7ce59e8fab48fa2e9d89957972d5) (br 143 (br 141 (k 5 8 0x30c1f56e31d2e879412d4f644ae45b8fa61972cd) (br 106 (k 5 8 0x49ccd30c8ba1e5bae49fa529da0c890b55ca3c5155543486d357295) (br 74 (k 3 6 0x7b48c995b962b9) (k 6 15 0x18ec3282cf14549e82aea2e6184ca2eb930cd6388c32987b48ccf3b83da46b93e85c99b3f5a425d72669874d1eccf4193f5a4669874d1eccfb0848e9ea0ae52730d1eb7)))) (k 6 10 0x4b96f1743cc715e5b8d5584be16a61b3cc745e72316b39ad0da68cf4fd0f2732741ab443d8629f232247b25c4b97ac75c89fa472731d5e8f)))))
(br 134 (br 86 (k 6 11 0x99a7f2f3544fcaf979aab922616e63ac571505733912d24cb3528d24e59a4889dc9c529123d92f1f31caf5cc842de3e5798e8bc6454652488c3a094130d72a9) (k 7 15 0x14a3badd3f091d3d6e638d58b852c864f2b1216254122cc345d6ebaa9a30cb545daa232a0adcb58dc7d1311b3558e3551b93a3e4b93e19254b555e334a531c6ca5b27091428b96ccbc97a9a4594da0c7d6eb30af2459247cd519a4894a855889395e8fa3c6488558a8c23259c863e4e5594864e8bb54aba5ea6a4e8b88552add72a7)) (br 137 (k 7 14 0x33cc7a49094e5292a67a2c28f31c9f33e332f0af9799e3258ea32c54d18e44a7a8c99e58b5427e95a3cb39784bcbd3f2954d3562e8f84092258a642cd7f23e5e25eae4ce7e8ba3ea32734d63ae4264852a65e5888fcbc48ae2852c57245458acd462e495a688923242562b36aa9c2c6124895231e3214a58a9ac747c9c98eaca33172bd72ad) (br 139 (k 4 6 0x89295670a79f93f4f5aa97c7c4e6c248a832b) (br 99 (k 4 7 0x16713b97cacb309ec253b52e5e426371f) (k 7 15 0x6b21259d234ae9e8f29c389222746b5e94f425b2b3126529862454b4244ba1371485410269025f9f94a3d8ee59c6ca794755e8284d856e5c494d84539663dc85aa1ed232cca752c529665bc6e5f1f256538d52f5664fd411ec8496691b5491cbe3eaf)))))))))
(br 99
(br 101
(br 106
(k 7 11 0x15747d2f2d53345c2be4e2cd275a5238999b012928f8a72d491ccd178c88fc4c91c9c9780a841f481254a14563a10e57acd234564e49d232531589b448991f45e32534ad255a30913345e4e9d93640450acd3345517899215449d2063a8ca12d9)
(br 94
(br 128 (br 102 (k 2 2 0x284a7) (k 6 15 0x12f0c11a65e8bce533087dad619aa5e90a661f67aa084fa9672267395e541348a56a58130653275a491ad2b9)) (k 7 14 0x455233741768a93a9952ac62954548cdd13299c56262859a2856147e3b194a40fedd2886530a42233151268fd6c8796e49b7424ca71acfa4790ea50fa9c95b23509211265b9ba24c8752a46a13c93d4642ed4a6ea46a140c248791e425414ccfe4e90945e321294f51949b06b186b51a5ca548e3e48c465431589ae49ea3a2b5295b626485ba11e35ac6a525f1347632c1))
(br 91
(br 89 (k 6 11 0x1372766687f5153b3366f6f2128ea3c4dede0d13fcdd0117cabbfc9c8daba998734ce764f5192f72b848d16689192f0112f0d93cbc3466e6684eddd3b4bd4d95927336030f2ba25e12199a287a471f) (br 145 (k 6 11 0x4256308f9bac76f2bcb3b16ad93e9b95e9ec9c80a8a8490d4264f2f20295c3c15f375bd634a52b84909a2a1f1f) (br 73 (k 5 12 0x11f50c24d93350187956dd0b9374d92d61e7b21210a991f517425722329966a5d15) (br 177 (k 5 9 0x24f0125f194ac14a6e92f278085ca132f11eaaaf30f9592f8c88496a976bc4743e3e73) (br 143 (k 0 0 0x0) (k 7 15 0x5c976568cd809a2a48754067a2ee6e8692f8ca9468a1280d348b9093365e23c5f1fd2f93b740cc735ad5e234471bd1e4f9014665e8792ba692f51cab43ed21bd472ad4d49cbe25f193687f24eb7a3c9f2370f1014364e3e99b2f6e884a3a66cdc87cac9bc662b33))))))
(br 79
(k 7 15 0x101a992644c89a36666126e6c9ba80a263351397a1e6f11f6c9f4286326450f5c837a4c75609b317182948fa465b35d13656a326e9b30915a4990144cde304d9469bad1142304a13c8811e612a704db64c19ba92246d1284c189891a5e8ba86324cca344c2724e97c8e1a26caf80a1eab)
(br 76
(br 82
(br 135
(k 6 11 0x1b294982275732b25737050cae1260cf4ad256d10b38495a949b2dd0730c36f25e8a57895dad615064f01)
(br 143 (br 145 (k 3 4 0xa6a5f4525709) (br 75 (k 4 5 0x7124c1c5271714689926470e67b) (k 6 15 0x28d130fa8b92a49d3b54d832cd635087a289ba1cc8f2bd6a26c398f24796a6ea4da338b5328c8f5f15e3d91ea98862994689913cd96c4d91e438f737))) (br 151 (br 71 (k 4 6 0x404dd0b6b1a67131bb091a327) (br 87 (k 4 11 0x3e8c63b8f62da9c509d4d91b2ab274b5) (br 23 (k 5 10 0xcd0ea2499b0d1265d86edcc6324d4e4b90e9ba84898ab9da4eb3) (k 7 15 0x26e5314580a6e869dc80a8294a76849833d3668999a9d8b5c4d3bab909b1cac3aabe9590a2d946d114286c645dcdd80a42608546725dc051934626516c6166755c92b1a295a9c752ecd99d8284b389cf44bb75198490d1d59a6f12eb384bd9dbf6a551334ee256ab25d4e36529484c12028c9a3132e495a3309334de14ebdc4c5ca8a8dace6e0f21a9ba322ce50c9e021f)))) (k 7 14 0x10ea125c4b947170da1d450a2e935a9ba4ba3c93a2e2d4973751f6f2de14ea3cdd2331a2e45d26438bc2da464b85f0c156e02584d186a5727af84a92c8dc5c7b21e6e4f0da5a8e6cfa464b92b2333b2264856b95d1c45e8a66a129dd5d67b790d2a29ea5319406be1564b9d46121cbb276a70c13a94e8f9b9bc1ccea6c8ae4391355c869d443182571850136517378509d4d95593a2856aaf))))
(k 6 10 0x26eb3a8e731f4cd1276e8f660909b78848ee3edbe6e7f2324a5212859a345213e8919baa12ce132f2462f8f6365198a982af1364f5492b69a80a370f))
(br 73
(br 82 (br 135 (k 5 9 0x202a4ae495284c112780a9294a133d17260c7cdd) (br 143 (k 5 15 0x4744a53b49f26304b910d7b2ec3e29c6713f8651966d1ac668d6347d7c6097217a5d23) (k 7 12 0x11749c509272e5a28494e3311a18c67509ba44ca38b91c6ec8c424b529cd1978bc50a2e919ba4045125c8ca848cb64519ba42b4468a32c19793c2e48cc2501232d9344c19794937468c3519b784f68295a5e871cc4adbd3056997ceebe4bd3b0a197afe47c4eae4ac6950495a276f2268f57e2e6f))) (k 4 6 0xc1376fe7f0cd689b260cbd0f))
(br 70 (k 6 8 0x166a752c644a64e97a1e47d0f23c89a9d4ad11134750f16a878dea5358eac114211ed1136a1608611bc771f55e2bc7f43d56d9) (br 82 (br 96 (k 6 11 0x26c8f25c25cc225f19404de47da21ec692ac79204975a9ac5ca5268a3e21caf28c8f25e027517268a3e8ca02d908126c8f9993b49d01b98a63182f23caf47e26a7) (br 108 (k 6 11 0x4647926c3ea848ba5c688fa254de3c9192148ca1d42b310e4292e508973786faf8be2570945e3ebb2ae8b90945cd1978be87aac105134043e91f2b4654228556af) (br 104 (k 6 13 0x4a54911e2855e4d837a14a15989526d5626c9521572750558b6af1bc5f47d0e518879bca116d0a2bc4f3746f43d1f4a86f479ac4a884a05195093325327478a11650aa7) (br 92 (k 6 13 0x5aa6c9710e3d92e5189e2f9191dd1e8fa1e6b0a14056a11e519370199901a0a9294913849d425cde12f2f45c9b27abe2f9238faec8788f47d0f5a92e9d) (k 7 13 0x97a3e18d138b8a65a88aa14952048f53977191d41432f2bc4096672a4941948a1514cd8c91911758e72813349cc9ce20de3ea8281348ad1ac5251997a3e87a84f30111f4392e478a6a3a6ea04792567d538b0caca68a64dc4cb093638b74ea2cc9b2557709))))) (k 6 13 0x10933426639a1c81509134d93a24ea1304b54249db79fc2936d1545a9a626a29139d8fa848d166cbc509b2143151eda25a8852d48160abc80a6f0f)))))))))
(br 110 (k 7 14 0x8facca70a78487d4ce2666a8c294d91e49d479a2c317a711ec852ac17b095652294a3225eb0aae8ac255949d1368909565494850150ab42949d6ca8a4dd1f84a0228d1d203274ceae10e39c256349e5e66adc80a1a8c8bd85191c254119b194066e2cd2730e3f1b) (br 104 (k 7 12 0x48a1ed50b28cb051b2b65386ac066e18729364c98f8c12dcd595c9c1aa47a5ec39589a8f232b0e3f6308ca3ec1ab95b4f5375251fa68a4a532b47d196aa371d2366a81ce6e91d253d1772f8f82b69294a6a9ba7b2f153a4a3ed595c248f91fa48bb09e8a976a3146859788aa5a9fa3e97d25010b1a4a5309465aa25361535194bd8313) (k 7 14 0x4a64e89b046a849d2f47d4248c255a4a45891661b648d96ec9868d94bc4bd46569ab138cacc23c898ee912c5863d9765595348cab28c15ea323cbb8b96b135091730c61b0449ccda994691857c5e26a14d84d9cca314d15f1747d2f519371315e5eb0d4e505591f55d29c9126c504a74654296a3ecd12750922af25e56c4c2b4f26c9aa55b0c48ad56701))))
(br 97
(br 101
(br 135
(br 128
(br 91 (k 6 12 0x528e26899a54da46751f5e4514ce56bdddc54d348f91e95c8c0e77368c4364d1b9da661cdab4cd2346e86b314f4f4654ad3a6c95a6899add) (br 83 (k 5 9 0x13a569a25e89d2bd4a890cd4494ac11ba25d823569a990cf3294d3993a24e36a9) (br 139 (k 6 11 0x257675542cd0c4d91c6e9f44cd21ac9435053d4851ba7a4e8f25e93a42a0a6a9f0a952a6aaf24ecf) (br 147 (k 5 10 0x5ad9d2b2cc732c259eae97a5c59891d9d4f4ad2e7f16691abcb091ea7a3e9f141948e6559aacf) (k 7 15 0x41d5c3091b153673388e9f13a6aabcb3aba39a3c57ddc50d4d4bf2e4af1e25f2bd18cbd0d4f2771f11d3ebd94360d7b5992b2cf8e086518e72b08e9f5ecb3db89353ca548f4e33a5363ebccad7b2ceee26b452959f25691b0b9562d815dc44b0b6d334aea835913d504c2b2d3ece97)))))
(br 110 (k 6 14 0x32464a535108f544c294a6428d512948964895c25514c9c44a52b388c2d913e09f59cb39bca52b23647cf515429b223f2966b4455d3b5454553cb5c7d2b949b2c115a688a2ca46ca765721) (br 104 (k 6 11 0x5ad670cf48d3e238c7575dcb5c9cb712729d5639ade55c8f2dca7949aa5ccac67a2a33d773048dace3f37) (br 155 (k 5 8 0x5451309364b92a2c9304849926c8d933d4da09832b) (br 158 (k 4 7 0x2e6121854964d845cd05510abac3298faa2c1) (br 86 (k 3 4 0xa916695b04b9) (k 6 15 0xa18e2d92ae2394e5b9090af64a123394e5bc8581506574929e59ec24daee53c60aef61aba4e5b88489d6354d2f52d59e425368260a5ca0a132745c4b49d9094da0ade56b9)))))))
(br 147
(br 87 (k 6 9 0x648fb3d2b49b9aa89b445dd4a5559e27a8f6098f68c949569f9188325d2359c045ad3b5993e58e571f177216725153d58ec291a5e4869b0d) (br 103 (br 104 (k 4 6 0x6095267152730a91d6b225a6a7f) (br 132 (k 2 2 0x374d9) (k 6 15 0x971455452d4bd398092a9ea6e95a3e86b04a0844a5c6b2cca727c9b1fc8d80aa4294b3354b52a60248e1a22680a56a52cdbad9))) (br 139 (k 5 9 0x12b44d732424050d4ad134ba3c47adc4052e86a272f113434ce077238faa7c05134352e9f) (br 91 (k 7 12 0x5291e13e7f19e465996723d3d26c91ab74f4bc04b387fbf91e5b53e53c341324a95a772ccfea78d116c974fa1b370a7ace86a6e973f8b1a5d1f2b07f2cca0cac9f4b895a5c662364ba8ab363c3b27e6e0769bd9cb71f) (k 7 13 0x193adb56b1a368990e972c68da0c9d8568dcdc649ba5b08547a3e0ba9a89664cdc5991c23c9f53eb24066a64aacfe304a9085559fd1b27901324a92d93711c1f2ac44a0289a1aada7c5593c8f53cce17d12d6b326be7f3568d8e63fb1e59a571f2368f20289cbd2ea7)))))
(br 143
(br 141 (k 6 12 0x30ecdabe9bb26d1d9c4baccbe99a1924d14a64e14abedd2e27aa7b0a97b3941344c19b98359c070dc4f1fd4e4d50e9f04396d3725d3ec7966cf06526d2e9b85c89a9ba5c4b9fd3e2df3725d66b7) (br 171 (br 81 (k 6 15 0x970a93368a336129088e203450b509484b94b92343a7c42abc4f901a2a43b702d92e5711c874f95e4f18ca1a9c2eeb7a3cb93552e354b64aebf17) (k 7 14 0x13eb3a569713e8b9354f4a2a7cb559d2b4ba5a09f4b8de95f0e42430d927b452753e22e4313d8b92db72429f4be4ca2a424ac2a6cecf13caf0ca485729f4bd8c2b90e325190ca6a973094852d4b896a5d21db8c6505354852d3562e5b16e48cc12de9b8ca2dd0948572974f89e958c67f)) (k 5 12 0x4ba7c634ad7713745e265baee16f012a541305293268a346122de42485b75452d5dcb718ec6af)))
(br 139 (br 141 (k 5 12 0xaf89cd3d2eb789721e5e4782d26d3e678973756f014dc60992306726c99f0d) (k 7 15 0x1014accf0a296462daf56c86c99468f8c8b793e67cd53b4f52f13a6a84364ca347a873980a5a27284cbd1d4b62630447a870195a5c4ed2b8092d868358d13048928d1f194ac1f53a9089728c83479ab01ababc86a324191e23d37539194359e3046099f19137689832b183014355e19e89a1a95aac5b13f5f4dd4733)) (br 91 (k 7 13 0x10d20c8ca1a7f30e418bde1d672cc6f20e66734ac324d946dba2369f8ca57372322948db766e95d5c53e0286a329b891c053726f192f72bab853d3db3af7014acc5b464fc6543b1a5c4fa6e50d379589748e024de1aaf) (br 155 (k 6 13 0x7725ca367c6316d872cd2b5ed0d46430425b44fe1fc372d8d1424c146499982becad5e13f335192e1463f9ad3325c8f50cb3cacddab8a196625f271937636cf) (k 7 15 0x10d97abd1b21a9f05ef2e4ad4fb1cbd5e53e369704b515b1abc4357b57ccd1b9781828acaec6a7abd1b4bddc404ee4b8fa5cd134788f9592b08f404974f88dc671e31a7abd9ba28caaabc9795d3d9f57101abd9c4b859cbd2b55d5e1bb4f43636a7)))))))
(br 110
(k 7 15 0x14e4a976d111f529625e8bb2928fc6c9223e91234952f4ba294bd388d1428bb2caa4c6ec225d331fd3f2ec4588bc791f9fa2f1bab8d94044dd0d4d5b242a3f1ba68bb26e4b94e8bc6e868f0d1a189bd0c4719c9721db22d8d14250a22695b65012c49b29d7a08e3390ed91b2848f258af44bc7c5ea9e36a32365ea3e23693c7c772f60246cbb25e8da148d9dc4263694c7da21768793a489471f2f562ad)
(br 104
(br 106 (br 145 (k 4 7 0x25680a3e33d5c9fa668dcdd27) (br 172 (k 4 7 0x1214349b90a2dd24770a94a9165187d48abd2d) (br 181 (k 7 14 0x86a7b4f44d274248d91f4052b4864eb1a12899bc24296a4fa162496dc484ca4de3a80c1950906749f1e6f34b429485493a122cf4f15f27425133789c2ce3e96891578e449cde29c3e29c779b87a8788e288b63c9064b) (k 6 12 0x12755ca1ac2d0b1365286b0b437725b712e31d21253d1342484a9a6f34909dc8a9427422123786f139a7125251f27a6f4b6e24252f4748fa5a6f1c8af16c830f241e85891a4a69bc977d)))) (br 141 (k 5 7 0xd94b43b9666c94f19434ab94ea7a6ab18a54d64f1f) (br 96 (k 6 15 0x252a68f254ad2accb55708f2ec9528c9b19451cde5694a324a62686b649b8a786abc44d1d94a6e4fd2149e1b1f) (k 6 13 0x4dc6715e87a9c44d414051f2b287d0e6e47d2d4661a47d379487755929426c2ad26eb0853a8e5255d5c87a1a949564254f49d1f2f))))
(br 89 (k 5 9 0x90b64b10af23e5ec9d595688fc9d1f0142449d4b56848aa501579ab13) (br 132 (k 0 0 0x0) (br 108 (k 0 0 0x0) (k 7 15 0x252a0a728cb04a4ac48fa1e938c15797a8d8ee6a8bd22e4fc7c114b14695647caf49d224fa0cb78bba5a4f1311b28cb6224a95797aa7073449432a5224dd1f8d88921ca95d9dd5a25a8f97a2ec913bab51e18251abc770d22ee3e11289ab23caeca9244ee24e912a55ead4a8bd35477066d5d2743e561da2e4f87f3bab53701)))))))
(br 101
(br 135
(br 128
(br 102 (k 6 11 0x8baac9491254a9c9492955abc4093a49d2d48d214a4a755a7c3465245cd13c8e225d232cd722b58928b4d5552950552b72522a682bd15e53a52d5) (br 92 (br 87 (k 4 10 0x123304d55352d2b49927c9d246b7) (k 7 15 0x1bca12ac399ec810a38b96a379175588348d7945cf640a5c1f49e518a0a2e5aa952e9313a2b4278ee40a952e992daa6830d3d174bb5453d2ebd12e25cc14c97a7f0a1d6c529376924d0a2169a4e952288fe4ac4f53c36506a6927174b87d264d1598b391adc4e9463171722f4f4b945549234ce4e9f)) (k 7 15 0x9712eb70b7549414b949b7859a66b716142a9c5396a979d855a533bc088bd14cf22e91a5eee214b510a60a9c9727ca4d16da516c6182a727c9716a51982c09414bd16b250d734ccb4a2f45a7a9455e52a2ac2559293655b2e659d845548f3b94e67dacb9a4757529ab271564cd6e4a561a79aab68a7cac6328ec62c34fac8970e641b6e59aa451e055da29632c6834cc67acc94a5a9ec8e4eaf)))
(br 110
(br 102 (k 3 7 0x5b92e4fa3f29484c1) (k 7 15 0x2248528da2475b23451790a94938d94a66e9ea6c99a3aa6951a28b32c2c912f4cd6353ce625c93294aa4dadcbd9e8b9946c9cdd33475234869223b37a1850af4ad1664fade3e27ac0a42949a22cd339b9214a5022a94a28536b709b2955a5b966cf2f65709))
(br 155
(br 143 (k 6 13 0x17f29d472837b56ec2d98adc24c1a68a3ced778dacc830b3849a2649b294e0c2a33b2bc9b4f860aa33b2bd6743) (br 153 (k 3 5 0xa0a2a60dad4d) (br 81 (k 3 4 0x33d2952455f2709) (k 6 15 0x1094a5494554d2ce5bcaf5152dc1a0c33d454b515282276852754a5c99a57e4dc328b73306c20d1506bb093354597a9ab3))))
(br 158 (k 6 14 0x4cc5152b508e24af222cd4316e598b3ad99e606d32b15747e765a55b97d76c309544678b4ab76195d040ad84ab32b2e6c24ae82b8ca4127a0a94bd8f992a8b04a1aae9390925f292e52735656d1) (br 104 (k 6 14 0xb0a36b319e2cccf5baaf430a54f9662399e53a8ca3c8c156afaba2e9391a49d32648fe4556956d232cc599fd6e539aa29299c25433559f2b) (br 161 (k 6 9 0x282ae8b78494e9f32ed3a8ec394eb318c58535206122bc91ad30933455d2e5796eb99096118759f0ab4dbccfa09832b) (br 164 (k 6 10 0x1451b31d2d6a096ab927691c24424b9a28a7dada753484a9f5729e422baa7ddc671dca755ec25852929e832b) (br 170 (k 6 12 0x14297d154d90cac4ae13412a424659cad2f45e42ac92ba0a2ab92569094124299a832b5cca4504b09aaa195972d9) (k 7 15 0xa2a3f0956551504c1256a091f60941242a094584cac59b474f50d844d54da796a84a824d95a42541b09292c2a2a6b09161a2a5ab4ab25aa9f212c25ed054d282a6e445867696a8299a9b8516b5f53b4bd4d2d6423068284db656b9)))))))))
(br 103
(br 147
(br 128 (k 7 13 0x1fc8f2ac29573b3a2e4d9cc58e56bdaced993e2ad0d8b9634bf46832aeb595b53e724e52195a5a2c2a55ad59a08a72d4238f67d9a83357c971a2832be5343d4c112b53454a5392f57acc516c216ac2d4d639c91753cd19785796d7329ec2d7ed7130b52ae6a9ea7323) (br 134 (k 6 12 0xa72d54a4089b6cce46cd85590c12668b94e9b14f619cb244f6a2d113d585514bda25395199ca4364c99996a4cda321) (br 143 (k 5 11 0x5f4c90d92d4e73714c57ebc56a5c6491b2ee6eb30b5a9b46831615467a9aa43632eaa6a1313) (k 7 13 0x10659a670921254d052913d849092c2d9a09412b59d5456194cdd21161a0a72213615bcd5b1b262c2d942521242aace4578ce233264b8cc2f8f64b8ce3f90e53a989ec24c1484b5d04504d9486ab399983f97709294871aaaf59cac68951586524f49ed86126a860ca4d126a9ec265e2ab29516ea27b0913d84d85453069a142a8ac253d92949833d2b464a8b553667313))))
(br 137
(br 177 (k 4 5 0x17729e9765c4bd9cc3aeeb395f1f) (br 153 (br 139 (k 4 6 0x5448ca84a8b24d921ac114d9b9566aaded1) (k 6 15 0x1434f54f535a23447540885232ad2aaa7ab3393557f50d4d5094da889f4ad83371b79b96bc3859af7373052bbb857b6f37afa9c0ff37a1ad76710e4f8bbb38af27d4f2f)) (k 7 15 0x1be9e0fe439b2a18496a608a6cb50968cdc9ba9e39b0e9708ccde72a784ba855543656a9a5b17142808a14056a2be91aa7512044bede33a8612143a8cdc9bc55a225b5305e68b61355555366f6f59c5554d9baa72b155b7acf2f50e2e4be3ebb)))
(br 132
(br 143 (k 5 10 0x46c8de1c9748c25f0eb396f632a6918a2a526aa6ea9575468dd5c20d2314242a8eaeaf) (br 149 (k 6 13 0x2cc5cc635555ea9d5c0aba84d191966af9be4c509a29093748726a9a8cabdec8b936bb145b58b7d5c4a5199bdada24dd571499c89ccded6a1c8939a0a4333043a8e9f63) (k 7 13 0x1238d92eb791b285415466628c9721eaf370b39ecbc9991b4cc9754e6f4f0a0abf1b9ba3a2ee4697a434917b2734f5dd538d93725d53b7848edf37579395ae661535091f37af850abc4cf1ebdd3eae55ca123c99976b39794f4cc7314235abcaba5c4de6697aee2f19)))
(br 142 (k 7 12 0x1170a2d05596c9a299a533728aa0a66455451a333a7a2f2b133306726c9a24a4c1252acd04d19ba430d0b53454f5445195e5da5717ab8a0aa3392a2aed0c21caf9bd5c6355e4d93f5f2734f99c64176d12c260a52a0d16ae516c71f) (br 77 (k 6 9 0x106971cc3ea8c55e2ebb26eb3abea7ccc9b917ababe4ad334dd874069e24651d163eaf02de569ea3eafa7ab363) (br 172 (k 5 10 0x55d875ed514cd394f53740450d8b59eae99a362c2a0cacdd14319256c19b90f45) (br 177 (k 5 11 0x4a6ae5bcad3d051a674f5dd6755e566ea1b45080d74aeace5b90f4fa29a31f) (br 162 (br 67 (k 4 7 0x99abc276326ea1ad921a2ee3ec123701) (br 62 (k 5 8 0x16195d242853558657395049eca445d575797645e3701) (k 7 15 0xb30a7c5eae9ba8d3310651aee0eaa348c6e97097258bebb12e2573747d6a2e69190c5b61d935ecc228cb3a0886aaea98b68328d438b94e287175d89ba9f194a45554d9ba9f2b99abc21b178dade4dd0d47ca7578a0c65353766673))) (k 5 8 0x1579c8b6bdcad1f1462d8e69ba7ac3c54509669b8fb33)))))))))
(br 139
(br 141
(k 7 14 0x9797c24c13444852f0a397afec7adf3b13ba9ae74f528afa5e972dd722ac4ee9eafa5e97354bd2b69f2dd9a283532837393c049992f37053c04a914eb4b44c952839946a72ecd9325826e96f4bd2f0d)
(br 147
(k 7 14 0x479cd335144b8733543743f39926b727cafb989fa98af5dcc199c04af9765b92ea79411828aa9b3364cbb9828adcd5f2b13e5b956272a8abea6294c1376e6544c11a34d376670d0b53652e4f95edeb5e09b586725ca12689b2a54b70a57c55d674d5555465eafa5eee156b09ab09304d1a6901425bb13)
(br 153
(k 7 14 0x1cca33546a97c3987317cceab946bfa3c51cbc6bcde4d8b69babe8986f57d2621c60c4c89ced469f1093353bb788c9773b2e5454265e3393eb71394be02a89a29099226e6f6349e9a289c24216023461b6915755abe37a6e56e4c546325693768a1a13dacadeafd15574ee0377529454ec9c97268c4c89cf53714580a832b28e4fafa5b94b0da690d23c44d429b9454751e86aac9f27a86b25823062aaf)
(br 93
(br 183 (k 6 12 0xa324cdea52f4d508fa94bd89cbcb3a26afa6e44f169f0a3528de4f9aa8723c12ea5356263195335506af126b7) (k 7 14 0xb59ab1f5fc233134bcbc2339f5fd1fa9b065352d4e62643a7c5291a86a026a91fa9b463054d35626af2dc57a764eccd08fbbd1515a18af50c378b6cda7cc647d7f57d3b2989721c8f2dd2627d462bf435fd67c192d25e57b5f3989d5c22697324d58fafe47d3e5b9135789723abba271f23caf16c9cd7ca1e6eaf930abc4d43979a350d098f99f60ca347c50f175721c9b4f9575796f87))
(br 87
(br 189 (k 6 9 0x426ae9691f908c1b468328eeea52aa2963e8692f69226958d93461b4d1564f90d64a5a908c94863ec1) (br 195 (k 5 8 0x1ab5292e60c4d532268f982a6a8c9b89cb5769156c189913a98c1535476f) (br 201 (k 6 14 0x13747ca6c4d515cd5323a9d8a5a29a24e51f89b06b991d44c2ad8345534c6a98558de53cad1f51d5c14689a3f575295754d2ea6c24436a24dd3d9ca832d2df15) (k 7 15 0x1ab4b484a5a306428a896a73693045ad36264653743515d9b067323eaa9a2356028692b53c9cc050db990dedb46831395ad135350d47ce75305593301364c93454ac2982a6a5a90a2aa31458fa1a48490f0d15a18e1a2b433190946501436e625bc3899134aea622b4328b13d58418de55b42a514a6a9577714a6690d55b054d4554757))))
(br 75 (br 137 (k 5 13 0x10ab0a94bd2ae5e4bca34796151460af4aba79194fa3b3905b28e5e286568fc244be732d) (br 169 (k 4 6 0x90a5b1f23c9ca5a95d7d6f) (br 193 (k 5 11 0x1ab33e9de4c14247ab71940484a3b1fe188fd3d594753bbda0c532b68fa02a3) (k 7 15 0x4263e47d6f2fe2c2e51d4263eaf93e875dd3b08090c931bc218df77e1b5646501518a34548ed3c3754b8b26c1aca39cb268aa42b94244da123304b1ec33e1946834799316ca353d3e4ad21af909505514863f43)))) (k 4 8 0x2f486a024ee868f9836bcaba78ab89a7d15)))))))
(br 143
(br 91
(br 89 (k 5 9 0xcd344ceb7cdc7f0ce2127f51468b666f272126688d9f44514d930fe6ca430993a5d23) (k 7 15 0x24f2b63c95b1faf70c29e68c6cbbb388ec7e6c424b58d83f97693c255d2d6c60d523d762d8e63f95e93d8e562c653d63aba5c7f49cb1abd3e8304358d57579765a55b04e362c72f60c3355e5743084a87574b897375938d8971ee4e9316384895d5e8a5145bd932ee1241a7d2d58d5f23))
(br 87 (br 106 (k 5 7 0x4ad6b51c39aa61988712d06970ba64a8e3253793acc96ac723) (br 79 (k 5 9 0x12325d372ccc149ca7a4e504c22748725cbb49e124dd4721c814352149da2a5) (br 76 (k 6 11 0x1130a3a98a34aef7572aecda46c3a6f6f2ae90953a3d8c59c9c424e25091293ad41f4e62189e55c7354d2395a5c50d3729d474bc31d5e8a5be1290a4ec9) (br 70 (k 2 3 0x7d2d4a7) (k 7 14 0x12730428d23a992328e562d52359906a50a7958a584a4ed1af659893adf532cc667503e90aa12d4835298c4b896cdede0ae86a96ae25ec66f0bb44d7bab897b7ac6424a793884a26bdd5d6f58d27649ec48c8328c90d4eaec392151ec620d1393819c57aba4e9b94ea5318a9a8ec3a5d2729f46083a9a26518a3c9a944b94f6914ac1bda049382d9465dd5d6321327a9b4654c8344ca3bd9272ed6687))))) (br 79 (k 7 13 0x29eae9f45da4e9b89b9aa6489926a708349c25230b61a289a9f5721d4751947b18a7d05090faaea131b4b89b8b66725e4e13693d049397b09182a75da9453cbbab8b9b78feb18ab92f092e546167092e636304dd46e4ec9) (k 7 11 0x11d1926ac4c2139353d26a197b8991d44d77571aa15f18d7b534aeae64a8c5e99212f5312e930de9bacd4a2cc9328cd54382d92f534d849a8659a94d566c6c9b8662d92e3253713c7f25d6617d63ebf53354e6344d53254d4262613615a275f25d1b2264b9cd2727))))
(br 147
(br 91 (br 149 (k 6 10 0x9316699cdc5b2ce8315b514e65d92e68f5e8f1764dc9720cff6f2824e66630eb3ead6b5ed3359d3c99ae6af) (k 7 14 0x4196699c24a910659a46a2ca44db24b396715f7315eab3b9066345926c689369eb757753e66498bbab627d8d2e56c94d3d3d28eada9e9ea7c9ed9e462467f1063f91e7325d67011662cebac388fb585993e91d1d294ed3d688a2e65575b5a32db8b1933d2a29ea8b67998a52bc5926d6a53c34948d1366a29c90964c873348f1674f27cab88f5bed7332a294c8dbb37)) (br 79 (k 5 9 0x7d344c9294aba12a2a66529931314b012a649a6640456406f68d913435375d8b6a7) (br 87 (br 100 (k 5 9 0x9ca84b934515484c11a2346463662a60c4c584d15994a5858290a470d) (k 7 14 0x212478c19ba7aa110e832d4509064389ba862694b444a4c15a94550c0440542689530d0c1c7aa6365614e541424b51f656344c6ad61a304972732380aac95a6e8688a40537a096a53a345687b21c971a3134050d5096a5cd5348d331091df1ea9c4c584528ee63c7af7010ae53626dd8570b8ee4bcad56991664ba46b9ada5351589a9e4549cc366e9e88ac84d1426560b52592eb30c64e4ee59c8e02d5)) (k 7 15 0x1cc63147175566a992b3182a2aae43642534d5998b64cd132ccd5324ff5f22637612304c7b5ecda6e7346c5a90a5b25d4a1326a9ccbb2ad0e8f2661395ad9f39b575324da32733395a7a4554d898c1376034f30abb8732ac5b25cbb899336e9134ce1b2f))))
(br 91
(br 163 (k 5 9 0x11b16c8f27c669fc972ec95af6af133a2ac61cc7f25caf4ae9f2f) (br 167 (k 6 15 0x334fe39c640c9344ce41c6d664f83facc8348d33b791bbd8835eeaf3707352c04ab9a32b01569395a7a8cae4a5336c691a369ba5c919019993eabaf661d2355d7b95891cae6eaf) (br 171 (k 6 12 0x1331764be7d7f5bc7f11520e324553ebda56af15ebda1c29cec4ad5e8d891ac6af246dfa5cbb41857c8c6648d09218bb298465013352f635ccbb4993b426672f) (br 87 (k 6 11 0x68c2db7761d4a8ae3cb9a46c3a7ca1ae68aa472b22a4b93348e5620d3f3726e99dec9da8a4e51548e5763) (k 7 14 0x2128eccc21cfe338cd5ddbc2ef3eb78166a6cce12732e4fe8f27c4548ca96764354309fb1a7719668a4aa24fc661220d4327a8cccd232568ca47630b7b0edd4552395a6e8cc244cb35772f0a521d7b3365e972125c99a5bd1e26d3e2665396b01484d9464d12669ba3268ae45055b80a329bb3459ce643a6e8cc265f1b)))))
(br 100 (k 6 11 0x27284cacb7a67492e41831320eaeb1a673d226d12929e9a2bdcdc4cd099e8aa9b6daaec6499a425a5234868b0d) (br 106 (k 6 13 0x53d73436ae9ba8eb1c8cab9764aec7150e641aae974cd7b28e44ccd4ec68c26de247471328495268a9e66b3) (br 79 (k 4 8 0x3e94280a1b57226a2a9f4725c1a2a589a1b37) (br 76 (k 7 12 0x14711f3721ca712b40a321dc8729e1a9488ca1b6f55e6e6f0a79491e4e944286c69996c44942b5157218663991360ef697232959235dd9761cee256c1a26734ba6e63ccdcaeaebd889a1a399dc3b5ee66ab) (k 7 15 0x474acbbb2ec39dc1dce6974dc4b8ee58e57575ec4050d3b876bdccc28e56bd8d142441aa4d93b868c4ccd53e8e43486cac772cc51aaf872ef7b2ee6e20c399072b68c3b1dd7b4b94ea52461bc833ba8e1dd2b2ef7b9b8b54252e5397b99886a9b771ed2317c5dd231ec5f3b876bda57474dc4ace6bda5d56811a3434ee0264195651d5cbb58e564ad0dbd8d9284bb59a1c4ed45a0a9e2ce664ec755a94e8d)))))))))))
(br 110
(br 141 (k 7 14 0x12459d854d17459956672ec710fa5ea66a32b4a7ab612250ac34915fa4c54c0ac33d136a7d066e62c6b26d5b29d791b25eace320a751942bd2dcad2ec509225254a64ace3f09109508b710a48acc8b2ee3ecd2b62ce7a212b360d239ba1a21280accbb58e3f270c59434f2cd439e8a699242d25610856cd066f1d) (br 151 (k 6 13 0x28c1a49652d3343cbe47ce7090b384a1c2ccab84a4427a94c7e1363095c2546999674f0a32ce3ecd0ad3457659a6658d3f4cd47131b2213652f4d95986cc4d0d2dd7727) (br 91 (k 7 15 0xcd294418cd519c4909924f51f849239399a852b44adb290959525218e9454d9594864e22f3747e1266d3484a9221f7321e93c8d6319aa3abe241375747d4655ca32ccfe8797666dfc8f8a526d09275b2a490d28d6324e84c8c4ae1293a1a66cceaf752ae2af274d93747c4194757849572159b6b0bbb99464ad3d23ec6212d95269b6117756496b18a325e9e2f8a547c853988ea1ed92f4854d8a92159b43) (k 5 10 0x5052b2c5014857328258a0290c7d6552426e3392e53c754647c6892e33a8e2628ca12159b43))))
(br 104
(br 137 (br 106 (k 5 9 0x23a8ccfd4b29250c545ad23a4ab32d212948b5a873759d4fac9033320327) (k 7 15 0x42566c5ace2ca3f372ac814341fc6759d665583719d1f45d764ccaf61c80a32a8cfca6d2ca5a669f8a6a88dca747d4f19c6ca3f1751d0c2ec5b94a1a9b95645ca74dd472f26e8b9514667e8a8af29d2d9989ad0c856057347eea93ad623ea32ee5e15996ae75147e9ac1)) (br 132 (k 7 11 0x97cdc56aad530b329e922b4a7509b31b29257b5426eb7a68a75fd5b525378d92126f2949cbb11b2ee6f496a8a5ac6a32ed732cd2397c7c94a6e26ca75591e1573d465214d5375254f9782d506538d659abc8547dab2b) (br 142 (br 141 (k 0 0 0x0) (k 7 15 0x4fe925d1c57516ebaca5535851f4dc9baa68fd34a0a7a90ac29496148e3ec113f53e929485dd245aca63ed528290aea545715654148686b08d914b2948541585824cd216ac345b93fce85dd5c7152f1215e8fd0eea2851f609572a3335d5ab19)) (k 7 13 0x12b3044295239a6c958b6a32cc3552f8c84295253d5d43536573312f8ca3f4b12942adea5c842b6529089bd5d4328660aad5315a60952d58cc548f8b0add211b30d47e9a14e52d35614845868290cac428d26c95f01161399771f6088fca457a3e48a56a96a88b58cb32eca093796a7b01436360d92bd670129e5f27))))
(br 128 (br 89 (k 6 13 0xa71614f636568b556e5e365ab270ad93a443664f590b722cd593a6c538b55690a565aaaf16e354a32dd1628cb7539275b450d6682cd1aa12797a86ad354a1a5e8f8cea35a8a349d4f13) (br 83 (k 7 13 0xa32d9563b94246d3f16ea32ae9e28c51c6cabbb837a2495c66da286b2cd073a18a7d0c8545906232948734e513455b46a983590decd51abc878d5458e65589ca5e47a2cab1575341c9c4fd1f5152d22e8fa7eaf4bd469395713) (br 77 (k 7 15 0xc12dc6a8d5a2830a0d235b88f93c8551abc354a3458a3354af8ba82cd2a68d9aa53e465b8c141c9c49e2e308d53ec4c5494234a9225d272dd5e3b84b4decd2bd27a093950c2159a28d5e5bd3cfa2ca49eaeb98c20e4e25e8a13498258ce48f9e44355ea915e47d76abc662ead) (br 102 (k 5 8 0x1f54645c7c771465dc4c458faa08a356a0c519061dd1689) (k 7 15 0x1768bab40ab4bd43974188e2fae609ca8656a31068ba78285473f23287ae697a5a95d166e3b850a8c8b8fabc5b95a044a95165da848747856a0e568fc9c1f421caf50ad48f87d272428beaf50c5d46284478af47d5b171423b88e2fe1d795757713))))) (br 134 (k 7 11 0x49c89a4f290b59484d976af4b67251682c10a59c9332d642a12822829b28e52a90a3578bbab2a166828d5f4515ecd60c649ca9aa08a749cb70a366977192a54249d2958893a85512722d64e872663e9169b1aa51c4c4d9165a95251abdb246c2bd4ea32dd92b3) (k 6 14 0x49cbb1519bade9fac25396221d4297850a32a7a1a9aa31525896115951850e6ec39bd5e91c64b150b5427297ccd425a84be6e4e956a184909488919489397a8fc2562ad)))))))))
  · exact (br 139
(br 97
(br 101
(br 135 (br 81 (k 4 5 0x3149d18a8c9e454a3446a1a4e94b1ce42b5) (br 53 (k 6 11 0x27b73052a9ee75959c5854d99919d1b0625e67a947b24ca7b9d2d4f14d9e94d90b46a7afe0be5ba2e5e88ceca58b723) (br 144 (k 5 12 0x1a364d6753cb3b0e679274362ca1e0c2acb935686a78d53cded7326aa6a5e49e873b16f1b12723) (k 7 15 0x1435cd4f4ed2346ca0a7694a46a6a3692d2ca2a82a7a968da5292a479f232a5e44496978329aa7a468d89b464713169775125a5d9c549162d8c12a69a26cb72a53a132949aa9d1aa5b1326aa534d3ccf452c5bc6ce62d8c1d2d1b50c6e96f3333c47a9c9f2f)))) (br 81 (k 6 11 0xa91354a4a5356968dad42644126d6a8d19e2a4635591b412365591a2348f47e67230ba2ac734e91b19) (br 141 (k 5 7 0x19c7325e484a5a3d9eb511a9790f4119e97b746791e9090f23) (k 7 15 0x8314a49936539568f0fc6a97a6088f2ad6a54b3c9988f0932f4a72acbe1f89e47a3f336e860cce3209d1ee4eb52a4a714e274875ab749789e2355f93aae9673135294a93049b316962d49d294b76e86b4bc871e6824692f15233b3c3049ba5a268f57cafa9e67a7288b746ed048d93811ab5678bd4f4792354a609bb4b1ba67ad34344c529826ecce328b))))
(br 136
(br 137 (k 5 10 0x515375448f4bc6edbc55931a2abaa8b4c5d956c71436ea322ee6f3317e919766995648eb727) (br 141 (k 7 14 0x2354d5b55d18a6094f58597b3a1c2ddba9ba1e48d3743ecec18b54dd0faca544ec9db369bd3cfe26e7f2aede2f9234dcab4799e2c2a7d74732a61eb11234dd6a2a48d55873879a6a31363656e4e515628a36989b56d374ccc529ab68a55e9c48d2dd5254d3b59d5b20e4ebf093d0569559ba5fa1e5ee6f2f) (br 157 (k 6 13 0x4dd1934c34d4d5768a55a1a9bd64a2a1a55a6eb12b251a662dc713564ebf1634cd27a0ad2b9a326e97e9b8b4d554587cbc374c156d2334e4e5192f99a9f67) (br 145 (k 6 9 0x43ca31465fab243f169b18e69a1e19d0f9988fc5aac4566650e4f5b15350e72a8a4e999464554f4ceb2bb) (k 7 14 0x43d5d54451c55390b14bef655c9c5197e9b945c58bf28d36d583f23d4328cb1cd8bf23d2f55ccc28ccf47c93cbe86b7a9ebb1465597647ade8fa5e2accf2ec4d976b128c55927465335dcbd67a1d8c9390f4dcbb2ae675311525edd2fd3799a4f5b316bd9565d93347ec643c5f60d1f27d6728e86d3)))))
(br 108
(br 94 (k 5 8 0x13d2954344c529272351e38c6c699218d9373750f2365e92a64499765394ac1) (br 82 (k 6 10 0x6e8dd9ca6423c8da18a5a469923e4e54c6c3c93a1d9724792f8dadc4f4992756aa6867aa5192755646a8c5aa329a94ba691ac1) (br 154 (k 5 11 0x37523272b091a9ea8d4d176176dd5351599a262fd1951cbc98ab6176dd99a46b729b2511ac1) (br 160 (k 6 11 0x5d4679bb610a38dd3451cbc235473949447e468aa626eadc6e841b171b468ea46eb6a98c54648da5a668f15d535099199e25e6329699a3dba99) (k 7 14 0x152b707f6293a8f28cc10b52e85d6e8dd3a91a21e7923453956dda694d56cc129add24cb7d69394843c9bb4dd08d3212b53754d2371227290c8cc133c5b67297a1ea5a128689ece509a2b742a61e9ba462247b1b5a64e4c12ddbb4dbe8dd53545424a696b21b89371a691ce5514250d515210b71d5ba46d36ca99)))))
(br 143
(k 7 15 0x51d2cc74cc2ed53b1abe89a829194148e66247434bd25136d5306962469963ad44e543a5a424d65f1925e5d93348d3b5bd6edd113518949aa92a5ea3a5afc3767222b4b49546286a9a66b7a42bb4ed6ed3)
(br 94
(br 96 (k 6 14 0x49d334ed1b19e4791b5a87a238b61c4a227ca932c8c5aa6a54cdc5d93b93a664cccb1916252ad254a322956a288b62c4a72a4cb0f12343c9358a5e89a3413f214bcb1a1a2643c8f4be669da36dd) (br 106 (k 5 13 0x895fa32879069d136b505143cb52353a91089c8d6a991229f29c4daacb9) (br 71 (k 6 10 0x24667ad4653748d1063296a5588b107273157e4688d43c6c41a6e8797e55a32132bb628932051b2f3024668631e4631f1f25) (k 7 15 0x4cd234ecfe27a9e6799c5313b3f99e7b10e2d48b2aca55fade26c8d8799e2a42d4fe8793e870cf91872a3ac5214c9232947b43ccf339212fce31b13ea794a6784ccf487ac6374318a11252ad54d43cdd235332f17e6790f2d43db4d3325))))
(br 157
(br 73 (k 5 7 0x17e4cce45f9bb2f4945497248cdd588b95166a4cadcc1) (br 45 (k 7 11 0x6797ea78cf3919e13654a954351c6c2a28cccc6d51cbc1b4c519d47251025a9a25486913a7929e91ce4a9588812669d0ed4a515379aadc46cb5375614dd628690d529379ab0443d694489b2dd433caf250444a62b548cc19c8a517c7b5dd2333cd130632d5) (br 38 (k 5 11 0x6914d5894da094a38c6c28d4aaccbd2525e38a86177594bd67a6a4ab716252b04224b9464d2d5) (br 31 (k 6 10 0xb70b74c96252c6c5f9a70d1a65fae44197ed50b91778f564b74c8993054a20cdd34cbf588832dcbf6a8b94de6a69) (br 24 (k 5 13 0xb728cc13542354111b898da72978e292a6a34cbf235193756e5a5392e5196a98269) (br 17 (k 6 10 0x4bc671c4bb1ec5597e8ca8c6ea32c1106d5038a94b14d54629499cf50d234dd5b8d337532234dd60851aac99465aa69) (br 10 (k 6 14 0x1fcbb1ec97a325fa8c8cb042ed06d5141234a5534718d8a39c8a397a4a27a90c6c699bb39243251bb2f4c85fac535234dd5b85fa8c9d2edaa3758269) (k 7 15 0xfe69a6469976b70fe97a325fa8c6ea32c11322ed06d524217f4d5048d294718d89a852ccd1a6292333d62a39c8a3978a39283767a90c6c3fa4299ce452e472514a6ecbd3211a97a870f14645afc4cb4d191165db756e19ea7c8d0f146bf465aa07d3cc3c8d3758269))))))))
(k 6 13 0x1fd4f33c50e962fd165dab6a3119a597e5dab64ccbc8f1463751545ab64d976b72326e92387b0431d658797e698c191e3c2f9464788d3750f44d8248c9b2ed5b5b8bf97e0525)))))))
(br 106
(br 101
(br 140 (k 7 13 0x9d63c468cd508f22f5325c945444da51d112773544cfc21d210742d9eafa2e8ab2253a5f4a1468af2ac8966a94a59419e927be89d1b509336ea52d3d446da4f4a3486ca52e6a92c8c448a1224990b67a2e8a14688b43c5baed7acf) (br 135 (k 6 10 0xb9b2693d2d1b0a733c9e2e8ab2e4f266d0c4856a5c88d5586b3356e57c8c9391a5596e2e8f266a7b330b53193a224a72d51aa3) (br 145 (k 5 9 0x26c3588d52e2666abc5b9064fc6c5a86355b1c579134c97246aec319362bcbb2d51aa3) (br 90 (k 7 15 0x2368344c5caac4a54a44c872ae7e14697cd5272359f4b1322c8f284935949739b2265752726c8da5e4422499c4a125c8cf29697870991e5394259e09ba5943392e54b7d127139432da220fcaf1ec6f0e2cfa5dcc4d96f6927e89a864fca5a5d7c4ce5e9e94741) (k 5 9 0x4c9128d1bc41aa699a6c294bd596528493214ab718ca35c89916e792e54341)))))
(br 137 (k 7 14 0x9dcd5234dc9ad2ca5a469dd0c58d094fcf6459339d8b9abd652de9fac23ccee971923ebe8eeaf94ab4a768893549c44b0a329a28d91888a76b59b852abe8d27645cd5275f8a5aa666ac2a1a5f3b11a5f8de67abd1124667982bd8caec5ea2229691cd4a5e5ca5ad291e2499d7cb09a34349d1a2fd6950c35c8c9aa87373189199f732466788f4715e5e9ae32ab) (br 141 (br 93 (k 5 8 0x16e37a0c5baac55d2d371ad1057a88ad488a4ebf) (k 7 13 0x444449a2a196a4ca343191b270bd20d222873320d4268adc4e4790832da8a890ae41e0499508bf234a1246ab24eb528693d2c449328496f372524cd057a2d44867e6797e5b264671fe7608dbdada93afcb1336229b0fe5a84c907235f54750a2214288afcb546866a848d31c4ce762362215c8b508f6bf17eb54d97520ca112988a13330fe53a66db8b920ced6ea3)) (br 93 (br 153 (k 6 14 0x60a7b1948cab046535c39563fa8d7eb7a7e464b797cec465239dabc424b95a923306324852f21c6f5fc7c9ba46a0a3311) (k 7 14 0x12f48497b265b8a533cc14fe3255a0c428d2bea225bd4c41a7e4d6962e6829b844a9440912cf4fcc18c956464abdb8ab4ca8c9388da899a5b89ca42832fd4f4fc9fa66764645b1946f264ab2355e26426c9d66a34ab5e8a318e5aac4bf17ecd0992bd1aafa3228d3637d2e3e2333f19b512731549e232326e8ca4e14b8f97a88a7683222b514666a34ab4c64743)) (br 77 (k 7 15 0x444e7274eca3a2a3693fdf891264d62dd9e2de66af28e99b1c57a2226f394242be3e58d6d678ff3fb587f19a86cfd214f676426b642447d7f9ca2a2bcb733c7f9fdaf3e23e50a76bf23c5a9fc4453b5f99a589755b96b3f0bbc7d379ca7eafbd8b12d4b7c389dae688afcc12c4aead44b182b799867afc57b34a52d452b04b117e7ba585f95c7b264a53058ea3) (br 85 (k 6 12 0x7331c2fd5e50a762c4cd2fd3d4846b9395ba198c0e68e2bcd61acc7190a349caf5f8912257a5aa3428e728c92942522146a13c8d61cca31ad72242af445a2b7) (k 7 13 0x23e9bce51515d4dd4d54e3e88ccd0f17e57ae62331f2dcaf41b362e77b2db431198fa0e7e63a1e7b306b397f47e6690a864f5213361e43573335219fcec8aa1250cb787b0ebda6663d6c5093d3349d8c8535631ee3e9d94257afcc123e57ad51b4b)))))))
(br 103
(br 137
(k 7 12 0x1565e846952ab57a642c6ab93a7f11304538f6c4aa60b629696ab29691a044692fb7ca491c355e374af39b2c9b9234dd1926f2f5353246545247278889ba8582294a11325094ab521b2365aec48c9fa8a93c445fb05767f23291a6e48d379f9234dd5b578559433726ebf48ec62429ccdc90c66de0a52c559b699a9ece45b4a79cd344dcab579b28fd0c469425ab2e96a3)
(br 101
(br 145 (k 6 12 0x87d954d54c9f2365d92723cbb1565d93f1b54e9652cbb43ece52eb26b29646d4b338d95d93d5648d879e4505591c49ec35299f8ab234b58da1ea313e2eca349ea721) (br 141 (k 5 10 0xa591aa943cbd304b512f6ea82a58a7530a0e3e7aa58ab54c9f90d0c55a1e18a5b4856aa3) (br 157 (k 6 12 0x2bd3f1030f1769309e87a7e57dcca295e5dd0c43e8aa318343d06299455195cc1ae76f0bb409475321e5794d4652151aac87aa65a9bb0d) (k 7 13 0x22cbb25290897a354dd1a3ea30af43c93408e6295355191e6cc9b53edf83097dac9328e521cc9329aa355dcc5788f9e4a6cbca3486c249cabbe8ab4797953521a285e54da5d15394853f94d0c2ac3324c9b64d46b9b0652ca125255b74b0a62a2c3d41a1d6c5da8293883116b52ad3f14249866bb16a559cca6a8e9753))))
(br 141 (br 81 (k 7 13 0x26c26c83a11b49c952c511a9911a162b2b14b75588d1365496ea55fa142b89b1b4c52dd6216e84b146d4686d1f532a114d5f55d1f4cd508a7ac2209a2c52ed431a2b75596d1fcb7104288ba86b157e434c51746d50d5d5ac445a9425f91ad9) (br 93 (k 6 11 0x16eab4dc6c932236da136995b87f29e55ad4d956e4f2314c6c8b55e9cc509b248c535ea7753222284d94a4bdba87314d321a33752f1743) (k 7 13 0x992dc851ac6090a7f1111424fa14fe5326e1fc6b8786090a7f5f90c8898c2de462e8a6a1aa64c8478ee19d0c5348cceab11a28486314672d4b755885444b75cc5b982588cd88a6cd9318c117b43d2162aaca65b0dd5e891b06bf8885ba14992d45b97ed9559cc3f8c6444e62866714c5896e6896a6c9cc628a65b559ec2acb5a1866c44d9318bf3045aaace68b))) (br 93 (k 7 13 0x9905ec650637a9613288a0c90939a5a8d6a6e841a5ea34457e8113149e825f8b76e95350e32a5aacc1b4690a96486c6a1aa73717e58d5349d6a6ea6f0d282a6a4a8885069ab71195ea83393052547ea658d27446524fca8a6b639b90958c5067f114961b23) (k 7 13 0x1112dca9a8692a230f066a42af5bd8d4b0d9216722de232723c9b91e8695326d3b9c855ce49b66d5b84a424ed25305112d64da82cdaf73750cb6a824dd4c245114db36a0ca67e4352954e1e14357a3f2954e96a3)))))
(br 91
(br 105
(br 110
(k 7 14 0x28a84a434d5d42ad7b4c9425889d434ab264bd9dce45899a5fc4451483436722f4a1a995365daca797e8cac220e7688d8c335594853d2fe9a32ec219645a7d5350672889633305fccd0943d21a68ab4a67228623230cd2c4a6a8a8ae5cca24258d3c82334a648453ac6c22c4952867a8cd0c999b24f4b98be779f8771958f3f93d276a29de1e59d3d335212c69e2557f1b)
(br 138 (k 7 13 0x2eccb2c2459965c8af55a6f4311a50d636b2d6559761636153cd1a1d8c4e51132d8b2094d1c525445392a4d932d5e435073b13ba0a224f91a58ccc444cbbab6e1b241c5850ac5112f5062fcd91589f26f3f2fe671b) (br 145 (br 47 (k 4 10 0xcba128fe2c6b50c9ea32cb26f3b26635aad1b) (br 61 (k 5 9 0x2c4ab254a30531ad7e4a4d99ea337523e2b0fe8f8299fc9f5ad275fd7c35996af) (br 26 (k 5 10 0x16517a94a235319a93d048da7c8dac462c990ad338d8d62bd765589327d9643) (k 7 15 0x43537306a3a861cf164c85699c6c4a9ac4990ebb12aab1264fb2c9d9535048d5583b02c6b26f4344576282b2a5258a23750b635e2c2b276b2b8e88a65338d92121d9651069b29114ed1fa086f43cbf47ea646d6246d3e13215a671b1ac4990ebb2ac4fb2c86191379fabe27e934ee9e2795e5fa3e27)))) (br 152 (br 61 (k 4 6 0x4dd3d1419e97f531073b143ba86b2ed071b) (k 7 15 0x15350d3b46c5656240a528897a9aa7b3f286b9ac6b5a765d4838de4ca9a37af2a64fd3d485439d8d61dd4354d3d6586f27c4fe663f9dd3d0a3998d6bf8d97c46d1a44535cd9434ed094d51fa091bb2911a9962271722e56234a6a94902888cb4ec58a5288c6cbe351654a48699b11364bd8d9434cd965d857a665dac4bd4d48697a66c467643)) (k 7 13 0x13da9ae6cb1652359658d0c1b327b9a6f1b03b5897e8cab290cec47d9642545a68aca428ca1f3f9d93bb9ad64eec65d49db2e9390435976838d97b24c7f2ed1f13dba94543d5eaf9074d2ea4fd5e2ed07bd2224a53747e9b93a19ec65a364867643d6f51c65956bdb373f5cd6b13f51e8763316159073b14320aea41c6cf769)))))
(br 101
(br 145 (k 6 12 0x43d4d16ca693a5d1275d85f1bc8f27e3627b411ed9b2361eb39e42a49d1ec9b24e1e43d3f46cce2e55e5db3421f1bb293f3d93e266bb49ea7211299f88f8da3e87) (br 140 (k 5 7 0x24e5d9459fd0c9fd4c39a76335216e93d27b454d42325e4f90d4b33) (br 135 (k 6 13 0x9312f484cd218b0a8b5b178398cab9cbd213354e335274314e4194aa1c6c2f5112362a4ed1108f2867a3b86f2bc8b2984641cbccd2354a142444e64ec9e57cbdbb33) (br 110 (br 141 (k 4 8 0x28699aa6a0cf4cd484398a29ce66419772f) (k 6 15 0xb9907270aaaac5bccdaca1373156b9c9c60c932fa3e4795f5f2ee5e1395649349ee65dcbd113351fa088b4fccc4f44f9993345d4c3795e4e9573b)) (k 5 10 0x8723617d151bc7b398106a54565e66ccd4357aac0e633c6caf2f846a0c63528f6b5)))))
(br 141
(br 93 (k 6 14 0xa1aac1bc7f52ad41bca1a673d1dc650cf3623847a0f5e2f53b4449ea5e90b64a1559af67d8fc3b740fe9096b65242bd282d96ac66c44b3cee9e2234f47c8c97a8737) (br 81 (k 6 13 0x8d2acbf0c19ad971fca74192f1379768d679998a48c2fa15333b0cd878c55586b3157e2a56b11099cf5624e8fa8891a4ca8427b4153c1f5593e5a89e93b415f85fa158d42646d9) (br 69 (k 6 10 0x1cc53a0c2dace9ba229dccc998de1ed7f730a51ee1f4310e3ca426693a4c8bd29d822349f52a2a9b) (br 63 (k 0 0 0x0) (br 65 (k 5 7 0x63c3597c6f0d9998d6539cc29ce69b17e2fd0f9994e5b) (k 7 14 0x55821dcd4326e665b54c4ce1e2673f53c5766619c3d37230692d93f0bc8f1bc9f63c6094a53c3d36633124d899aac332d9ac0665f1bd0f998a71dd5b0ce86919534cca70bd6f14b0f1bd36266ab0ccd66713a5091a2f5416ad290d71127e6e91a2fade37a5f7350e66375321bb112f4a109d150998890a5e94ec14d9cc398c60a74d9cc9f93ec7d0eea2e6539cc67c598a7b))))))
(br 145 (br 85 (br 146 (k 3 5 0x9dcfc88aa646a830f) (k 7 15 0x2bc54f56a3acf27283332ec51cb53655e99e2d3b126a795ead93f5d82fee66ca768d27a9dd046cd4e6654d412347b87d34b2a9a2e74da98f613f99dcd97595476ecbba0dd493a1ead9153751a2ed0f65d5b3d90fa9929c4dac57abe5197d62d5328ca991a9387a7f4312243d3f49caf28cbb66537436823750d597121a4bb28d0f49ea622a52e34309328526cdd4693f49c4c529adc3cf711)) (k 7 13 0xca8ad343651528a1f251379f847ea69bcfef6879ec87b0ebda675b2669fa1a9bcec3da824fc93d3cd11a28f1b265274b1a671fa98d14f54f9b8b49465acfd394855b49d33948dd4cd114961abb2d69dab62bef6c38af306664ce1e4853915f7b49c47a5286b05152669096add2768fa1a4ea95769b)) (k 7 14 0x22b2f12f4d5410deafa323ca35ba9898252b6452a2a4c5ba9ba33110776ea331f13a2bc6f5584f5025593aa51ed6a35ecd8b6814349d13d54942ab61dba3749c93d9793aa53063209ea354e6f3b1556ea828ca6ec3a4e234cd4dc8cc445165ed947e6743)))))
(br 94
(br 101
(br 135
(k 6 11 0x5cd0d1b26a69d3469a321a5529d09995d164cd43538f611999aa4c5559272f2460d2bed0d3b46f12b297324e5f2123429c8caad3b99b06b98ab91863a848d4993324da6cd)
(br 137
(k 6 12 0x1773f5dc112c74a53e50b748d11a2350e49c5dcfcf6b5053cfd2f4c64e0a51c90250c64c563aac47d8f232be5d8a1a96cfb1d292753148d3e31c3f27cbb9f89f2ee3ed3)
(br 151
(k 6 13 0x1564796b2ad8e23cb7330ab63a7eada4c999272716a8ca2ccb94b21d1147e66ad926bb16d4954da5d4c374b52acba22cbb4fd332ac9e66d0c2d53a5c9573b0b554af662a4f1b)
(br 102
(br 105 (k 5 15 0x1b526398ee2b8f6b790e4597c4f53c549bc4e9764dc7c0f691a751b449429f) (k 5 8 0x17254838b1d1b2ee46a1252929595052544543192663998eab))
(br 144 (k 6 14 0xdd46449e86499a6b9ab69da467b09cb4d5150c9c932713169a5f712a393d9489f91f55acd4c5a93b46da646e468cd94509ba252dd45a362246d274a1245a69f) (br 67 (br 179 (k 3 5 0x13e37b4cbb18b1b) (br 158 (k 5 8 0x8f638ce5d9169b1531ee7ea78a14f8ded32669da4b19) (br 186 (k 5 11 0x11b16d332ec8b129aaa9e92a62d354499cd44713236922c522a9aa5271) (br 193 (k 4 10 0xa791f31547a5ce57f2776122b112972518b1b) (br 200 (k 5 8 0x54c9aa62d35cd5b0d3466b3330aa699772309f6998b1b) (k 7 15 0x8dad45b245c32dac72378d4cca6a4a8d90469925a9ae6ad8bb91a7634cc58d8b7a7d3f99d6453d6d638da2d91b4891bc696a84a6654d7356d234ec62c6c4fa7f33acf2424a94a6b4b34d1b638b634d22d891b0aed35a8a9d6667bb12569ad698ae6ad94b2ee469d88cabf5999a37ad2a6b993f455a69891f2ee4613facd553147e66316379f)))))) (k 7 15 0xab34c69a665b0914c4b96989f5596a9d1ba559334fd1569d344993f47ea653da691a662a69196aa91ba5527292c64a7b4e7a4cc4f923a794f8fd2f3e48d1934c448b6a6d2f223748d0e63dad5231265db4f062465aaa4713148fb4eea27a8f1a74f27ece34c2d53a2da9a69d2eb26b)))))))
(br 105
(br 76 (k 7 15 0x15f1b27b2a69dafeb5cfc49876359764da77231339ba5244d8e9db744f89f448a209c5de4cda1523fa669f918b159d4b6ec6c9fa425d889c8cdd9cd0caaadab0a32ae848b743bc8c89588afb388131e2711242153444f65da768dac45d1ad3d4867e4fca22773f13f1b43e4725) (br 136 (br 56 (k 5 10 0x9f252a9a668d91b4de76bf1291128a8bea9988aa20ac463c4c8ca36cd) (br 51 (k 4 7 0x894e4593dac46b2528c952cd) (k 7 15 0x2c42253916562253232857e66a76272a6aad374a6267b0b13dace3582c9b27b5f99b1b02c9ec455899b431426c9523f07e2a6b124e8aafccd4ec93c4cf610a4956a22ac4cda18454f6b159c6b2fccd8d9248999a5893f4550f4ec9bc6c4e5634313955a6e94c4cf6530893653e2453922485589525d))) (k 7 15 0x14348cb14c422c915c9526cd344ee7f4113b22cab5c9226cd64bb10f558fe4197e4d9234f88d1125cd56b2144dda087f5d83fade1fcde87a6c588c515c8150afc87aac3642a258feb785b1fcde9f13a508febb3d8224b91b6aa150f46514428d04dd087ac4b54d9565d97e29a430bc6cdbc7f4f9ecba1ecce26c9f50443c7f4d97e4f976509ece31b)))
(br 137 (k 6 9 0x91a32bb1424586f3756a5fa6f2f1ba5088d285265ab04a998e5848cd449ac9d335d899aed17111629793f49cc53d85daa4999262d4d988a351eab) (br 85 (br 71 (k 6 11 0x112a919b1105899aa93148d0ce861525356d43356c526c439988d41c6c5da1e0b558abcbb2630f21cbf88899aa5431532703696c5335a669b3163723) (k 7 15 0x92a14639768796b0c75fe8e359767b50c6788c8c0ae7320cc74d89ba191a6281cd2287aa54310254a6c41a342e506c5428c550c22976458faa91a835977234cca1952939cc3324842a6d4313a45a1e5db145291687976a9298bda6c27c6f4dd0c429023e9625cb145d8e6a92e89b49c7b24f2f136629530f1bccf1b)) (br 73 (k 3 6 0x58c8c8d37466a853b) (br 145 (k 7 12 0x6e9fc2d4853f98ebf43c909424cd065f91a9f1212fcfec18bf998d66f0998d68f1ec99216da8727a14292a766f1828d8f6335891b9089d2859a1ad213347e23721174cd25846a6466c445494ac11ba468fe62c6d0ebb) (k 7 15 0x54c99215372742a527315436e8a9c9d435aa6e2fc9f8f70f282a597b8786f27d5b1fee6b189bdbc9fc187b5fa0c2fc8fc184ed99271986f306a6b9887a975317f273d93e7313b1edba5a87b51c9f588dd4dca5c3e4266d0d371b11a4196a4a61e6e90a4de22b98dd9d89da3e88b75370cd60c6497a3688ad48892c4e5114c4a55aa1d7733)))))))
(br 105 (br 76 (k 5 9 0x224b50491569a488f244a34a6922b69b42456add) (br 81 (k 5 11 0x6d26c890393d90f918da235123362ad10cd24cbe2249e578fe3353e8f8dc43e364da9c868dab5) (br 66 (k 5 11 0xab099a7ca78d8d65f09f24e723c9423b9a27b454194792e87ab6a1a891126691a6d) (br 51 (k 5 8 0x2ec3b1acc199a9b46c37852449766396a22a9b24da27b) (br 46 (k 5 12 0x2a46327c8d07ea1a4c4d8ee5f98e419564487716cbf20c7f469761ccbb1b4d1499227b) (k 7 15 0x1136e8da59d1315dac4d977430cd1bd366394e18d424fc6c1ce723483f8d69b3c98e4497609a9b24c6d234911e4893789c8d29b584892fc361489ca2a9b13ba2a2a9327da22450d1b448b756a7b1365d8ab21cbf0da9b0da44a7cc7244f653)))))) (k 7 14 0x6ed04af9533716a559bab4a6f3b1379dd0c6696a5f90f2658a49c4cb158e2a56d277274cd155d893a1e7b2649ba1a94aed3650d5d31d6d27f334550f51c8c6697e5a90f4a4a92d58a3053b43ca1142505ba5eca99b8a987b3536315276382358aa094287d3491c3460d744a4a946942cd2476d518dd11b553520ea7666d0ca919b275dc6c5153349d56638548de43e0c9aa72939ed6d5d93748d4713)))))))
(br 141
(br 135
(br 136
(br 106 (k 5 8 0x565551a4894a4acd14aaa83432dabe97a66acb19) (br 97 (k 7 13 0x17e97acf6d62467b14d350cbeaea6e97ab6a5aa29845594e4a94348d534bf0228781d291f32ede732da555454b63234b294649962967a1a5ca68a3256ce1374d4b4bd5892d5f56d2f48d2dd7e29ccf232b3adf3397aa434cb75892a37469ac4cb4c8996898324767548b12fd7b5d) (br 103 (k 6 12 0xb7464b1a764c54d4ed3f91a6c66d0ca19ec8b2922d71e3354d9f8b545a8caeb025499a50d3f918cdbba76464d12d65eb325ecb) (k 7 14 0x183136418f62fda6598d337c8c874bc6e9821f47b0f6d129cae952b55192f4587b699535ed652f6b2cbc97cec346b6998ff230f6a9a46979cd6665adc16aa323d6e4599663966a50b1d3d3f1ee46246cd2fd599d9379794324698a76d3132c558aacb6a9a1ec8b2ccab5face1535d534a76687b29cb314eab588b532cb34ce5ebd))))
(br 106 (k 7 13 0x51484d042cca530572d2ab284adc71282424cb30d6f7b0ccaa73b4fd4baaa42a09419ec64335435998e5f88d1fd46618cd50cc3bd8d153c9297a8d558a13445eaac6896aa332cc35bc8c8f97a658d132f4a27a66ceccb47c5baf63329) (br 148 (k 7 15 0x7f31c9dccc25e574fd966088999a9ea8ccba484694a691dc89b2cbd4c87325aa314639a2cae952668e6b3276ab24690b2c4b5462ad3b59a47a55b8c306951956659743ba12a9a7e9dc8c65a04335464595665adcc78cb3b91648e7fc1123a98d1318ee534ab9fecc918cd5b903a562ab22fa5bab252acc29566a3166c317a4ee3f532a697c4e32cf) (br 103 (br 157 (k 6 9 0x51d04408ae65c65ded568ca956b13d8cd645a8b1d0566a9adc0869b2acee1d9432e6a1aaeb75984caccc3bd9494867f23) (k 7 14 0x30d6b61c314b797ac458a87532d62129b30ccb91af458e7a9f868ad6b74665f590de619314955b8484097b91ab30909959916659569badcc597d345252d58d46204a5565862eed1aaeb1adc18c8d46556a559863f12a9d8caa953b1b145bcc55916352e9252eca96896dfd3fa9db43f858a6c71254e63389b4c92e1336354d3f1335b25c672dd5661decacd0e4741)) (k 4 7 0xc7166bdacea99fdab27654d67548e733)))))
(br 136 (br 106 (k 5 8 0x2e65f96b9bc9d4316a52aeab68ab1c4812857a66acb19) (br 103 (k 6 9 0x9398a5594337186629a2bf286dd145b6a7e5e9ba669474febb190c5a1a32137a2a72aeac76b93a5f2d) (br 97 (k 7 13 0x56d5759d47272a6a62dd08f2fe9a86a8abd8d16294d4c539514d1a1a4f370a3a5eb53764ebd8a9698b5628c534ca919ca323d7e50d454dd4db0d54344d3586de4ed6b9b9572aea2ccd5b54d7e54e4e2736d6957b3152797cb425c5da64a92aefe25d274f97e5b4bd3752d4ce5f19) (k 6 12 0x53a356b1ec2ecb32aa6ecfcbf1be76b113f46677532941ec6d3349769a8e5552d284bf49d66a991f4dd4722ccb54d7a9f18a939765ad335ecbca3a6e9794317ec52a49f8de65e8eb5b4d62ab)))) (br 106 (br 151 (k 6 15 0x4e6da5e8b4b26bb94a6099f6b2b3339e855d675ccbd99ad684d65654e62b1903195637cccc6ad2bb99e60dacc38cd549513d4563327) (k 4 5 0x296b98ab5cd7f272ae5168f19)) (k 6 9 0xbb19b532fa66daca6a7a6e8c550e764eccd5ea93470cb9392d6294b376871f18a30d6b5f96b18ac36e8ac9a2a5176bd4a63230cd124f6b3165a5ee6f2f))))
(br 137
(br 106
(br 154
(br 85 (br 49 (br 159 (k 2 2 0x2853b) (k 6 15 0x456d667aee33ec6a9a5e99c3d7319f192ba8aa5f2314d4c4c387d7c2cd3133d7e8789315c6b91c9c588c32b8d65399f37)) (k 6 12 0xa5a6e4e56b576468adf49b97c9ba2a8b266a11329e93a2d499275a25c8895e9335ad43195345f8ca1dc411947d4c89a1dc93445a216a7328c9daed122ccbd2fd428d)) (br 135 (k 7 13 0x50a3ecf54c870cf3d8b635a4c5c96a5f99e9188d2fd273b4bc146cf21c933d8b63594d9da5eb314d9da5e8b068ac28d55519194bf2d67622a9d24cb92cca75e87b8fb0c5794a48c5194a48b3d6a1243120491468cf28d42cb) (k 7 15 0x4e5214fd4b32e30ee652d27245a28d2966f12f2f89251ece45a769e85dc9d2f4fe464249fc8ebe17a88aed6b22d3b9b8344e3754e696b516651851ad6464f4b39ba84a59762ecbe176b54ccc39d84ccafa5d1c57d7caacbd374589da9651ccd42bf05097f478a8c757eee28eafd2cbb67a464ce5e2e688d9ca599699a849ccee7f19)))
(br 136 (k 6 11 0x5fa7e516675f2c222cbb30d7e5088d2fd572750c2a6ab33c5597ec3938d1a1cdc30cd193a7f230b593a7e5f4a55b450b368a5f6cb19) (br 148 (br 140 (k 5 9 0x17260af49d335754f42936b9eb1a66d14c699a5eaeb33) (k 7 15 0x1334dd232a645c3ca58733361e4ed5799a3430e1e5da6e919541ce1ec3ac6ab9579998caeade998e62fd23a59767131a23ec325ecb19ebb1865dc8d6a2ecaf48e6e1ec54d2f49a2c27d16c319ebb5f92f13d49a3e65b0d23878b08a5c16243d196689123b97ab5145910cf5797a659947906f4254baa96a3c8e4a3ac297a72a2a35572726e4f5555364743)) (br 157 (k 5 14 0x10f4dcaaaaeb2a72187594e62a9fc654302d4d19fa8f3955d0f57d314551a52d3f8c890c3e8723) (br 163 (k 5 10 0x2ae4cd574feaa8aa7b191158cd0d371462d4c36591949e962c6a5c6543296afa8693a355723) (br 166 (k 5 9 0x43d554dc2bcbb8498668c8c3453d91d0c4c543919c4afa867f) (br 145 (k 7 13 0x2eccb166635aa1e4e4992d54224539484c70d149ab62b8af0dcd6632ed572714b98a2a909c4abb12b590f98a2a5749d334d1df452d57b2db493b0b55456728d0cd57672aca1e8aa624e5314572e485a2aa8acabf5d30cd15ae7b4327293ab255e92a5abe50e5e9bada9f8c313ad18aa7b19) (k 6 14 0x5140df394f53132a9997f492e56b271c422c93b0cbb5f94226261afd575f0accce7b0f27aaad0d37272a193949e9216660ccd3faaa2a2aeaccccab9596b57b5c66693dae7b19))))))))
(br 136
(br 103 (k 7 11 0x4dc9ba8b631312ae6eb1cb49b97b2ce5ebb05fa6e7b56d6656d862d4dd25ca148d9659c3b18c39a7c1ce324497e68acd5625eb363d77270ee8c90d516ba26e869ecaee0c57556419669126e59af458e1d6a32ca118aab465375388c9ed8329da33f) (br 97 (br 147 (k 6 13 0x8f3f8f62798e69dac5e8f65b17e4fa5e264bf27ca92ced68b11615d4727ef24a45d4354519cb659d6c478fe8f8a8917954ce5ebb2e62d92e91b2c4dd1eab) (k 7 11 0x2728cb1d7b17b9c937b7abaa8853276a336ea8b3e7b8fb4c5966e9496b6392934d374668b572aea3863c7d2f6e85598ea291f472fd2f8c886af68b2deab2ee6f33063d5efe31d334f849d5d335f8b5cdd5b4ccabced5332ede63d6fb389731c55aeca8a8aa1cce5f2d)) (br 85 (k 7 11 0x23c5493f47a7c5487d47a3499cbc51c8d5a94e4be66cb093a2d226c94e25aaea7e892ba9fa04915a9ec4dd125994647869b1c8d2a4bb315321064a98a7b28c8f5a93331cd3539454cc34e7ea31a64bd359f9eda2b1) (br 82 (k 5 7 0x659165db1c4597e8f0f64bd7691a0428da25a94eb1) (br 79 (k 6 11 0x265a659926539ec4b90a4c84bb44992d54612d6896ad33d92659cec51a4e599ac3d93356c9bd7d169d88b4cca7498c754c8f65869ca4971cd66bd) (k 7 14 0x13f4cc374bfa9a4c94aa69bcec54d3249c8d4fd2d5ac8c31e7e9696631ed64a6672f09bb4cbb252a2abe9bd5c264a7699665dcb457e1a9a90298cfc5fccc6f9d82d5a299a8c549a299aee5e21a94ceca12fd55132dd49863ce45d9a3270d15db0eaecfc21d7651ad646b1))))))
(br 94
(k 7 11 0x2d4dd25e4e8f9275db2c659670f19543d96579661379aab252ad5762ed0f6189320cbf43cafb5cbc658a9b2cbb4798216abb43e5e28697aed3b9b94b19e8faecc71762d98e87cbc47a6e63b04167aba5cdd218b647e9687b2d8723)
(br 145
(br 88 (k 6 10 0xd114cb51469baa694ce433d4647b0c518ab4c9a25997628c3ba65872f0b9a7b294353731d865f96ac1) (br 85 (k 6 9 0x4dd291329aa533911ec3109519874d04ba872727b0f29a86cfd9ecb2ca27f351329ad3612d190fb593568d09689872f) (br 82 (k 5 9 0x86ad451926d115731d0f5190f978a6a1eb9434c76091e27a9723ea343d96c3) (br 97 (br 148 (k 5 8 0x63a6a69a4e47ce45d8bb9398e87b04938cea591f51a1ecb) (k 6 15 0x4353727297a1e90a7a8688fce50f435214f53b4b4931dc87b2e9a43d4db2a649c8c743e5e43d9735)) (k 5 8 0x9ca9abb52c9a902a6b2ca6a773704cb2cc1a6c3465a866667329)))))
(br 151 (br 181 (k 5 7 0x2cd5f32cab1565f8ab57d8c59d53519824a47759d7b65c3c1cd96558b6b196727) (k 7 15 0x2fab68ab1748f265ba464bf96cd44c95647a1aa5156b127296d94a2a7296ca42d849b2e1e32d3b5197b49d76c315e43c87ced46bdab65d8a32ed272e8bb33919388a343cf6232a34ed0f49f46428932ed82d115e51851decf6ad97651d35428dd4653747887cd54d4a59709)) (k 6 11 0x51ca6986938934ee865db0451c4f54cbeacf6b5d543938973763e04fa5dad1f1673b18b4d87b2ca3a6e4b48f32e4f39))))))
(br 105
(k 7 15 0xa928d3b2dc27f2931e465ed3f2cd5350d232a6919ec8b246cb5b86894e5a97eb115594d6493162999d868952cd28c2d4f65186b4cac55648d675d424a7b919299dafc508e240952cd2462da7616a7b55ac57a5ecab26d771375edbaa6d4c4cd572314658d0cac95358af65fced8711)
(br 145
(br 97
(br 99 (k 4 7 0x49a3e7b2968fd0c4f526a5a672714688a6cab) (br 89 (k 5 10 0x17e7f16c731aca1a233b1aa4f5834b25e2652d4a50d3567a35512cb13a86a6c35936ab) (br 39 (k 6 9 0x2aecb4952f29a92a5f0d14a51b54ab2ba938cf47d334d93d6acf65591fa5d4c33d963d8d632ccf3f8cb52e6767) (k 6 15 0xc5a3ea59ed4f2ac33d2766d8b358a3658931acf64cd560b739946a5a4e6b50c7b2aea61969354f1e1ec5b152abbda762714f2a543519365586799c971cef62674f156bf4f6ce3b))))
(br 106 (br 85 (k 7 13 0x3349727aa7d75310fa448895093268a34988e61accf4ceba4ba2a2fcd146cd463d3aa996656d7b50c776dd5327acba878f0ee5b12e35acd2131c9c578e651827e24a7d75314888d3c8bf28cb91e542445a2b7) (k 7 14 0x12f5fd431423b97e68adca1a7a224fe2bc77444d68f9ec6796ed58b699cec8fa6616c732bc7767d2c4d4b7358995353d4a53108d4d4b7c193294a9b6b3d88d2ae90a7aa6cd42bd0c9fb3c266b36896ab79d88d33e96a30af3da66224532d93da58999d94b14d3b26546931292252e1accd5785a98d46639260ee2ea24a1598b319aa15e8498ae379fd275c8af2e4a12cd6ecb)) (br 92 (k 0 0 0x0) (br 78 (k 0 0 0x0) (br 94 (k 5 8 0xcb2b68fa6625a522fd2f2c4ad9ed564bcc74a59711) (br 103 (k 7 14 0x97adccb302659b3250da5052566c4450d6ea6a4a8888926d3d485960ecb718d477d1494c53d978cb28e8692a23b518bc7af659acfa7068a132f5b941659465064a4be2258e6450557928a52354165892a8d82525314b54d4ee232918256e4a27ab3978a690a51cbd25558a0cbcb9a8c9b4853d65c3424a731fd3694a965ad2f50dab62c97a875b52d4614693d0d2f4955753) (k 6 10 0x1535bca43598b4ee52b32948f0b366b2c9f86b365661dca6decb3be88d948a6d6c4315cbfa9ea4ccc93a99594c4911a23d94642b34bf58aacc7)))))))
(br 103
(br 161 (k 6 12 0x46596a3484b12966a8d5558b2a9b955ad412c659a42a6aac44a32d52d692a7b4565cbc2a6c32ce5f3b116bd8a9315195592f9d8ab4d849706aca8ca29572f6599b11) (br 169 (k 4 6 0x4a54d0bdbe94a36f7f49ab32f) (br 173 (k 4 5 0x17724b2f5045056b97ced11) (k 7 15 0x465214f4928c3bb86ad757d374bdb5ca45acf35f12794d642429ecd4c557e534d093df54d4f6525ed044c549848c36ed7358ed6526821dcb392cbca5a7a5ad4158d4d24e5e908ab252889aa8b3463b22297cfd4616cd1d5d6b0a39a97e5e96a55b554d05ee8efab594a49ab32f25f1111288a1b8f15924c55a2e5e4be237b6185e8a16a92f3661a2a48d55b2d673b))))
(br 97 (br 148 (k 6 10 0x1964d537536d6bba5f111192dd354c5164bd598893525e576b31159cec2ad8b8893523293a5eacc467753135b9967659274d6774b) (br 136 (k 7 13 0x6ad4d2f651e6c638a9458b76b0d641a5e59aac22ef62798e59a6c4bcb1bd8a34bd56534992a4bd2d459c4eab16251a5eb39eed64dd0c4db2655a9a087534d76b11fb5a0cb362c939529b2ae67531495165e22a98cbe864cd46cb12e26e6ac7d334c5195193713cb354cab5156228b274dd4d4c519ac89ba92a9d5493a86b6d1450d569bcb65f3b) (k 6 12 0xbd55cbb8b350e5ea6b2c2872f65d051f54c18e86d2d6797af61328b16c44972ab5e88acbd4d65a3ea0ccc4dd435ae2aa692155662234b92964ba2a9ec654312e4c98250e2b2722a93ade5f3b))) (br 101 (k 7 15 0x4bc97ccc9325f3b24e28e6a8889328c28d2743213735ac2f526c187f6315d5b111598b92cd262bccd3b0815392663978971ac348f24493250a341ad5d4c6766355b54998284cd275673397a6a25f3b1333765e6b266496b654b36222632f2764657397c4686b7) (k 6 13 0x2dc2a6a2a520dabe9b22d6e439cc0c4236a6979cd6eab31c093b9a228b1ae5e094a1a9326b8321ee72f47e9628d4d046dcd272f12fbd8ba86ade7616f114bc97ced56d5)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3.main
