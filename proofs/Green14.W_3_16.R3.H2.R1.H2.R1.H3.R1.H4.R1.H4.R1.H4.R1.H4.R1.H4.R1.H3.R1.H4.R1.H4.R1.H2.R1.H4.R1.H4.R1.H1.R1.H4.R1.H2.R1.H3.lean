import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x420040002000000000000000000000000, 0x209ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x400020040010000000000000000000000000, 0x8249ffb2400000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 143
(br 141
(br 99
(br 169 (k 5 13 0x12d1fa7534e10901c6aae9f97c9ed9ccd27a9fdf4a0abf8f1364393f7edac9fa7ac915a2f4fb35) (k 7 14 0x1012fa64d9493aaa9ea97290b733565abd04abac64f96b350b9252d1324d90a3092530193941c49a72dca5b692142484ca5fa58d6d2d66b6b27e9ea320d993b2e53eda66a136ba09279ae3c29284d1460c85159b95b16a404bb2d56ebe993459485ed254d958a7e4ccd60c4266e4d90ab724e90a9e84e3ca7b02c5ada66a12c1dae826449f2d66b5f))
(br 91
(br 151 (k 6 12 0xbb8ada68cb599416ec2413a5da5c40726959fece40eaeaf95f55e974532ec9826e4dab4aecee9ad65a99356cfecfaaf4f) (br 181 (k 5 10 0x14919b6526a4053593937849744dec647121525661d8eeb3a5651d3cb5) (br 175 (k 5 10 0x12b4d460e8aa7ac67f17140e8aa6945a0a6e9ac9c5065694a4f6f0a6983374d54b81a5757) (br 199 (k 4 6 0x49c9ea3377127a5ab6a7d0535) (br 205 (k 4 10 0x4dc6169aa2a32b8cf5494d41deae95d054f) (br 211 (k 4 6 0x4dd272dead983abd0493ca54f) (k 7 15 0x55d275bd5b4dd6332e9bc0c9ba6a94d9cb396b2b26e9f15b55d4da29199aa7a49d2ba09359bddd4f26e9ea124f5714ad194064e56d094ad6f52d499494549e6aa7f2c4b577ab92e4064e9aa52a7efcad927a5a569ba9fb3)))))))
(br 83 (k 7 13 0x584b124f01232264c984ada58c847eabe2bec1ca5019386092280d16da525018985f8a2a51c4b11bac92449384d9c58a0248458a434964901659096e9d44b64260a828088cc84712c541848a54d57d426da254c1406265f152589192a58264a4e898ad464dd32612cd) (k 7 15 0x59ccda6912d78c088f4d3d967b49538aab69fd5cb3b0e6599a2d8e6870daba935af94556f07272c6a7ade9f8c1b44d3b38c95bca2a42a0aee9fa27355b66e4fd375349ba9b5f504a0cd4afe3ca6a83839393522ac943a7c3b906345124a9664dcd15c9a62d7670ae43d5d27152751124ea1254b357e97))))
(br 126
(br 78
(k 7 15 0x12946509212a90a58ca5228db184a444a5092457229452c65926ca7a56d841748caf29e9bb234d5b2122dd46593510dd94a3a84ac44fcb3534a515add5c8dd588b92b532294a7a56dd2fd1964c841355bcbec729cbf18e4914e1094a1ca5252d4940ca2909224dadd3b5c8c7589272f55331)
(br 99
(br 108 (k 5 9 0x25a94dac9ea1296a522e5578cc8c589baa532496a2f35) (br 88 (k 5 8 0x11d484c1325091615cca42e54a5ba462e65a5aa6b31) (k 7 15 0xa4a3284ac228a62b92462e94a5bb0425c9f5bafa9ab443054ac91315ca1260992a70c1324d1b78d1288c93e92144e2e23298ae5093043eb254e611352de62608b78ca12649a26b192689d45c88ca132368a62bb)))
(br 92 (k 7 14 0x2762fa066c8fe5da5d6717647c9c9894a304b16c9924ac412b5baa72ce53a4e4653149ca529e0669946197674bafcb293b58cbb909b3171092125692a2098379269213065221521306ca12e699fd03308d65394b49ca340d62b7) (br 148 (k 6 10 0x2c414aa748c9360a12cb0a7b594a91a6ad90b356ccb29cbf8c89dcfca548692c90b748c9360992304a56c8b723c9729d62dd) (br 71 (br 169 (k 4 7 0xaf0d92ed5e9715e81a1c9f1626ca4317) (br 176 (k 3 5 0x1194c4d12c4ad) (k 7 15 0x169544992628ea5658d2b9ea969fc2468d24c927a9694ad91b2648ad848bbb45518c89fc658298d14909499891942531a2e9c98a92264c1364c9a2a6b991324896260a42649b21ccc128c64aeca73668b8b1a26e95a464952f4a52b68b7d))) (k 7 13 0x10327da74fcbb52c9745c245a24c85db45525e8912a59214f194c5823248497f234d5b221c97182a70cb8cc5d273986cafc498d626abcb707368aec48ac260a62a71d85da1d5749d17192bf192b7248d13049194a9ab6460b24af45))))))
(br 151
(br 129 (k 7 14 0x1bab126469b44c13657d262a09a26c9414c4d947d144789353123326a25496e324d92dd41afa6a2bca72dc762da5bc24c9364933708d2a4d384945425b2609cc3761226295424dd64941585096ca746ca5a2a612608b734d4947662b90c95b8c9366a2af8bbaa73125da729) (br 105 (k 6 12 0x2fcb92de54e8aa8a5a9089f2be964a54527721c3a9c485875390a3dd9c24284cad4e2fa9aa9cc629ecf570bbd152195b1e4f96fb3adc54c7390a5b17) (br 165 (k 6 13 0x871a2b729c544c9464b7479192a4b34eabc2dd5e23d2b5fd4e4314e4f26e2bcb74e9725b0eedba2e9b9cc2755224d6ba889d5ba329715223c9d1949f2d56ebb) (k 7 13 0x356c9a3d372429d3262dae48b854d150995a8c45ebe5155264ca35b8b7276a9a47456acb59cca3a889b9fc8d26f6d2de42545774756d2de5a2ce8b8a395d1495d844c549a2a5a908b7534dc4ae1254e429dababc45ea23193745ebe4b56e549310ad305655392e5bd152dab8b9d15094670ebb))))
(br 101
(br 171 (k 7 15 0x294872a49ba9c21d3a53adc13a5f4bf5cac31913a5ca6ea923b2e05bada971713b035ba5c0b93253a4c91ab721c5ba3c5ad6e37a5c47a9e067f05cdad5f81acea5c9c5c94e45d5f48d7e2073548f6eb1a6ea32c2504a0a6a9da9913056a5d4c4f49d1e54e6eaf) (br 181 (br 81 (k 0 0 0x0) (k 7 15 0x1294ddb2908ff2704309d67cfe5b5987616acff0cc6a5adc5b92f6f043acd8f2d4ff632cebf54c9392729d3a243279b9279489d29d37a592714ea5d7ede5dda74dca75bea624f9367d876ac5b54f965bd53d19295f53726f4bb3abc5791e544af4b8479fcb90fe5aa756e3654f03)) (br 186 (k 5 7 0xb094db1abd8726a4d69b032325b9534b15ba6b1eb1a965867727) (k 7 15 0x4dc399674dcb7b1b56cf95157cb7585632db2d427265870eaf094c64b7b08e6464a951d2c326a2af96e9a97d32453adc324e298cd6c30307faf961b194d0e75fad89f2de9658c7352da30a7598af4fe4e77271532ce5bd8d875785bd847328e964b5351929ad8606584b0d7dd772dbf6cc81e9d9b63ca2dde4f891674dcb7b18971cca3a593525a9ad860656d8f58d4b2ced1cee4f7f))))
(br 96
(br 171 (k 6 13 0x29eb748c5192e8ba5681864c5d2b4fe8a8f16e64d84192af29d1f53192918c940d6f3712740d6eb92a6af92726c2e96b5f6fd67546d6d095f1d62e1fc96c04b15b9199192146592c7) (br 84 (k 0 0 0x0) (br 181 (k 6 12 0xd93246396e49194b49cc63a639916f8b16eb927e98a033754c29c7747a6e569366892e5c85cb44c95b86cb4496ae4ad26e95c058f61) (br 186 (k 5 8 0x4694d93a32a509f2bda26ea4c689728ca02668995a4b9a6add23) (br 191 (k 6 10 0x639925ccc56936449d4a4996f4125b01096ae4ad334d1528d12e501464cd5b84b96ed14988ca259361) (br 196 (k 6 11 0x648b45b8c9639245be2d99202651cca095abcada98d14af8c9a88f753202b90689eca35292626c80a7ad13356e2259361) (k 7 14 0x52ca725d034652719a1fd274649b648a7498de91a3c514c719361a89365b51a8ca8c2c499406f2b49925c894b4481ae51929ccd326c2b711a4d8c78c8c727e4e1fcaf2eca597727173035be9c90ad26ca020cd47946a524c80a3266adc44b26c39d246499924d91a1fc9b236be5a4c92e5035b931484b99381ee4eb6a32a524c689728c94e66adc465124db26c393)))))))
(br 91
(br 176
(k 6 11 0x322a4a8a425499bb4484ab4b18b631d2e51a964850969ae49dac70128a98a6aa796a45567b28b9405193262e456bebbd5d29)
(br 148
(k 0 0 0x0)
(br 181
(k 7 13 0x3b96681864c0d2d4aeae544992a5413450132dbcb7e2c58d2152d276894e56b1eb3967370fe90aaea58b7a5b2b51a06b90f2525622c855cfe5db45014c89acc54925b2124f015c84d69b2149d9261468a5651356c9ac65ddbe12c7)
(br 186 (k 6 13 0xa8ae2b4a42d15253104c962ad63c24b19214264ea5ae4b1c044d6e681a56a5884a9ed3aca5ab1c9a96ab2e8c5ac0f0628b2b40c77bb9312a52b8b9194064757) (br 191 (k 6 11 0x2575f5059b22ea0e0d770b8cc4dd56e8a9ba83652d4a2ade9bc8c4cad2a4a6229693cc5695257252592344ad26e12516034d) (br 196 (k 7 14 0x109404c92022b4dd4057dabb329d149544992a54134501b7a5a651034ee2c3754d648c9848bb688d1425534528a96a969394f45d7757d232469aa4ec922eddabae464a625c96384a9296a024b42ea9f414d56528a8aa5b1708e514bab2d7c96c8eaec7) (br 201 (k 7 11 0x4d4a5d7c8ac8ca2a2aa0a969ea5b17232849926891e505729bc0cb2a2e91d9c4f54937612989315253d242dd6494924298a12a4b1c84a9337192b4a1296d15a25a54980884b1d4b49c52e2eb3b4d734d) (br 206 (k 6 9 0x2923268a8f27a9aa8a9d145af9198b92d91b1ca2a9693a5ab9247371724c57184932b490940d2da4884b1c9d5144dae642516034d) (br 211 (k 6 11 0x53d1760d2313db9a564de47b12bec1a2e91a6493a9eb2aee95abe8ba46ad28a9bad2346125c93d648a2b2463c24b9989b9614b590a922e6034d) (br 216 (k 6 12 0x28b3b48c2e642aeaa284a5b6328a2e6c695c9c9bc0c98aca5a95f5954f6ad91b186ea635fb996f2e6565cd2b8b88ccac5cc0c77bb8a4a134540d154b64757) (k 7 12 0x17d4dd4f25b232ca295153762e4d565bb8b5af880cdd2d91a648b919b2a9e5a937918b52df23b998353d2337ab44f54937612989314f4818e349292dd649491baada936f62d7d212a0a93372f2c8d15a255531325692bb09137212c6b7d25722e549132a4d8e034d)))))))))))
(k 6 12 0xc72fc44951226d226569bcc0434e026ea82b92f25ccc45aca54d52363880a655ed114a4d9a615340c9fafa942946f47e3c939a757cb56391aa8dacafc8ede4997f09)))))))
(br 139
(br 128
(br 141 (k 7 14 0x4f4b4cbd2148c4bd6e4794e3357e2ff3a25c8f2ff1e4bd39c093e930c13768aa094f9c85fc9e7a2de5e9093991b2c4f44564e69df5a12a58f2e853d658f2592650c47c9c8d2a54a50e46d909ba7c8f2fd2f15269d9e7aa0a42bd) (br 156 (k 7 11 0xab8d3b9a4cb78e6b1a96518b728c9969cecc719a55847ab45395a2754a992c431e464996ec16e97eaf052a9c5594edd2e5825490d14a5397f754f4af5194d4d51548c4794e5594add2a532d911e0af5729d6f4b8b63995716eb0dbd5e172b7d5ca95193557c9aabe96cb) (br 138 (k 5 8 0x53c9f2bc63ab42e553a1aaeb0b049b98e57adc93adea6aae5189d2ad5ecb) (br 147 (k 7 12 0xaf1dc0e20cd5d21a2a7698a7ac111eb797227c732268f0b94bafc5babec2cb0b747b3ea79235fc91d3d3e16edd5dd3148d5f4327aa29826e90d172c14c526305313756e1735b514dd4c66a2f447982d92a4b91c49ec654b2f) (k 7 12 0x49a7657adcabb042bd5d546c625698d15532e6ae69d0c2a25191ed92f5761525cd16af2f09097e2b9722dd1e9716c6728aafabb2c486864ad826cda163d7d4d65e152a8a1a8c95f2f504a2973354f5974b)))))
(br 108
(br 140 (k 6 10 0x24252a83390c9a8acb2f093324a55390d4a9a25cb049589eb44b99194a64bf425e4eab94648d5e4d606cb) (br 134 (k 5 9 0x1231b32c3248d50d8254962acce493ab296a4751) (br 110 (k 7 14 0x13d5297238d847ea364cac491926468b9a1b044bd3723ccb46d4a1d45f5b53d59e6b411434ad3d4554193a7691a6e13b93cf4a2d0448cd5fa24e46b04fd9c8c1345975908d4dc4deb2a295f5cd0d822bd965be3721) (br 92 (k 6 9 0x2f3451233512260cb434e3649d9697983215a464e3665a5e9dace5352d60d04afaca5a54d48cc1bca2b39) (br 74 (k 6 10 0x2de9bd34a6d45852869bc85151fa29491a6b0b411436096224cab9fb45a88c11a24898377182852a248b1eb22569bd66833d1a21ed15498d1529936d) (k 7 14 0x12620ab264a475124452d048d82f8eb934ed675293d9a86d1d4791fa7d047c6ccb52a1452a34910caa929a9ea5ac1ac85365a93d6447a4c9ec8c9ecd6a24b47d2148d33abea5ac12c642d126a4de42536a22447d19291d14344bf24636a899660d64b0982a8ce67a89))))))
(br 138 (br 152 (k 6 10 0x2beb92a463972224b9b0b04529824485892681add72548b937593390dd34cd12e6c264a6e326a74308d8195e2e64ecb) (br 104 (k 6 14 0x1fd5b236ab99643134571ac2a56eb12eca6aae9e8b993a76934d4a9a9aa1d444c92d4dd355cad25e569a8d8460aaab096154e869b99721) (k 7 15 0x585554dc639844f6b25495ab097249d3b4ddba2e657a5a9d99a7f19aa31ba66d5c5b94ec79cb0417256d853d9cac49e95ab0d4460ada08f31eb2919265bb04916e8fa55ca1a733b2f439946cb5cc8444ae29e972196dd90aa2c9))) (br 158 (br 104 (k 5 10 0x304973746095a2c99254913510ea5bcc497c641536da8a3a5293f4b662b1) (k 7 15 0x254adac96ea72b2a29628924c26cb76eaec1cab2448d214a5ba473922563312a45f893538a32dc29dba868d3448fb39565512fd5e2753165a76c90991a42da6f592a58341139a291e55a1a3f4a8a64913253a304b74e58e31d7719)) (br 93 (k 7 15 0x4f25e7f5fd3f40cb6a1a98cb4bd0fd6895a0af4554c56aac9d11ec7ab8c950491b447ec66065e89bb45614e49c953314365b5108f6be5a3b9268197acfabe67d3e1fad12b55f790bd9099255d2f9884cab291b450d225391829796e9ccc4ab97b212c4a9326a36f27e98ab22dd59a0a32344894e49b94e66b049c96eb12a6a365) (k 5 9 0x9ca6a649533126289123325357e8a95bb444e4bf91a6a5bab49ca8268a470d))))))
(br 107
(br 128
(br 151 (k 7 14 0x464bac9c8649c9fc9927b7a5c2e49d27cc1939965bdec5b0b94650d4bd2c1ec8f32c4324ca793ade7314e49d192f4934c91e5baec8c8434c68c91a5bded9f5db26b793e43696a30a72ed5b48e4e518a748cbb53e3232d6f1b) (k 7 14 0x2a663c8c91c6d3b23690a776f2fc2a67f6ac5bd6cbdaa6b5dbe36c195734e774f0b7aba76a5a2665d7c608feb78de30557af8c150d3e57cf60933950d1e5f8934b56e1fcc7a3c9f6589f2fc5fdacb72d78f32c63e7acb9765fa73238dc9c45491b652d4ed8251891a5b272de918ff438d96f37))
(br 138
(br 101 (k 4 7 0x2da93b052129e93c650911952972d9) (br 141 (k 7 15 0x2533f53ca0cdc9aa6e939570c15db56ad94f3f5bc94a334f3a9775bd274df26466fa55d3753d6f6b09cac571304fed5937ad8b1304b75dc8ca1a6a5b841b4236b64beaf64e2fa5ba3c9aa4ebf5beaf83) (k 7 13 0x1612acbedbc91cfc9da474f096cd5239faf61d8d14fcdc5c8a548e6e27f2b44c94a42639732717252cdec258d23162c74dcb9abb04a78485b244aa2d12b2a0ae5834d0b93756210add4f53126e94a24b9465833917a9692755c90d349bce4afd0f264a521464a197b09346a21728c983391a7439dab44dd4613b27d0a969263bc9cfe585294dd76699230b9aba9a9ccde06b7)))
(br 108
(br 151 (k 6 12 0x1acbb066a724e5261a4254950cfdbea325d2ae69a4e29cbf2c4ab218d629cab5d9bc9e84cb4e422ee268689993889306329313a9ba361464cb4e428ca946ea92a8a7a8ccd432e4e51a7e5da3723) (br 101 (k 5 6 0x5bc91d3d5f23691cdc29c933f93e69d5f27d1f27) (br 126 (k 5 8 0x9fc6d3b25b1346489d7c68a7a89a32466be9dc9c5ad778da6b4f) (br 141 (k 7 15 0x252919fd6f56c5beeec79654f5354a475a996591cfc96ade60d232f96f248bb52d6f3a94f4fd6fb3d5c4da465653f48e864fd3d9acdc4d53f09d6f53f7e5f8dd304de295354f86f27f6627cbfd385fefda727f3664d6711eb793f83c784f9fd5b2ee4727) (br 96 (k 6 10 0x49b74d10856ea5ab918e949439e9a25cc8c93a4694c4c499274dcde2e8a8ac290c9d374ae9a91c349fa864f6722e6af19) (br 81 (k 6 15 0x2333b4ad1350d8f5fd2360d775bc90a32a1a4689d7cafaa24b51348e873722691919486735721b4d) (k 3 5 0x1511c4b148541)))))))
(br 148 (br 151 (k 6 12 0x24e69886359766f09f4fe867ea325d92b4fd6727da611e5fcfc7727e4e93051a4c8929ce2dd9761a25eb4c65c9cfd9086597a4fae4912c53a9ba94939768d996b7) (k 7 14 0x40cc75bda766c305af3fced2318e91a3c9db36cf839d0d1b91a7c48e36989fabf24e48d27a193b48e7212719305097e8b12ef0354d2360565526373f27a4c5fa4ed039c99623284bf52321a9ece5439fd7c5c922272b94492327e93609a227265a3691ae45ca24914e89dd0c96ce51b58d3c4ee865ba062a3039c95340d9737)) (br 158 (k 7 14 0x93a6a8ed445ed045ea444d5325196e0ccb756ac42b4b758cc4505331915a86832d4e95194dd2b6729885b58e324c5194488f498819273950562c11034c9822655a16e56c248ea65624bcc14494544d0d4993ed1) (br 168 (k 6 15 0x7e95ad110d4d92a4b9325196ec125e4fc5f1fd5f53cbf4be46212ad272b4b04de9a88f4356eb118239a1a0fe51a3d0d58a4c2468ece499425628ca741bcb760a125a499525411372142562a7) (k 6 10 0x12344d375bd675fd5f11e5babeb7c9c9ca9244932505315c85bc8531505a20ee932f6132f2364865eb5a4e44ebf3f)))))))
(br 151
(br 91
(br 128 (k 6 8 0x935cc5dd24a7891b464f2d24e51cec48d196893aaf24291aae252af4ee4e49e36dd04c923b791e7f9395b5bc9329c7f8d8992a55ecb) (br 148 (k 7 13 0x20657a945ccc4275215ca5c989820a9868ea84c0cb114e9b91e7f2071b59b2452ad249d3bad966988d32bc3064ea59a77326260a8d262553130576d10d31fc972ed263b8c92649d2c55e2bca734d279d9213f69215a931dcb128b498db742367f1af1ab99262a54ecb) (k 6 12 0x6ea4d494b46ea8a4654e9b860a9e1a304ca4c50958858c2491325194ecf45d8fe4994e4653a48519b089d248ca0cabb2768a2753d29d2d9bd44b9)))
(br 95 (br 128 (k 5 10 0x3993f2715b4c52327e4ecb17247d5cab9225c962ad0b9aba8c898a9a7a8a56d23939631b) (br 102 (k 0 0 0x0) (k 7 15 0x2a48d8e2c93449e857a36c94795ab109721d722b5622955223ca3688a71bc936588da3cfd07b53a8d932914553eceab8b348caf9ec2b1b64e2141d5381cd663d8d13694d57c9c3dd5c69ddc434ba9aa5d1e4f5492e2a8a8319236d129294ae5fa2376924ea8d3425c9f93a375b15f2365a760cf5712144922a71269aa4615a5d46d9))) (br 87 (br 128 (k 7 14 0xdd29cad26463d824a966538d129ce22ccf63355a48d96176772cd1f271a15f64295a5293854a7293a958f899372a293c86d64b5395353791dbc54535909294364e8cd2c2323b63c4f4ad3a9b8919dc3b4ad1f57) (br 148 (k 7 14 0x12753c688c16ec74b79769bc25191a221add36519609fa518d965865a9c425135390e93a6e7f2ef6632cdd364d1d09bc60e4e3b92e9b89d2c4774dcd64dcfe244c1365194349d53976a5166374b359d0e364dd53919304fd4b89fa62609323291ed134e4e930479470d4648e983315387f50d273f5ba2c4a368853c9d96c9) (br 108 (k 7 14 0x49c1f6c28c9a286eac939669321a466a2a71824c9fabb0d1909094d62654cab8ca1b972dab0a3286e3455cd389a1295a4e86e0c1ba6899cbb89a324661a95a473d08f9e9a212a5da9ccb27a84b74d189a56375770e36d4ecaac9cd190921345099183464f21585695261b6f) (k 7 13 0x28ccb3f54ec921248a82992a519119649bac13449ca92a0a42146ab585534dd0d688654354eb110d689ba568ad25458b747e90a56a6e47b46a2344dd59cad139479569bd472e3771a3452d4252b49d2143706344ad08f4dda25694f51b7847a6e86b449511a699fadd2b6cabb)))) (k 7 15 0x324515713f58248ac284a82326633d2c4588ca39957486de4ea8b51122a2a422f4a512dba29493658d31827ececcb2630364ca4479774c5966e973012028c8fd0b669976304fd3388f3f4cb1993f5eed77d237674ec9ea3351af90143484cf48927a44e4d3b544da4049ea824492b0912b212031b25290c3532d9))))
(br 95
(br 147 (k 7 14 0xb129cb912d5c93b1523a9cca5011920bc9090c689ac4b9127f94929498c92a54e23c9356c974c52327e0248c6d0ac36edd5f2bdb21b4af48d3b8ab2c9ea021edb723db24e5795bd4127eb1ca468aae9ac5501af814f5f6cd3515cd93d3449cac5019189ed6c6cd349ec57071b1434e6529ea028a85aca51540491a2aa92e596123014259aad13d6496268848a83190dad12bf3d2e5b2fd) (k 6 11 0xabaeed929c9cc5491a73290b1ad8fe2445d1c5264b88528c755accd53aae29c438af5b48c94acb5fb3c6c2c5924252324719122b96c895b653d24da2fd1a6ad))
(br 91
(br 99
(k 7 14 0x14b4ad3b27a1a2af8a97680d34428eea495ea5a562be469dce458976fd13f1b2361f64e21692b9845656919fc9196243578b14dd159dd7c06b9bc54bb2c50a23c6b1fc808ae454ff5f202bb04f17c8fb7901afac4ee07f2ee6f5f2d8454fe2b8d6d14049d2023593aad57d5c55d191acb12bd2d12d5c962a49929ccde2a2c5199e891cb5732bd494ee52214af2453a2ae55e4e7725a5b5248aa3291abe034f)
(br 167
(k 7 14 0x31e63cee8ea5691d5c8aa52359634b2f64a6564fabc5262a4ea031b0549669cd45622bcb119669a4da715e96e0c4996248c8e52257571a269cb4af166bdb2c4ae5a57997b3257a72fa8de6c4ea6ebea378f25aabc8d5f8a8935cd2d2bc57b74cb57c4fc8e0327)
(br 171 (br 87 (k 5 10 0x5bda30ed2b51447a7423cb14f5012ed7b3b901276ce4f65737) (k 7 15 0x3fa74b92831b0cb24d034e9728d8ef5f0fe32cc61d96f13cd33ba5681a3c8aa021060f94e1da148d83fb4546339767740ccbb780ee7f46c6725d03b7c553d4047e5bd232f83b87695a7693a07151498aa061dd2b40cfebb23a4ecf41bcef01af82d4ad5d9dc3b4ac9714e5dc0d1f37)) (br 175 (k 7 13 0x4e427d454e4cbb190159f26bdabc5ed5ee7a92cfb26b1aed03101216924560665c6c9d95e8196a0fe5d9a6934ed031baaf9c98d2d54522aaf17703a68dd345fa8d82653d3f91e9d152a71234c535375613fa37012bd9727) (br 179 (k 6 11 0x25a65a06c7a776f123949768092d24d0332d9b63c80ceedf27065a74c7a9c6e9a70193923525734b4935da7c4849bb0509325ba4a4a6cdda240596af) (br 183 (br 155 (k 6 9 0x13d176bbd2429abb68cb4b1a973b0d12b6f64571e344ad4fa56af29a48e3694c0c40cfe35af6909612b53d4e94ecb) (k 6 15 0x9f40c3baee57a07a35cdaf5fc6595e2bd2d32ca75dd3ed1863236659dca7c7d0c80a2b2b07748d9b19d6346c636594596af68193ebbd6c59a0627d034aefe53929514ef3b)) (br 187 (k 5 9 0x33e14e8088f4e9779f93a7c4eccb40e4f7f0ee0eebb479452748fc18c78ef4322b4d32e6eaf) (k 7 12 0x3bae64999681c9c2973b53b362e51b58f1e479151033fca50129cbb13a53a029de3e6e236809773791a7c95a969d8374cbb0a3c9dc371e0c95db74a6891aec3ba1b44cb17691e7e6eaf06ba594e40d764550da8a020912d5635115b3746f2bed63f539919032be77292d68ca47011295854dc6922bdc564f7f))))))))
(br 99
(br 155
(br 141 (k 6 12 0x9cd7d274d6b65395b5fc9fc1b645ed276cd942f612968a7a4a731513e1274d5b3594e5499fa9f3d08a8e2d92f6be27aa0b64bd4b64f01) (k 7 15 0x1414c501123479463653b2f7265ed6d57efe5f5593246cd36ea080e3c6f2c77757ec32708995e8ed864f7b5b45850d6ca3496a7e47a6ed611ea5ac7275ec8ad444551d4ed23938e2469bcacd7eaec10d92b2378af569fc631c480ab29baf8ab95ea49b323435294b6a209986a2691b64203591f87637d5c5986f53abc8ecb45665a57ab64f39))
(br 167 (k 7 14 0xb12b67695ce48aadeadaa28ca7a94962c11b258bf45ad533f8beb64bd5acb1adc6c4c440477b589f47901c7abf6107f2bcae37b1e91a0258d5d825cd2d1375713e43a3c80e3cad2e6add7e72232a0b65297e84db65572f4141d5dadb2ab98f3ba5a7f57cd393eafd6e3727) (br 171 (k 7 12 0x13d2bc11e27dbd7f57c91abd333913d5bdb2246b1b66a2ad9414ed9352d7b8a8478ff595aca5d7d23808ad58b044251948db258976adbf447a46afc6c2329ace48c91ac146e2a4ed23a88b2a9b1346e7a4eeb73f) (br 175 (k 7 13 0x1194548aab4465299ca8c565cf9ccac2529ece6576b2b25dadf2313d538fe565b258a0221a8ca46d914eaf13a58cee72404b14e55b2704f46d48d83276ca934d1299096f918bd2c48cafeb5a46d917abb93bf422b595146ad833f8ae588d146585ad8995d93559d4f276c8dd2e5015e95b4a6931b) (br 179 (k 6 12 0xb78de4f90948d3b9fce449d2b44d23465b22d7275451994927234ad5896b80b04b592956efe4f53e19d6b5dd3d544b5c8e7e5dbf4aab1e48d8f4f852652a72ed5b1b25dddccbc8e7f1b) (br 183 (k 6 13 0xbb4f50104b4af4fd336b63d234ee4f3913b485239ca8c1d4495458f60c366d691ce53b1b28ad364e2c493b651a24727236dac122636529919299095b4ee4efd) (br 187 (k 6 11 0x2bc479bc9f0d94f5292c45864e89a32a760cfcada7657ad63d835b64b11274ae7aa8a9e7efd13ec782265f6c8ee3a99aa70cd53af45eaee7f1b) (k 7 12 0xc2a62a6a2b7f2aaa8a9a4f50127351c78ad5793f63176cf94e4f846ad6c157d2c21da79683f21db25e97f23d4d46d3f5b2b723058a2ac13f6fe4f860a2b7f3dcec9ca9a7e8248ead919abd8d893ce4a32fe95ab6c1242fd13d24f5b29db25b6925ec6ed614e29cb17e92b9cca460946b59fad9534545194d673159d8d9274b158d3b2727ea367f2ee473f))))))))
(br 79
(br 83 (br 157 (k 4 7 0xfe39a72c13f43385669d0ccb) (k 7 15 0x14347976bfaea3652da6a06c13f45f5356cade648eb1b1fa1b499cf89e56ede81b2c0ce3fe4c5e8ad82a695a7e8d91fabd4788cb64bd1d63610a609526713a329fd975f1828d9967e91bafe6c609fa9c8d92f52d13c5b2b4d3a19978f05db64c90dc4f1fd036095a7e8c11d63783)) (br 101 (k 3 4 0x655056d2c315) (br 126 (k 1 1 0xbb) (br 86 (k 3 6 0x2253d4e49d53515) (k 5 15 0x3f8d61f86b33afebab754d4e512345393b97f1ac9341b04286dd4e43f60a545854d24d82b3)))))
(br 75
(k 7 15 0x571ed7f66d3b2d78f50d393f51b1fa8d9bccb19632ea232d9a8f0b9aca7e52a6a23cfd32f1e193608fcfd32e761676feb91b379fc5894e365669188a9b25d926d129cac983258571d4bb29cdedd20258a2acd608dd28a49976d17e9770fc8089e1d84edad3b48d664a501bda06570779da9d96af)
(br 71
(br 77 (k 0 0 0x0) (br 83 (br 102 (k 3 4 0x3f9231515f01) (k 7 15 0x435190ce3facc3b07f609fa69cfd0306f24ca5374c9609967e83f9fa28d846ca2b2114a49992c12c43b7d07f59876304fd34e7e81887173d1a575f14b4fda34aebfb366d8f1b25797a969977729aade0d01beea46e9922cc3fa038f40d96750acb646f24cc96083247faf8ae516eeb30fe31e3d036595b51)) (k 6 11 0x4fc4f3249fc8d036eb04648d99ca9ab3182545a266ab46ca7afd02baee91acc278ef8fb798f358b32275f3fa06cb)))
(br 87
(br 126 (k 5 8 0x28ab0cf4a2a329e976650d141a323e92a65aac569216ea6329) (br 101 (k 7 11 0x3fabeb7e65af0b6652129095264a74a287f48652a70770ecd62be919dcb33f92144d3d4650d53889acd67166b3a763b13eded910d2aca7ac8a720c6b528dd57d3b4c5779a92943647010559dc272771ed196715) (k 7 15 0xd922509505012c49fa9c6ea546c99290acc418fe21889489294c8aca462ea44852942a4ee3fa649368851537a1945b5a9add0774ae6f574a86528a731bb2906cd86fea68f6a1c354e5a86e99c7b10a4c91a49d8458652399619bdac435b28ad3566c1090a12dd20226576d133515a19374f515276ae1236e96701424c12a4cd9c8d14569aad)))
(br 159 (br 141 (k 5 9 0x2c4c12b694a324a6ef67129b38ff9b1b24a6ce3757b5f1d4cd) (br 161 (k 4 5 0x7e8fc9695c5ea5a6f1fb8f) (br 126 (k 2 2 0x5ad7f) (br 156 (k 4 9 0x90a336b66d8f4ecad242569ed7f) (k 6 15 0x206c91bdcb6fdb3b0aea3fb369d826e6f339768192d1dcfe64d7b52c5ea5ab9aed031fd86d63654b1cd031fcf622b7763efec1))))) (k 7 13 0x4a51b19252c34b9206adebc40ed79f4ec305431f95a7e96f65e3c95a1c1ccbb1fd825bd5a4f5fa305434e4fd9d8958f6abb04bdd0d1b3f6ee304a1dbcfdc79bc1265e99c3f1ed4d55cbb60957366363269db653d7e807c73609fad91dc4e8adb264e6e7511d53b3996b44d939b8871dc3ecb12b505b2658eaabc6cff5f)))))))))))))
  · exact (br 99
(br 83
(br 85 (k 6 10 0x1fd251ecfd41c2a9bd0f0c11ed124e92abf11292a268c879608bb839fabd0cd44c954c9fa1333e94a8aafd213f47ec4d82a1) (br 97 (k 6 12 0x10f08ca8c7b8fa8e93ce4879332514344d0f2d86f47cee49d1928d5ec11821835f69c2763d5e8f3f51b) (br 157 (k 7 15 0x7320cd307e3f8df998772f494a327eabd0922ab9162cd5189921f5328c7eaf43f84eaf398772bd661faaf27d067b133132b320cf66992c45906698df19b0f27cbf1be5f8fa5b1fa60883234b6589343f1be1f8be5f9dc9e9631f3d98c305073f4f669a266f) (k 5 8 0x11a8f3f436906c12644f4bf44e8e262609e5192febebd2d6a9a0f1f))))
(br 93
(br 94 (k 4 10 0x5596ea120ea387e8f91e2ba264388744d3e9b) (br 143 (k 6 11 0x28d1327acf88128cdf494a8ada92a32fd43c8c7ea8f5324a5188948ca57e8a383a7c41d363e89b3750e21d46a596266adc5ba4a295fac3) (br 80 (k 6 9 0xcd13cb128c93afc4c91e929fa50d2383a7c479326f2369287f48c99838997e9193f546ab136264fab7) (br 164 (k 7 12 0x28c5329a55c1c8f2dc5d1565bbf4618dd2ccc22ad29988dd2cca20c643ae5628511b3f68e48cc39389f2acb7838fc21cab2de7241c8f64cb7a69fa21c6f27cc32dcab429349392395a262de0e5b2463796e6195677) (br 171 (k 7 15 0x51a1c6f30cb717eab06328d0e378dd6196e55a142150ea99865b95615085919565b9862310ea98de6196e558c449ebe5f9232dcab6fa0e3f0fe46cfd43aa6379865b9564d10ea98de5b9865b232688fd43aa6379563756e69) (k 4 7 0x4647d2cc98b7421c3f2664637986b9))))))
(br 88
(br 95 (k 5 10 0x6315344dbe47a367ea1c478c6398962b9821fa87144633dc8c9da3e509fa9f0c1938fe319faab) (br 80 (k 6 11 0x272918de55a8c519569193f1b13f0713950509a384fce5098fbf428e463793e8f08f20d3b5c8aa2462d0fd5e08543d66358865794641d650eb7) (k 7 13 0x5bd596153d3f4246ae9d8b255c942b2871450a2dd2541e3e10e84adcd29512734cd2145593bc34a3a465baa22e8b737ca31465ba0e7e9a676494fd063a4a52b748c32a568707ea1d5c56c7fa1a0f3b4292741d5e41c6fa4a83e6c41d6e61a464fdbe3eb90c32dcee37d392dd073f46f9fa5b9d8fd5781daaeb0add0737c9ca6aaeac2a8bf63ed1)))
(br 78
(br 95 (br 85 (k 4 5 0x37d1b24631c1c31a8cfd) (k 5 15 0x3c9163e93e49d1e3b9023f98c4b0639195c6b1bc871fa83aae93a2a998df43a769b)) (br 80 (k 5 9 0x871073f646bd4ecaf1bc2560e519faab10e359364550f41d4645523a3833a8cd38fa66b7) (k 7 13 0x4f60e52c644847944d56439868925257c345596e579f426cb75e90a579212ea42a73315b62a26292a42bd06290a1493abe521f43eadf4b2ded8a8ccd263138fae45787d5b9861134866694af48522666c7caf5ca3c48d6e6185b5a86915c7b4a54647c6908718a3ea0a1572950a308aa8e3ea39ee72479237e8919a71f838ab6fa36d1)))
(br 138
(br 53 (k 5 11 0x13e3786fa6d5661d0c23e86aba728f9be83d448d2373510751d1b37d564396e699867f) (br 48 (k 4 7 0x8719ab93442acbd6fa362ad3b3360e4f58289) (br 43 (k 5 9 0x17a87a3e83a6c8da0f350a5a4a5268c9c98a3449d6e27b2760a36304bf8f8ab6fa0e7f) (br 38 (k 6 14 0x304df46d071314a68ead88623a674310747d37511826e9a25504ab0692949a32710a9ccd428692c2af298a345593e14255a1ccd5b8ab6f82fe9284a45313445fa863628531375827f) (br 33 (k 5 10 0x4d9ecab1bc8730c60c9d35234668a14a8285a2b746cdf4397e7f) (br 28 (k 5 9 0x1334e4df46d0727ac10c32dc52cf52a304df41e4246cdf438a52859a2e49b2bca148d7e7f) (br 23 (k 5 9 0xcd236872fc8d98222cbf28d3e3789b4d5563051b6190e89) (k 7 15 0x23452529609a2988c1a8a6a93860d24d14c4aa46d1c2366333131614bf4da6a93c7c618824694a11e57a52dd14ad12e84d91e4fa151f284774a81dadc42a62265431b156df438b92859a21c50aad7e7f1473486f96e4c9833b3fa662fc6fa0e60a263e5797a25))))))))
(br 143 (br 53 (k 5 10 0x20e3fd4c519064f55320cf6318ff3b1be8730cb7) (k 7 15 0x4e561424df3f5071e46f8df84a0f3d16e83b3431afc8ca4a839fa1833937d0744cfd4ce46226a391991bf4df0fd59972a3a8d0e4cd13226632268b0bf295fa60a8c834f860a4e9ac3d1961a24518a344d3322c831fcd34f89f37ea63d82651260ce4df0c64fc1c9ac4c6fccd0911944a26fd918fd618cd5b95c166fd23d2537d3d438f227e26669861be2cdfa87334fe61)) (k 6 14 0x17ea8a4298a6c959f4a52455649d868523293a869ca4a7e90f37d2713c6f9ed2b2dcec87a4eaf079374bf4f90e37556bd)))))))
(br 95
(br 131
(br 143 (k 7 12 0x51e0cb0e4c24b67b0dccaf8a39dd8c5b96197c0d2316e97dbcb32465b9264f9033f5962ae9aa5f030f668c3d035328e9796e918b7b790fa9a3c5797627d46218c64ec5199687adc9fb1aa663d2b62d5327e4624d2f144cb2eca3141ae87e55d02b99475f2f606b9) (br 138 (k 7 12 0x1be81cad5b2ce59c6c59c9c6cd638d8af55d0346c7ba1a1f531318da4e46ea69f07f0d195c0d27af91b43f1ea9adcab931b285bdbd53a48b721d4d2d8932dcab534875094d659315ed1ca893163c84cad674f4b3c593d2dab9be99358d572eb0352ca4c3ea73b) (br 93 (k 7 13 0x18db30fc9b1374d5dc8d9cc21a63b196687093d6e3619d9f21d63a3a7c2335f536a251d3d27a6fa1e368694d1265952b5ca068698edf2320640d3e4353d51d0f2f212ab951316421cc878da4e10ebba5693284af51c4e24caf28c762e76f151cfaef2b6dd4761c9cb17572a3273192728d3e1433398251d4606ab) (br 98 (k 7 11 0x484b0adb394643d9562ad6b8d91ba9d6c9cab24d632a0de4a69414952752d394beb76f0ab435533587e485392bd0248e373d156b79fa3f5bea5941879652f4d14e6374729aafa7615e3ea4c7b5f502b786fa4c31a8d3a4850f55d03256af28d5751) (br 88 (k 7 13 0xfd3989f030712de067f25e9dc3c9da46df1562ae5e256894e67691abca59be93a373d0ab81a96879be9e895876a9a06ab57dbc4293a6093b578c137caf9ed943f95e1a2811ae068d9575b0a73461eab8932af1b4ecfe26d3b2968da4dbf47) (k 7 14 0x2c66352c7324d1b1819d87695a5ea3063559464d839956a99be6328d4e43d4b55d1b37cae28c5b8c69d3586328c1cc635593651a74fe0e6ab28c9f08532d564f9469d4490f2367f1cc4894aa32bcdf0ab245be57946a749cf4b3))))))
(br 111
(br 145 (br 147 (k 3 6 0x5ca8a4d63686a2c77) (br 91 (k 5 8 0x1169d08b4e98c6b236499eca921aa32662fa2aab) (k 7 15 0x57d8f27b5340d1f4bc8fa6623e99a1ea654cabd3913b785050f1f3168a86881a4cab256871bd5c2bb5318b454350e4708f498f6315334f68a869dc2ec8b438f65599d1b17a9d87e4ecbd32d562e5455251b4358f1fb5317639b572b43886a92630ed534acae2a4a554ccf47))) (br 91 (k 6 11 0x48cc54e4c4814e8872e491589b44c54e62962499567b0a99568da5662122a7136b1275729e89b42491629a3152661caa29e89b94a3e8a962c1) (br 85 (k 7 12 0x2ae854ecbd32c95898ccd2926b1581a1c95a669da1e25687a3aee27076ab92945606958dca98af95a0640d2fbb91928f2b4395c4553a35976671294560646448a6cfd498fd155195ea9c53593455161d89e319434ce5727) (br 151 (k 6 12 0x7755d4749c4cd135388b33a4e3b9ec3d92c4acf6572625894a4e8a5305315387fab865d4f036dc16d4f8f54d572b85753e8e2964e93093448af29cf6548d14854a4d4a94666287) (br 157 (k 7 11 0x9b1cc89a2c99953398775183ba9c8755e267b22a5898a3f15721e26a1a064b115458e6454952959618a8ca4f29146b9514b7a1e29f0eabd4cf6630ce3b87332d0e6f28a4e94a2bca5438a2a1f0e1dd45ab8bbb8eb3d7d0f55d4e252a2a9e8e4564e93) (k 6 15 0x43c44d0f43d5ca89fa81a1e43eaf8759c4c51546d33afa1e8fa9ca993346d1f53a4e0bbb1c7d0d5cc734cc8dd4da311ba98ec47e2aa6d9c8aa628b2625cce699cad0f47))))))
(br 135
(br 138 (k 5 10 0x2fb4759ca730c5e956346eab74a45baa694d342af16bea52cb252c1) (br 98 (k 5 7 0x670bb1b1c43198655a8c54dfa869478d84f9950d2ad6e2dd46b3) (br 143 (k 6 10 0xc32cc49a2661bf4a30a6d1d5749d86cb1337ed4c24e7ba6a622c47f59adca996ec115b2954d659833b) (br 148 (k 7 13 0x1ec3facc81b049d0892ccc192a9e306925754718292d266268d444eaa45e946539476096e2c34725e9ea9cb765865b04b392c642d681d6d96598cba696e5ad4d60c9c54ca898258cbd1214b5b614c12ce322c54d29572fd) (k 7 14 0xa5952cb28697a9a4da8d1b49493adc2dca4d1e9a25e61d1ccb2dd1b9894a1459eced1b2ad825252f54c9da4ea5a12a0a6347ad8cb2dcfd306a2a7131a893b54e7a46c7251cab60d2f54c86277414648c98252a9c9a32d032b8a530531359534ecfe2771934512276aecc498a94894eccc2dca3a6727544fda68b746cfd43855d0a81c951b3f4c1558b330676b1)))))
(br 143
(br 148 (k 6 12 0xa551e7c5193c8999c29d7751e1d6f1fc61b0e49aee43ac6af33ec3ac6bb07f2a4fd3165ea9986534338feb33056f030b17e98327) (br 92 (k 6 13 0x52d0305791a5e61d5c274931766315e5d9fd962732327c3f30dfa47a1cab8ce55d76a5d1c52986518f6a713bada9a92c9c9182f4db03989273dadc57cbd5b8a4ade9a28c81ade7315) (k 7 13 0x25314a4a72894f444a7a60a3262860c0d13426c2be8c1b7a04504c146513455035315330eae338a32ee8e9396e28d272ec7e126a3318af49c674397a8f1276892a21cbd144ab8ee5bdbd8b283531b6463f4d110f391fb1944897a465bc0c4bcb781d4e622ce9db2ca33f54a534cb54e2a9d)))
(br 163
(br 147 (br 154 (k 3 5 0x2c5fa84d6d15) (br 149 (k 4 8 0x292a096eafa76c15348d98315) (br 134 (k 3 4 0xb732c8ca52c118323) (br 204 (k 4 8 0x605654ec166abd35238d94d504c17ed2515) (br 214 (k 3 5 0x4948ca83572f581) (k 7 15 0x29b431cd7348d33141aba525eb0250eca50c735cd6348cc3a4949139491d92330c9e53d2522a7ed24c7b71196597ab2a769287367c4f18a672ec8da2a5b29afda4a7ca781629167f66b7ac71b23715a4acca194dab97a4656dc0a760bd59a464fc6d1929a60bf693a3)))))) (k 6 10 0x5dd5cb2ae65e88760d292f4ceb7aaf3317619d4d398bb439874b16e534b348db365d8a525fa4266b1b))
(br 167
(k 7 12 0x2b6c132c8d9827ec8c609fad3a7cada662867e9fd1b19e46b718a94a2acb9154a526b7b0c5d98a94ab76b24661e0c464d14f55124e4864652a748ca1a68a428999886ccc8dcf56211e8d9217ea1da710d586669ed3493a3254aad765dd672dc3056e7ec6cadc9e5216691bf459a8c59add8b2f)
(br 171
(k 7 12 0x5393a8dcf5232762cc9d5b90d91ccc5b9fa8db14b2a4665a3660c5446e46bb1fa9391b49cb32c67a060ac61a9ece4b3a0659c2445b6ec7acea99671921b219993313dafa4e0da4c2d48c2cea232e7aada1c44cfda8a7a59eb6ab5d892a252323691d6c55acd8b2f)
(br 147
(br 138 (k 4 6 0x8b1fd75246cb304506460ff494aebf1b) (br 145 (k 5 8 0x15bb7a36bb4348da6a86a8a90cf459d2f8ca7a86ccc22d6e465fac5) (k 7 15 0x2dc5db2c553f51b14ea8a6629cfe46cfd588fd1871b628932c47713c634af5e26649cbd3bd09331fc7eb17264cd292c4c5bb9ecad993af91bc19835cd3327d03978cb61a762b72f4eeee890934ccbb659fa2cebea07298da9423e669e855bf4b74358a16f4d4e461a32fd948c557cad9a2b5a7b298d91b5dacc4353d5447f276899990d21a7f25e26c855593e8994894c35622d699aac539564fcbd76c1)))
(br 91 (k 5 13 0x33ca4c510e2932932d871b0274b11fc43a8a87312ccc19498b0307b2cd0e2ce7733) (br 83 (k 6 13 0x62a96fd1fccb2529ea8c51aec609fa59c571bd47330a18fe54a8ca5304fd949629998b03133afa6a7e98b1b) (br 67 (k 5 8 0xcb10a6186e659fb1b14b3d93d52a638707eabe6633b26c3a0777) (br 59 (br 195 (k 4 6 0x1331135da6618303498f777) (br 165 (k 4 9 0x1263712d6b4ec49ad69d87c7b2bc67) (k 6 15 0x2741cd13b2996b9a762d8ce578ff3315edb8ce3fe4c19cc7a27b799a8c53493bb9131f95694aec1fca950cfd949623f523629094e66703))) (k 4 6 0x27499b0ec52ec60a4661c0c4f5871b)))))))))))))
(br 111
(br 145
(br 98 (k 7 11 0x14923f0913d44e8a4bd5944d72a9d448ca0421d764f893d1553435375792f5bb44869722be7a55d49264bdacd042656e6597a32cbb5c8b727d6a4dd4654d0d4dd4557c8440d3b4f9265789dd1d5d1ac9dcdd46b1) (br 101 (k 6 10 0x4e4a3a4e3f9129bccc9794622c5f64d259e9934966654ea2bb12744d72abaa68d9279bc54898ce40e8aa9aae83a6f1f) (br 110 (k 5 8 0x146a8a7a99aec5587740cfe46d7649c54a3a4e2e62a8989f2bc7781a36b11464994d5d96f1f) (k 7 15 0x4c481a7655916438ab16d1e4f9035b95e4de66b126e2a29ad3e925652195b0abc94944c54546ca8aa6610e85ab9514555ebb16f519771f0c9a4d514ee66448b7aa7514cd3d588714d5278a87b2dec2952a324e3e2369eac51f4556e21289a4c4f68a86a6ea49dc54ea299a2aaf47d76d1))))
(br 91
(br 96
(k 6 8 0x236819f52512f3e93666c649e99a5d93340d4f0d093216364f47f2ee1a950492ad36348615451f3e95edd)
(br 110 (k 6 10 0x17a3ba3ea71215cb14932b29b881214995c83d564531fe522549955c54459464d92915d270f0a4b150ab9a6650d73595261a4b95ec6c6294f0d) (br 138 (k 6 12 0xab4dd248d90e5894646e7aaca42c50a4a6cab1754f5373b21d2b3129210a9d206a747d3610a4aac49d1fc2990655864998fe8f89c8f97e9e28d936bc2717cb29ee56b915640a364844aac572d1) (br 54 (k 5 10 0x14e8fae53d1dc4e8b5274b123255a44cd2065ea3e8cae54f3129a588b15ca54588af26576d1) (br 61 (br 180 (k 5 7 0xc54348325433ab2b9102a707d539064ecab4a8a747d7331) (br 187 (k 5 9 0xb91dc7d1369512198a9cd10d13190eb12365eb1493) (br 194 (k 5 8 0x206c54950d16253ae446b44165363e9062ad2a2c5295c9a331) (k 7 15 0x11f18a539376f0a7b78946293a5399c3f94f592765ea4c24d363e9064ec872ad2a2de338fa9d29cb7ab2b15c9a3310c5346de29cce29eb24ecbd498589269b23eb934663bd13b57ede33ab247e6249ebc53a3e2e47726cc5254d1436de128ceac9261f49320c9513a8f96249a6cd198e84948b917329a690e5e95793)))) (k 3 6 0x4989394a3f034851b))))))
(br 85
(br 138 (k 7 15 0x2774320d3316353c73a3894d1e4e1cd4fa992b694a1e267649eda294cd2e45ea9ebe55d0f49ea2631a3351129892768a6a551a21ac79254874485d255622253a2754e9b272608b93448920ca9a9e062e4a79d84384ddb6b233ae53d10edd4292128c87659267f) (br 148 (k 6 13 0x1512a290bf42434944a7a868bd5c9a21fc553f4db4d05590a824889368a9427733a3a6f31126588ce26d1940cbd53996c112f49e3686962dd) (br 153 (k 5 10 0xcb869fa50d2581a773914a6e982a9a774109332e1a7ea772110346ea69dcc49d98319) (k 7 15 0x1515d4438e72b4e5354bc319fa932cf3b19abd32c9d86b95a5e238ae9388da4f4919ab3cec4d87f4d4fd26d724ac0c7ea168e109a1a6d353f4939367ea4d4e10a8195f071fa570fe7ea9d37b7842ae44d95295344818da4aa4e8db76cab10af24e0e525573449329cbda3aec8c8fa4492a4c5a24ecaf2156221257b75195d883197434d5190867f26c8da6a97a4e8ca4d4f3d))))
(br 151
(br 73 (k 6 14 0x8c952a712946d0d1dd1953cc4a55349391a8c9fa89182548a94654e9510d46d4a4494798b4486aaea38a9438ce2a4892354edd0af32c9927cb128d1254431244812c5216ea32c5) (br 55 (k 6 13 0x131578a55ca74bb0a527d723bac4c11625c93e8909f5d946dd2541dc875d912cb06749d5e65827a26438d639916af32cbb2c51220c8732c81a26af2edbac5) (br 61 (k 6 11 0x25258a3eb93742e489a8e9a16289a8dbac51468b34c589ba2449d204aba6f4d49c89b758aaf23e3758a3fb2c234fd49e9a2c5216e94a1fd82236a91fd3598a32a7) (br 43 (k 6 10 0x31434cfd94a7b3719c1ce0665a9c39a6669c9c938e7470a3448b93454a28ed31fd19988c1a8dba87) (br 37 (k 5 8 0x99abd0311353b2cd322c2953146e26999a6bb03baed964dd723758a32d4e9f) (br 31 (k 6 12 0x47d330b480c671f5126e94b831ba52a62331fa1cd1340dba47d4a98dac2e546698a31472b1acd3539973b1ba529822c4a7b5860a9c6629e76113c18732eed69db758a9f) (br 25 (k 5 8 0x1463f889a1d76dd10ea38fe5da3f31172308fe8f93a68a94c1) (k 7 14 0xbd0d340e5264f063157a374c14cdac459a651cec4eccb53a6ea3b2753169448ce3e9526e94a196bb27c3748232a5644a9c21abea6196dd5dc94abf31176a3a3ea5b588fa7aa527b3137676871ba2bccba9881ca53bb583c4485d9468921a62226bb32dba2eca334f262f88910653b75313053e1b1825294747d3311228dba52e0d0e0d328d4e218d63fca49d4cd1f3167629caf2ec43b4ea627))))))))
(br 157
(br 73
(k 7 14 0x87a9c43d9d07167588f22cf3347e269099a112a719d07a9844a32a734477b7a0451cc53994d32d141dd7f2334f196bfc3d1fbb87732d4f47c6e3384dac29ea335f47d4e57d1947ece52d754f467a3a4f290fa4a93627b074558a9d)
(br 79
(k 7 13 0x2529ecdd0726e9388acdd2790915b39fc93a6e59d3741cd7831513458a8a87ee15432a563470a191aaf9a7153153d9b8449dc67bb8b391c67a3dbca2919b388e1f4a959d0e2527719e1e11e8e93ccc318b92da8616e2616c7b3997a28e83d2d138185b0fd034589548432c4c332053365915295a6a7)
(br 55
(k 4 7 0x49d0719cf6af0a923a0e3b8a943a8ccb)
(br 49
(k 7 14 0x3d515193057a0e6232f5138181da0f034dc7e0fab91943e9ccb6304a5334ee7b0a553839a26a743b2c2947d2a54ed320e2391f0fc5b154cd538a53b85ca74b13744a4fe60ccda38a755e679b0d3465725e98b852a50ea3152a1889c0d2113a43946a18ce399dc409723f16d4e9b)
(br 37
(k 5 14 0x399ec43916d30f62f44f134409dc5b1ac9b1ce261ec6b1ce66a187d2a5a6a7069a9d0ecb)
(br 31
(k 6 10 0x28c6722caf32c5c9155152941e068992999a9c32ca3408762c4af32a8a206a726c5332c5389b8a98a8f95f3f5193170aa318ad35c8a32bce687)
(br 25 (k 6 14 0x32caf4c84c91aa722cd314e62a8ccb5e89c1cc5d49d4e4dddc3f84e1b94e4d9a665d1c0365a87623c0d5344c73539a61a6a76589d336298be539fcc51ba6598a3be14a95193687) (br 19 (br 67 (k 6 10 0x22639996a734c34d1941d0353a668fabc9b14e6285c96a7f29c7614eb92d4c5288a719a9dd8952a3) (br 87 (k 3 6 0x146a719d0749d1f) (br 101 (k 0 0 0x0) (br 105 (k 0 0 0x0) (k 5 15 0x2348963d2b5e89a8f8b6a713c519dc7f051af51f16c7753a2c53a6c67))))) (br 13 (k 5 10 0x11353d7c29d8f13d4665d1c65936698a781a56a98b3a06a32bc6b32c76548ce87) (k 7 13 0x103a38fe470fe5497b071dc9585ed1d77818eea70ee3f889946bd1cd4e8b34c53b2c0ad3349cd3bb933146a7afabc538774ca6c8183d88f030d71353828a9c6154e8b19ce60a539a9da614e998cea39cc5794cd36586eaa4674d8689969d2c4dd14e59ccda3b0699e6c29ebe7ea32628fd464c528868bf4c546477852a54687))))))))))
(br 79
(br 163 (k 7 11 0x18a6e95350ca99ccd30f683a1a9ba8cd349236b9a4e319494269a49ca39489b1f6ca932965192928c6e9388da4e631725334c5660eb5a8d0ecb087a0e634cc7334d0e2e4f22e546bd153838b0a9a5ecc52987907df86eac4c5455334a6fa21d4b28d1703) (br 181 (k 5 8 0x4a593206492530f5bc89a6f3d10793a275113d8393d2be6f53) (br 187 (k 6 11 0x1675bca727b074dc94a2a62962d58d31cca326e8d98d535d889a0683a86770f32749892cdede49d1346d372529ea2a466ce92aa2bd226cb538a8a336528a8cdcc8cc0e675f) (br 193 (k 6 10 0x24d4f41d3715343d8b10ec5c6ece2665546c814966ec38a8a7b4d3749ec564e59d0f495514f60f5f) (br 199 (k 5 10 0xa19263da376715ca1a66a71ba8ac9d070c3c3d4e17a9329e0f53) (br 211 (k 5 10 0xf2bd2bc43b2d81525031af9ba1ec3a4e8398c5953740e662f4cb53ade7b103538af9ba0f53) (br 217 (k 5 11 0x1074dc83b0ab49ba2f4af8aadea89734c67a26f6599a075f) (k 7 15 0x11326f3340c524bd22d259b90e93a06c395140e0e6313740e66b7889af4cb539ec899155ccaf2f4cb99a364cd875393d5460e4550793a4c44c874cd0fb38cb65d035389eb2cbd5248aa7a99abe6e5453d83d4c93a6683a0646d3349d2641d2731967317074dea7bf))))))))
(br 163
(br 61
(k 6 13 0x18a5f18a2e5626e9a2651626e98a549c46e98a8fa242327eae4b52a6064c4715ea9c8f05f53a4e930a95192642a6c49b4c266a723d0ecb)
(br 55 (k 5 7 0x4cc47a8d0309551a4c49a069b0a54db4c52952cb) (br 49 (br 67 (k 6 15 0x8f8b929d0d8190a14f0318a852f7362f70a214bdac952a308941d1953a4c16c9353a6c42a4e8d8a35e92654d3d8fa66bb1192330353b4c172a9ce4a9c560e81935496363764ecb) (k 5 12 0x2947d2f846c5907464e65351593a9cd30be33aeccb0651248119a73538cd3391e9b)) (br 43 (k 5 11 0xa723cbb19640c4f22d59c1836b5a8c13211ddc83b16730e28ca1d2753976315a654d9693) (br 31 (k 5 9 0x8b32cbb036a31cc5194e65a3e818e6332076b14e41c7628cd32791b1cd1610e20536a728e0693) (br 25 (k 6 9 0x11e538ce93a6451ca4519530ec8b4989b3745ca8d0a126a38f8518d649a9c4ad4ed38183b34d8f23e83d4c8b40d9687) (br 19 (k 6 13 0x81a8ca72eccb1462991622ccb819a78310f4a51f1971b0cf33b39a6c78a334c9e47cd350d1b49d161193990e4da9c7f34c6781a4c0d381926a732c8faed0e32e5353) (k 7 13 0x1161b88627952a34cc5334c08e0669876458e6299965dd4c6992b43d4632ca381dac225195385296a5da655f4a53617aa71b97360d5343cd3136659a71b07733119539a703438659376710e6597b532630383a4e9317610b592a43b5ad7b40d466582f93c4a99b535ec21d4e51c0d261b))))))))
(k 6 11 0x46d034cccea8a81c7d0f10e4d88757d9c44d3340d0f43d5c4f6aea2ace8d89546d45999158184d90f6755e1e2263ea72a28fa7b07))))))))
(br 97
(br 135
(br 83 (br 140 (k 4 6 0x59a45412048fa52d0b045451fb0a5331) (br 77 (k 4 6 0xc13f44fc7c4fa4cab182929fb03) (br 68 (k 5 8 0x8d4d460c9d151831f22a183612ad6f98d448ac8440d153f91a32e4f29) (br 50 (k 6 15 0x43a4d223fb526695eb3167971512c567730ba65a1a7b094a93615045bac5662c4813d891144b13f6d3850c2409628faa294b74252a8c0d1f24d6e578a8a530324caf51a373119715) (k 6 10 0x6e98a3e94a1468f4343a9318a3887f28ca94543acb166af11e94c7c183618f93152493cf4dd3144e98b73455962e4dd3160641))))) (br 91 (k 6 15 0x11e5c83c90e9092a54acc4ab047b3323db7652930b924eae60a86a6c544dd0d23d66194415c8b528d3668ac440d533d89b4f62a9d29a9e996a1832936852bdba19c6f1e4329fd66c5) (k 7 14 0x59926b114993aca9bca51522a4989e59b2c59c7c4994b5ad962146e9969319668a74599bac529b1547c455968f926818931cd030dcbe57a388facc89294c1375159389d0fe3594351b2d1f9ba7c44a068f8b137459a4d1f47a2a8718a334b19392f3f50e454b3ab8c52a7152cc2cd9660c7e6eaf)))
(br 143
(br 91 (k 7 13 0x28ca9a58dc2edfa8adbc5dd5ccfaae5b1155daae7f18a4191e6e94b65abc3e9155d8b63355f271724e87b48cb3306ce59c634a73e28a5cad6a9d5c67d26548dd6f2be960db4d4c4b33065e2cd9b031723d90398a2ad3) (br 87 (k 6 12 0x15c810dd81b0e5d88c94767b191e8708981903c38a35ad2f32ecea709aacd674ae8ab08fda9919344cb315020fda9b46874ad3b571ba9ea965899b270dd346123062b37) (br 71 (k 4 6 0x958fd5da9d2714ed31465da4e3e9967f) (br 67 (k 5 10 0x892a5030a951a4a28d967ea9c40d4ec9a6ec3aae499fc5193e9290a7eaec5da2b27) (br 63 (k 4 8 0x10359d2716f2a546929fa65982a7) (k 6 15 0x54926b7aae13a995347e98a8cca60628cfd3057669a9c278cb0935be06b387627a56a3539a657177371972712b40cbb34d4e1b8ae9ba4e6f069a054e2b8a35bc3d946a714ebb34d2794a6e77))))))
(br 147 (br 87 (k 6 10 0x15b534dd539633d10e2dd3d6e9a2bb04d6596e7eb14539ba6293a14eb322444d34dd438fd58ca46598315) (br 79 (k 5 8 0x3042e4ff152ecc527456d12529826e91b8a8819268aa4566a7) (k 7 15 0x34c5642550d622d7292df3b0fc874996a305325493a7f166608b320c775883facd233758a5d93b2f136629764e9bc81a2a65839956ab9dc3fa36cb1669340e5e29b2f13cad8fd1529a93b78c12cc65a767f07f335666093cdd456be30489294b3236dd454dea71624e9766983f93a33b2d4e8f))) (br 87 (br 151 (br 158 (k 4 9 0xb496a89a333934d570b384a2751212ab9a745) (br 148 (k 6 15 0x13105190f7b2ed033bb8e375319591253569374c54c70ea70c52ccd181943314fdb7d9c6e996b727289cdd19) (k 5 10 0x2ec264c13f576a70b75db44cb2cc4385a1fa764e69a559253f7062dede157571dca72dea2c5))) (k 3 4 0x4549d314cb)) (k 7 13 0x52cd307f10cbb19e3669a12850772ee2a69a37572973b32c98ab69e8930dd2cd27652427ed245da967718b0332e9a4f4c5274bb4c89352c958831b34c314fd8d97669d2449a923f9dc68a4a6287f1b4b132e3da9cd198886a44a9599830316698a06a5b2e523144c4c181ca55b4f43db4e772f)))))
(br 105
(br 131
(br 91 (br 94 (k 3 6 0x46c8f275152e4b3) (br 76 (k 4 7 0xfe874f51f19b151375799abb1729d) (k 7 15 0x2445f2e48aa7aaf3345d87f2eebe498bb4f6d653e8e3f19ab58b929ccd2447d19b3d13158d2753e971f19abbaf83772e8e4553d2ed1f2b79b2b69be3cc5d4d47dc91f51f4e16251a42b9242913347dca98c548d3abf591f4a923c932768e32caf23ca7545760aa51a4ca6d64a98a95957e7a87))) (br 151 (k 6 13 0x2a69307360d9f49d0349932a71fc2d9322e4c549b4eaf2f495884a634b4e68e1cca6f0c9d23db505cacf0695abf7d54ea24e5279e95352d275eeb68718a58857ac4c54391e7b) (br 61 (k 4 7 0xaf0b354d031670f23d0f47) (br 163 (k 6 15 0x1cd4f1467f0aff1d8b67d0927284b3f5733f1b1676340cfec783fa841d124818fc6f1033fefc5db3551a78c7a9ebb12715142a747881a9c98c54b13161e87) (k 4 7 0x2d4bd2bc87c543f95ec547c3f95eb1)))))
(br 91
(br 89 (k 6 9 0x196818ee4ed295364e4f52b1de6e23ccd2e63ea72728dc54669728692f0d93747c7e04a1dae50d9d842ab2b99485ca3694a1b592a50eb1) (br 138 (k 4 6 0x4ad72254bb68cdc65c3c9c9971f) (br 61 (k 5 7 0x4399a21cfa1951947d729d0ca21da221d4350ac49d95e9397a93) (br 54 (br 173 (k 4 6 0x4c53751c53c3d1f24327) (br 180 (k 2 2 0xb923f31) (k 7 15 0x26281cecaba6e8fabc8749c4c67647d5e4391b93f2c9394f49e5e9d93747e622714d55e5e9ba4e5f242948af51d274ec8646d214cd4f4dd1f989274bd3b1392949d1f2fef4688b1274a75ca1a4dd1f98ebc97857a9f2f49c9eae73b24f6b0d25c99a21d1e9ba11628f9762e6539326629e52a38a72761e8fe1497a1e8f8b14a51f2ec9d32c8fa12a733458a3e53ae69b77))) (k 3 4 0x2f5294dd1f)))))
(br 87 (k 6 12 0x21c9f13d54e3eb591f29e7643cdc4ed964991e92c9c65a622194a3d98a598a55a5314ac5daceae27a8facd3113e599ee6e294b32c64e4ad3102aa1d662ceb62fa6265166ada631924d4f2f) (k 7 15 0x4547f2a63f9672f1253f45896662a2b0fa39254381a31ba39fa92ac49d3155324a7ea731f9b88fcdc571266721e5e93a7c1fa9f8f90f28e76ab89b1fa9fa390e1971f9b852a7c572068724c65cf498c6489a764f8ae49c7e5e26452d6c978de8d91eb34564ea7))))
(br 91
(br 93 (br 131 (k 7 14 0x4dc3f2ac62af44e93746c8faf95f27c8f47d03d3921ca88f5e84997d4f1fc8f40d567d2c691a4e819372783749c4f97853d7cfe49c4f1fe9e20d1e49c7f23e3e872369ba9e1f93e4788f8fa6c4c899435231f9034388740d565eabc9094e47dbacd) (br 151 (k 6 11 0x17aafa5240ca3438865799b310d14c9093369a212d10faa15597a264bd21ccd36c8c9599a15ebd15f2921c9094e2791b95aa6ab84929534873361add1423495ec1) (br 143 (k 5 8 0x6ea1c6eac443936a30a6d4e2a94a133d2127e9535362b4b1318aa128c9bacd) (k 7 15 0x13711593e3c7f0afbb8a39ba7c3e96b4dd9f578ff6705dd3650c9d822ef276ea62b3dbc4dd5e29a5ec9edf232664cc7fc789b17aaf4fd4c84aba9893332e362329ec8cc13751593d7c50e2a7ead6c79154f6beb78c156cdd4556b48e4f5709f51b1ebba663f49f4ae4663d654cea636eb38bd4fc8d8f5ae4f4f040d0e5f6ed4b1bc8f29ebe4cd23a78c1374a7c8ede2969b1f53e262bd5948a9fb4932e6f47)))) (br 87 (k 5 11 0x419ac2ac873d8da989bb3310f4c4f66eca462c5435c7c9191f97ab29090e7f) (br 67 (k 6 11 0x1474cd1f02f8f853ace5e37a2c22d669191548d0749824c6f42a1a55acc6d999fca791e1fc5b97a6e57d8f83c6c6144d19c612634b8f92f53a2b03) (k 7 15 0x879ac4ea548f97b2f484375071b47f2d54e2d58a4993141d3a7d21e218b63383f5764e456368192c0da3f96a83a9c9316ac53e95493a9633a065f09d94929628a7545334a450a1515126538ce42204558de40a9c36a741ed667f4a84f42f195190fa71598da83a9c4a9a230c5414d074a8ca9d2ea444592a2553a4cc6d122409a2953f84aa74822e90f4cc59ca51590897a2cd6b9))))
(br 93
(br 131
(br 145 (k 7 13 0x29e2c53e9791e21cb157d4427e06b191eabd1c58a831f15948541ada7a4268f370878f9479be9c24f2fada8e103279ec3429e93d6d3d51d3ed783f49ec3a4e9fc78285254f97b5b51ebe28e9f6bd5f3f91f1b12b0ecb34788f558932bcee24c55abcfe2b8c76f) (br 151 (k 7 15 0x51ce693dcd9328d4340c5994681e0c2e566a19465451f81a6f5f20639dacbd0a627d2b29ce6172af2f47729d2b419460655b52b5794f5151e06ab25659a4e534bd4f85e93d5e9313dbd867c7f19ef78366d46399514f49be4d6649921b99732ce4e2a4fd0c5afb8357d725593b511724ec7e0687) (br 85 (k 6 14 0x57d03040ca30ed372f99c85afa1c24f5f95a3c93abe46d37287273994681a7c8190e9b93eaf20657adea78a1a7ca7af8a93f51f7708194ea7926399fd0e21d4f4797340d3f47) (br 87 (k 0 0 0x0) (br 73 (k 6 13 0x3f144992f40c5aef83ada2aa3c6c92c0d27af97a9f03b151c1ad698d3d1f2750d8191f5ce9653e3687) (k 7 14 0x263032f51b29e13d573197c429968daae03366d73394ad3146d0d819fc19ad639a3c5857331967818b959c7c65a3e8189ea65a7534bd31881d8c9bdec92aa22fa92c09425e8872845f4c6079f10327e3f064dc9ba968d8bea324ec5a370350c59a064b1032854347d7250ec23985f2852749531486361477b46c92d8d439b98ebe46cb1d1d732e6b29cd4340ed69f))))))
(br 87
(br 143 (k 6 13 0x13314e9bd4c2954e9b88523d0e331663754edbb2ebb86e3beccafdac218a62da878192c4bf6640eee2ced62273721d77a9a7c226fd4393e93a4c5e8ee54d45212a0a63374392723) (k 7 15 0xb11fa60aac5890e7e90d65c8c284d12cd320bab356ca548cab7e9822655f2f4628ceabab8bd1fa6091eab0ba5ea7cee14acb166fd0a565835a25235c94f59d66991527ea3d0e2ac659fa4c91e87182b118223c993f4ca1caae5d9385994a993f4c113290902988e2479fa8753cbc576462427eaaea5d6c7ea86a5ca484cf65f37))
(br 143 (br 79 (br 147 (k 2 2 0x52d67) (br 96 (k 2 2 0x11e9b) (br 151 (br 67 (k 5 15 0x26faf65da75b4bd33dedcf6ad9313c81e1ca9ccd4b) (k 4 7 0x266b697b6751d37226a7)) (k 5 9 0x40d2344ca594d4e626cb0c619c7749aee51d67b596f91a8c84a072514b439232954658a26fd)))) (k 5 7 0xa9c4d6b2d632c97dac66166cba9a1ca9a664b1fa63)) (k 5 9 0x99a0632d43c7ade172b31cd33afa7c3b96b60d3350d034f8cb40d0f2f1824c91eab))))
(br 131 (k 7 13 0x2a454a4eaf2a68d94615697c3d1b10ea3a3aa2a70a349d4e9315649946488a90fe8da06912e45ca8d3e48d3b51c97d2d5713e5969e9ea8f1b25e91c9d0e20651aad3b4f55ec510349d3ec791b49e9e8793b54d5f1514e4993e5494a4ed2fb092f48d5e0ce37a7691ace49a8c49d2caf4bd7227a97abea71f) (br 135 (br 87 (k 5 7 0xc51294ecba359ec2873749e7649ebe9f07f3f53a8a98aab) (br 71 (k 6 11 0x146348fa775ecb311328c95a38d64989160d4e51ed69f14eab24e9b8a313c9f22d4e4e89d29e672f) (k 7 14 0x254fa8b242599cc948a3afb7e378399ac9522aa3a3a4c1da36374e6528a5378962b87d424a53dcbc93a6a8c9fa62aac037291868e2b8549569d9989d3589d1846b15d3749e3e2e62a116b928cab3742d946b34558a15c950dc0fa76671dd27498a92cc609524bc5b07c3b46d6655a4459c244893a59a954e9f2422cc6f12e5e3d84a8d62992f59a0649a44549f4b928d3e7f))) (br 87 (k 7 12 0x55d0315262ccca5d6d3d2cf292065ed032bac48aa48d03674393d4beee4beaf1f1192250366c131334392ccd8966f97a9c44d3d91a7697cdc4854b9d8c5274a797a462751522b2155891ae6c54549d47c59a06a711291a050f27) (br 143 (k 6 15 0x1475199c4f61c5194aa74dc3154624d4e87089d1d2f51a3c5e90e53a6f3310e999b761ca34fd8c4994757266ab91e7f09d2cd0e3f9612251953c0c9ea8f27) (k 6 9 0x4fa969ed1c4cc8b1fd3f3b27658d33559334f88749d7c458862ace62ccab15719b9a8649a36536072f))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3.main
