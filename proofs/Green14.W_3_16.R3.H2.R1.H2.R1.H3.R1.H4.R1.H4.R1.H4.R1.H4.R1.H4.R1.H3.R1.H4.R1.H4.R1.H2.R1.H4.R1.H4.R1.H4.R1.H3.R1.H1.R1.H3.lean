import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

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
    ClosedState 115 238 (0x1200040080000000000000000000000000, 0xfffb2842000000000000000000000000) ∧
    ClosedState 115 238 (0x200040080000000000000000000000000, 0x4210fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 136
(br 106
(k 6 12 0x17e6996a8916a711f5615042764a54d54918a9aaa82cb0d90fe2dd0649a457e548812a43ca24b1698912c5564d5411124eafb495e56aad2462dd7ed1)
(br 162
(br 160 (k 4 9 0xa39b2b296799cc55b284c4ada69abe8ed8555) (br 170 (k 2 2 0x4e531) (br 105 (k 5 11 0x2290eb2cbd1755d232be89aae8be3497a475156c98aceadac347) (k 6 12 0x21edeb2cbd572d26cb2eadaca262c557c65add355a96d57d353c8b7418b73153557d9756d475089d5344c53b6f37d47595574b14951d5b5496d5256e2d4a162949494a1566a323))))
(br 85
(br 176 (k 6 13 0x12f51d3b53c5057f2715313282978dc2659250904a88c65b9a65b4cb6292cae8c95063a6fa9a5518aaaa621463aa748ede58f37cfa5f0dd6496a54a442dd4151a265065eaf) (br 190 (br 87 (k 3 6 0x374b52a4d12c4c5) (k 6 12 0x12f48d3317e3c963272a2b7a67132a299cec93a76898dc9a8b19393534e269d9045698a5a8dd649626892c6e9a23257937cfa550992d5926886f9f45d5349d5497c4ca924e96a568f240962549a273)) (br 204 (k 5 8 0x2c54114da5a466ea83335945057e89962979bf6f) (br 211 (k 4 8 0xa7495132622c58ac791e4c69abc9bf6f) (br 218 (k 5 8 0x15d1a6dd2b51d23a14abf44cb14e95d474dd649bf6f) (br 225 (k 5 7 0x55497a56abc9465c5453696919baa0ccc275628ea825065f6f) (k 6 11 0xa0cbc92adaaad4458a2b7918a68a636514da5a466ea83331620e699afc97c4cb14e941c78a59ac99922bf1e5132c5922c5655051da69bf6f)))))))
(br 176
(br 64 (k 3 6 0xbf344a1504a8b74d3) (br 57 (k 4 5 0x18add192aaa82315ba9d) (br 87 (k 2 2 0x55541) (br 50 (k 3 4 0x141244629529d13a87) (k 6 10 0xdd2fca1192aa8a11c6826e8792fc5b95247a1cbe9d071a09ba18add0babf47955375411ba5fa3c5a912826489d5057e698ec6ea823754116e874e924899465f95f438d95753121d3a57)))))
(br 183
(br 64 (k 5 8 0x14126636a82a1282b53742d55a929555094e689ba8f) (br 57 (k 5 10 0xa08f24196a6eb2c931628b1ba7b106bdab634ed6318bf49896374f68f) (br 50 (k 4 9 0xcb29c7b322918ba5a8963da4c8b07b699168f) (br 43 (k 4 8 0x6986e6b12c7b22cbb0a7658f6459769d) (br 36 (k 4 7 0x284a52c469a9c5064ea8a6a5b98a9d) (br 29 (k 5 9 0x2fcdd226d30f2649ba658f64ac7b418dd459769d) (br 22 (k 5 9 0xbf37495a0c58a2ca08c5978d2cb2826e9ecbb2564d551314d63d86b1eda62fd162fd768f) (k 6 14 0x349ac4b22cbb16a508ada08c56ee64bcb1e388dd29d0e6fed43750e3edf4476562bc2f56b14d333fafc8329d9611c833d8c4aca97a828ecac5052395daca0d6c7b498bf1bca120cdd2c5162d5769d))))))))
(k 5 10 0x15258afcd131491aaaa11b299aca62ad4ae9b2c9504a88bf2ec8b9398add))))))
(br 139
(br 106
(k 6 12 0x59d1f1416155a7d15a8f2257917e89d55610893657e89c649aa6689a5ecb08f546328ea3e91a5ed1)
(br 57
(br 95 (k 6 10 0xd12ac8f12f64a3b6146c97a7658e8a47ac234e363714b62d5b22ccba28c9b0a364f27635841a273b55a367f) (k 6 10 0xb52acb13245b8a957962ad099294b156a2456a3c5aa82505355651d8c992cb232649623263ad11591e51332632b68fe469a6dd))
(br 87
(k 6 9 0xcb196a1404ad34420c2f8c9ba1ed6b2eda691d1451864a0cba37a4658a74659a2628cb344c5358d1314dd2e8c518acb51962ab)
(br 82
(k 6 13 0x3753d17aacc6555504919ba69d4c459a65de2c5b95229da69adf45d96f6f16a9e9734c65e898cb2b4f22b54644c549778b5157eab11222d4e689ba9d226559465697e5896e8f16e4f5319a9a71b)
(br 52
(br 141 (k 4 7 0x29f394755b17f310bea7cf4bd96f3b) (br 85 (k 4 7 0x131264659ba5fd046eaba8aa9ac9474b1) (br 78 (k 4 8 0xa12764597665afcdd2b4b1) (br 71 (k 4 8 0x13117a5d9634f17c2fcb12dd165de2d131636f) (k 6 14 0xbd2c4659a64996e2eccb2df1624cb71a65be2c2253d13d391d2f4b12825e962810f941474bd2c4a097a58a045a5357937c762f4b117a589a28124d142c49916281a295c5b8af6f)))))
(br 47
(k 6 11 0x10262cd45d1d48d9564793b1d18a992f444cbf55a36c917e2dcbd2b4bf4e8ae29cd12fd021934d17464d84a0ab4995588b2aca34791d4d45fcc44ccf63691)
(br 42
(k 6 12 0x32455a3647ce46898a649248e8a9374a1a099361192712149917aad06eb251d234ad264b1558dd345022c51315689e2d63479314753d4d49acee3691)
(br 37
(k 5 10 0x99027d5aa19a93281102bd15640a36c905ba6475204bda28bd32481b08b7b7931197354ee3691)
(br 32 (br 72 (k 5 11 0x2629aa5e23c6f4f0831ee8a4e96155aa6c59358dcec1c499458f669d8c97a6b13) (k 5 16 0x11b0a3474bd50696c1aceac8ad9e8f2979934f26a6ea3aa097a64cec418f669d8c2fe6a5e99313)) (br 27 (k 6 12 0x5b916b09ba6897e8115d1b18a689ba5f9353262622596ab2268f1465f9621fcca2b8dd16ecb558ad1f477374d14091e91) (br 137 (k 4 7 0x156a293b352f4c92629ea76263459aa5e91) (br 157 (br 22 (k 4 7 0x2746eaac5496e9ac6c5397e629ba6895a7d) (br 17 (k 5 10 0x5ba6a810ed8b15c2bb1691103531ba53962ab16e9a9bb1b) (k 6 13 0x5ed358daa6559ada30d655e2c5ba0d5b1a24d5022fcae1a281a98bf4e8dd558a0a9d01376367d07d418d6244dd3da3646d7620cdd29d560f135a2aa62fd3a8d95619))) (k 5 12 0x22c7b34cbb46c9c847cd539a5ace9ea5e2e8ab0ce539f59f1fd461573d4bca3119634f)))))))))))))
(br 142
(br 95
(br 72
(k 6 11 0x22c2ea4aa695b4eccb398cb1e4d132d14575733453b61316ad923a5ac28f1526493b515a2588f22cd4a47aacafb1e9aa8aa6a829e95f9dc6c929a269a82d5)
(br 82 (k 5 9 0x8511b4eda2a096250ebc448e23c9924ed394bda2589746ea1a8ca7aa0942ab) (br 57 (k 5 8 0x13a6ad44d93254111e8698a44956b114b9d93b29e8ad1) (br 67 (k 4 5 0x345411c45e91a2cd92a10a134486b1) (br 47 (k 5 9 0x285710672dd42b89a434a1a1a68a4eb44525428c9bab3a1b411c4d5) (br 42 (k 4 8 0xd11c541284c92f4d512532c7150962355a269) (br 37 (k 4 8 0x16264a741fe4aad8e265992a11125e9427d) (br 32 (k 4 8 0xa2a3695a5ea0d8ca6a6aa0c9c354d66ca373b) (k 6 10 0x28541344b12729ea82344fa364b50c8a12c4d11184f4d2a1504b13445b272b6c5864956a11aad13e8b1118a12c45b3b0a9325a2a08e246c64c34ab23d422ad6237)))))))))
(br 88
(k 6 13 0xb30c9919a65594eafc3486cf48f10d4f566afa243254e528962a8b73495ea1156699922ad5e48b1452d6a48c5529ca546942558ab46d92d1)
(br 158
(k 6 11 0xdd1ba55abe16f61a594749e32911bba160452db535b126cd4455a1a6591b2adbb411ba1a48d93abd297221f49918a512bc3eaf44795657a954ea1)
(br 151
(br 110 (k 5 7 0xb09ccd128450ac2b7a8f0d1768f0b6a69923248231546ab) (k 6 12 0x176d1256c51a25ea0ca8922afad2ab1515bd4791a842dd35316966c895d2d49a38d1584c5b28d9596d2afad455942928e65a61ac916623d428686128447a458ad3))
(br 81
(br 160 (k 4 4 0x5b5491568db744eaa30d) (k 6 11 0xb2ce43254b9cc7c46cab9cc8c14559325a24348f2ad4252ea3470ab5d632b497591abe2a36152525a5923284dd2cecf3b2466ea4aa891ba4a8a5d5839dcac50a4a38b02b8aa335))
(br 67 (k 6 10 0x4948ca9c8cb2cd128e43656dd14247947599533563f4b2324355e5e976598a123cb3a5e445d9662ce97831ba8c9a2a088f46cd5a5dd4579929190d15c736e91e5096648d9767) (br 46 (k 4 7 0x1a247912325ba34551629974b) (br 60 (br 179 (k 3 5 0x50468942629bb4b) (br 186 (k 3 7 0xd149d3b12c5f1cca5) (br 193 (k 4 7 0x16a931fc9f2cca4aacbb) (k 6 13 0x4e535504a3a56595479da6aa0d2c49d4268ae29da83bb22a5b4d1454c537697ad0a7d2e7248949506569a94193a76374be345413490d3754b9f14149cd5489274d5413994b91)))) (k 5 8 0xb7ac27315191a765856da3aac6958ab68b369a6b1b2329292268b5491a8e8f)))))))))
(br 145
(br 88
(br 57 (k 6 12 0x46acc6056641c948f125598ee4193b3891f0d0da86a245991f0127635a36518b32dda60a50120d56ad236259065b44f45956d115623cabb69318695ac5) (br 70 (br 87 (k 0 0 0x0) (br 72 (k 3 3 0x19455ab4c5) (k 6 16 0xd12b58b4ed2740420c89284bf2b61aa986b478ad8d93a87101599a25f94a372026897e5095a410d14050e552acc5))) (br 200 (k 6 13 0x34c5e95a34e1a4ed8c3717a4ed3d2715a5e93a871544d4d54955a2e97a4ea442b58b49e1a4ea94af) (br 18 (k 6 16 0x20cd306cbb46c599a262d3d2718b3b0c9599426895a871325195637202449426898a569046998a4b0ba5e95a55142569a280a942d5125055a62a446898aaf) (k 6 12 0xb320cbb18b4f1833fb0e6fcec999b32717e268ba5e8dc699063169e20e76939042fcfe9a98a6992c2655a5e95462a44af)))))
(br 95
(br 106 (k 5 8 0x545011515053ad90b6d05495689aab4b52f60258d3b92a44559454654ad1) (br 94 (k 4 8 0x2590e93afa8f28a8118a9d262ada4b1b) (br 100 (k 5 6 0x5d8e6505576f141b7931b2ab71b0a1a6a321b34d98a830d) (br 154 (k 6 10 0x2b4a513ac54045651a8914aa10895298a808f2489525114a5a98a54a025d13e1428dc495749e82b2931157014965e81) (br 82 (k 6 10 0x1015f44c501a6e24a6dc4a6e6c86a7c86cbc52465cc4811c501448732d4856891b51523652a237549464ad489425360341) (k 6 10 0x8dac67349ca8cec5a95486a365597c5693a50a1c8d931a2a445698d275522a56a2a4ab809b2245422a4912884ea442ad5b0111aa1152dd152b5364d341))))))
(br 151
(br 98 (k 4 6 0x5593a4ccd44ea1ac913abd) (br 104 (k 5 9 0x14b21c93aec5a9ba2444fa6ab2a52a2aca3e53c4b2bd27a4a1a92b54535594961ac9) (br 110 (k 5 8 0x1a693952a512734d5e9908f5d9328d21ac928abd) (br 101 (k 5 8 0x16d1429d142c926292ada5ad149a9326494aab1063c956d51b362caf5bada54a4f0d) (br 86 (k 6 13 0x3550d101a0a6a5edaca310d15198dbd77ab101a6a92aea8f9b131435777b62c28f45354d61d8b518d5f34c974b13a58daa86cac404f22e946ab) (k 5 10 0x2ac5149d524ab989422db414c61a4d4bd324d52ae4a2ae02b3))))))
(br 81
(br 179
(k 4 6 0x344a6b36b2a830d15e39a9f53)
(br 193 (k 5 7 0xd1282c587662caf65aacac8cb285922b6830d18a568c96885f21d971b) (br 186 (k 5 8 0x141595593142a51a508cb40cd46591e56966a51426caf45090d62966c9) (br 200 (k 5 9 0x54933352cabd324b2d042cd22c0ae22f54268a022868359) (br 207 (k 5 6 0xb2a8eab2ca68a83452ca80af2a3c6c4051ab293e32e8359) (br 214 (k 5 7 0x2cb3513abd325411254051a4951951541ae96d504e759) (br 221 (k 4 5 0x344ab54cbca8eadc6d0d) (br 228 (k 5 9 0x57d4d9b5954132654d0dc3b4ecb92bbf8b3a3abf59) (k 6 13 0x18928b652379b28eabd0461d5fc590e57d4c808d15458140535c4899e24ae54501346ca51d39a99012053e2e6b2ad29921539a0d6456541a295b51e365061bd7)))))))))
(br 67
(br 179 (k 5 7 0xa0aca39dbcb28e681282b2c346991613a45add9753) (br 186 (k 4 5 0x29f1b282b2d141d9975319759) (br 193 (k 3 3 0x46cb32830d) (br 200 (k 4 6 0x13513abd3242f5ba2f596599a359) (br 207 (k 5 8 0x34cb32ec9d2ca4fa04b2ab2469a34513e46ab31b2830d) (k 6 9 0x16311a9d17da0d14a7c6c65bb657d4c2f4bb6e94f59886964afa9f5d659a35923655da73274faceeca7aaa39aba5ed1a2028d2db5d1ceb3ad))))))
(br 46
(k 4 8 0xc518a58d962f4af324d131498b2cd74b)
(br 179
(k 4 5 0x355532dea99196aa1a79)
(br 186
(k 6 14 0x1410230dc4b2969e5bd1f5fd4f2f91b205453567614b6f3656937ec62dcc9374c5399453555e46d5323c732bcd51984b0dd634ec6497c732bc821cc5f58d3b2bc9f4b)
(br 193
(k 6 8 0x595415f58b15e68996d516f51d574999655c6c8dade86a82345aa316d3aac55dbc55c6c65b569679)
(br 200 (k 6 10 0x5e95b4f0dc4b1565f294569ba649cc55abc50a9e32496938bd354be274dd4354a2750d344ad374e679) (br 60 (br 207 (k 5 8 0x13a55a3468d94525665699741236a2afa9f1a265b5480902689422868359) (br 214 (k 5 9 0x515414e440483374e632cbe5069e506c6376774b) (br 221 (k 4 6 0x62d4f58c559073b156a9a1a6aa8359) (br 228 (k 5 9 0x504911baa51666498a6e9cc2b4dd398ab2f8b7b6eafd14d9b1941a7941356774b) (br 235 (k 4 7 0x731bb1b23c9d2cac4aac4ed5ad52830d) (k 6 12 0x101504a134473142689526e9766497a629acae8b23546617142689926e98a5e9764f1ba345012b4c537541398ab23cb727cbe1a3454c541a78506dedbd14d95a6c640549376774b)))))) (k 6 10 0x61d7f55d472caa0d14a0acb6f11a51e82b296551d3f1b1a262a3c2d56951d5e36569b1d4c4ae0248aa2a091e68996d5))))))))))))
(br 151
(br 165
(br 143 (k 5 8 0x49501344629529d2c28f16a629ba58da65fd142755ec5ac7531a6d5) (k 6 11 0x202b6aacd5142809a262d84a9ac33105b96a8da68c2d34a698b5352562314dd34d7a2049d2ad7d535926056967cc8ccd514066a23cb362dab251c32d545b7b066caa215eab2d36f365613562b2b))
(br 160
(k 6 12 0xab4c4afd84d526237498a0473b0961479af202b9adab0e2ca6ac331559016ac9d2b1ba69abe58d5f57569594589533d51e570d2d6514bf54abe2bd5f2fd6ea89a71f)
(br 110 (k 6 10 0x20243aecaf46a8f4d27a5ce4e86a3e95a94a6a8ea89518a96154c7318aab57e72c903ed85014091ebd) (br 105 (br 175 (k 3 4 0x2ac5d90d95afcc5) (br 190 (k 4 5 0xa129cad28ac510d509022856369) (br 195 (k 3 5 0x54ed36b2ac5997ebb) (br 200 (k 4 5 0x2ac92d15532ca64ad30d21ad5) (br 205 (k 4 8 0x55d34b1294bd5c4c915ad5) (k 6 12 0xbb4ad6b156869354355a1c58a5f94f6917ba6a844356653b2453535478e64095686aa66aee421b692d55a5096b5f935325534358a53ebc4d4a54796f559495a61aa990d2fdaba5)))))) (k 6 12 0x5767a9aa7359354b79aab0d44435aa58ab29ad244355645d3492b32b697a9eaca44c6e316de86a3f450a71cea655a1a24a86d34b0a1b394d6bec9)))))
(k 6 13 0x559ac8da4ab323cc58b247aaa59c4c598818ca8269a1c439662ce278311254dd480d6459a824796ab110229602a8a82504b8a82a8d55254052249562bf15641aeaaca828c8a8a8349495194057ecb))))))
(br 95
(br 139
(br 140
(br 106 (k 5 12 0x4e545071568aa2f8fa5297b512d76111a5ec04a0a3a9a8d2d90bb2ad3ad1) (k 6 10 0x1469d15c7362d61064c4d46ab13a51a3c2ac8babad64ed4bb3a3eb709d15c9f23ed6ba834a749113a93a3eae2a473245563251d416c2cb))
(br 128
(br 82
(k 5 10 0x2ecab23c35a62aaa76479433515a479ab27056519068fadc6aa8b51)
(br 57 (k 5 11 0x26a47c8f6a91aad16346ad4a0a6a46aa41168d0f4653769a4c4b6356c6bcaf48d956b1) (br 47 (k 5 11 0x2b4d12d4c5167569b2508a25ad045196e8d4d494af4d5) (br 42 (k 4 6 0xb111a5898b1b58411ebccd522d5) (br 37 (k 5 12 0xad344b7314b5081569ba369b2508a25ad05351965baf428c975697a4f96ad5) (br 32 (k 5 6 0x129354a09bb455549aa5246d7a46c8b2dd6228daa91) (br 27 (k 5 9 0x8b4ecb71465d9a66595c6996e2be846d17a6add4c5) (br 22 (k 4 7 0xbd17b7d163454a4d5126698cb418da2b98a91) (k 6 13 0x5f56b56498c8d35272ada7aaa95b94956b09ab271aa516ceadcec65a5f131625ea526a864358b732d06368ae6289eaab1b17b7d11a629634524e9ea2729354d223)))))))))
(br 143 (k 6 10 0x1135498aa30c534e96ad8a934c5529576ad16765d7ba2945a88aaaa6c25451394b2c39916e3b3e18a8bb1adc5b9a6d5) (br 137 (k 6 9 0x5852913951aac55a142ed5a8f135bea8ab094b49cab2ee531118b829ba58d4f5da772f26698a524c66a5852993b2c689a6d5) (k 5 9 0x2ca46d54c1acf234149e9311c6364c55a889270e652a3d675542fada45acf3165b74d5)))))
(br 143
(br 145
(k 6 11 0x1b24886e34cc525a5c59e96bdab6459cc356d6c983797b6e770e7a7252658ad32d2e871161529765925214ad06e4bb2ca8a3269b550da788f2b4cb43d5c0a66710c932ccb1a2d0e22f1658ce6b7)
(br 142
(k 6 9 0x24ca597664c944baee538e6a30a554abeb690d58632324a593b2c4994ad52664be5649d634cd9655d9f21c12f6eafacf634be96b7)
(br 130 (br 106 (k 4 8 0x4ac6b46d2258ab519162d1) (br 141 (k 5 8 0x15297464d30875491a69d5c39ac61cd63a496365adca70a51bb6ba0a525ae7b27) (k 6 9 0x5496f2f0d397897cad6e2dca0c9d191547365d842ec8b23e5e14ea9465962c699b2d7b08f97a832b5bd144f5455059616e69cf5515065f29))) (br 160 (k 6 12 0x2594a398a943a4f015547d14db5b1f3114f3d10e39c346494a3990e4f6a20e643a04a8a94c9548589aa5288b1b8ce4b2967323695aee875b8932dda72f) (br 166 (k 5 9 0x2eeb5adca5d4489aeed349c34cb78d9512a4a534d762dd9669d5721d63a5cbc9792fa5aaad5) (br 106 (k 5 9 0xa28529a6bb32e5f5f15734cb797d2ca2ad69cd5519) (br 148 (k 6 13 0x11ab293e34d5455ebf452aebbb4d6928aa8cbc5458faacc4644b1586be57c9faacf53f041996b729ce6234a94399729d8759ec621f3e29e274b) (k 5 9 0x2974546d0d0b723d165997669ac440a362ce8a32d3abd0a532cb7a286596f45455398da1ac9))))))))
(br 147
(br 106
(k 6 14 0x1011a29da6a569673464a4d58b535298989aa528f8091d4ed2986d7c4066a49623551554352914b3980c8d050bd2b4b359d5d556034127282a829da3b19)
(br 148
(k 5 11 0x1230b0cf55da0a462bb414d53f988b732eaa32eb70125e555236594f0d056d7e7a9ca0a5aeab13)
(br 134
(k 5 8 0x12f4e4ad2474d156529a646cad2de46b119691b2497a573b2364ad6e285971d)
(br 141 (k 6 13 0x14d307412d73d14d57d4989a6208e98aca59d055f80cbc4162692cd4554a12b626629a26ea63110c5af9baaba9ea0a6a9ea5e57e4b1d08b6e93956d558095b8cc8d3b) (br 176 (k 6 11 0x3246586ecf54f4c65f0520b4d13197d053b13e2e725525319793359549a0c446e8cb8c92b4bd1f1d) (br 85 (k 6 12 0x80a632f23aa6a769a95b254449291d8ca02cb1962c6228ecac9c89f8890557e5f130d19598a92a3280adc5b9964e51991a768e868a62a4b745291a58c04afae6a4c4e5e30697c4e238b) (br 78 (br 197 (k 5 7 0x8b6ecc44bd965dc4d3b0d188a3a5bcac9c95b19) (br 204 (k 5 9 0x44caac951914188a6a92a768ea465ac8b4ee5f6f) (br 211 (k 5 9 0x23244d4998b2cb324c82a6aa0a3b2b1ba92a2cbb) (k 6 13 0x4ac6ec9497c4d19099c45414d498acf2f48d96106a096311476569d92f2d5776f12f48d1d65926598cb474b395a762d665a5f332d577c325698a262b6324be4bb5)))) (k 5 8 0x32cb713e58a83114d51d2022ecd389cbc4be0232e3323))))))))
(br 151
(br 137
(br 83 (k 3 4 0x15298c14d3) (br 75 (k 5 9 0x3f9a6bb5ac2850dcbb2d2b05b1cebe4197669ad33b13a9898a94a1b77) (k 6 13 0x6eab51132cd51aab595f9d90d658a7b4c932ed6b1533b32f0e0935dad69de1ccbe390d214d55acb5e1ccbdb853da64995f5daf78732f4e46d7b5ad3b32f2e87)))
(br 134
(br 98 (k 2 3 0x59ac4c9) (br 105 (k 4 6 0x23c4bc6cd512ead15aa72568da76b7) (br 91 (k 5 9 0x325a2a4a02474a5509635f115c5ace17e561072b43a77411671cf164ad0f23) (br 84 (k 5 9 0xe643a3c5288bbb88eb392e53b2c2ceae3252e53a8cad) (br 83 (k 0 0 0x0) (k 6 16 0x1ab23374c90ad32eee22ccbb3b0e2c664caccbab8cb20d0e096b12348b1cca32accb0e96761d57158d52b4cb1c8cb25c87238ad324ab5f1aa2575759d87afdec569962575f506ae4bb0e63))))))
(br 128 (k 6 12 0x585311ab254ad1b29b290963990ea782b4a96591ece508bd62d7cb0a62312bdac6afdccb6abf4f8da5611b7b695892cf5f94d048db742bf6755cb76a8b78d95723) (br 146 (k 6 11 0x16f4b48c47d7cb193b398a7d2ca7ced2b48d3a4ad1e55cb729d56c526aa8b2e21d1e6769e3583712c5f21d9726b4f50a622a29ea5254d7d23b3b2c59d23516a228b67af88f629a6dd) (br 110 (k 5 9 0x5f59d3b544a2862d5ca755a372b156a2a3634cd95466299d3d4923a2cd318d98b3d) (k 6 14 0x2c2a123c2baea43906a794f9aaa3315242dca916f51c88b4d476a2defe23ab765951538a5d46da5469211b6d2534d27662d11634d4b3d7caface5f2ce53e2d3b95a8269cf43e8d298a7ac5))))))
(br 171
(br 167 (br 136 (k 3 4 0x514ab262d118add) (br 130 (k 5 11 0x13950533659aa8dc64d13753d13362d6165a7331) (br 142 (k 4 8 0x86c948f1418ca1ad50d523e326ea4a9eb2d1b) (k 6 13 0xa0c641465e95b19262a4a76d33156d8da5626a56a825ec64d1404b2cad9653535122b1928435a280a83194d4d32a2699a42b97c689f45e60268a45ab23)))) (br 67 (k 5 9 0x5cc2dd272b256cb8a6ad96c6b18c48d1d446569dab6831515963a6a95f94a6acb) (k 6 11 0x12b4452943501196bf9654a50544657771ba24a559975f94a822ac4b918dd82a6b632628091d8c9199592b466b24a6b6314a9466cf3b)))
(br 175
(br 159 (br 91 (k 5 11 0x435019d99767163658b6cda7ac5a02b5a377322247505bb89332d0e49539b1a772b) (k 6 10 0xbb1cc8332d0d2c662d3bad839b2cbb46ee689a5d2b222129475233fb2d0e32ce6272b0a8d119dd9c26711156318e3294d5964ad1944d4777)) (k 5 8 0x4ed1b43491a7a4467689a569722291a776720a88b4e4ad136594777))
(br 179 (k 6 14 0x1655056b5345bcd595a9298c4488a9a65c8c88cec16b92996a6d3d631969cade871ce4629b1d11991b567629691e2486ab695a635114b9dad691b16525360a54492b1531376233f) (br 183 (k 6 11 0x32d7353c227936a91d4a64a19d93888d51f84ae6aa8c4495a27054a597772364fd96a7088ddc8758e56d9b2e9d92b4eefe58ee6b7) (br 187 (k 6 15 0x44d3321b1d09d95a62c59516aa8b110cb444d595a62586270522a5363a4acd5516220b4abaa8b2f4b62997254ac9dc050d50652534d52de0b3f) (br 91 (k 5 9 0x2ad630eca5a333b2c643b2c91ad6a590161f16cf90eb1dcc48ec643a772b) (br 83 (k 5 8 0xcb2ad1b5fc9590e89a37a70cb9fa379718a8ce6c88a533b) (k 6 12 0x2e6c1cfc6aa0a94c4d3366c8dced6b086d05354c5119198322294b2d9b2e7239f846e468ea234f9da262226a9969ac8d3f23a94a233b44efe62c65b074f44c88a2694cec4a67665dff0e97))))))))))))
(br 101
(br 67
(br 91 (br 143 (k 5 11 0x97979aa2b6528ed0450a975509d569a32315f97a3a91a9668b251911b5099305) (k 6 11 0x48dc3a5b072b4f44ae824b9314052b21b979184e9a2539430d15f3164823d4264cae0b2f101a0a964349d23d299192b13a50c359282d9ca09674b8d156646495928ca0a32446d42689ab054665727)) (br 140 (k 6 12 0x267535644f64f5f15aa9d5cb5aca6ac7cdf2a64e53d8fa7e6f93d93c74a5ab29e8ac94aa182d04a0a3a6aa366fcd4415835653d46e9e9f93d4163f0b27e8f882ab2bd2d48da1ab3aba4f23) (br 133 (k 6 12 0x11b49d3f4f50147c9492f9289fd9e565152f8fc8ca4ac22d4a18091f9e82cd6f23d436749c9748e574111b9ea022ce9ed149ed4c52c6e3e2049d95b744f51d5152349d295063e1614e91ea13465705) (br 154 (k 5 9 0x2f2ad28282a47494f449d1b4a6573112964898ad4a125c47a592f91c94a5a824a64701) (br 147 (k 6 13 0x14a5e99246e22dd14f97d345653ab0a37553545bc8dcf50197a3f411babaa5e9ea831d0538f73d4ceaaa0ca44cd39899413263e1028dcf5419596123c99d4d2998c1468a022b61b23) (k 6 12 0x1114a50529c88a5282942b32ecc93542474faf9be97837505326bf2f48c4c592aa9ba91913b6cfc64b7ece0bd2b417afa5c6f19b1ed53af91eee37505324b30be5ed7eae7f))))))
(br 130
(br 140
(br 82 (k 5 12 0x1c4389438912ead24eab95a2eb3abe8daaea3b7515757d27a98a155a8b392468fa4f1b) (br 87 (k 4 10 0x1564ec5d6f57d2747c2d59361152d52bedf) (br 47 (k 5 8 0x2d4ad37c9caea8d9ab2715a56dbe6ac5c4f9dcb0a366fa3eaf8c99396e73) (k 6 13 0x25691a634f47c5a92eae8ad33d5c2b587a7abe771395069f172668da3e5047795a63771318b9beafc4c5467295a7a98a832712e4e91e2b3514d5122a4b34596e7316a5e9391c54255))))
(br 137 (k 6 11 0x2b4c92cc29e5e6f8a78f9392a7318baa4539318b98c25d5231d7c13e5bbd9315a8d54a6666cc9c56a7aa491752e63352ce3988f1669d27c39a5e4e15f27339673b9be7f) (br 149 (br 147 (k 5 9 0x143394d53d4444c682aba9e9edbc9ea228ea9e98a836127a9ac6cd5) (k 6 11 0x15f21652a6a2c34faf95e9729e85d9c9aa9c1b8962f8a157adc28a9a9f6c6bb881295314d69e284d14c55f34d5c2a6ae0ba57aa52e5383392c5f2bd6f1f)) (br 154 (k 0 0 0x0) (br 143 (br 91 (k 4 6 0x50cf44794e25d4a50b4450906ad) (br 147 (k 3 5 0xb0a373d4ccd094b41) (k 6 13 0xa5354d1364c92cc59e8a29e6614bb30aeae4cf4a5aaa4515234a541a8e5c2be961994b23889379077b08f46cd554db424717548c92954e630a925eae31d7c29e9215ea1584d19ea8294a470b))) (k 6 11 0xad15b270ad939fc93adc316beaad6193a3a4e5514be2a296362af174ccb6c8c558ada9ac32724e8ad46624c692dd))))))
(br 137
(br 140 (k 4 10 0x4cefa2aa98d954ab8ab26493f9a9ab17) (br 110 (k 6 12 0xafc9c25e4e222976289ec9ebebb8a2d7c5bb38633155fc3ad22ca6ca7a8aa5c938dee62a4ef2f13d5364e4458b17) (k 6 10 0x15262c5d5f53c4d4c58b96552e224d44b94f2747e52b4929afa5eb518aaf955939279494f4a66a31531345698b8c50c52852e3bd7e5ec9)))
(br 81
(br 139
(br 140 (k 6 12 0x16ba293aa99aab0d3c4e91e559aab092c2ad535869e584969115655f3e6f89d54e9e6aac25f14bbb85599d3f21697a79cc4eac2559aaaf) (k 5 7 0x52d6a628c564a471f1564d4af14aaac2cc55a94f2be4701))
(br 83
(k 5 8 0xb55545556a48a5c39a1ac923a3ea822f481326168895edd11f39a8257a6b19)
(br 171 (br 43 (k 6 10 0x62c7ca0a3a52855a94b23554148d35c8aba4bd234d491a6b912ad3c475414d69e8f88ca949777216a09aa324a597a529a8596455d4a6465f) (br 47 (k 3 5 0x2161c50b1fe474f) (br 187 (k 4 6 0x11f8ea1697d3c85a5297a3e37) (k 6 13 0x25c198763f862d749ae44ce0f10b5d53da7ace8f8d5c8a5225e858ff4f0fe62d75294b9354752925e91a5297d992c8f842d569714a5ea3d612331b3569e3723e11e8ed1481216ab3569f9f)))) (br 75 (br 57 (k 5 9 0x4751192a62506533f29eafc6c3150b6e925a59932f0e262a331f) (br 167 (k 6 12 0x2a47f1c4a09aa8ec644d5114755f548fe3898a595b3859f48c8811bd523898a912328587564d51cbacea5) (k 6 11 0xfe1d9ab3f37d1f25ead8a0cbeee8d923325b367cc54663e32480aca64a570b4d5191fc858fe8ce7e7e4b))) (k 4 6 0x8fa6286b2485a22dd29e2f95f23)))))
(br 151
(br 46
(br 110 (k 6 12 0x55a64892ec9f0c54972e3a8ab2048f54ea23170e97035d15532bd0d4bd9c5291e4884b18aa8d3ca8ddd2f5719240ae65ce1662a9c59e7a8fa626291f85c5cbeae62f4b0aa3673167a98a023461b27) (br 100 (k 5 12 0x1613e8d62ca3e68c947115192b141c469629a32b0c5a5ad3310a9af98a57d3252ad30d) (k 6 10 0x3153140426286aaeae238af1e56e93c8c62a628084894a868dc5d98a4b2bd2791a5c4c4b2d587e939014c53531696b5)))
(br 53
(br 165 (k 4 7 0x62a6a91c04dd1354bb0e53aaf252af1f) (br 145 (k 5 7 0x85acecba5c4051fa788fd3cae2fd5c4c5395256780a1b27) (br 160 (k 5 13 0x2055914e8baae47b2e59acf3d08f55d3c939aa9aa234910252a2264a6b3143425d071f) (k 6 15 0x26b2547d0d1254f51f4bb5e435015595765d6d5ed1718c711fc8ea232727b0bb98a5474bd2168faa2c94472255ca4a9b27222c55450bc38a4a028fc2caf1fc88b16d2dd))))
(br 32
(br 60 (k 6 10 0xc948cdd2be629234f20286c9c5a9926e92c93a7a551425aa966e9922aca1324dd4897c64a466e911a784fb24a12d523374963750d4f64e7d21a4b9ba12f0d53d9273) (k 6 14 0x95a1a8fd0443682ab0abd7d594d5535354b9288d9f44d2751d958b71c4c549c4ad6eb6d061a3163ec912e59d975b85faba4f230c5268691ccaf9f8bd29cc668976dd))
(br 25 (br 60 (k 6 12 0xa4d2cdd156649ba9192c3ba6a48d4b3256e5391f8bace29c7b27eee5f0c985abe6293d9ad3c8692e6e9927324664a8327) (k 5 9 0x14b375410ee95ace8f92c5387b5b97c628c95ba16af1ba649cc59dba91a8327)) (br 18 (k 6 10 0x2628fa1b4120cab08b2ad6e93c8c4c62249d4add065929a298a3e116b729e56c913d4c51f436824355655c3711c47cbeb749e464c50d345922f4c9445ba79) (br 11 (br 60 (k 6 9 0x29cb7282a59bb770ae8b94e4894b4f1673ba2e3256e4b12b47d6eb390b315350deae324dd8b97c9ea824f4dd80a1b27) (k 6 13 0x68a9691c94b9adadd1bb4914152e026e9a33124e3b94e5b98b0d21a6ecf417caf3152792901a48b73152786a7b9721a6e90b57d41375316490d35647670b767c6e258be2dca742d5f2b14f1f)) (br 60 (k 6 13 0x11f5342860298a3e86d04970ad5354b8098a9ea6268a1aab163ab86e2384b0dd2e33e8fb165f5b90d93c8c959a21c54d346621944c9f4692961ac919242ca952a22dd) (br 110 (k 5 8 0x1b8e70b18c4b9fc4f48e1789753b2e436cf2727e268c6c5) (k 6 11 0x12b525014c51f2922cc9d2867a98a3e86d0443682ab10b59d974b9975b85fab898c364f2316e62a4e0bb3ea1a770ee53a4e653464a988528dc4b08e53b3e5f14e516ceaf958c542e3ec9)))))))))
(br 158 (br 148 (k 5 10 0x1328daa7014351f4ac47d6e9a9beab9018bd2c52d6b5f25624f014c52b4356b41) (br 142 (k 6 10 0x24e47d5149d4a47cdedd2ae8fa4f1923262d2d3504c8d152aacbb315ba1bb61604938b7a5abe4eb456a246325d) (br 154 (k 4 9 0x23719504244732be3298a824ea3717) (br 160 (k 5 9 0xa7a3f1b455194cd2b16e2366ed3d6793a668f8a9d5e3317) (k 6 9 0x2731949cb71a255abe345018cc2c6e893b75698babe55d2746d258cd645096a42c80c66ca61d9b5cea655d27af901544c54669646569acaf4161bec9d6d17a52c2dbaafa974d))))) (br 165 (k 6 12 0x94a028ccfd2359c28298d3e4757055d3d559a91d4fd614e6324651d6ec5c5ecb555d5248e331f0ab98ac3acf4f14f47c67abac65b97e460bea78e7193743993fa798b1f8b92b94a2279) (k 5 9 0x48c5296b013445ed04c914520656dd2824ce2e9a8e693c6491a830d))))))))
(br 89
(br 137
(br 151 (k 6 12 0x3153530e23ece46cb0dad4f11e8e46d3b53b4c51d11698775589ec9cd33170e54b742a2a3a936b24e9ac6cbbc3b5e49d065346fcf531374ad6988d2a4d31526999c573172729d5705) (br 148 (k 6 13 0x34ca75dc62952a88546aa80ab4c54c53d699924c4d182d1cdf1393560a469065ad56244d96999327) (k 6 13 0x1c4b1049e9aab5149d5855a23269a6b4753c9ea729ac9c69a4f1f8d9274e5aa6fc1458cec2771b584d5a394e23698a6747356ee1ab47b39be2a4c59f88d9ab0531ea3d564f11)))
(br 134
(br 151 (k 6 12 0x5b5ccab2af23050d1d579188d6e9936d2e6b4992919fc6ea46c511fa09561ce46b708f4391f4ed6e2dcc953b4c34ee65ed6b62d315364727) (k 6 10 0x11948c91a73413062de466aa8d3b11d3554648d279ddd4ac956649a6a0ca449c8fb4c52a364624a2594b235092355923649393553b4a682b123b3d))
(br 128
(br 85 (k 4 6 0x13d28e3154e48d6f2f056d04dd97c9c48e4eb1) (k 6 9 0x11b0b5376372f24e3765e58a3d352b64bd5b8dc8c93a6aa09a62954b28e5aa8e46588468f25ac8d4b97b5442cc52de3ea3a4e5f49aab53d2f56a256b9d1c9ec9c5dd2758c7da729))
(br 110
(br 85 (k 5 8 0x14e98a32444ad95c144bd3dab93ba39054be4e37f165dd8737d5751efe6b) (br 78 (k 5 9 0x12f4ca8c51d46a54f4529e442c7f315468da623cc444ad1f93a16584ad8c9116c85b4cd5305) (br 71 (k 5 8 0xdf4950b2b32314a98a4a8fcbd1114a549b3052ae46d0ea394ea3) (k 6 11 0x5e91f4c8d94f55b2f13256c9468b7c8f9194acdf51d1fa596f47c69cae5e24f2b27e93c7e0a0d3438ee9394ea551c939ec6c9295a3b9be5394f4153d37d2727b2f47e3673))))
(br 140 (k 6 10 0x28a56d5d2546c51d85514c428c8fa1daa4e49d2ac54946a894a4eb563a2ad9215a549bed524e9ec6e0ad1) (br 104 (br 146 (k 5 11 0x1635719cb721c29d1f85ada62a4eb5246a12ac5394643d54476528d956c9) (br 143 (k 5 10 0xde1bd528594b1bd6e93c14534d582d5482a3a4ea84a28b76aa5323236c9) (k 6 14 0x94d2d552daadc8c2a55a3e91b0516a2775751c9dadc87918ab648a3ab61b8ae4394ea927ea3add0b82a4f2b0a3c8e564aeaa16e85cae0b4912b829054749d42d425aaab3d))) (k 5 9 0xdf1a6559292ad9291cbd3d15646992b128c46d924752f69aaa16f454a6471f)))))))
(br 110
(br 137
(br 136 (k 5 9 0x569768f3142ee4e3f98a9d0ad1ec8f93aa26998aab29b1b) (br 139 (k 4 6 0x9ca9a9909d5796a5eab4629a6df) (br 157 (k 4 8 0x192bb8d6971dcafa9b6761d69) (br 163 (k 5 10 0x46c25e568d97655959535a646f0e2f4c9536e65452734e0b2f) (br 166 (k 4 7 0x3bdedab62ecf2f20b27) (br 151 (k 6 16 0x11b2362d9763d8a8e5d1f35835e5fae1ac8e4191e2f441b2505db8bb2ac8fd3a5c770bdd1533545533d9314e551958c95dd9c92a63772b264a1a92a6327) (k 3 4 0x29eacce4df)))))))
(br 143
(br 134 (k 4 7 0xbb51a4a6fc75750bb54abe6998b2f) (br 141 (k 5 10 0x6457b3d2166989e94b0b34d7a5d99262cbc5088725d275d99305) (br 169 (k 5 9 0x1a71748c34d5135881324f6b59175dcbc27a91c2d7a6295a57b7c3263a3252785a4725) (br 71 (k 5 10 0x25e928994bd4d247254e57a25e3da16bd56d1433e4bcbca34e525a2aec5193ac5) (k 6 10 0xb52f4ad264324c626a7e68b7c85a47250f242ca751a0a9d0df2b456ad4c5a29cc28abb5690a1aca7518bd2b49d6fa4a81)))))
(br 71
(br 173 (k 5 11 0x10e53a0b1b246a337c8ea47254442174f5eab43c8d651a22c527abb) (br 167 (k 6 14 0x910875aa649710e82a849d0915ea8c8d9264594682a94459a649a9c46d46414a3858a34151646d26a90809470b12d1b5eab44c9028ea2251aac97a7a5191d4450ebb0bd3c90b48c8d51a22c5) (k 2 3 0x10b22cc5)))
(br 167 (k 6 13 0x264ad559272f21d051054e8b5324ad2ed02869051dd5693a0c97a16458992b68a12b5192645af4ad2d5022168c98aa322cd38d8ad2d48b4e8b586956a7) (br 173 (k 5 9 0x2c693c6d0d13f49e3a888ad82a2ea727e8b9dc889236fa2e83) (br 149 (br 147 (k 3 4 0x274ab4351b) (br 163 (k 5 14 0x1024ea1a25aee29c99544bf2f4ed23414ad1564ec44aa90e258a94655f2fc6c88a3677) (br 111 (k 4 6 0x8daf4ab2b4c521a4e956af) (br 171 (k 5 9 0x1dc9729d1914e51a36a9222b509d888d2c52b440a36bd) (k 6 13 0x9fa964193b53ac6c7aff9721652d3b18b65365834049dc2e5f77050556779792f5392f29f4f6f22249453aa32f4eade2168ecbd39a292f4e61b670498f65d8f32f4f5053b90e298be4bc5f436cf5f))))) (k 4 7 0x8bd1480a625a992810ad858f645a750d)))))))
(br 104
(br 137
(k 6 12 0x97a4e6fa375f51c51ebf3b2d292a9a93c45170c55a90655a2e6a8b2b16234b2ce1f4d52b5524cd4d4a5314691b3564e25255cbcdfa8c146a91b4f531829be9da4b19)
(br 143
(br 93 (k 5 8 0x35c8cc94650520a649425f232829927d10535666af) (br 81 (k 6 11 0x2d45ab24af1174656a1e4b52856e628869c46b285925f0672dd4745cbe3995e4394c21d92469424b929aa8732be0a8ca9c42d195a98a8f) (k 6 9 0x21c4b56c4794f2b25f1b0c52c5be296a75b83cad4c52c51e8b15e5a91e2d4c9499ac8d905459cc64aaa82a32414c9465267b)))
(br 149
(br 83
(k 5 10 0x43417caf25e52889574b2535514a42cbea7a4e8da2257c1446e0b19)
(br 71 (k 6 13 0x16a56963570aba7ea35a8d63d92641576871225286e25a5cada022f8bb5451943d1c9184188d4982a9614b05464961fcbe2ed0ea3adc82a3327) (br 47 (k 5 10 0xd554aa28cd1d5715c8749c43aae293051034b5b8af6fa4e83) (br 41 (k 5 9 0x21a8d9aa9721c3390e8dd1d5749c438ce2bd7f2333b4bd6e6f88737d7faba4e83) (br 35 (k 6 10 0x4ec912bcdf4bc38a9280d1c4b8f65dd9c8749c6aa22978f64652e6f84655f675dcce4ed6369c92a229cd9d9714982a46a5cbc43ac6df5ba4e83) (br 29 (k 6 12 0x65cdf5bc6bd495cd232af2f4755ccb92fbb8b762d7737eae8349c232a89ad2e0ae85ad6ae5546f48e8e93d3c9d95ed38af4ee8e4eeae57cdf55d6f7f) (br 23 (k 5 10 0xe21aa2b9c76680a5c672228749c339114392e2772f5ba4e83) (br 191 (k 5 6 0x4bc55d5d6751c6725e18a97a78b737c9753d5e83) (k 6 13 0x25d272ac4bd6e3392eaba4e83055a366b4b81ad2e3390ea30ce43a2c33a4c41aaeae48caba3a4f4f2da445755853955c82a472f37d27418dfad95552c3567e97c8d199289ca53234660367)))))))))
(k 6 12 0x9721e4a80a63230abad4972ae4a9ea634b1aa52c65050a7a5e93c95014356a52d0b5545564b4f435921466f96f1d45e3282a9ca5a3282893c94c941452a0a56a2f194354f5b))))
(br 98
(br 137 (br 140 (k 0 0 0x0) (br 151 (k 6 14 0x43495af63dad66f8e2649294374a444c9cd91b192abc8864c6d0dc38a72ac53aeeb3a8f69beb4c4b93e479928d96a55a4f5f) (k 5 8 0x11b2bf27494df09d2b56a2569d2f5921455697b4737da71116a26592699bf17))) (br 143 (br 88 (k 5 7 0x1950d46c4a55e48cd339a1a830a38ded339a9c1cc8d20e46349428f) (k 6 10 0x94ce4ad37d1b23a5096a48e5252ca764a8c8ba8e919258e8ef83253750a5a2c8309d43507731063bd7d9209e93325476982df16b59928b4ad0b91cbc4663a4c6533d)) (br 149 (k 6 13 0x123202308e2549921dc69a3c475dc672dcd2938589468f2751b488ab2755f2526a28e3a1bf1da5c6469857a52c9266d22dcaf91a330d) (k 6 16 0x1a6aaa97252462363e916972ad5549cd313a47a365592f69aaaa792d3c2f4c94469f310d3a7cf411f252b485a8e9da46df46e9f1923a53c3492a629e9a645e3286894b4d551258ea2f194354f5b))))
(br 86 (br 130 (k 0 0 0x0) (br 137 (k 5 11 0xa3c7d27948df8bb4c9aad46ac652f053cbd3b69c3511) (br 140 (k 4 8 0x91d04d54eca2c5c4794f354f50d) (br 143 (k 6 11 0x17d29b410bb16d1a8596ed52165496e92ca497a468da842174157d29a2ad4578f25159f1b56945d2355c4194e9158b4c4bd51a08a4a4a53cbda6544d32de470d) (br 83 (k 4 6 0x11eb11354a682b516758b4d0d) (k 6 13 0x2c458a832b0a1a089ea6b415a8ab96ed54a4ab51e462c5a61574f1764398b51c8c21b414a65e9ead424caba7d2ca5dfc496164a656b4abea594152d295ad9cd347823e9f2334eb701)))))) (br 83 (k 6 9 0xd32d56117a5bc6cab11f1cd625791b2aab74956a55ca42be32699561a68cd9d6e2f6371726a2c4af2f44790b4d54661d7347d6eb5a09572f) (k 5 11 0x43adebd2c4ab2ec15f2a61a85a6b41978ab4e6472b0a0cbe8a47a3625f412d55534e1a5ec7d13))))))))))
  · exact (br 147
(br 62
(br 67
(br 130
(k 6 12 0xa932446e32bf2334f2333d4c45fa6264cac5f9ab1f2b415d41889aa97b444c551648d194864cac649aa56902688b30d8885a94f0d224d153c8fcf5b2cb272479524651f8da5edd)
(br 140
(br 148 (k 4 7 0x27a80accad344b39061cab65e94ebf) (k 6 11 0x9334c6b20c6897e8f2cc35566809a26e8b328ad1376b224cb729c8f2ccd5b384e86647a374113a8691e690d28693b771a21177750982d5086a7aee6ea7d7f11))
(br 136 (br 95 (k 6 12 0x56c114659a49f4e8d96a91f0753c4e8d24789cb44c16aa372b0a0b2d3a479ab2519641d8353d339794932ca7116ca4f89534dab0d102449a2dd) (br 151 (k 6 11 0x21a98a4a689676ea9eb321aa712d48e026e92d3253392858f5f552eeb0cb523164dd29e1acb1022ec8b4ea1a4790f6a9a707) (br 172 (k 5 9 0x53e1ab323ca714f0711ed115f5a92e968b291b2c23d6a5997add) (br 193 (k 3 6 0xdd14e698f64596767) (k 6 12 0x2cca732cd137415cddb28cb2cc8f34853ddc65d14b34a48f3d8cb344dd4952b8586ea7492d168216637ad49743cd36ad9c6e9a228b014c54912d65c9453c3486a92d1376cf91))))) (br 146 (k 5 14 0x5f9825a9a6d52f5b264a1a5466280a1f2f0b543d2d80a1a6e9830b) (br 148 (k 6 12 0x345972476702cb252d48e1a9eb2c8f20264996a7123ab8c13294ebf15743e1b3125a6496743e031f) (k 6 13 0x1474ee92969a251e629cb242fe5e699a287b5446d0f42c694ec75236820998daa7411d4814364611e59c8d3b42d7a4bd234f66a4bd0b43c85b4dab01))))))
(br 130 (k 4 6 0x64c7c97cc5110b75f95a88c644653188a5edd) (br 140 (k 5 11 0x8d15a60a4611ab72b4c19486497a4088b415dc9f88afc2acbf1ec9f88a4630652950c194a473d) (br 136 (br 95 (k 5 11 0x99cbd413541988abbaca4f949364716ac1c5bd4583cc4c51aa62cac2ad3edd) (k 6 15 0x142b6c04dd12b4c54f6582f6e8c927cd583a5441d2b83149293776861699889254ad2848323c91a5b4f12db1d0cb380a6223d014c58a0bc896e83ca748f1924eadeab1526cd146cb560f2f)) (br 148 (k 4 9 0x15746d964794ea1cf4a0a5a47966a1cbc95) (k 6 13 0xc5858bf8bb24355963da763762e4be16d90a8b24d99792b311aa1526ca042ad452348135cd4bd0b7659a25688247b565e4f4815e5592b2bd354ba2b2995046889f2856a6095ad53c92b01))))))
(br 57
(br 72
(br 130
(k 4 6 0x1a298c7c27e2250e3668c640f71988a5edd)
(br 140
(br 145 (k 4 6 0xb32fc4c9930717ea2b36634ddb293f11) (br 136 (k 6 10 0x11eb3374a720e6ed64c51822cca7b3a5483e0c8d856e346f164dd25262e8b773481155a5e9bb8b69439a093ebf) (k 6 10 0xc12f48d264305255fb2447d96ada365f52d516862c35b28b43ac88da5abf517223055b2368fb2e7a2e29ed0ecf29)))
(br 136
(br 131 (k 6 9 0x5f864dbe5eacaac8f152374c52c53a225013755656d1f610a9314d99792d6b562366ceacd142ad5a4a996d5) (br 128 (k 6 10 0x32c374d24f9aabf25419d431ecb7b3ac443d23569299697a1325aaac8f46dbb2f0ab5f94f539452ad67831bb59) (k 6 12 0x952fc4eb1698ade408b12cc6b254bf55a36dd0f653e5e292649526ca1699cbc2ca54629126ed6454afe4acb)))
(br 148 (k 5 12 0x17e9eab2cb11e8fb54cfa7a2feb62fd62ac91e5393d51d5965a3f1b16b5061e8da2f2f23f43) (br 150 (k 4 7 0x10b4bc2932fa09795e94141e464be6b01) (br 152 (k 5 10 0x649826cc1cc5374aa9ba5ec051b202688ae99c5c83a3723) (br 154 (k 5 11 0x6089e9bb072e6a7c2e5e555795148f8b8a9c1e466ac04a792f21cbf4f5968fb645998ac9) (br 146 (k 5 10 0x166cb62e0ed9304354bd87c041bdba4f5418098a4f5a2608d164c2d3b0d5809b2649a2345bb17) (br 162 (k 3 5 0x5665e8b9ab41) (k 6 16 0xb0a37592c2bd3543571a41d1b3567a31aa1afa8d9ab59132c6ea4a95e6cad8885a466ad95595e57d17a6ad573242ebb410ab35553a0d445565e3564749))))))))))
(br 101 (br 83 (k 5 12 0x9aa3e8ca0a6e90d46592327864725faf0c923e6c2256a569326153a4296c4165e5ae22bf) (k 6 12 0x26b251d52e4591e204893253ab508ca3c8b5a982991324793ab71194ca4a609a25b9015fab42d4854c9164792a16a9925506b3)) (br 131 (k 6 12 0x465394c52d163010ae4f945358f629cb345853a2d5b16f162670d274b3d1676bdc4469b544c6233506b599a6498b63db16304952cd161eef72f) (br 143 (k 4 7 0x11b809a286ca441966689bb052026e9a30b) (br 95 (br 157 (k 5 10 0x119344dd4f50d21ab7266670b719d9788c9434e1a9ea4a6ecbd1b) (k 6 11 0x1114d5052d6478ce6996623d265aef66b2226a85a8db6b6098b6ad9b56d6e21b0153d494f5314965e8b08b2cc9356e029ea0a504a094f054a63222ca786a4b1b)) (br 89 (k 6 11 0x1734ee369790f5ccf6a7069c35018590d4c5254650134cf68f2e691891c0519435a641e5c48d0f80a0a34cc943e4a1ec8f8c9bb670752235122d313261a9ea4a8c9a34f) (k 5 8 0xdea7ad51943cad1063d916dd13b1ad061824ba0c67a7916d1)))))))
(br 52
(br 72
(br 130 (k 4 7 0x98c7c56855ab49d888f71923288ab2dd) (br 140 (br 136 (k 6 15 0xb33745b53a6e8d1aeead27ca9324b5374ba3c855a36ad2752d13a8db775abf0b32aece9506f10c5968cdd04a3cd05775f92b8318a369bb59) (k 6 10 0x376b2b3a6456a044c95abd0e2c915a2b7430d12195f8fb2e7aac943266cf294945b88f4957e24abf25494cf59717)) (br 148 (k 5 8 0x15644566446ce1a2bfad8ad2f442cf596a1a3f01) (br 136 (br 110 (k 5 12 0x2b4cb28452599b3a5eac8c91bd334951722d7eab2049d15695a037d25f1b) (k 6 14 0x9d11e2cc89284c5254b127658cbd59a28952cca1558b5285ab070a2d04792855a2e97996c046a85fa8698a569d124813551bbb8992c84e8b52eb5abf0ba98a032f5671acb)) (br 152 (k 4 8 0x11714560e1e808cb2fe2f254b4ac97b23) (k 6 13 0x8dd64812f45667ab28d9566ba264a9d8b4b41544d51234be826ad25451074cd92505a26c8b12f602324c534501859496aa7617f411626ac062f252169da2e217412f6032d))))))
(br 130 (k 6 16 0x6a90a479830d2229c97e47850afdab1921a8cab447d2b6a98297b4417a46a84d98c95a68a9e98a7a2848f234952749f2ccc12b61a2c90a51cc98fb2c459a2dd) (br 148 (k 6 10 0x11e2557f0d17e17f113548fada371921e689413457e41883346b647c044357e535a31f2462fcd98c91988a02cb) (br 133 (k 5 11 0x10e829e9ab0123ed91aad14e52d202609a30d0dd32e47a9f0d598dd27656256a0ad4dd48d9711) (br 151 (k 6 13 0x2aa6894598c1cdd0b54cd7e689ba4191e4ccd1599771a24c9648537596a7c346585dafd3b32ede99a7b252ce505255f90647832d148f3560e1455f92a68a2c83a79233759701) (br 136 (br 101 (k 5 11 0x13a56afd6702b72abd98c830cd7eb3ddc6497e5921a47a36dd) (k 6 11 0x359764191ed13748391e5d8f641ab44ec6b0ec7b868932b4956a91e29f598d88f376ceb3145478bb22cdd4e9494cd19345016a8b334c5b8ce4f93395a2c8393f3b8684c5414eeaec6a8a8b2d636bf)) (k 6 11 0x3048d98265cc54919660b24344bf32e823a9025e82c8e26eb2d3964c652d1961327f55cd98d957478b12361b01)))))))
(br 47
(br 72
(br 130 (k 4 6 0x1414c45ba36305a3191171f15add) (br 140 (k 6 11 0x8dd64404b3314ddacc442ccc5346b32918a5596e60c5c22c7b27e2291a529516e5594346e5246e46102249143327e22bf2825e8cb2b71b94a473d) (br 136 (k 6 13 0xdd06ad9e02839ba8760c6e98a9502111479a091b4f85ac1d254a5016aafc5aa8e2e6a7a865dda185a66cb2ccbf3164a099a0a1e91ab45d4b494af42fd568db76022c699b2c7b5ed3b2ae0f2f) (br 148 (k 5 10 0xcb255592fcc135465ab6acc6c50596b3a164f5458bcbc59e8296d0d1f) (br 128 (k 6 13 0x6c90e3ca345651a39114a4944750dd9e82ce5ed10db5523c871e68299055902cb20c8f157072ce5e15a32a64819e8815fcd4688bf568999e8ba36b5447aa65f8d9265aabd) (k 6 12 0x559421d4bd6e92a5fa3e83b645565e2ccc525616c91072ceb25b926649164bd3d50495354c985a7632c8324c5fb662ed10ab32e5f31))))))
(br 152
(k 6 13 0x5ab24bd4b5011ba23c689ba9d4351bac98f48ece48c9f5fc45351966ea36a391b8090f868506decb5450f92cbc56e024650d405968fca4689665f9ba444c9344c1658cb3765f05)
(br 162
(br 148 (k 4 8 0x5997f01232d12329ab2c80a6b5b4f51f) (br 136 (k 6 12 0x11b17e2fd598ca6acb276ada6610c6f8cb44b9ab6b3a9e5f94e20d6734ca72feee23d6729d4f218df0d2ce4197e47ab665a9f012be9d8bb5ed3b978a14346bba955ac93b1eccbb391f07) (k 6 14 0x4bd494e4a0a730521a8fb25354b4a0a1e86a1664a732512fa09aa9ac046482f56147d42cb2ccad374a9324d182a7719)))
(br 172
(br 42 (k 6 13 0xa111c590d388a468ca0a8f25a91a2282e644650547df485a5a8ca0b5320292a0f1b19620268a857e46566d52229c8a7265a280a3264c3465a0329) (br 32 (k 5 9 0x659a3194f442d9668c9453d665f8b565c34356228ca1b0713e53c04508ca59a1add) (br 2 (k 6 11 0xd14153d4a456d665f9970d1a24a59691c644c91edd22291a6b07142609295ec04324bf92a7a4a850b2cb3346322cca1809191ab118389d54dba2544056a5fa84a91a250b261a2d) (br 22 (k 6 12 0x88992cb193250a13059668c6456d9753d669594e3557e16aa123ca727d970d1325e98251d4301196a993a434f62ed1edd27686a023550d88a3691a6b07) (k 6 13 0x1aad13743653388a1e9aa168dc94918a12d62264c344c90d375426097b01047185651ee23191a2869bb051969ea0329)))))
(br 182 (br 42 (k 5 11 0x10f225ab0134480cb46aa37112226ac341aabf88a7b191618ca230521ac9) (br 12 (k 6 9 0x4bd3942c6ac044065e40a4664c34838d5436ce3549f5fc44434bf8892a9ec6451c6accd3d8ca568fa1b05) (br 2 (k 5 8 0x40492c450d4645053d8cc14c90d580a1a17ad9929118c8a0a7b19829922d) (k 6 9 0x649a32514e54c04889930d05eafd6788a7b190c1675755863288993051ba46cd580a3e354c986888b64c9928b397f114f6320d1a0a7b193260a2d)))) (br 192 (br 22 (k 6 12 0x5060a6aa5a9dc646ea3311405291115a9a30d2728cc944be2227ad95e53992a324be5232cd13760a55) (k 6 10 0xd559d3d0d523e4a86cbc659bb05197291ba3451192a02444c98691151d3d8c93d344dd47d0d82a524121a2fe228c888c355346cd582a5222c4c9764e982d91166d17627901375a645ad46ac3c8219)) (k 5 9 0x8dc44d54d4356229194d94d9c80a5a689ba3564a4e5655361a32e532f13953e1a8f9bb05)))))))
(br 42
(br 72
(br 130 (k 4 5 0x2628fb44888f719222dd) (br 140 (k 5 8 0x2645663640af4c9193172b25592ac18409569f5fc4459d43ac92a2b4c132e7b29) (br 148 (k 5 8 0x8898246d66ad887cf55925b2f6592da1896d9e3f01) (br 136 (k 6 13 0x5acbc87324bf92a62cb15b14253a2c831ed1e65902559ab0706ca0ccb1ecd3478a12b8b132a8a2fd594be366ac04448aca24d9162c9558d940a36dd) (k 6 13 0xb0af48127ab6aca41cadd2abb41544a8b546ad14649aa324d56c8c9375171a30ba08b1282d580c946c84c9628f14e6ea04acb560264cd48d844ab26ca032f92a4731262264b148d355e479226032d)))))
(br 148 (k 6 13 0x1664191eadc04ad46459b4413268ad4b327cad29e1a9e92d48e025653d8cb2c3460a58898d9e031f) (br 134 (br 130 (k 5 9 0x11f5ab2c8b29ca9192b33745b9165d9664b952d1) (br 133 (k 3 6 0x16a919a66ec44d5) (k 6 16 0x29cf6b293e5f8afb06bf4b4dd59434e8b6f4ce5f1112d34e22d554c88a1e98d354717e4f8d357cdd41cb397cec465924bc5727e2323))) (br 130 (k 5 11 0x11f065af4c1235425395259c6498a7a8fa32a2aa66ab448da22dd) (br 140 (k 5 7 0xca40af456a7260d04c91ba27d1b5f88fb3c4468996d5) (br 136 (k 6 12 0x344dd32c4ad7e6e9a26595736533cca3c34ccb47876495a94c49223ccb2b8499a68f32e2c508bf32cdd47df45f95a988ad688d95660345196d50bf29d2b32e026ea631b) (k 6 13 0x15983a3f0132cc14b414298a05530dd4b576698f6bda3c5aa1e9a9a696b560e2cccb8dcbc2b52f46cd5808d39c982658d568897a730196c2c55d1e25abd2c4a7d063723)))))))
(br 37
(br 72
(br 130
(k 4 7 0x98a3ed109f5f95a598f719236dd)
(br 140
(k 6 12 0x18359166374c5acb07112b268ca51704095c9f60e2294a540ada0c4465b23292286e9568bd053b48d2919929204abbb8219bb114fafc2757aa094127e5213ecb09f5ec1e473d)
(br 136 (br 110 (k 5 8 0x12b17e62c872851f61099366c28110797aceac92a5faad1b) (br 131 (k 5 9 0x2c6de2bb169d116318d63d9668f15aab1124c8b1566926cd144a962284cba4b32ac9b2d5) (k 6 12 0x5f8b794f6861699cbc9510e97aef59106bf9282fedeada672598b2c598d55f92a2fcb3588bf23cb3c19234b45d1b65e162bd1b6b301))) (br 148 (k 5 10 0xab24d5b17ecb1ac830ba5ea5aad95a8f246b350d1f) (br 150 (k 4 7 0xd1325494c42932f23723a0a6a42d7b01) (br 152 (k 4 6 0x56dbd0146d171625ea3723) (br 154 (k 5 11 0x2fd6147859a4a87cbd1755a8a2b479524996ac044057e59a5617e454ad968fb64c9) (k 6 10 0x114851b5323ad0446e46b1123568dad522e4f4b185af46a9626090764a02404dd304c5344c985a761ac8f254bf3262f25))))))))
(br 152
(br 148 (k 3 4 0x1013451f1a2cb) (k 6 12 0x40458c3417ecb4e93351d6f478b3c1ccba284fa8f1934ca7a8f2d17e6593f238684fafc8f32e37110cb88cd4868bf1c4b34588dad48b80865dbd0192cbc4357e59a3e3052f689ba304c93459705))
(br 162
(br 148 (k 4 8 0x5690647c04d10bf2cc8f8ca7a9ab2d1f) (br 136 (k 6 10 0x23d4f86a02b315b8ca0286afc358f6598bf5d91669c1c32519414bfb08d932482d86ba24a809922d1763392e17c889720baf2036741c80a1abfbba6acb) (k 6 14 0x2730521a8fb25354b4504c997c9497ab29da8e1b4b11d68221f2f9a9ab0117a6482fcb35a8de99917776455d3460a9da1f19)))
(br 172 (br 32 (k 5 9 0x929298ca1acb17f0712b0110694916d113253e1a5491e94acc2fd078693add) (br 2 (k 6 10 0x1764991641afc2dd3228f7718294d85355a8a6cb13a479aa23d8386a52d124a82a325494f8691e404d194acc2c4c94161a478bf23ec2dd) (br 110 (k 4 5 0x32c82a329d0632a6c28f13264a0b0d) (k 6 13 0x182a1458d613ad54bd262dda641afc8390641d7645b445a885a6aa78feb54b9822857e2757620cbf41c8f5b8534fb2c5fa9e1d8d32dca96a8ae1930d464ca478cb3456740652b3)))) (br 182 (br 12 (k 6 12 0x83a4b1111647953014646aa37050d5808d55347520523444c98689e886d93264a446323551f3750d46e0a2d) (br 2 (k 5 8 0x43499a4b11465052f44e902c92c222d258d905869192a5aa435924653a2d) (k 6 11 0x82a03410a9809928ca0ab50c94b5196595b2523e92a0e56ccc6590659b446894259a2c5a8b6415192a5aa408b51bc8b496364454d25a8ca1687b55058690d64925222a3c653a2d))) (k 5 10 0x8323ccb5ec34e4a4c9a2d91a2459b42b61a4353a2ccd36a8bb47982b506b435963d9167f43d29))))))
(br 32
(br 72
(br 130
(k 4 4 0x23ed118268c644295add)
(br 140 (k 6 9 0xc10ddacb07110c5ac9a329183170dd88a464b6529511e60896b2c46a82b730652918219ba9f88afca0a533d) (br 136 (br 110 (k 5 13 0xb35f41672f556921672f6c992c1ab22cd0b4a97eab1b28125f1b) (k 6 13 0xbf3247b2ce1932f255592fe4acb116699663d931364ad4eb1640895284ad559493668a6ac1c1672f2d523254d32fcb1568ba4a57a4a65b01)) (br 148 (k 5 8 0x87916bf27acb1965fa2e91d9c68d6c5facf1f23f43) (br 150 (k 4 5 0xa4b44c94c448e822257a4be6b01) (br 152 (k 4 9 0x1410659ba8bdbd834065f250b155a3723) (br 154 (k 5 14 0xcb2a248d1e4bea611eaaa9f2f2dc6597f254acacaf307558a4cbd59a28cb6ac0423cd580b04c9) (k 6 13 0x156a9133551e4d95e559354bcdb4566823a96223d7a6acf41ba99236826aaab490ad2346d35683451b258982504b12f4d5809921aad130497962c985a762b26ac04c11aad13262f25))))))))
(br 152
(br 148 (k 3 4 0x464659a30d28301) (br 130 (k 4 7 0xd1375394bcad232648ad68b2c32e1ac1) (k 6 12 0x5045c562ac902658b5345930d4b486c045bd1e2824fafc6eac468d653a41c56b44cb4068a34d1948e1a28219b06bf32e37110bf88a7b351baa391b809a25bd5143e4a48cd343e1b2f)))
(br 182 (k 6 15 0x2c4ad2a5025e88f9a9aa91c04205352f6032d324375624b50f34d0b6a99291c3483945689ba4ce1a1a6d93264a80c445e98213a969ba5eafc60d656788c64234b3346326e9514461a9e9413263f05) (br 172 (br 131 (k 5 12 0x13d5052d4e5011335450192a7a9ca5a86cbcd508b214d32ed02358a743db260c4535) (k 6 12 0x3442848d4b596599a3194f4464c9658d568c944c916929256884eb4499494b565c342cd7a9e8cb86c045397e43566dd)) (br 202 (k 6 12 0x3746897988c948d9ab011924e52d496230d1ab1921b0521b292729aa5a68a1a648a4c1cd125b012aa96b230d88a46446321970d3752b47e0a15b014665345) (br 212 (k 6 12 0x9d24b0d2229ab552911a568da2ecd322cb6494d16c8d5878fe430b3a5ed92662264a0a94d843f9055a8d587cb488a523461b7b24a356024e549404c93230d889114ed238c896c065345) (br 222 (k 6 13 0x4050d0d9225393257eba92597c44baace9ec644f6329cc15290d5809a2969929aa1a91a0a1b29ca93074046597ea7c36224453b48e3247e5345) (br 162 (k 6 11 0x149505354b525179366826aa6b011a264a72a48bf32d918692d80c445057eb38bb94e46b2cd13760a9d88d91c6465a929ea3f29) (k 6 11 0x3746c9a21aad92257988c94a39b28d9ab012466492d4955188c343461a95a3f0525ab2a7aa9a82a48689bb05a3a7627c8d306471912a5994e4ca8329)))))))))
(br 72
(br 130
(k 6 8 0xa0a8ad925e4291e56cc4649b26891b59c7c5b9828d855b05111825695b25716afc6d7f192229795add)
(br 140
(br 158 (k 5 8 0x13abd504132cb3d8ae2f6824fca432e82608ae374c14f84faf60f23) (br 95 (k 6 13 0x204752f4c91963895a608de5b9924b722ac8c1b3ca4324e256983230422b4b38b3c1d948a10d773753f11) (k 6 9 0x5ba3660d6448d1e4e8dd0b36ea1eb221f07110cb314d1acca45b98317060b262e156572367b27c59e0e2259e5295)))
(br 136
(br 131 (br 106 (k 4 8 0x954eada5ea5abf12655ab45596acb) (br 162 (k 5 7 0x4c955a49b32f2c4548f244955a49b3672aaa4a0359) (br 85 (k 5 11 0x595334045fa5f6f0fe808561b9a62df0c4e9ba56ed49786f5fe9c6e94256e64bc9538b) (k 6 10 0xc52544ee5e4ab06ac89dd052f27d7e58a744bcb14ee2c69916598b6142b7dad993db362cef660e5625e8b34f168f)))) (br 128 (br 172 (k 3 4 0x1b46aa52bd2c2dd) (k 6 11 0x51529354a093e2b5496aafc2cc7b2ac75204d5b3a54156bf15aa715640b74b3b3ac4539662a5493157f83054d046ac3d23568ba2a5991e4994a65a4a57a2d47945cd926aaaa65bb2f)) (br 110 (k 5 10 0x58a74811124cd6fa7b06acaac55afc5f95a2b8ca408ad55cc42ccb14e97e132b160cbf55cad1b) (k 6 11 0x58a3c9d04499325164b3ddd2a4b4c948d0e2ad255f951684a49938d364a7b430b4ce5e56d3317e8dcae62cb))))
(br 148 (k 6 12 0x22cd30ab344995bacc22cab5fa0ca7262a49552cd319e97d17e47add47978bdacb2c6090f659665f9418b8b391d9cac91b45cd15f9675b2aa4f555a0a5b431aa4a9628da86357231f) (br 150 (k 5 10 0xd132464d253125e1434c8f2a4cbc8daa723a09235e4895e8a7cbe6b01) (br 152 (k 5 13 0x97d04bd0c92f4b15ccb5d04d9635834065f2510f809ba8da2f351964bd562f63723) (br 154 (k 6 15 0x548b24cab2554d357c97c8d1e42d2fa989e95a44ab2cb2fc3c9625fa474f4ac5f8b397c1d564be8a2c450d6479524996ac044c84cb2ca72cd5b8088bc951b6ea568fb645890ec9) (br 146 (k 6 12 0x29aa0b44b1107a4a82c90c9659a6498f655b642c4bd3561f011418086f6e98a0b36ea1e99234d5688cb404c5608b353c952c5930b2373b1b212a35b2cbfa083597f41254b13560317) (br 162 (k 4 5 0x33b593545665e8b9ab41) (br 164 (k 4 6 0x23759246978ea4bd5554d1b4113d91a16d5) (k 6 10 0x2f4ad354548f26cec45697ba52b35d0f2bc9536d16146eb20b136a668256449584572057a364996acf4329595e9026a83697a99132d5a0d546a84caacd554e8351)))))))))))
(br 152
(br 130 (k 5 9 0xbb21abf0b74be1ab347c2ed6e4795a60a5ed121a568952b5a229cd164982cb11e5495add) (br 148 (k 5 8 0x11b56c87a470d464d11012f646a08c8afd735653d8cb2c878bf346331f) (br 151 (k 5 10 0x11653dbccb3751b51c8dc04599965a9926894e6ea1f0d107436de87aa325) (br 154 (k 3 6 0x9d23d4546d7f11) (br 136 (br 141 (k 4 6 0x2026e997751965724749) (k 6 11 0x1e489464a9266c7a8e4ac7b32ede32f4e4952dcc8b148f168f1a6498ad375762dd163d9592fd969d0bf59e0e8096765d14565478c9a641d479685d9a6458b6b115ccb27e470d)) (k 5 11 0xb332cdd2f46eb2456e9a2e8ea40ab2658d12d5930d4b42c63647a1b01))))))
(br 162
(br 22
(br 148 (k 4 6 0x17365c6468d2468cf480a369ca9b1f) (br 136 (k 6 9 0x324a794e5697f0d16586a92d129e5659614268b557f1917e4191e59cbf53a9e65c04596722eaa120632275325494148d1934db307) (k 6 10 0x545494e49cc14c94d52d28285a9264a732512fa090bac9aa4bd5947e6b012b25e9922ccad374a9324d1828a96aa7719)))
(br 2 (br 148 (k 4 8 0x15a6891e5392d8f9970123e47d9719) (br 140 (k 5 12 0x35429c8d5091264b2cdd1aad10bf346aa41cbf508bf86ace5988637c44b3cec6e88723) (k 6 11 0x9cc145253b48e1a8fb25354b4a0a1e64a1725099ac9022e9629a9ab0119256cd9177514cd65838cb688a7accd11769da36bf32ca7868ad554d31b50d4b60311))) (br 148 (k 4 7 0x65c645991e5fab68f99701) (br 140 (k 5 12 0x1ec8b29ca0afc68d64569a21772b42ea1324d147d966ec14ac88637ced23) (k 6 9 0x4e4a0a730514986a3ec94d52d2828799285c94aca829a9ab01192292a1162ad83925525a2152acacca713ea8afc5fb2e1a2fcd343d414b60311)))))
(br 172
(br 2
(br 22 (k 6 12 0x1965997e3269f0d17e6594e3456759c04659665fc9432d4e5facea7c643463260a726488f1948146c58acb0d152d588a7641501306169acac96901979aa274b3434d588a6b07) (k 6 11 0x344dd1a26e8f664c9426622a4a7229c4718565689930d2826e9b22d8b13696a87c04182471847b596231927a688cb869bb0521a659a256e0329))
(br 22 (br 167 (k 5 9 0x41cdd2ceaac94b38bd2ecb5aaaf301223191a29e9bb051019799246e4685a0b0d) (br 182 (k 5 9 0x5cd4ecb1118ca1abf21a59af397155436229da169acac8ca1a404cb6a93aa9d9c86a2291a6b07) (br 131 (k 5 10 0x4f5394352d10286c44d524ab2aa29ea7296a1a80cbd35) (k 6 11 0x10147accb98ce16d7353b2c2860286a4a496b6bf21a1190dad8d559e5c68a4a809ba17653c34609932514301658d54a56767149535338891934525404dda0a8e9d8d132cdd404c185a6b2b)))) (br 167 (k 5 7 0xdd2ae99c94b0a366ac0485a4664c35191a26ea1b05) (br 182 (k 5 9 0x23286afcdd11e53ab6cb166ade5c809ba659676710d32cdd8891b82a6b2b22291a6b07) (k 6 12 0xb33743394ecb24a406b6bf17e65af64652570d8d5eeb7970bf86a3229d5b809ba435014959659d9c8098212e87b44bf4042cb2cdd888d13760a9acac9689d4362232daa4953d4e52d4350197a6b07)))))
(k 6 12 0x1aad146cdd11ea99118d8d343dab010dd34d2d888b1a691a4450b6a92364c34889929cc945e99259ca0aee869aabf88a7b19222166549ba68d0551153a0ccca8cfd3d8c99305))))))))))))
(br 130
(br 110 (k 5 11 0x6f95a34ac4535634928428d62a956429c772a52347dbec9312b095b1915656519686c311) (k 6 13 0x2c4a1324c1091d64a2d24c915a3e993295b9494a51a4bcad37c8fd35524cd5b1ed155252d4ad292c2a2c3e86d144456982674bd5b62253c1a54156ada3eb7c29cb3568fa46d0da319))
(br 136
(br 110 (br 141 (k 4 6 0x4ec8cd3cdf45c4ee7f83292629a72f) (k 6 13 0xd3464c50bf459963d8b390f19b0a3c64a321358cad4ad2c6de232836853331786314c91a4b1da91919695dbf4e2933531519cc91911665dbf169d18b319432fcfe4cd8b8c9a6ab)) (br 131 (br 162 (k 6 11 0x4cd432d6cd8f6bd98b53d5665d9c53666d0b2ec6a466c88cad28b2ee712d34158cd9a3a034b2d2a49b2b2a032f) (br 176 (k 6 15 0x504b2a2b2f27c7b2c45fa3c978f65891e2d1a64bcb14e8ec2e8b14e924595154e95cb6a9a969942ccb5314b14e9cc5047b27d2f6496a58aac6598a81) (k 6 14 0x22c8310ed31edb51464990628c83658c5458f658a74458d63d9964914e5f95c51906499163599431516358f6659cc4653a811415947b4bcb1cfb8ea792f174b12754d23244ab716ab))) (br 128 (k 6 10 0xbf34c2e98b6655aa6a5aab17e2a556810cb50e2e6fa9e2f65e96c6c2a4c5b4b72cca926cd142d55aa697b29) (br 146 (k 5 7 0x2a47f2dd35133a290228c954ea52c513a47a8a948a94d596bf) (k 6 14 0x1495ba6a9d204ab2472946ca58bd1052dac94b418b315a2e97a2ccab28cae1f56d20e2c1e53a55a5247aae5167ea7ccca0aca34a0d7f1905e95a96d2d675645eafc958cb14b1)))))
(br 140
(br 148 (k 6 10 0x21c9556459cf4ceac2c498256917a1a36bf21e20883104a3cce962b72230561ac9572dc5ea0c419eb2c56b124f582c5) (k 6 10 0x3048d15a6091b46c8c3895a60863d23a0b12bf5662ebd0ddc48e2608a1a0ebf1c4c18bb245bd6555d3b838c3dbd4554e9e8f84093a47b2255afd5920e55cf62f35))
(br 138
(br 148 (k 3 3 0x192cb192d1) (br 154 (k 4 5 0x5a453916c93646cad264a1f17) (k 6 10 0x21e6cc5cbd0dd58d641753a4be365552d2aa29c8b346972fa9b2447956b0d1c8d9963174346e5e4051f346f646c4b58c8dcbd6f410b132556375554b4346972fa98c553d434be373b)))
(br 148
(br 128 (br 98 (k 5 10 0xa5aceacd740e68d6446587a46aad347d11a95aaabd) (br 161 (k 0 0 0x0) (br 105 (k 4 7 0x10f45d1f23c8fc948bc6cdf) (k 6 12 0x15da15249ea2e9292f4961e2ceaa919414954d55457527121668f9970f48f66b702a4c1a6e251aaea7a3ee945355d87a3e17f412ae3691dec4accb87a3e32d1747e4619695c3e9735)))) (k 6 10 0x2dca96855b3124695269d2d1b12aa4a664d489649826cb2c5f9123e93a3257a5695253582c515d5349d2b6a235a97a34ad277126244d65cad548ad62a86d1))
(br 150
(k 6 12 0x16728b0743c326a6ccc7c46d925e90758c5c83ace65ab687a3e8b98268d048ba0f3b2a6b297acc85ec1c972de3701)
(br 139 (br 153 (k 0 0 0x0) (br 128 (k 6 9 0x1523c9b2a6ab28d1562ad1eccade2b4c5376365368ab112f17f635bd0755a8b3511e54c39564594098f5656353636bd) (k 5 10 0x23e326a307095648b2449526cb2c2754546d9260b1418a8f37cad58a5edd0dd6489d36682d1))) (br 146 (br 154 (k 6 13 0x54766a7b170748d3f1526c9628f0659bb230e4492b6a62ca04649629d0c92a4abac454af2acabb014ee0e25eabc1d4387aac8fd8454e0f1b) (br 157 (k 2 2 0x20f23) (br 160 (k 6 13 0x31a8d274bd31abc9625693a6ea5e80e245269ba50b1c1edec3953b3ab68f8d1a7eb3dbd1f97db441cbd589ba46a0264b4d43) (k 6 12 0x8fe3447f1b2f6f5ad37497db43156247e5f712f4576a287a022969d3746eac44093abd46e47590c9a59ba47d57aaa1e2d6a7ab65fd4c4eb2c8f316a7aac649b34546e474d)))) (k 6 9 0x4f4b1534a6d14bd0ccaf51e624852b54d409352c4a3a9f4d55c8ca6a82a292f9ac7cae96aa794d564bd3165f1b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, false), (142, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3.main
