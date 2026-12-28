import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x1000400060000000000000000000000000000, 0x1109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x10000060000000000000000000000000000, 0x25fff80000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 143
(br 92
(br 91
(br 138 (k 5 8 0x13352e5f4f29a4a9ba97cec4bd7a569ba4e9933107240a82d7) (br 75 (k 7 14 0x42d7b52d1b30ca6ced434dd294b45dd5ab693a9696617543325ba9896d3469b450a6976820ba7d244a11c93a275922754d4c9027f21298af24c6d6a08ba9f49d6196b50e2f710832be5a5696d3e93a95) (k 7 13 0x428e6832764716c9ddccb1cdcd329aa1d2c50c50d34e6d287f5c54555f022b54da583fc2d2f30d0add276998dd4292fa5cc49b9379fa66639a61cd3334cc725e2ba58a3244c70de73b78d1132c32365198f0b354b142acc639a633edbc6c5e93b3f31c4ea2ed34cce6d286c9469998e73b792a1424e9fc51b5c9b2550a7b)))
(br 105
(k 5 10 0x99a1c5ca1ced0b115498b3455332f12e3f97f1b32c263174ba1e5995ed521ec9)
(br 133 (k 6 10 0x2bc4baee6e9865eab44392e24c7d4b58e25daf1b15e638af599bb2f14d4ed2d4b96612eaf1ed179fb5430cd54b90e8b95e638f6cb) (br 154 (k 6 13 0x2c4db0ad4ce2e2edb66498630d3b3d8c342d0c324c3a1a64a689fbb8d7515b6b5963a38dd9dc6c2bed6376365dcbca68c34b9618a8af4ee62cb) (br 161 (br 77 (k 3 4 0x51d1743c97) (br 49 (k 4 8 0x13e5792ead155524d9a6a2ad546ccb) (br 42 (k 4 6 0x649b6a328f1b32c8aa9ad5) (br 35 (k 5 9 0x1864fa246ac547b13edd1176a98697112a6a7e2189f3d8be6e92e7f) (k 7 15 0x5152f4ec6d97a64db46da2e9de9427d7744889a688643c9f598f629b475ad3b45cc34b9418a9452152f46dba7128e8ba1e2cd3f455ae4fd153755e0f1763757e878b13252e2c4db5787430cdb5fa1e578936b92e45d3b22e932049fa2b8f5ac84a9e9db6ce22b0d55fa1e3551b4bdae51d2f32d5e39))))) (k 4 6 0x9f43c6aa5d1b10f2bc9765a376d))))))
(br 108
(k 7 12 0xc7344972dc535714bd6e36d96524a1455aaaf28217add57a2f4516d4a8fa5b88725cc70e22cade1a29a2490a9d2c4bd6e899255a2c311ab684d2748d508a13e9126881fd45509a2b7325bb09051d3559c6d629f92e51a2a0da3e93a9ba8450a969f8fe69acd155b97ad7)
(br 132
(br 91 (br 110 (k 4 7 0x75a08751c48528a848113a51942c9) (k 7 15 0x20d3732d3240b5208548cdccbb0951b6af2ad0451c57956ac41329d5e551568a1d348d274ce90a6b92aa2ab5634909d56895588599f58d5349d64a845249d5694226ead2349d2856264cc433ab1568fa4dca132c94ab6fa12a3895b85555312cb4932e9ad1)) (br 161 (k 5 11 0x1493444fd4dc798f40ad62b4cd5368eb13748b8ddc78af2fc971ded6c30a16e96a68b246e9aadb) (k 7 15 0x9b34cd0a82a4a8b0b35e498c748a8eb113685b0c37424d1acf36eda535652aaa49bb4151d454a53b8589d99eb1325a71b136619326d9922a2c336cfe859a6cb0c2d2d0b569a22848d669966396615a9b2354d34c67a2f6d2db0b589322b50b3345697659b758664b7c584912c55abc8be99aa6ab6921a6b11f4c932e622b48d534a6c2da2d5)))
(br 100
(br 102 (k 4 7 0x834dc4d9a7491f46acc46a9326fc34dd) (br 97 (k 6 15 0x14d082a6d244d28b2d06f976b7a48822687a96db45352a592da7d2862ec7d53ca6d156f0d12d5b96658a1ad116e4e92259962dd1be658d15b9ab31) (k 4 8 0x2dcd3142535a2868d52d4b12ccb72f6629b)))
(br 80
(br 76 (k 5 7 0x10d3e8b1b6abca6d14568fa5ea7ea6b5c589b64497a9fa2acd) (br 60 (k 5 10 0x4fd151266d88b2159e4ba7e8a912d7096b5e929126b31) (br 164 (k 6 10 0x6db34af2fab5a8e6da6c4bf1e4cefa4eed658e8e6dd445acaf36edab18d137e76a2d0c9d97a2b485354df6bc2c165ae37cd15055e51536b7) (k 5 15 0x21417f6b5f5352349327cbd36edabfb22659bb89))))
(br 76 (k 7 14 0x11acd1554505f6b986668d7336fe244cd9b906ad15a591941bd45668c318ecd569c46b869245866a99b0d18657a9a434d2234aa9516e136b72cd222bd4da28a6addae1aead2350d2bc555888d10d5ba6a976182f88d25c5fa4a6eb14559ad1) (br 72 (k 7 15 0x13111a19a595689a328b7988494a96b5f54724dba165313747228ead1a70d4c4dd34d2430d5a989ba7918633ccd858aa1eca316b47698a34da2432b0a126a396f495fd372355aaa92a86ca4619aa5b9454ec4bb0ccd948f230cb7b4912d1) (br 68 (k 6 14 0x5250d3754610ac3146d710acd8d834849db53b1a74f66a8b49276a7a8a4aa6ed1186dd6f885c5cc32869a88b177174cda685b355a26a69cbc9b12d535374d9a6df98ac4db) (br 64 (k 3 4 0x4c4dd1e529) (br 60 (k 5 8 0xfab728cad4c4d72d42b4d16189b9894542c5bab50d4c5aeb1) (k 7 15 0x6b8a6a54dd2a8df0a43513465344dd9892f4ed5324e8a50c83374d32359ab10956196a6a8a490e6193b24d3698e3c35cc333545a4df4a1a164d89b98dac35ccda49493766347263350ad254dd4c5beab9465a6366aa6b79589a45553106915586989316b88730d9b49589646e8c31967d5693b26cad4291a2dccf5a99a0d2c31baaf35d812aa6ed1456a1a6eb356329)))))))))))
(br 139
(br 152
(br 92
(k 7 12 0xd323a4ed732f55a999b7432864fc51afda6b7ce456a8669cbc4be6a9991d4ccdba19a6cb28aa693f27d3629e9f9229729da6d504d99697ab8bd4754632d1d638bd95665c75a61a651afc9f4fe661dccb2fdb6b7)
(br 132
(k 6 11 0x2a299adf6d374b69bb4d0cdab9769dd0c6196e535619d96f19b432deaead19a648714dd623b8712dd8f50b0256cdd9dacadf0d1a699a56b541a4892055a4e8b750992cb)
(br 100 (br 105 (k 4 7 0xfb6d644a72dcd51a2cb) (br 91 (k 5 7 0x4fa6c2763a3a9f49697a4e8a72749b3e962910fa6e996c3) (k 6 15 0x2ac2e9babd2ec97284b53fb7d39354a332c24c89284a32c4b56fa7222b0f28d3314251b7cbb659aa9b19b35))) (br 104 (k 6 10 0x14337ccb15a658a237c6ed0c61b2cd534da54d11a5956e1459e534cb618523a8722acc334d6437d2f5898689) (br 72 (k 4 6 0x6993689374b71be5b8f2449aaa1) (br 68 (k 4 8 0x2f5391466255b4ddbe5684d9a6dfbca72b1) (br 80 (k 6 15 0x2dc2ed366f9aea69a42d4b14da3a790b10e48124d5936d231bb431ba65ecda528797196c89bb894d87d1569b35d6f39) (k 4 5 0x16d25e569e424cbd3cb74da8b76ea6f39))))))))
(br 167
(k 7 13 0x9fa1ed51361af3f48ccf3755510aaae5d6f1b4bc6c996b9aa73913f48cdd66a2a9c93f46d0a173555b561236dd5e8b9236d1375b2246a0c3ccf28f1b658baaaab0e0d792b248a7e5199b1519b51ab8cb2dcd538669d5ca6a8cbcb2e6899a9cc6e7743)
(br 170
(k 7 12 0x5baf48d3033515abaad697db55163c58ef64bedaa8d94bdaa29a8265426ab351acb1695657758d9a2e5ae618df84856e6b635142b4d5669796fc26ae142d7324b91aa35572cd5e8b92466e99f4519a30dbe5dc259743)
(br 173
(k 7 13 0x689bab5ac265a5f352362c36d659aa9b27646cdf2772fb6adc4fd47506366a9bebadec2dc5ca7684cd73a43ccf46cdf4bedb97109b099a97d44589722e6c26e90917c9b334b91bec365861b448ea666dae4a297284b75b221335584b6ac2c8a469fd1541ab8bf17f2f2af8709b244d7335a255cbb6e909b0b7e7743)
(br 176
(k 6 11 0xb1aef454fd475444daa35316d4d5776e9af3b23a61a1235cc327eb95e8d130cb9515096594535d096c9592456d27f45426ae6bcb1a36dd5358f0b4aaf835e5476ea9adf4be7743)
(br 110
(br 161 (k 6 15 0x58d5754c5e97617c9b4ecc32e56e19d55976c9344b72f4a16f85eae45096f093455b592ea54e3a2e6b339163565866689dab52f2dd733513b366b24eec6ab8cd85d14999b2c8adb4d) (k 3 4 0x13926b4756553))
(br 104 (br 161 (br 200 (k 4 5 0x135504a2a12cb22b57282d9) (br 194 (k 4 8 0x16355ccb24667d6484ab36d17da8da5411b34d) (br 206 (k 3 4 0x565455a54d) (br 212 (k 4 6 0x50db4c5986cb22a91a9a97cecd9) (k 5 15 0x31ea8a6b155a52333c454b148d3f5a509324d9a893f48eb24fe8aa086cd45bf42d33a699f6d))))) (k 3 6 0x54d935acd546d2f)) (k 6 11 0x448f24c957bcd0ca29324499aa10a1a19964ceaf0913f5056354d2fb6a6a58c99a2a2f55b59515415342af7f8a89f1bd2e9189aa8369455235fb1e87de686b9))))))))
(br 133
(br 134 (k 7 15 0x4fc10b1d4ed453367ebfc6c3367e57ce4cb55cb7a964ecdd63ac627f3b5154f5a523224b357891966af66cbc509125059a4d8a12263a619a264b3ca799a15665b0ccd648cf344cb27264b3542df166a69126199e46c5bd5d6f59c9c95e6998f2f272a4d1d6246c698fe57addb2d7) (br 164 (k 7 15 0x4e4284d12ce9e3561261a3acf14d4e4b7aba8e6998ed71454e6aeb7b272f1722bcb931d9697c3c8485deda84c8c4bd4d59505ae67859e3a47559618d584b7e7e9d8972bc84b7e8e28a84e5c5063aaca12b1d9c426b2a9a835751c5055a479326fb5e1e37d0f2de35dbf454ee5f43) (br 167 (k 7 15 0x115374a12ccc32462c561ab966af15f6315e4e67e69b3c4e48baba5e2dda6d71aa65a830f2ae5797353a8e257573652e16a5e986ad0ab2c4bd649422ae12dd2aed16f88a8c36fd5cbd3667e27642c74af30cbd5b856db4d914e6c92b550e24552a53b444ecbd535aa25d5a5bae5ae284c92f4cb6794b28eb3d8e5f43) (br 170 (k 6 11 0x4fc55d81a2aa6a6a830f0b7b189cb0c67d068a6bcbc97d1c8d89755e1e5b99e18fbbb1648eda4a539a2d5dbe344b733cb9247572f4d99f84fd4f4558ca09bed7978d75668f43) (br 173 (k 6 11 0x15dba68d5d4725a6caaf0f2dc4bafeb7a9659cd16fa1ed733cb5cbc4e4d59f94d504a0a9acb87a8e5ae5f2b) (br 176 (k 6 12 0x4e4cb14d3768a9dcbccf25ed725e6596ba6aa70f22a14da2cd52d87884d5cd94b496b7e7e43cb3a396e55d0f6b93f678c95dd6319aa59bf451bed74ee5f43) (k 7 14 0x2ae22b57a1aced71695ae870f06596f09a1a7e50d62978a1c3cb728aa6a872f286d75cdb4a092fb6af247509334a0a9a9fa5eb925ecb15787a9a4b4d99f98f4ee5f6d1be87a7fa925aa692d5352fb6e746ba3a66a13910b34561e5b99e48ccf6fa8f79a1b445367e879419786fa6a95c3c2c4bd6fd1c5e9b33f2dd2f33e86dd)))))))
(br 135
(br 149
(k 6 14 0xd12d4d91b70919e2d6b7a82c31475333ca2cbd4e33cee246a999f670cb46d8667e5d2e54cc79b3834556f19e7f6b9595bc8ad4eaf431961a32f1ae43c8ccf668d733e2a4bce6d3)
(br 134
(k 6 12 0x5b5965194151e366fa6c1cd4f1fc551626aad2716692333d363354b5786ce0c5725d874319e618d5509626cd4464868b34af589b2d3)
(br 155
(k 7 15 0x6199ec7a8e9b28e19f6b69d83b6d2c4dc6c30c96d4d474db7d2f2d66d9baa399e324d997aa635c4cd2dbe28eb31a264b3d3f3763735354a9ac6a59315165f5115e6b9312964ca7e8dd65714754154d8658cb1ab33115a6fb753f54d5bb5909564733265fd8cafa3931374b356e5e2bc35d4256513490d750a4457a92b13259f43)
(br 164 (k 7 14 0x48d6351d4b0d31fd6d91a96df1be1625cab4cb595a6b6d3452d5ba895b69cbc5b6461ae4bacf234fd5baca9aa085599e619bf671dd87186a7b58beaa2b0c755915a26d1d335bf3123aa0c268e3351528edf5052d25aa3a98d3acf6f35d5b51e5f43) (br 161 (br 107 (k 5 9 0xbd55cd90bd30d5a6f87f6ac8c34d564d916add4cada832f162cf) (br 163 (k 5 9 0xa8a9ab0c755556428d364899a4757257cc45ea6a2d665cc523b99b296d3c6cae709) (k 7 15 0x16b54ccf23c9919edf46d2f1b26597b52c7346d3e2af1e22c9b59d5ba98c31b2c7aaed629b1d19657cc4b3aa345978c967a9c42a2aa58c327c57b3d5315f2f5395c59e5e32d9e4c646770c7b0c9f2cf2333d9623a5c95f6765e5a3549f48d536ca5c1bb092e4cd2a2beab246b0c9b2964b99aa8a2aaf91822acb46cdf61e0c60ca763d876f9aa82193594d54167909516a757))) (br 106 (k 3 5 0x45572d352c8d) (br 111 (k 5 11 0x109a395b374cb918c932cd197b4c324a191a5e7f1a638a5f6d25f3528e9b1474da6b4b) (br 151 (k 3 4 0x2c4a11a6c91a6b9) (k 6 15 0x151abae657c25590fe9695eb69a6b91862d6a6cd48d54696534d0b1abccd5512afc76dc9a91ba734d8731e462f69b234d34d68ecb196a3)))))))))
(br 149
(br 141 (br 161 (k 4 6 0xbb9b6aba8ed70d16b99a61996cf) (br 105 (k 3 3 0x12f16ed7212cf) (br 189 (k 5 9 0x1865ad6560cb7d1e6e2ef3f51c6f53cbf6b90935d9eb7) (br 196 (k 5 12 0x17736c0de41a96c321c915bcbc2dd866dafc5b9a261b3d0925e284d9a4a1a215a2d7) (k 7 14 0x1273f2fc6199aaba7ecf4bc5969ec789bd3e8e9f94f9790967861d2d9b2df876b8a7b1e9f97f3727ec713fbbb1e26f3fc1b5c6ca92b48dd5ccbc84b3eda31c52cbb97a6f1d424cf0c3a5b36c3b5c5e559525ae6ca3a17ab3374975ca136de090919f812fcc397fb725e9f9cc5f99e974e4bbd98c321c9fae4d7424a7b1e4797e5967e6796997db74ab7))))) (k 7 13 0x162688cd345332f32c4e58e52d3f679ae9793f4bcfe4249fab6d75d8619ae9fd5c29765a4cbc596ae5da974db69575ad3928a98a9f2f424bf15e9fb3c97aae3f976d7c4adc4e43fb5c6ba12bf33d6f7b22a22a9f9c47f1159fadca5d3daea393f51d9e52d6f51e5f430b563515578ada2b2f4fd8e2dcb15fa1216f4316f4d1b2364b168cbd396b99ed3))
(br 141
(br 134
(k 7 14 0x50c344915b962c79f89b67865b25be28ab4acab09f4735b45ba44489a2d397c746cb4ab68b75fa86679be56d855856753d77514b3a9f3b694264692256268db65ec30a1ac56d3259e69a5e6397ecd09684ca163a48ac44c902428a36257b4e962d95b84cadc2d56ed9b685bb64fe344952b491246b1699b6d7)
(br 161
(br 103 (k 5 9 0x5249692665b44a11475bd374fe9255da2d7091ac4bfa4a5a5e8dd64b344d562c3) (k 7 14 0x9d8c391ab65dc91ceedec791d9f9474ed7f3715591ab62926ca5a9da7c91e3c9bdbc58a12a0afe8e5bd6956c16a9730d3e3f97f23ab89da8e6dacc6da5d4d2db23a795725c50ae6abddc60d86a7e3ca4a52db1496470e68a52c6a9f239fb5c4b68e51d373767623a84d1cb749884a3b475bd37918c9618932534930e7edf))
(br 154 (k 5 8 0x16284ab442543551592655a9699ad10b74f95b35ede97a7e4fd7eb91869d99add) (br 91 (br 203 (k 7 14 0x2b4b68b099258b64bd6e8c29aa96a7eb9a492a6895ab31395243ca1c918e94f1fd8f4bcbf4fd72504b151612a10b8b0a5df26b318ebd9b6dd48e9ec79be5f90967de4b68cb52586b2ac65ad7751e1355) (br 210 (k 5 10 0x1655054f5dd611bb3b42450932589411f52d2b4bd3757250561848bd375b36d) (br 217 (k 6 11 0x1ec9b10c5b27e554d756ede7325a8519eb7a5caaab6b0e4c6b8dd32d618ece45eb7c65a5a34491cfc56d56de1976f4b89936509c09092f5bf6d) (br 224 (k 6 10 0x2447f19ec3a7e732ca85276972136f2ca5eb7c6ece44cb42c68b93752d5889697ab9b28b3524b9375b36d) (k 7 15 0x5f374791fcd92d45a90c3f9225b19e9f9415557135d5bb79ccaaa5a8525a2d99632792972de5dd4f606aab3ab65dec39329e5f5ae37565525618ece41de92b29425eb7c244a1a4ab22f2c6b4456ac53227e599ba8517e9fb06c6962b2a5cada7eaba46c29bb6f0bd5992e6ed2d7223aa0d257355ccb84821566d1555492e44db75b36d))))) (k 5 9 0x28459942b1364619b30916d91a76a38d53252d5b59e4edbe33d8e25acf37f2e9b)))))
(br 134
(k 6 12 0xb71aa5bb3ccb057aaf3f5b8b7a3996c71575b8d16ab5c4a56e6991a3359233542df11d53d31244d72bda5292b49936d5b8c9365a62deb759d5b51e872f)
(br 155
(br 156 (k 5 8 0x8e89b9886ed146ecc4adc76f6d2adc566ae9f91d325bf43) (br 151 (k 4 6 0xd952423ab765b1cbb143a4a6a2dd92df) (br 106 (k 5 9 0x8d2b4bdab85ed5f66d2adc55e92a294529309566aa98d0cbe97a66b1b51) (br 111 (k 7 15 0x15955d551623354268a3417a46a16864c954a4aca98a527115a4c942284b5649fc27d7655e7655ab65956b1af5756ef630cafe7899e0b66524dd34531d2b2e2ae55d555ba1adc58992335a2564c9989bb351491a258d5d5a648be96f574c8d1204b5284b119ac6a64c9d893f54f4e17757157b6ae74932f262845b9424c96309326eb51) (k 6 14 0x579369a9766384fcb6d5b2664edec72df330abb7abca7a77151156973ab6afac9af697276989aebb5bd5c9f97eb799e398b75bd5e4586196a569a2b72fd762ae2c51d9fadd322ed9743)))))
(br 164 (br 161 (k 7 15 0x264b7356f2c39a26196d848d52b5291aad130d099fb5ccb27e619a645b3ca88b12876a35d59d5b2e8aa5214ba2abd0933498a12ac992c30b755976d7abb7c849a65d8a6cc4a8ced59474a6a3b09325be11d589425b992df5f91d35d9f471835bace52daea3ab72f) (k 6 11 0x5ed511aa9cb5c3554d32d9e6bd3c2aeb1344c969951424fe54573b68b15e5515956e157589a264b4d51a3b7ccbaa219351596da1be5aac4c9345a72f)) (br 167 (k 7 15 0x2aeb71a6d526a5eb2c50a12388bd9a957698ab5bb7c6faa3471aaa6b225cb5c34d92b49732f055b2cc30cb68aaa98a5c3711cbb99c9d997471869f93eb76f93115ec5b44bca84c96793f16f4b276d3296d52969db7dae52e5f43) (br 152 (k 7 14 0x5cab65fadccb3553950c6896e56547a6a7255cbb6ab5c6e89da5ad32deb6658ad16e9aa845b9aad1186c905969ada9a96e2eb5ba19bab1ab95b1354199a0e3515957956d7350eda2c5796ed5eee0719a850d44fe30caf5b844abd75a1d5ededf1a2ca856906b1449422dcd364a722dd732f) (k 7 11 0x16b2d484861ab6da172b6cfda22ae6cc24d130eaad727ecf12db68bcac46b9228499ad1ab8bd1ae6196d8499b57aa861922324b784a7666d5dbadf2aa5655b32c4899a84b7466ab265d55be67d1c5156d5bace66a8e296adb44c337daf2f))))))))))))
  · exact (br 109
(br 135
(br 152 (br 151 (k 3 7 0x9f4a4c52451d2bd27) (k 7 13 0xc7b074158c58c7ba09bc5e6c68b3072524abcb063ed6c5796d4d4b3c66ba65d6763d57a09071375792d2c478ee1377769d0e147776ba4f332eeac8afc1a2a29ab4aab353165219a57e0c8cd6d63a08a6d06f232c7b99cdc2cb4d24b41516ae32665c9d41ad8268be65d15593754d998d3a5cbf9bc5c60d973135b4cd655484fa44d726ccd628c1aa5a9324d9524b7a96aede4a0d966a14d0732e4f4f)) (br 131 (k 6 12 0x53d5d29f539ac75412452d4bd37152305566499a304b1354c52652e56d9621cb1334ab67c9c928bd9689b25e4ed7) (k 7 12 0x5fa664394157c9c9f515170ce15b762985fc9d15ab8f651b5ca498a4f95ecd17e2acb14d99e25d372ab27163455787d15e4fde4c52ae8ba3d9a25d278e8cf2ae4b99ea919e991154cf224dd174cef62a4795a5595269ec16bc9433cdd669330f7376b8439af338e850582af21cd71969733c7b3764f19)))
(br 107
(br 140 (k 5 9 0x1432fd6f58d5f17f3b06f2bcbf6092e98cdc3d8a96793360c9c939464fa768ba8707) (k 7 12 0x37d3c5f2bc9f09f2c46f9289ea7b146357998a9245d518388929c8dd3c4bd7c51abc9f9ba84629762aa6929e3993e7922e83a6ea92aa45d8aa8ce542142691624f9e42f9824baa51b2d24a50d0d59e3689a664953b4ce5a53d3343513af9412ae2996f5f4b64e505550e2aa8be41cc51314554963258b8a94a4c52845b96257906c113e5f2668ba244892a4196e4f95f1524aa0ad246a8a48a5e6ebf))
(br 139
(br 102 (k 5 9 0x53c7f57c5592a509ba265292a55a8ca9c6ea828ca3c4a65a4b4f2648c56ea32cf) (br 132 (k 5 11 0x15517ec541c326ab3105499258afcab286628392b4117e89a0edd) (br 137 (br 103 (k 5 10 0x5a5926ecbd651ecb125e2b8f65f0dd489a45696273) (k 6 15 0x1965dd3c5f2328f1fc5a512a68bb254ad2a4b1609ba4b889304dd348be3745f25ce6235655dcd543afc2f8ce3b865a5cde3fa5e4651f0717e2b8f611e5fa352f5947b3e8be48936a7)) (br 147 (k 5 10 0x1855355b504dd1926e94f96cc55f17e595a732d6e53c645fa9e2fd4163d6f98a328716e9b) (br 152 (br 67 (k 4 5 0x2fc7f23d4f29e3f91e9b) (k 6 15 0xabb2ecf276c5897af2af9f12e33e3c3993c4197e5f2669b9bc539fc67a0e3f94f6f2862f8e699a3c6ea6f2f13762a874f16556c8f4b8ee3fade5393b23d6e9b)) (k 3 6 0x2ae3f94f4f5bcb7))))))
(br 131
(br 151 (k 5 8 0x96c7433cb748c9c649ba9b8cb39c4c545496e8792a65a21aa72652533f4f64a6ecd) (br 155 (k 5 7 0xcd9296ea0d7c519762ac5da5cbe28cab22697378a14c54f4f262439765e54f66a269f) (k 7 12 0x192a0a33312ba53936a095fa7a8a98cb539084e1c98d5c92a328edfd3e4749293253b34a09bb0967955297315052d0cd96a63790bb3663b5156e9e06f1f65a8ca6c91426bf3b1ba1bc4396e2faad87b789712e7f28296adc5b97c17d0e66aeebe1ba5f28a6c9bc6592e5d9fca7a7853c64c937450d3b48a1257d9aab67c9c2ad5d9da9293a8a9c93b8ea6215b9da6a9ca8b4f28b27969394ec9cc9e3313)))
(br 103
(br 151 (k 5 10 0x1dca749d92968c52b5bacd24e2cb415ad4f98a443354f13296968772dd56af) (br 171 (k 4 10 0x13346c2cb3153d4949539a0887aaabf27) (br 59 (k 0 0 0x0) (br 147 (k 6 15 0x1f4994351957d3b53c84935495414271a6373e6d131a0a4a50612a78b7cf9fca185bd7765d0d651ce825069284a9e286a7d05554666289a4457632aaa5aa7a834517e9d8b7af9315268333) (k 5 9 0xc3a729da868da5ca1a268da677722699d9c25cbf54a6aa7)))))
(br 147 (br 91 (k 6 11 0x2ad2d1ed4d26e2444f6090da6ab75f2337f2623dab6afafe7f1454babca08912fa12495094b982bf26296a3b2f) (br 87 (k 6 12 0x4a509142549626a899505825ea44a7a8284865d0499425222f4659aa5ea44937b1ba44a627f1376086b2b4bd2fdba9894357da74bd764df2e57d2f89a53332622ed2f45) (k 7 12 0x1562b4b12f4df6f56c9693355dba44a62adb074f0ad4ecc92c4bb2f5bb2f2329babe213555051925e5f2aa84a3289989415552d11a58a3a89a6848aaca71c4ad2c5ba21d334747310e5592a58b642355a589569160afc2ee9e50408a872355a58c950922cbba9d7e97))) (k 7 13 0xa1a33413153353c31ecdd0d4f5fe66a2abc4c5579994f1311a54a9e62898d5d3729e2659ca78e860aee7717e9689d58dbaa7142a08dd4c69f3757cbd0926ca093e5385fd053312948a7d2598941978a0a4a99cdd5e8ea12b7)))))))
(br 91
(br 95
(br 107 (k 6 11 0x13724a6324c93a9383286364369c88e5061a4fcec11d0d27e762b24e4353727e764b1254cd09afa761632542533ab859d7d6f59d834c5be364a34ee6f2b26e849be56d3b50e2f1b) (br 142 (k 6 10 0x32265c949294f1934d730ab32e3292a93414b452e62628c14c4b3928cb50d2d99cbc97ae68da96cfaa69daeedf) (br 132 (k 6 14 0x13b16f2589765af6958a311a2b962a0ade732fa568c45bc969f9dcdc27655c566ea693752d7c98a4acf18a4ed2ba4a4a9893755eeedf12e6295750d3332d3b988ab4ee6f17) (br 82 (k 7 12 0x69cbc97a9d3325ecb14e99b3c1f52d43662df07d2b499a86628cc5c196a925e8a962a198a924aa3286d646794eae8ad8b90d6f89721b5163542435634512e29ccb35454d973345d22525312550d589175498327) (br 147 (k 7 15 0x2ee20a35414bc8d9961276532d22cf0a637a66b33044ad91434cb92931465438ba5c92a2e4b21a679824b9546c9825952f4349892ecb4897c4359132e4a998918b9a4438cf09192a6637accc10ae764ec9645e361bd3329e5618d9673122c19332acc5a9a5e059a0a5e6aa459e28291598cb4b9827d) (k 6 12 0x22a6087120ccb5268220ccb526ba6f97327cab32e4b2f23665acacf2aa54a5237d06a486fd552946d8a99cdc948ab082cbc58734ed069998b17))))))
(br 151
(br 100 (k 7 12 0x2970d1f43e9bea4a875d17b4107d315963d9572545c4c50e245435dca0cc596262cb66cf64c576123318dc9c46c869be4f9378d8f6659569198d1458b7a4fa1a435bd4e64f3b1694a90d5252b49468cc50e4c4df31525344be34533348873984392a58e5c929e58148a5b1d) (br 105 (br 87 (k 3 5 0x659565da1cb1) (k 7 15 0x4091aad21ca12f4a92c4549a24343e9a2549b232f3f31438b121d4b4ace61bc6ca9c99262df344b1bb8a0aba6fa2f31346c6143315250d346b2a50a1345392530d52cec21c4f2c68a41c68a95b2ab8a9a8647b2d1b4ecb148c9c4354a6c8d93e9326fa4a68a5b1d)) (k 6 12 0x4fcec524a9659be609a3311969cc9ca1a4a41d434964f2d4749d8cb314d198cdc65a1a2629ba5b9f10d4e66296e2c594cb4e663635290733c68cc55e9d86aeca41d969cd064e594cb4e4d94b63aab)))
(br 88
(br 100 (k 5 12 0x57c4da763dc1cafc5c4ad4b46c5ba3a4e84a2e48b3c30536496128eb7c4d9229f) (br 105 (k 6 8 0x49c98abf1741c52a2e84893ab522cf0919ba8e4c4ad494bb8ba7c53895b5cca425494ad4248a4adf10620c9620d761766d95922af) (k 7 15 0xdf08e9cb3c83b5451d9e5d9aaabc3462942314b795e4f857b44a56f98aa1a683169a4f9aaa1c68a1be8df2bc5297657a851a25d5a142d54ecdc37caf27e6f4b22e368d7474a53c8df33d464e55e5d8bb23cc13149babc8bb3c9f15e8eb7d2e37cc1314a94a51b2d)))
(br 81
(br 107 (k 6 11 0x11d3909baf88e2d94226d1b37d0719068842aa8f2df1be4f2bd43370a9469226086faa4711e49130591419592be579cd3950a6b2d) (k 7 13 0x9b9f48ca0c715243e8b2952cd0d0ab6899e599be22ecf18a52d0d64b7d22324a520d3f311a24c85bcded3cde762775f8388ca4b3b6f89dcdd17192df98a6c1a3315166ea399e3149b83abcbe91a4fa9a4dd1737d5667862cdcaf2eccf50a825349d41ca1c5c95a4adf33ca5a7d9309232969096492e5592d59d535d42bc9ba3aeea9d2c6792dcf95f67d773f95e4fa973b83895b24ab4b5bf1d))
(br 74
(br 165 (k 5 10 0x4ed438ea5a9290999c1d571334b61aa4a4a95aaedf16d2b54d84a7737) (br 186 (k 6 13 0x4ac608579b47d23542ceafa4ecdc28aaf266df9ba4aab4343449b9395e52899a8b2741e3b192be1f4fe1a59e435274d85999ea6c9e8a2e6a0c9c9b51d078e91d53612c9) (br 193 (k 5 12 0x6499e595a706d0d4894a1bd37272bc37d6f33d07b392b9ca1b3b0a691b599b90764c24d7) (br 200 (k 5 8 0x3048689d4566ea126eab2a68bcb46094a4d95e344c18ec6421e4e4da12c9) (br 207 (k 6 12 0x344a93066e971392bda7564cb27e6e86a842bcdf9baac8ea76d3a1a2bd1d4353b27eb31923a349226f93637e12c9) (k 7 14 0x12b4950d24a86a572d14596a9a4ecdc5768a8ea1a9d93f190df45d2e554a4a56cb43542435494ad55559415dc6f95e55ce5652decb9b84364ea3a0e8bd7c8bdbcdf1078e8d248a2ecf649731bf0d69ca2aaf658cd9c9ba2ebbab220f2d28a8ec64c9b28cf37cd78690751d1724ecf6593fbb1be5998a2724fcdd0d508cf37d37558a5234c1284a99684dc9ca2abd3b4763233d93ad))))))
(br 165
(k 7 13 0x14ebf9ab3b554cb56d1b21257cac96a6a15f4110ed1989358489761c4f30e27b3c9f2be7654d3b153b7aee67a768799a870755c9d89da1d5546c57c355ba3843d1e562574761d7f277672789f4e51914b334aeaedf06ac24a526ccb4f9be594a9a76af17d0f37)
(br 186
(br 172 (br 39 (k 3 6 0x659153ca8509304d9) (br 32 (k 5 7 0x4c549495371426ca4a68a1ad31325293a6a98a4758319) (k 7 15 0x294a2a93192fa4e97a8ed045ecdcaaa56a4a4a22e538fe65a84990fed1365a61972741c8db7d178c86ad7c5f2be6e8710d6991d8c94d344c59b85c41d311a325435a6435562aaa123ad118268c96822bd6d2949d5750d476322526283a9292843b44c59b931525253450d6990d27531294af4763233))) (k 5 9 0x22f69292839a286d5486a0f5f13b98aaa95a934110d9da568dc6434519af95f37))
(br 67
(br 193
(k 6 11 0x32f5e6f41c56d3793a126bd7c35ebe8f25aa38a795996cf10765abc86b7c32da64b9564ad3b4c6322be5a1975f2be6f59)
(br 200 (k 6 11 0xa3cac9b1176fade479474ad9e7b2364da4c95a6e8ba8eab2b6658dfc5d4c869a22aab4cc52b4354237d175583eaa4d1306322534754d17968a0d7d532be6f59) (br 207 (k 6 10 0xdf41cd30cb69956c3ae73113345e0f2d1499d956527168dc644ecd7af95f3715f5cc6f8c8af20ea4d7d73509174b9495591751d3b6985f595532be6f59) (br 214 (k 6 11 0x83a2e8f1fc4192e69b3ca3abc8bb7c2b7472b7176f8fe4792b2ef5b6795e33d1765d9cb3865adf67578bf37) (br 221 (k 6 9 0x45d77182b3a0e6f17cb3a666ba8e4c5198ba3c54ece99a5649e8e9dabc9da2edf24eaba8e99a3659e76cf) (br 228 (k 6 11 0x32c86a628ca932735c98a5a99a7707256df23317109af8d157cdc68a1a32886d056957c86d554245d5615ba2c9c9dc1cd737d178c8d11fcb2ccd45494cb9695f2be6f59) (br 172 (k 7 14 0x11e679bf7331eb99be5b2e66f14932d435f21a41d1737e3283119478fe19719af95e6fa3467a5c5ce4e8b9beab2be5799e6fa8e8395f8bb4c12ea12a49126919434be54d17418cf37d4e33d5345d963464b2d1393faee2facaa98cb3455f37) (br 60 (k 5 10 0x23c7f25686b7c4d9c46fd248ba9c6fa0c14e5b9d97b3d8a795b3c67b2c13ebf37) (k 7 14 0x12b20e95b4c8baac67b24436764d9565271695a3719117af8ab57cdc8d8959bd8d23777426da1d91b38857a0c8b8ec9daa78d0af8c99269e8c4315e6fddeb633d175392751ccf45d961a28cd7c55abe6e252365dc6f426da1d91b3898d19269e8c6fddc43ad8d32ad4e33d17658af5be6e136455376acec332ac6926ea09ec51d9e1f8dec795e6fddc65d4c56d2b8cc748209)))))))))
(k 6 12 0x9d354a91664ad34b54907d195822953235d531904d94b2d474ea1315857abed052d4762a4ea8454932275426cc3428579365ae4da12d1)))))))))
(br 103
(br 140
(br 87
(k 7 13 0x12b4cc25d454a8ab51851c746894f3b4ce960c652a84a93059a19655c756527cd589d1cd70d10cb12f2ea4a869632d4b3793b0bc3368e9db7d8f559331833b4194356da70710e35a861ac878e853a8c87989ae1ad5b2ad2b66c3c25cab4ab223588757ece66a2727)
(br 107 (k 6 13 0xcd24446d4e4591e4c92e22663528239642b0e53551b04252bd3ca1e4baa4668a3334f237a4ab316716e66afa26a1a76939438ba36bf13e5e952c5) (br 102 (br 96 (k 5 11 0x596346f0f651906459265fddc4a94b8921a9da4e92a6b4125a9aa4ad5127a8b1a3a98b1d) (k 7 14 0xa527c93a0e878754a4f2b314113a949e566a924e54aac9389f54afc5f8bf2ad52c512a254754a5663e97e1f57a27693a2651aacbf4e8a89c54a09d43d4e4a9ec692a34127d52c92826aa5a34a3a10ebd23ca52fcab2ccc5bd85597e53a9241a278d5e5513153e12b4ed27296a2c693ab32fcc586a849a8592857a5051d5598a99)) (br 137 (br 95 (k 3 5 0x6aced5b49d4b) (br 98 (k 4 9 0x596670725c68d1cada8f172cb271a473) (k 6 15 0x9d028c93bbabf4b13f3b83ace538b7b0e994cc54a9cd5a393b56d473562e1ecd593af464952528faab0b251f1a9a90749c7b28c8324c97bb8a32adaa167ae9a34737e3ac1))) (br 147 (k 6 10 0x304a514a6598a60d64609563052a9106ed64bdab69dd9d66294a96099651d3b2776714e92e0d7a870bd084dda08d232d5f60d3b8e9aabf) (k 7 13 0x4ce0eb332c59aacbd22ebf141acaea1cece2ba528ba304f3771cc32e0f8ba588b92c8b97c735fcc4999968d97e2970f41c99d1e62870a7968c11830751d4b3b09159d4b1ccb3987344a5a5cec2f4a795a7659a1e8e087bb94eb3d2c39aee43d1d43878b3a9621c736ce5aa094b98a6b47296506cebacecacd0e0f1d))))))
(br 161
(br 107 (k 6 10 0x5056211d7357d9aaca855509313e635ad1662d5756d2745c9612e768dafcb585192e3de3d5f95925ad859afd170f) (br 102 (k 7 14 0x14f43c43d32a0a9e9991747173a3abf7705fddd3ba7a1f570bf458f65592d5ce8e2aeceab88b2ae9e1ccaf87a9c2feee2ad2d266c918ad3a3aae55e1e770ab1ec8b97a3a43cc9998a93265a526629dc1c11f5153455af68ddcdba6457b0c96ed952553e825ed454a65a2bca72b7474be1f270b1282ad2fdba43d3341e6225247a646d9290f4a58b17) (br 87 (k 6 12 0xfedd43d2912e55abe6e9a65161e28b0f53f3eb12be4ba1e69d64b389729e9e83d2ca5a5a87abe4ac929ada60fa9d55cbc5146b87a0e2b907bb871a394ea3) (br 82 (k 6 11 0x2a45391e2d68b4af22b12cea321e515334ed678bafc43d45318fe28b0f549a759069b249d2cd562ad4fb58712a596958ab34d5f9dcbc83aceafaae4b9318788392f31a783b92e6334e3b4b) (k 7 13 0x14b4bc8bb14b3a973328f49156a494f071621bb1612e5f98cab2bea3a4e9e2b7072ef472596362ca3a0f4f34887a9d0751cbe324d130497a0ea3a44e71d0a3d9d2f8ecec5f8559969db2559978316b2951ba64a1ea0a5ab122e9dafc325bb51d632cd56cd8f629c8b4c5855dd969dcbd2327)))))
(br 168
(br 134 (k 5 12 0x133494285523fa4e4192f2d0e2409121859c99a4c9c463564c558b742a4c5a78dd93afcd3) (br 146 (k 6 12 0x4d52953c83abf330ab89a8a0b383aad9a34d5f5763b2f4ac52d5b4ce3a95c3c66d5c87a5aa08c95552d4bd12399574ad5ba79134bd972714f56e2666c5c5fa1ed7) (br 131 (k 7 13 0x2ad92599621ab2d6355d1b49daaa856d065a865a42527649a687b14504d343eaabc8d343edaad12f4cd275559256a1e49da74913284a5a6589793e1c88aa124e8ea655e49cd330a715883faaca764866aac2ea7284abd8add) (br 164 (k 4 7 0x2d3835550f4bd4b0cd57d92aa8df69a9713) (br 167 (k 6 11 0x49c649565fa96c529649eaaa112d5554b50d8496a96ad2769aa5e99a8e93b741aec52c2a9296a09c5462836735d273f8a74ecb6d1cd7b496751cd7bda66556af2b) (k 7 13 0x1092971356c968cb19269a5aa5c4d43610c934d2d52d0f9594bb9889cb57352d0fb691755d0fad8c94b6c2c516942539b689dd1d0f55efe24ea55aece49ccd4270a5aec22669da729aa3b472cea3cbd2789ab6dd1ae9393925a61d7f97ced5f56d2b52c94a5f4749e2755))))))
(br 105
(br 134
(k 5 8 0x5a6cec394553cbc46d2b4ee5f57125aba8b2725f07)
(br 131
(k 6 12 0x4c55f5dc28b4b1577b9897b9c93196d1d0f45c4c5131267b22cabb58914746d2deb2d16972f29692d5c59d57558932bca722eb727)
(br 137 (k 6 13 0x2aaaeab2a2a9d2513961c94a6309b49222d909a2945ae8af2b5735554f4707b4ba5edf2722baacde453dbe76b193ba3c5c8ba4a4bd4748a8b27) (br 146 (k 5 8 0xabcec2af2e1234bc3aaf2f43c69eb69da5f2725e9da4f17) (br 164 (k 5 12 0x4bd0f55c87c9c37c488b6a2a9cc6b62b48b78759d5797a8e4255750545938add1d274be1f31) (br 170 (k 5 8 0x12f43c5fab32724e20ca73765e2bcc5ac8a123d7e122a2cbe9731) (br 173 (k 3 6 0x4ee574757d272570f) (br 152 (br 110 (k 3 5 0x159284a59e4abce509) (k 7 15 0xa11947731489212449ec8f18aad12762d2ba091db992b8792fa59154778e52f6a4ad2f52f4671296399419da4e578ec8da5697a76a597c97a4ea5a76830cd1f51d274e21f84e9c4892994b43d2d2e8ce2450f4291e62c835695ea7)) (k 4 8 0x17b22484ab45ad323c9129ca12dd212c5)))))))))
(br 98
(br 135 (k 6 14 0x59c6eac4bf4bd233149caf24acd35c2be62939af5509198a4e8e99a6bd249892f8ea4e669af07127a692fa4a972b) (br 100 (k 7 12 0x2fc21497559525e8952149f12ea92f4bf39c4c9797e58917898952c4b3b192f4cca5a5e58cc69e2f49d5352d2c513a29672fd2f2c52944e762c64e49c93e2ccbb0289efca6a8ea4e94a18ea44548a98989749d175f96309) (br 110 (br 132 (k 2 3 0xaf2ccbf) (k 6 15 0x691b45893a5995ebc8c2d654d5955524b792ca447108b16523494e44cd5e2664babd27275228912244a04a493322d5e8b8752f522a122644d2224447a26ab28d9a99)) (k 7 12 0x19a4993e49d5f130cd3492254a724d254cb048ac49f475122bd5244caf35e7294a5c4ad0d1ae894e5428320eaf8ee4b858a3a65cc52ba3aae97817a9ab1abc5087d4955294b365a426aaab2569daaa23699b5c45a5d57a78495628ed7d775564e3351d44d27978831c42d957134962ebf))))
(br 84
(br 135 (k 6 13 0x2ab414cd3526727334515355354b14a4899b8b2b9472dad2d2d4d35d7b49e66284ab57cc49396d142cd5366349146669ae35cf249d5664c1c2ad9a579af25) (br 95 (k 6 13 0x12b46c454a0dd58b5246b90f5f9593b57e665ac334ed5f8d858a9e274f053c3486a6b2514992cc59a8993352cbca0a5a49509506be4bccb50667270a0a5a570ae624a95a25b3199a4b17) (br 100 (k 7 15 0x116b9a96cd0f6622e99614f315e9c4599a10e5654a49d4ce627d07d49c97539970d08499b315250dc6887245093a93a8aa844343d1752d2754a3e87d89a12d117b4cca3899222c4d15254a1570d4959a95) (k 7 13 0xb1304af19a8990d4542cac32dc391563541b4a6a5250d20f2db992e22b2b3454943513af89d4550d0af448a3c6a2b2daa8af04ea2b4198a9283b350944e96a10fa2ea9a2859a44ee6336fa142cd5f54db4925af8a58689d436aa24a58b3498a94998feaf0b294a465aab))))
(br 147
(br 135 (k 5 8 0x1562bd9731262a3d6c83af35519683a5f4915665c94a48cba0b4ecdabe69f072b) (br 150 (k 6 13 0x1ba3ea4a50a447f5145e52236941344fea29e451d2236859e268a3fb92347722b4d130752276a3a446d1fef2890b32f4a73d9354ed474291365982c915642913368c93fce529) (br 110 (k 7 12 0x84d245899a8985ed5466d04b625ccd1b8af24dec97a62a6a92b99494d52faa9655e682c69fc97a8e25e63a487332e829d94729aaacc53b41d13bd92f30697d253b25e63d8a444be9ea6a8e9d93b4aebe4c5494bd07a0ccc58866aac972fcfe5055557c561fc722fce357) (k 7 11 0x12b12b84917491830d322bec94568ad2f4d5488d54bd4260d544cd4f86a9268a4a2fca2aae3fa772faab24c69092655a2b58daa8c9635a20e260996c91625699709566625657563533306a3a5f31a484aaaccb4ecc9838cb324972fe4b41))))
(br 56
(k 7 14 0x29aaba0edd07741d66c925c97a26bf43cb08bfa4828612bc8bfa492f4198a4a4493214a56d25254a48122499878b12562b62644ed29922695ce4896e828c975290a5096331224668b15f966dd263491623e93244c959335)
(br 63
(br 182 (k 5 12 0x272848d789a8466b243752d2fcc937d0e8792eab828e56bf4b50f435136ba0f5f) (br 189 (k 4 9 0x40992cd2fc5fc4c6f92e3baae6ba1e89a0f5f) (br 196 (k 5 11 0x1ae5799aa14243752d324df43a1e4b9ae4aeae4ee0f5f) (k 7 15 0x1136ea5a5f992d39be8743c9719a9da135717e96a1e89b5c44e5eadaae9dc1c5697932c8952539425422ac9743d322950933593351922d97e3b93b52513b39beab92e6ba0e878a4a12a149487a269917e59b266b97))))
(br 35 (k 6 12 0x13add2b539204509e52922496a1ec117f0916266b2457a262848998aaa58531568bf3264a2bdba55) (br 28 (k 5 8 0x42489993615545fa1eaaa83314943e95e66b743c8dd9c91294a121f509335924958263) (br 21 (k 5 8 0x2926e95aa54240ab4f27d42cd13231abcaaa2696a1ed7) (br 14 (k 6 10 0x13942464a276112f505435521ea087d64cc464c942c4f244992dd1ba56a723ca52275125553149582285555061214ac12fcb13359263) (k 7 11 0x107424a78c983d8489d545799a224c989b742c61ea09926e90f3776731112849322c5932515a929396e87d35ca52751253c9f32d3928a8989d3e969669e46b94a8950889a2ebf848ab2fcb10da99c4d4542450b35926312b6e8a1a4a5217ea18483e8cb315554914a4eb7525649320f))))))))))))))
(br 106
(br 139
(k 7 13 0xf71335d27095529ae848bc93aa18993b505354be0e57d2fa1d544ba2a43d2dad86bcde9e2fd434beaa2fd8556e2634e0e3350955507bc84de1293a5d5b454adc4ec2ad047c1cc1669352fcd389a4e6bc9441d4a1633741e1293a266bb444b5635287f23cdf2fcc1898bf44e4e2fdae3246d3059b19)
(br 151
(k 7 15 0x4d5375fc4d0f1425047d4cd7e939a24789bafd3e15f0d345be87a94142bf668df9da3a87a4e284d157acc2bd1a9a8aba666cafe4e549132a5514d5be87b045094a0f29295294b36c268a3b1513b438b30d13f8d1468d154a1d5652da61a6ab364bd65896a6e3459269a1c635d864952cd24b1d44d3e142689a669142559a6a926e69d255f07)
(br 85
(br 135 (k 6 13 0x1be4b9bc92a6e8727c41d9a4ce3a5790793d7c4dd0e4f907496bfb31192b59a8e89bd4e4fa724f9b0ad668971fcaf93e3ca7aaaa2a968ca569be0ca29192b59a4ce3b6b11966a528ea4f47) (k 7 15 0xa3aaf19494ab94f4268f2b12aa4a4a8acec1be2f8ff3b8ea268a866d1d3b44e5a1be3f8df1dc7fc1a2b3b928a2b354f44d0921289dac84a9f530fe49491344a56fcee67070de3fade51ca7d7ca3cedbe3b84894adf4b88ab3499a52a3c25134fcdc4ba2a4cca1a772d14258cd49dc960e276cf92ea3c1e6eaf0c1213152cc609668acee6ebf1821fc5566eaf29e8f0bb4399b47d7d3b83843a76c12cd7f27))
(br 157 (br 61 (k 4 10 0x142b16499a34d665e982df0976f8be4fb5d27) (br 79 (k 4 8 0x2c59a4dacc4baec5e992df2324bb5c4966ebf) (k 7 15 0x37c6fa9ebf2bd4715f2741c2f4d36f85894adf5f95ea3892afcaf9b85fb1eb799c5346e4e2ec7f0fed763c5d97c5dabcdf83a1c37ebea795e93a0e2bcd3a38a7b5d472bc8ab7d270fe2f95e6fc1d0e330b36f95e12658b5d7e2fcaf9b8a5304af35e4e1e4974dcc9838fc5f95ea3a6e182bf35e4e2ecaf8392caba9e465ae37e8e2fcaf9ba4e2ee0e570976f88cb5eae3049735e4e9b8af25cc92ee0e63))) (br 79 (br 163 (k 4 6 0x3365a8ec1c66a9e8ec3cd7) (k 6 15 0x2cc50ebf072bc285255e95e5892e8c966d726ebf15e8ec3c44caf9baae22c9b46dae50d3383a1f9b21e4557a9490f35ebf8f2a62f4b36fa9eab95e6b9338394f4de1f7720e8797e50c7b6ba376b)) (br 163 (k 7 15 0x1a6af17c8f35cdf2970f2666f9ae87dac6fa1e1a6871d60e9321e83899c1cd737d0f438cc6f95e9ba4e878a9927194ddae3f15e879a64b1be9b88737e0e879ae5712d4ddae87865cb5334dc93839bc2cdbe9b886cb5194ddae93a1e7b) (k 3 4 0x1272970f37d07)))))))
(br 100
(br 111
(br 85
(br 132 (k 4 6 0x14aa134495136dd1839da5725) (br 142 (k 5 9 0xa3b064967641d0dafa6c92d444ee8e87a62137472a33b83c6451d1597b4c6e8bf5e4fb35) (br 102 (k 6 11 0x2fc6b09b989f498d85491369ab7426b314ad07cb93141ed652a84295523394e83a8e4d9a70d136951174ee624c53b839414ed8319) (k 6 15 0x1533b43414e50922ed8a5b1a772f2c5a631897b4d915d4bf28cfe9aa333107b27cb19d858d9c58dd4375624f937a9d2e629b))))
(br 139 (k 6 12 0x2c49f1532f14660a6c26c58b4e6283a9427c51136972955227cd3588458d69da7c52a8c935e9824cd354ec4b5ac8b266cb5fc4c2a5424aa322fd19305bacd0a519b31549315f8bf344953156309) (br 151 (k 6 9 0x4944e89d24da73114a98ac424d1a29493a8a6abf2265897e3eb144993e5c4bd4ed2998aa42a4835f9262a54ec1) (br 79 (k 6 10 0x83c4ca32628ca4acd10635883439461f59a50aa41ed528992aa7136488735e9464ab14374899892a4249b2452962942b1) (br 73 (k 6 14 0x26289a4b3b08729cbf9dd3c52c2de1c971be764dad669c1c4b90e2268c8f69755c879da0e4d9a75f46d0f2324ec6b1ed6b56e0e86a362450f4d93141da747) (br 67 (k 6 15 0x54a8477224bb8d6b3aaebf36e54a6ca734c508be4491909598cb69da3645d2d732b70f53887a9d364b8972f5a65159747) (k 5 8 0xb12f42da6ea725c5494e9b091588f26694a3f97ad3)))))))
(br 95
(br 139
(br 96 (k 4 6 0x6e8fb1323246a446eb34a5) (br 101 (k 5 10 0x1524b92243cc4a6a6aa8abea7a5e99c4c4950e55c9c989bb09) (br 81 (k 4 7 0x2624492e911424bc24cd12aa5) (br 46 (k 4 9 0x133a1a4f31254aec65253145295d8499a85) (br 41 (k 5 9 0xa125cdd454235ba50a32a52c4245094b99a2fa2a2da3ecc495528a52c5ba71) (br 36 (k 5 9 0x17c22c6b4f9565894edd0fa50931254a1464e2a510e5299b15) (br 31 (k 5 12 0x52a128999a0984b570b769129989124aa4a62d149ba8662ccc2c61289b650f) (k 6 15 0x4ec2ee6289a4a1762f89693a77315554f4951315d5c57d4a0b92266ace2679f59c6a14a66e44574314a6e8cd8acbc50e626294f4eca53366f1b))))))))
(k 7 13 0x50577096318bb2451321292a82a32eaa499a8999c5da4a859da7c14f48cc53e66a27532a69daac17a8db698ba198a0e251acc38b7450c5454b059a32c53d879b9bc7d29d335284f95677151bbb0e870fe55a9e3a4cd5f143514d452aa4c589cbc50d1b30484aaedda36879d8bb29f1b4ec93978244d960cbc60ceca1d4c17ea6675592f65c9c10f313351d49e5e53d4549ea70f))
(br 131
(br 75 (k 7 13 0x5dcec6324c498f65a49128d5618a55d3e2e146ab29f17c785596250c4efe6f089aaebe2ae761ad268b8266beab24d3b45f3e28f1ebf97c3ea1252aae6c8cb1ed229f09f4a9314749f519fc96a4a146ab24c9f98a4f0f) (br 83 (k 7 14 0x41c5d3b24cab067669622ae26a58cb52d732324d922abcfa7c2da9b235434d587a7a4e6f0cd4f89fa59637f1171ec69aacde24c9f6f0ab4ed17669467f0879dad64f93b3d927658b59069b9a68710e3f15d1727d762a27f31a99c9c89b4d572f0e64dac6a789f1572f98855cbe4f0f) (br 63 (k 6 11 0x133334a35ac4dd766987b5594665cbc55ab6932131715659ebf3b1730793753641aacb3669460f6cd4c492c765e9f) (br 59 (k 5 12 0x7d434b79bc9a95246a4f2f25f0f152999566c8da518e628c73c3843ab8ab4bcce4c61e9f) (br 55 (k 5 12 0x19d175bd0f51a6c5b1ac5188e21e674daacd332c59936559969f) (k 7 14 0x28c518dc499476f49c5192659996234d349e5e4f12f6ad8b598d33455651c3c66952999b236887518e633466a8c73c384db351314a6690ea32628990eae1ac7b26c21cf6bb28ccb278a32953187a7c436be27a4e13c432eede28e5e879570ac431cc4f43d3e5f29624cab28c4f9792f2f8cd47451a9666cec245565897651c4c89aa6c391355ad6335879de3c8999b2f4f89b132cd49e1e67))))))
(br 79 (k 7 15 0x4dd815dd453da9e4c946cd2928cc743368e1f6ee21cab4a65f3121228c58c26ea2c58d18a92d355b07d21d76589569713355d7655962dd1ba42a94a32ae298ce519474cd97318985752294cc42a5154a6624a9baa59784eb7495264a366c5d0d) (br 135 (k 6 12 0x11d49c558f6cb13655acc28dbb5ad4b162a5aac56cf64da6e55a9687a38a5a4c2c4875acf6aba989a922a19a654cc455b34a1c752797897c9c2869bc5ad655b362ea7) (br 75 (br 139 (br 63 (k 3 5 0x5594aa32557f) (k 6 15 0x11349c4ed3149d25ba8a332f06b38cb28c4f8987d1bc3e32c5e29ccb1fd3c5d458e0d67a7e3c1bc3f89ace305637f14f518ab89afe5f)) (k 0 0 0x0)) (k 7 13 0x1ec37afe935dcbfa36a1cecb995624f312de559631311b1924f433794f2faff170b1152a8d3e2f3709528e2e7f13550ca99889acc4a530626183313759a2aaa0ddc2a6aa96b04aa9554b61a4ee86dd0929ec67306aa305ba2ad171b2bda0cc64f2f)))))))
(br 85
(br 88
(br 87 (k 7 15 0x37c6fa245191e6fcc44cd25629bec126e5f89923e4edd21e97226a7a8620c4e9be9b8fcb59a2899bc689a68727ea637d3727f3622698d4f1e24e87a2753c18cd2ecbd212c534676227314b68e49469a1c4ca765f07) (br 102 (k 7 10 0xc124ab30d337a1e20d1310689cb44cb750f47c1c53e2e8390725b27979274784d9a6ad344a187a9c98942628996e8a950c50aaf3757cdd4b60e15a54cc4a131451c1c53ace1e9f11e599a24dc8f29d6d2a53598949264696e8d325a9b23542df) (br 72 (k 6 15 0x21d1e3391add023dba96a6ea722e45afd0743e4e23d0f4d91ac11825492adf0bf6e9bebd044b7d0f49d66d3) (k 6 10 0x10f34cab8da43d37435b223da269c9c5d98a5fc2441c8f25c9f2fd0f1308f3050f34d2e34e0e43d4e4f8274a998b446e91a8eb05be9b))))
(br 108
(k 4 9 0x1846f5f93753c9d1d17f130dd53a949b)
(br 96
(k 6 9 0x92b348b11e979196699621cdf0719a6ea9c8c91d49d2f6eabc929ba2a489988a0b34af089438f266c7632df)
(br 84
(k 5 10 0x1255051708f83b34464a166a7caf2fc5fa0e3f91ecb135494a15359a5794adf08f57936c5)
(br 68
(k 5 10 0x49c6f8731918c9b48b742451e8b93e578af6fb4c26d13475272fd224eb2cc5)
(br 60 (k 4 8 0x7d0dab48873d8cd475558a96652a84ad) (br 148 (k 2 3 0x659f4ad) (br 156 (k 2 2 0x2949b) (br 64 (k 3 4 0xa13141746fb2d2319) (br 48 (k 3 5 0x6f8f6a1494c5) (br 44 (k 4 9 0x44ca526c466a2232df4947d6849a8a93a91) (br 98 (k 0 0 0x0) (k 5 15 0xe45ec9f32c1d1f441175c93ab7455cfb8d15d495ba4d0df6ed449d09d5e4758387252966a1)))))))))))))
(br 82
(br 94 (br 110 (k 5 7 0x8b2ec1c5128c8f29111230a642ee0e8b92f5393ed9) (k 7 14 0x3645f8a72fc43a265fb5cc11074ada62aaa29ab7d4355093a9cb326db2609524bd06224511122c9e52d09f8baa5411f4ad13e6bb65a622529165272b410e47a5e898b93ea95f8d3157bc935205435662a3a9e48ace423da63f9024da254331087a1d3749e8e3f9ae5395e5f8af2fe7619aa12a4d94f8d314e4793f1359ccd28c54a824f9023e91250afe2f19)) (br 96 (k 3 3 0x17f3119b0d) (br 95 (k 5 12 0x9f45c23a96a1e711666250849c5c9f56b4d0d1764b899ce4893889147b74285314393149a2edf) (br 93 (k 3 4 0x25caf0d38b95ed7) (br 104 (k 6 10 0x51b7d0729c5395e9ba0e93a1e8710737da6509ba9303da148b53887b4d272a55f2f0df3652e34d4e2a5ae43d4717) (k 6 15 0x9f039a1c9391e934bc9f45d4226a69a85414b6f2286da34d5a13e2c8534913e6f95a389e4696ea1acd027e922c8d2a12b50d66b5cd9))))))
(br 79
(br 94 (br 107 (k 6 10 0x2373789962a113149562496ea4c5594950e56d1b8993166b4c46cf23599a1ac7b22d1b89c642245f455168da76bf) (br 87 (k 4 8 0x489074bd32dd1bb1943ccd21ed3) (k 7 15 0x20e7921ca32c49d84299699e7e2e87afc4a58a36b1683cbc374d38b8adb4cddaba9ea38cb37439b7e6e3765e5384c962dd3160e22f3156d2f3757f1308732e1e4bccb37cb144d4e14f2f5f8a34bcb144c2c4a16e9b28783c74899621966e90632da71313254dd46b18ab18b93187a6c455595a552949072fc3d91e1843945553312654224426b074c49aa8a84998c84c9f64acd))) (br 95 (k 2 2 0x10912ed7) (k 7 15 0x4750943c3751d4b497285be15edd2860e4262e2be1ec510a4b8abced43227472b7370ac9b28f1b45da6a0b5c87a5ed907b2133141cb35094d194ad18b2514245d2f43d5b314349290e53a5e87acda618adf2bc3d916d325f490ea488d236a644d8a99179a92db6a6d5f18dbe59892c5da6796eb3426d0d669a6bb)))
(br 76
(k 7 12 0x1be57c650f21e83a6e89b74ad0f2418df50947699ba931ae334d734cb36f8afa6e93b74cd35cd357cec839136fa1e668d30ad9da964e656dd57cbc37c8f29e2687a4e21d136b99b1721ea59ba6fa2615ed352cdd4dd0fa386fa4edd52c6fb4d3705994edf49dba699ee7641c8f11e93c3c4998259b7c2f5ba60abe5e2852525e6fb4c6092f0f0cd2449b53b762eb1)
(br 73
(br 88 (br 139 (k 5 13 0x8329c97092b7e625392eafa0ea1a5ed325aafa8260afc4da2666b7450eb6358a74d91622ed70f) (br 151 (k 5 10 0x34c5f9be9149d1321ecd20e1ba5faf52962cd69d8c195916af) (k 7 14 0x43d4b1416ba0e41dbe52e1f4729651d2b878a3b7da66e97ebd4a4878df24f0fa3a539b24e87a9629f0735cdf43e8f830df699ba25293d1d2b8797f7721e4b4a791ed720edf2530fa3dac2b292a272d34dae6ea1e21289d1e0e44d1b6f97f5f0dd34c96a82a7cc46eaaf136f9251bca2aceaba62df5f8af9383047b4b8f2419432d18a68b760f3b))) (k 7 13 0x49d0f1ac7b5ec9b52c21dbea7846abe0e2fe4f3b29e4ed4334e0e87dac93a8649d079dd7c83866c3d4e34d0f57a4e34dae23b3b46d4f41dbf470d9539be608df2fd2293a264acc122d294e4a95799b2f19a4e95a44ca12757e538cd5193717))
(br 139
(br 88 (k 7 14 0x19a45c3c11e7966b74bd3644d49b6eb0428650cf69b8791e50b5c98a0e50b7c43dae19c899bc838fc876f90f53b4c212df0ae48b144f69a5c6b8d72f4cd3065a3068225ad10de3db152e3361ea306f34dae6e89b21d2e1072d25cdd47a5ebb15b4ecbb89847b748921c316625748a12305aebf) (br 61 (k 5 11 0x26c2859aa7050b3513539764da3c23ccd21d0f509b2569224db5c519aedf) (br 43 (k 5 9 0x6591e8a942bf2ec8797ea71ae53a6c2859a4d98aa3) (br 37 (k 4 8 0x50952bf23cbb21e5fa8c6ba6c3757e5199b41) (br 31 (k 3 3 0x66aa4899aed9) (br 25 (k 4 8 0x32cad2a4d734cbb29c6697ea3) (k 7 15 0x1362859b531af6b14666e6c6b93666e2428d7f77276b592d2bf19374d322a6eafcdf43c539365d94621a98458d6305965dd4c0319b6b17f3bc487f29d4f37cbf43eee871274ed0e3757e5191966d049d94e3064e66cbc35ca726d1a3052f2291b1373b176519361b06b8999a6bdad0e244d924e9da1c6c8cb26cbb4386e8227)))))))
(br 151
(br 61 (k 4 8 0x5e96669996df23c9b8bd6ea9c65a570f) (br 94 (br 49 (k 4 7 0x6ea9cdf34c6ea2a66afcbb152af) (br 43 (k 4 6 0xcd24428c8b4894eaf17e69a1e2cd4229dba87) (k 7 15 0x1827d2444a52260abc94b342cd7e8395e879be29cdf43caf336d620e6b14260b2cbba98dd49cd39da1c4a4a917753438a72bd2741e760f15e6f9512726ccd4669b2a934d274386c488e6668bb5790743caf37d0e2447344c5dabccdb592741caf9d89c6e9a65f9664e9428d9968ea262cd222859a244a92ed5e33226578a93059a3f))) (k 6 11 0xaf1a6913349ba4e59a0f5f1465f966839bf3b18259ca42cd271c5ba6c93549ca966927689761c48537da687182629be698af5f97663)))
(br 67 (br 169 (k 6 10 0x4cca758d5c7b28c5eace98aaedf2ae3dc9c6f94e5792e8cc1c6c929669ae699762670753caf4dc9bc3cd737d7b47) (br 175 (k 5 11 0x10720f411431d19a599ae9397e579bf3b0a123cbd12596b5cd36fa4e5795746cdf5fa1eb1) (br 181 (k 5 9 0x53c8f1fc6094665b7c34ca5a26b1a3a9eaf058b7e8ea7b5c6fafc6997b0f) (br 187 (k 5 9 0x1072bc5f35d4f13346d7adf2970f058976dd25e9e579be53d3737d7f3b) (br 193 (k 6 9 0x29e6fa3437d1b4720e6f9272be8f411a6579ae6f97e87c7449e9e41ca35791e6f9ae35d1b37d7e52e1eb1) (k 7 12 0x10f2bc570afac99a8998c564cd44cc78912250c7443c9734c52cd6ad916af2ecc626e69b5c69b7d0f25ac434cbd6f9275ee1e7b24e57a0e28dbe51d2741f1241d278e8f61bc4b9a6df4dc6fb5d271ae8d9bebf58cec37cc6e58df43cf61be5fa36764650f34ca12b4dd21e7b24e83a973ba090f1ed3b8e857976631be57a4e83a1e4b1eca79a65f95e53d6f59d476f86f37e0e93ced638f)))))) (k 5 10 0x2a5395194edf0dd284d335c3ba8c6b9570949169982976f833b7ede37d4eb1))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, false), (136, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3.main
