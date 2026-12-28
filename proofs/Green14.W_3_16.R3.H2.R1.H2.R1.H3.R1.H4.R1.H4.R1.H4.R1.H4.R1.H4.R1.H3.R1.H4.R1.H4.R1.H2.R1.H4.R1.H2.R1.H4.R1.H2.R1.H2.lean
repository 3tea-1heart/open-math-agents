import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x1400060000000000000000000000000000, 0x11109fff81000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000060000000000000000000000000000, 0x5fff80000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 161
(br 135
(br 101 (k 7 15 0x9ba6a99a3e95a62c326f6b068b0d414754a5051d4092630d322669ba95594d5575953e17268b0c98aa28da6e99a7d1d649ab170a8cc52b4dd3326f5b8bb068eaac2be6e8f8dd95a6b0b3069584da9e21a5ece3bb0e2cac1abf31575595555113b352a349ab86fd155d565555454d4d62f23) (br 106 (k 5 8 0xb0ad32b4dd3316b6196d2e55b918858bcc48fd04a091f56da31d) (br 111 (k 6 14 0x589863756d29ee73153442dae61d25414f4bfa9253cd5370bf30e929aa829ba7b1b27a68a6e48d41a4c7455d86a0a6f1f) (br 141 (k 5 9 0x5fac5171a26bc2c932645996a5c97e69a7cb2a3ec91795bd33a4926376ca57e3ec3) (br 76 (k 4 5 0xc935c30e3e2c55191a2ead) (k 6 15 0x376173d2ad374cd354c455cac4aeaeb9c5c18658d254d91a829ea6e9a8b130e62998abace5395e8fb0c5392ea595866d5ca18b9492932345c9328556ad))))))
(br 139
(br 107
(k 7 10 0x4f4d11a6458a39f8713449556dbe932d4b1a366f855a2aa322d1b37ee6a10b75d86dcfd2b5191630cbb42c8b6fac648da71f0adb6a7a688df9883d8bf3f5a45c9a3154c56e2e6af97eb9335b65051d4e5ab03)
(br 111
(br 104 (k 6 11 0xb689b6e92a4766eb726eab13ead26e9aa624d5319ea3ab11464f95255b34376768faec519374d51d558e62949f56976cb) (br 110 (k 5 9 0x11d19244d84811451fcb75495b3116e54d04549925d96ea1123475562acc95f9575951f619a691) (br 152 (k 6 11 0x30cbb186b58c34d9c424d3630cb7b2a06cd9565f4ec2feae508bf5acbb9da075b1515367681abf370892a5415293e2a5862849d53592cb) (k 6 15 0x191515594d44e5624d54db8848d3f4dd5a3e93ab6d1539a8d544e535aa8e3411354e7224e6a25b682a113b5053956992325436104ab0cbf15261b2e3e9c8b15066a245412c63b3d))))
(br 91
(br 97 (k 5 9 0x33d5cb624d3bb1a5c732ae504d1658bf9dc6c399968fccc2b4dd8f91f46e76bb) (br 110 (k 5 12 0x46d1fab89b36a5c46d7ba793e672be5f9cc7f4fc214e63fccc5cb4c8fa76bb) (k 7 14 0x98c0c735eca0ae31b23eafb3e8dcccaaac22954d4567a455235c95f27e62d3196bb4fc998a90e298ac432ebe8ea66b969afca89628e9155367a4fec24ecb198b249897225c6765976db14d5c93947d7355d3b32d5a2b662d516d368ba3e9455a56156ab2aaaa22eca7cc69a133bcd35614c5518a95732d3b9a9154c495a626d29f5f1624fcce7a12f3f29a6d294a8c563ad1)))
(br 95 (k 7 14 0x13b2845c942b0962b8a145d10a712768fa06322b6ac5264f891225ba3759a55986ad1ba56a3c1cc5291eb5a5d033888f29c9f22c7325d1b5497605f2786f031cc8b23f5730cc669b2c38952668f655926468a52a4cd4f922282b9245a6254b90e254a7c5c8ab1d64a8c4689cd85712c5415c96b51d23569574ec69b2e62d5) (br 83 (k 6 13 0x55d3b40ca10a322c7f34eae34ef632ca32651d819394ae374f14249a0640e9e8f2061a6558946d65acaab91ba7a7c67d735963628666196c597c3fa6cc3abd7c55d658d8b151903569ab3f) (br 71 (k 5 9 0xbb2851f40c5196a2a49b42d5661a065db2caba3e65a069f) (br 63 (k 6 14 0x4ed5724d9266a8c51976d32acdb30c6d9871b139505235c9a298b546aab4344cd34d465686d48daa9f) (br 59 (k 5 11 0x8197cab85da8c9946c55986cbcf8d108efe50a7c519768d9866acfc669a66a9b6619331f) (br 55 (k 6 11 0x1a6cb0cb594db8db3e2c606b1d3c334c92c503699764dec71f2066d9768fcfc5950351a36569aa29499324b914699aad969f) (k 7 14 0x2ae1987e6a9268db2cdb34c5185e5597661cfc28ed524cd3334c9518649275740d965d9871f18630e36568b92d4bb12ac934d4612eb92a451aec358c6c912e51aacc365836b25236aa7c6986ac0d562ad96618ab2b4dd172d3156cd2d4db30c40eaec38da2d96a518a31b5a68db2d2e5f061b2c932848dced6540d3f4f8c913ecba78c936e3e67))))))))))
(br 143
(br 91
(br 86 (br 160 (k 5 8 0x15561459db4dd5846eac28a962311966ea84a69bb49) (k 6 15 0x206d32ecd730c2cd3f6167a4deaaba9755a62aa68b1a2a92d12844fd235eed69da8e3753f949474ee93512be9da8e408b932e536129a9196b9fa666142cdbb555165371)) (br 110 (k 6 13 0x3242ecd3549865353a53593510ceae5556151db8a046190219642d8c8ee5d495291a292a51f4af549922528ea9a7f5257151572d11965c9a264a841c549549025c94341) (br 104 (k 7 12 0x19d554b1a7e5dd3b57d61a2991586a25c561a4c745d5855863aabad2aa961a28b1a4d741be99ac4615e515a4a8b4d362ceac24993f22a2a312949c4851749493551536fe14a49034454fa529c453d2e8a94a59a145d5357225d15535973d) (br 80 (k 5 7 0x1625ab5c6ba2abb29a454fea2a46cb1ae5db7cb09724fd233e936c9) (br 92 (br 88 (k 4 6 0x514a4af252c744b94aa0a9b3d1929d) (k 7 15 0x5252929a34d322fc011c94d47592b8a524fca4da515108995c529189292087563529455495754d0fa9d29a6128d8422b3d5351db0a528113ac6a521749d4749ed346ac56c2910a525252cfd69456c24f5295251d2931548e444f62abb881cf6d2a4969b6a9b41)) (k 7 14 0x24461104cb2054133ab685893a54a14d517499c8a542c571324792052b790b6b24648c39132ca59ed846467a5913a5a899d3436a9ad5588b22c4c23c9522c533490d534d623c9524c8c92649d2d4a529b51205412c67a0b34fd4d6493a52cf6c271))))))
(br 107 (k 6 12 0x1474fc37c8b2beeea6ad30b17b69aae9f97b5d868cfd5752daa0c63faed0b6f949554a12e5914cc8c28cd5a38d542e469f0dfb58df4994b2ecdf91b0c5d942428b95199a245415547d2e5aadb) (br 111 (k 6 15 0x2fcbb15a5f9a666976b11d48119a689768d2645d9a2d532448e8e24747c38d1324cb338eeaba4c6699225c6765c2c61e923267a6e9236cd6b3266e2ee9bd253d3b93f5deaec3) (br 95 (k 6 10 0xc336c8f2764f9ba66986ad122a09622c6aa3e8a3a44812c55a455235cb5424657ab88e3389f4bb2c32676a3) (br 75 (k 6 12 0x246a3a76d52950b30c61b2c324cd34cb15190a6193248c7b1a2a0ac33b52daa3555a324a92ecaf30d969f) (k 7 14 0xa5534dd48caf0b54cd763984f458c3a16374fd4632c9928c61abe9ddad2351d5f371929195e34c8d93c6aabe8e57068d1d233253e6d99c52c6eb4d3f48c91986859b6a3abcae2bcc315f239b8db33d5c4f866ae47d2245791ad16a8cd324c32853236cc334e36772ba8192346cee338c3294375924085097266ab54a91a7e6e7f1926d8afa38cb2b4ce354ee8f))))))
(br 111
(br 129
(k 6 12 0x1479da7a9f9474fd3d9a8b7add3b51e6f1b2c26ea72a0a7e16e58b44dd35cbf32e7b1d0c8a16ad28ea74dd5b32da217e65ab4cdaa8d156cd72fccb9eca464ad65b9472ac9f324b72b665cf65331)
(br 133
(k 6 12 0x2e22dccb568cd32d424d5a230ccb2dd4d186509a33fa48b76ea8f232829ea729aa7f1b15b4eccb568cbc68d19e82648554b24ad30cb76eca45cd3b32da2a48cb30dbb1d)
(br 145
(br 104 (k 6 10 0x1774fc9fadd970719fb5c5b9af4f04596d45246922bb7b9d99737292949225a4db4729665ab61de76a79af57) (br 110 (k 5 11 0x2b53b2bcd330cbf0c9a89024894298cdc30cc99b91c649429899cbd922abd1c6490298942b7) (br 152 (k 6 13 0x293514e49b99656ccb275495973a16eadc6ada27cd75253766d5c1f73a66adaa6d7ca4949b2adaa6d1d4f) (br 164 (br 80 (k 3 5 0x191544bb334cb) (br 168 (k 4 10 0x1aab4a8b3f55c5dd1c58934cd4749ba7f5d) (br 184 (k 4 6 0x29ab133455d4558ab4a916e61aca91) (k 5 15 0x5ec4ed5a66b23694e55da3a6e9faae55d4756cca38ac43691a56a3a95)))) (k 5 10 0xaf32c2b6b6996ada88b6abb5148b222b563551154e7225154d4e6a2a1)))))
(k 6 10 0x2854932c93159504b19b8dd4dcb1b386eade9e61c58d9d273b139a4977345619dd1c3b858ceccb9b9495de7ec3))))
(br 107 (br 129 (k 6 15 0x6ac2d5326214da3b1e9faeeb18da2a9f0a4dbcbf8da524ac9b52d1b63c958f65ddae7e15f4a559959369ba6b1546d0bab94d5a52b4a68e98adc8aa6a94a62db) (br 133 (k 5 9 0x3f96e45d5c94a468ed2c4bd8c4d5455053d4a6ae2866e4e69f1b) (br 149 (k 5 7 0x55d4951cc32caa49022b54230cb76886996f5753e6323) (br 155 (k 5 9 0x2ec9717b1fd76af55c16f835e56f51e9248d7750ae71b) (k 7 15 0x1470b7a3d5c9cd2450aaea4b6ca4b0c54d7b5782fb54c3c7856abcb74f97e3f9a65c4d18d858922cba2b49292aa95ac6a537115d334ada4aab511765b9298db467e34caf1b545551a4b0a2e2a6d2557b6cfece1a2b8cfcd3af82dabcd31a7572fe5fb1eabc6e8e36cabd2cd346e9f23))))) (k 7 15 0x13f32d574a4b792e5eeae59949374d1284c955e7f234cc3f92e5c6ce1cef65989e2f8c33255732cab99664a853e17c770d132d429f26767af868d24a19fc6c324d18da66988d1326530318655cad172d529256942b73764627ed532cb705c9dc8532d861868ad24a132e461bb612c6771b9ba6618f61d94a148d614c6562dc94b6c39c6c9dabe8dcde06bf24651a6648e374f06ed263685a0747))))))
(br 152
(br 156
(br 137
(br 105 (k 5 10 0x22e58adebf23caf33cd72ae6a9924fac6ada969199edf) (br 168 (k 6 9 0x555750fe5191f8532c2ea892a75a58ab42b62e40d579ba8f4d1534ce2e55d615dd839fcf45095add) (br 163 (k 0 0 0x0) (k 6 15 0x37caf0539966a95a61b2f576f95e29aa2b82d2b2f175bd7ea92a691a56cf1b637d1754b2f3f2a691cdcd7))))
(br 129 (k 5 11 0xb1675bd568d19965cdad6551e7a29ecb4de9a32cd36ec5d2b) (br 149 (k 4 8 0x37552375a62cb572cb454ed4f5bc5d3f) (br 138 (k 5 9 0x1331375191e6a996cd13bd693bceab4b2aeadd2a73d) (br 153 (k 5 11 0x322d1e255157eae57da55ecb7544d365869937af5be77172bebd9aa5b8cb8bcdd4f) (br 155 (k 5 9 0x15332c5d95e524af545be429aa55d6b5b8c76959723) (k 7 15 0xaf9a6616a2adacb571a6a8a5c50962c72cab7165668a16eddc644abd6ef6a9b0b6f1a65baeed759c5a971a6b3aca8b555eca54e8b472e6196df31cd35ceaeb3a8e1a77321469aa2af90b575946f9465d98e2e4ab325a6cba98b3af2c2a9aa3aa3571bb7319a142b76ed96c61965caaaad29eb79516594fd19bf4d1965cb3454b767717)))))))
(br 111
(br 145
(br 166
(br 91 (k 3 3 0x5b461b7549) (k 6 15 0x276ad947bdadaaf94957d7b878ada295761d47a5aa42b65baba8a37522878b7a6eb2a76afded8f276afe15533f8aa374c751226ada926599252d450fc73688ab6eb4c1fca95094531da335))
(br 186 (br 110 (k 4 11 0x2a2b6aaa87a8aa5ded991538f2ca3adc549) (k 7 15 0xb8d5d459b9a64a626658b5ded8f614bca8f494d6daad15bbd0916996e9ae74294932a4cf2dc9f152c3276b156e34489525d112489aa355c5615894d6da7d18e0b687966b1698fe2b66a64935508509fc286f65b52d52cd)) (br 196 (k 6 14 0x545295e6ae699222df3ae6b7aad15b32d5b8d35adeb4ace955c6951c2acacd056aa4b734e8a55c57eaf5563ea2b2b74ab8b7a59575e66b6d) (br 201 (k 6 12 0x294b709f32ca5388b16996e54ab4634cd569742dedab2a6a5b4cd3778a85162648ab2ed4b5b96d9ae74ce93a2a59ad5) (br 206 (k 5 8 0x15a3e9bab6adc1168bd5d5a5254b669bad3292a28ba3eadb35) (br 106 (k 5 13 0x44d275747cafb6ab43d1345d1f49d0a9aaacacd) (br 66 (k 6 15 0xa8af24496357b6ab45d1f49d1b15b6aea5b7469aa2cd056d45695e75adeadb35594162ad1f6da669bbc5) (k 6 14 0x16d0a564b3455952619625b8b754cc31a6b1b58abcd56d25345ec96d34f9e27cc316eb131aa5e28d3186a98b758d5f761a4ab33cb727c54b0f62294ab2dc5bb0c5bac74ead0aaa8b8d3755a5d))))))))
(br 135
(k 5 12 0x2f9066e8b6aa357ad95165c5d492aea4cdd4f27a6ed2ca3ad6bb97761c7c5acc3a593527e6f13)
(br 137
(br 154 (k 4 8 0x9bd359d64d891877545d3f) (br 105 (k 5 9 0x2c4c95ad1f1624f9aa64ac6af89da94d5325638fc5ccf) (br 84 (k 6 12 0x20da12af8f0cd27762274cda69aac9089a6a9445d774ecc365eaeb6e7461e4c3347d6494d52e244ecf6b29264f9aa678c961dd4499626a9451fd9e514912b5876b) (br 63 (k 4 6 0x15a5d87b6257ea533c4ec9b52976c3) (k 6 15 0xd23da949f1ba66b0cb1066a958658b24619622c4c9388589bc5d294c90e8aa2c54de096b53575d997564d4dd28b5aaf5f45f2e15eb1c48569763d98658a94c915f6ba88b115e63dacc3326da9b)))))
(br 148 (k 5 12 0x47d3f4dda5455654d49db12b0eb4a58d32b6079d14e659615ae6f8d27e32e3f3d192dd) (br 143 (k 7 14 0x51ca4dad755842c4c366b1a6753730ccb56a7aa6a6c588cb4de2426d5a4f43887356a6d6233c93509936d14a4999261ada7f12658d4b31353312bd9476b678ad2fcbb2a6b5b2e2e5ad4b619899daa4b1963bd90326ed65d8c351e969dadc32d265ecbba389b6796ea585bb7676d3) (br 165 (k 0 0 0x0) (br 139 (br 157 (k 5 9 0x192d34d5512a42455269b745d5794f5555a66a31ab7a9b75a8d6c586a337) (br 169 (k 5 9 0x28a57d7babac2a50ab5ed8b59eaeb0b24418da2a7176b2af47) (k 7 15 0x594bc97b6ad6b2af46c5ace5ac3258f5c5654ddec649036d17e6496261cd4669776267ab6ad6a6d46b75716e5d97b5ace22f9656e8a955d5f4d6b7472e6a6ad651597372d65d561388be6e85ad8b5599e4fb2cbb93ec9192bf2dc38936c5ac6ae2b44d952b12feb69f951534b75866f03))) (k 3 4 0x26a4dcfd37))))))))
(br 106
(br 166
(br 139 (k 6 11 0xd10ca2d89a349a35704dabae4ad12ec59a658d514cd766dc7cb792eb1aae69cec5d9a6878d1336a2cb) (k 7 15 0x2934716e4b977370da4891a4e8912c55a0e2b1268b2244c9329574ccd327ca89a6bf448cb525a22245b9342d0f4cd5cc7cb6972a48bb9194b57d239bb5ca5a6635ca5d9c6b972addee470f15f5b4d32fe3e26747266a5cdd9e59c56aa48d2468fa8ed3878bb11268a35af13))
(br 78 (k 6 13 0x224a911264b4a4d889204b138b26468ad549151f5235be742a55a3ee243891a1c4ad548abc7d15a8b12cd09b234488e2b7ce99b61) (br 102 (k 7 13 0x2468bae4c922e35e3e5ee469b1265c91f58992d307f8f8774eccb8b96d505555961e47d1743f3aa914955d128d22e8aa525b5578fd448b8b2c3d175491a4d917a8e4c5490a5691a2b56264e2435d366990f33c3aabd524691f4fd3b4cd154a523a8dac34d7246a2a94a568799361) (br 206 (k 7 13 0x1172468ba6d931478fa2e87aa48fa1e8bb4c58a528aa2eb721e8b936549175b9a76b2d28aae22c6ab891a64d96f6122695a2a91a1e8b93f45f12454b122fa1baac212343d724898565225153e8b932458a2a34d12ad26db448d174482f906a4a7649a24712055a2b522252ad225528d) (br 70 (k 6 11 0x48ab468ad48fa76ab91f524a5a2b57b69a2890691755a328b244aa44dc7144e3e4991750468d5edb931538915a5a849ad4d1448ad1648954dac5a8449231f4ecaf6055b61) (br 86 (br 176 (k 4 9 0x1515e5154a52b23eb9aae9dc5d0f75581) (k 7 15 0x1492bd3b21e8ba8c6852991926cb0938f94187a2e2e9812a6bba976d9196fa3d5c2ed6294a2a47c3b35d3f95a2eb71768ab02685513035745541b6ec4549154d9a65bb63bd2a2b8a2aaa92b4fd0f44d1545edba729ea3a6e9fa6694a2a95a2687a2f932462e94f45cde0e23e9231f35d3f45d6f8904cce6bbdb63e8aa5694a262a4d38793b8b85bb2caf4ef7b6b)) (k 6 11 0x11744ce2b119468ad452d6a58a245a92b34d2343d721d5927d05ae3e95a268b9c562b09121a691a1eb921e42b24fa4d)))))))
(br 101
(br 176
(k 6 13 0x27d8930d2910a50a06c90af8fa766396b57d5b878bb8ba069b18e67a565461e819fc8ba568999287956d303fa96a2a06b929481ad44f98640e7ac6a9ad1176c98fa6e30d3b40e2eb7)
(br 166
(br 139 (k 6 13 0x34cc7206336da63af6af8c75b8c96984fa9e67d6d5f9ad5cb6a06af96e6997663dbca296d57eb70f0cdb68ce99aa9bd8c9af8c9699655049f30d6f331854f56d1565bab4c325861ab53d9a99b51) (k 7 15 0x1374ccbb31cd352c31c6383cd32dc69dc75e57c9b266a2adc55f0ac7acf5134cba2dca5acf5f0fec7a8b512ee64b4c871f16e1eea2b69a703306b59b6999a6332a2adea7d5c4771c77136b3ab6a7a5c30c7b53d2fa72ae3be1cc791c3c27c7fab84faee559b70f4b8ee438ab579334ed7e5398e29d9e2be55a7691a7cafddc569ba6897264b0d5331e6f13))
(br 186
(k 7 13 0x224d1186439264f8d3559a10e5795b8b724d4127cab4098d0d2a12e469a244f9879d52ab48ba6e8789aa7cc3ce99dde97440b5a228ab348d3544ab2dd3ec4b7aa08696249f506da7d0811a542648c69471f28b1754b741537762541528db4f90f55986cd)
(br 196
(br 135 (k 5 12 0x1676dd872a31731c15e714e90a2c9ba5689f2aca5508a525caf5c8a558da226ab2cf4dd2759357) (br 139 (k 5 9 0xcf2dc30ce22b462374a22dc9f2acc35c8b72ac852b54230da21b4699f49d3759357) (k 6 15 0x376af2318e206b726cd309e9f4dd336f2b193a4295aa916e52a845b986228b6b1b443e9ba4eb26af1f)))
(br 86 (br 201 (k 5 7 0x21f3534c9b23e95a068badc29e1e8bb0c5f96eab) (br 206 (k 5 8 0xb7204932acbba946914a5596e9f0a78796e8fa2ec3) (br 211 (k 5 11 0x48c26d023794acf0fe8724c34d4a9f2ac40c9f8fa2e91adc87a3e5ba2ec3) (k 7 13 0x9348c1429baf90f9a9a6a51a6ab21e9995ec30c38ba6e8fadcbb97767917a9a8245d26559415b90f47cb761dac4996e4f98626ecf2acc7348408e244d44a8adcb1b4da552f148186199f578b98e27caba6e8bb0cab878b7694b5a2b5134e3fbb22e918812949a9ed41678cf4392648c69a953e21e7f26cd35590345d6e2ae9ba2e4f94f0f1cc8b2bd87b1)))) (br 206 (k 7 15 0x2e50aa92d4a10649c62e12e5baa5a534e3e8794b59545b69f44d8715496ed289f30e6a9d0855493a52b7438b345096d2db653e864a14c3295ba668d44db4ab696e6993d9a924ab8b2b747d1a25ccf44093d388b2209729d548af33d174d8b94f4dd5bb4a21f3d375a64f66a5d) (br 201 (k 6 12 0x4f4dd3348b96e9b93d8795725c8713e64987171334ae06b713e6496f4f31d371b70f38ec40e25ca1e68ec67a4e887cf4cdc685455242ec5ba5d) (k 7 15 0x2e48ba1eccad2b69f443d4a6d374cd0499565baa4a56e8da4553a45d0f9e99a2d4b91725a95230c54ad47b3d1b58d0a92beb99ea74548a94e945605695298629592dd186cd3888505baa50a3a94add1b58d07d5494a2a56a68cf4cd1a93d3743d1cda5454cd13a9e99a8524ec411f45d0f3887143d7268ec67a0e3b166854581548a942ec5ba5d))))))))
(br 81 (k 7 13 0x4dc13650b34a9aba77170cf35e2f0343c9d9264f95234c9b67c7c2f663dad0310335ed6a3abf2b26cdb162a0d2e3e2825893f3d1566da576d2762e189a5dc4ab9af4916db1993999771714ea4c0e9ab7) (br 91 (br 176 (k 5 11 0x51e56b9a7633cc7b44c981c5d4b4a53715f9eb1a56ada9bc7c9da9647e074d) (br 166 (k 7 11 0x35d1f0d2dc5858fd2d3b14518f5791a973726e5b4cb9a6b6dc469d263f331b69d9a65ad3b6393b1568527636d3b634fe69aa5939991f4ed7717136a5a669d94b4ccad346da4cd3b53a9247cbf4ee6f03) (br 129 (k 5 9 0x13b1b6ba8b95268e33cd3a0c7c47da25f9b617d9e64c5c35d5a368fa46ca537) (br 139 (k 5 10 0x47d73256558cf326d6919b69da5ca0aa29dccc2165655a76d330227a2a2d91549a76c7) (br 149 (k 5 11 0x33cd714f4b8ce9fa66639a636d5f4a5233f9935bd4ba29af1f) (k 6 15 0x53ca5b5cbf2965490a52da71f1fc9712ec758c2ae4663a97374fd3b0db62cab4eedec9a973323e639ae9fa6e9da672929715)))))) (k 7 15 0x4ed8e27d5f3715b52513a3a669bb3c9199e55986a7a6ed726a0cf34cd7abc8d4753d2631d4227523a495f0f156186852a450b36ae2ad6b25c91b4d265d8972a5a52ee77171474cd4b1635767a9e579175fa6e45d376bc0c4d8d1626a2548c73455126c63b4d622764dac53e1a28d26c3daae47b4d4a55c9b1ec46a964db2eafdad9f1f)))))))
(br 143
(br 106
(br 104 (k 7 12 0xb0af2ad16156e747d2aa36df446abf5d0d0d44b1be91a68409144b1aed24a8abe4cd5fa4d34aa891d55854fd6156b3a3e93f33c51976599125c9f48daeca4a68ad536a3151755854d4db12244a6a54b12d56e5854d858954549faeaa2e4561526a31d) (br 92 (k 6 14 0x11d15aae99a8e8d358682476daa49455069a9715269a9a8907d2b54d4a456d251d5b94d335525251d4a6173f2526d58d4a6825244d33562b31916252958b0240c8cb0b22a4a8315) (br 164 (k 7 12 0x15256d045449d5b86d5349d579525f9150da4684a4ea2b5156a444e8bf274da8e8859e49d2649524469568ad42ca932ac42751d588f24c9522a44d1528a99b515e44b99acea9ab1569c49fa8a999234cd3b34d0b2a56216a99dacaedd49bd5ea214534ee271b08ad26ca32a4b106956ad52289) (k 7 13 0x4fd33625815852b4ec4cea2c689a58b52b0d0438b12b887158b525c5a9684912c599448b7b0844d873b4509344b0a48ca454561a2a5379044b53515c5612455a09156d4561179568ad57512b1a2a9a255a964561134590822cb22651f68355))))
(br 111
(br 158 (br 97 (k 5 7 0xbaa9274c92c42e952588e665ab45450b4c8f242d22dd) (br 88 (k 6 12 0x25439a1668aa34d12a42d1d4293b9d29a5352b892644c99464869a166d475a2711572756e33cd135cc985936a1166678738bade4997ead) (br 100 (k 6 13 0x62da12159d5344120c9912a4194233cfa254a14d90eb71069bb1ca693248906a51a250aec46d6ebf) (k 7 15 0x11726cd32a547276ab834cfea292b3bbb89d286ca40cbb34cd7374a9a084ba929bb4495374852763ab7052a7e6eb456e6b98f0b1422fd2254a1c688f250952930ad3756e2dd8e5d961285966ba643e88596ea15688eadd5116f0b68840d22a2abd52cf)))) (br 148 (k 6 11 0xd4ae2912c54111a499326196f615e442ca3b3c52d2eb7324a5a8ea2936fe8999658491d466ed11526188ea94cf689924c902c08a3a6f5734d85a884ce155520682dd) (br 160 (k 6 10 0x2c49d2a42162a59e61cfedaad1a91654956d5418669935495699b61041db55a4a89520eaa52d0ba48cf9b9375fccd32cb152676a10a9284b7526769b9376790b5b586dd) (br 155 (k 6 11 0x1775b987495842de93552c22de936d2469d9232bb3ba4ac2abd44246a396f49b6aa34d12345ccfa8ada4c9921ec4ca356e12264d45871516e6eadb1d) (k 7 12 0x51d7730c6399e68a970b0b1a889369a163749514d511fd6e1bb5161cec5da3633aad5556185a9215168de4a8d54bf8dda8d246254a61993619dd14a694d9fa8a66949614b333ac4a9b3f68852677456ec745b8aeadcaeb3aa530d1d536764ee9315149545458594d5da9610b63d26d60c7a4c2c42d515ee936bab8a8d151d05bdad75bd8dd5aea2a6d267723)))))
(br 141
(br 160
(br 110 (k 6 13 0x10b3fa8a4a9522858e5d8a965adc6399a5d966db0972ed6e48b0c6d8a2aa4815b986bf0b72b55240942cf) (br 92 (k 6 12 0x26471174b09f54d14d604a9aaab4cd37a3eed44feba66e4457e9a534ba5699b49063ded6e5497751da6536173d0cd9f92e335676d) (br 86 (k 6 11 0x1a913aa11325fd15275436115fa6d24659a667b4a54a1661cf4684795b902549321c8cf9e9876d09f2fd6f24eda5bcbf24eaa42e7ab1) (br 62 (k 4 7 0x5b416671714995496b3d) (k 6 15 0x13732eaaa16a5916d433543855b429ab0a55b5468ba534994e8a12a6da66d244cb22c4ac2264a950cf4295423c902669755893423542285525927a6529a33466d854216349334a9b6854a867a71)))))
(br 148 (k 6 13 0x5d45d5558568ac35d0fa36df4cd2765868e9fa8aad0a54fd5a2cb5d3e99ab90589a3895b8c4b4481604b15485c95b61103812c45ab46165a5852cccf69cf446aca51ee2d0b222dd0f33cc930da2dd) (br 158 (br 133 (br 157 (k 4 6 0x5dd4d374871664fa5c6152ec7) (k 7 15 0x58d675256958440d6e478cf4b9ae63dacbcad2b0868e15495869b9b29f8f30a2dcd731ed7892d2c09b6b0881adc9735cc7b5e0c1fd035b90e4792e6b98e292d1604b15869b7d1aea6ddc5c9a26e9926d98e535af47192bc8a1c8902324a6a87022e6c365)) (k 7 13 0x1474ecc4962b0aee254b0b4aa7a927f516764fd8540cd7a68bf1bd37a3adcbb962b289da9aa1344b1c4aa4588db5dc81dad6e5dc5bdacc33f9362c46d9ba63adc9ba3db427cc912a5c8da56ac493a39612c49337583b289116e3b92e63b44a6aeeb19d99ed3)) (br 138 (k 5 11 0x13317730cbbdc5ad9bb12958c3596935f1a33b0a4ac35f19e61db66e698a157e66626774d) (k 7 15 0xcf344dd069afae242d71c28a5599ba3768f49147b095a285ba6885c9b66798ea3c2cc899db8ac365a4cfc586d29f9ba15a4eabb693353f376933b2c26e9a25b458d7cd32c365a4cac526caafaaf33276b8abe42cdd6153f5152b4cd3b30a9dd7d65a4d542c66e054b0c9f33d62a3cfeda43cd12deaeacea3aaf3785abe342b4db4d1584afcde8a6985be5c34d6250e94344c7a4c2d899d9711a74957e674d)))))
(br 101
(br 176
(k 7 14 0x4a541081d14b555d6e618d310e47c2cabadd7152ddc21d1752a244a8b70e2a50c5722084ab0ea540852d514bcf53b515924f55554d5153d4b04264abb45525a244da452d6354e7aa4a8aa090b26d51112d352e774d1866da822de5715206a2a52344c3326162b4c930d3658d033256ecf)
(br 166
(br 160 (k 5 10 0x31d1755e6685a965254b556764326e9da9eaa972b6ebc9eb5257e92aa902555725d) (k 7 15 0x296b1cf49da67490a5e250b9ead24ce9291899a96b742e76a2a6ed113d68a042546505d38b529932455c8689a84b4b467a2d33d48d375b62aa2d441a7856658f45c9ba97539ea2a2aec3b4ab7a6ea1a4a4658d4b9de046e869a6ed15b62aa4a8b71))
(br 186
(k 5 9 0x149544aab22b6a925cd04a0c74a0ca4a2a825065357)
(br 191 (k 7 14 0x4cd374ed5f52d5d4a4525a35520494dc45de7a9da535121e5a5152edab4cd4b5b9864b99f41292a8acaa28d35b54952d334548195830cb7325a2b490240ea35f09960d4a61902649b7535967a15a25e7aa5a6ed15c551948cf4cd5352e8357) (br 196 (k 6 13 0x52d83689433d4ad290711655a615424ceaa5cadb41085aa4b5aa6c92a6afde46992e2dd92d109729616a5aa689a867a345519193d53c68d151595a6610f3d5568357) (br 206 (k 5 12 0xd3ababb3d4ed4b4756d5544cd65a4844eae2ed7d659ea3a2ae4bcf65230e76a2b44aea5371) (br 201 (br 86 (k 5 10 0x4da946f27a94a04859368724c26cd352a7c8ba644ae824a5a74f8de2475758e16b715e45a1ec3) (br 76 (k 5 10 0x4f4894dd290b2328fa5cd046e972449849bb521bb516067ab6a925c9c45ca049ea3a669baa1) (k 6 15 0x14f504a0d4529181644afd45155a67ab8a8a948b9a096d5c69357057eaf5143d696067a8e8a1a4a969194999a564f54b5465285))) (br 86 (k 7 12 0xc734d0f1a6af2fc448c64d952cf24c57a64919264d89b34d4a9f0813d88a555495b68245d234a53e33d238594115d0b45cdeb7112504d199a9687b0c292aaadb4142d6e252a54553e2a49b21f0b2dd9e141abb0ea5abd3343d87a7) (k 7 14 0x68d255116b68b4240969a8cf52913d335a2409495088acf45cd05291694567ab8971a2a52a08a0cf59533693571694567a524b9a0a53a738ec4a2a922a23ca94cf4567a5c866aba9eb44612050a5d0dd5a4b91ec974543e913512894147529644b4aee4ba2b3d5b4b917349388dd2242bca96e97341308b94085a9b45c9f4cd07f255455bb754299)))))))))
(br 91
(br 176
(k 6 12 0xb95b51713db6cfd495149fabea7d045454b18f3f516fee39694fe933b145456969dcdc2975f51d659e96d51d71a489757ccfa28b9d1d659fa825a4859b6a3cfccf94a6f57)
(br 181
(k 7 14 0x6e89752e46a396d4567e99d242c5474fe935d595510972952a5f87a42d8957f3a2d4fe36e066bcf45ccbf5ed5f9ea96a3a6f2914f85a06a5d04a4a8291b029b855d0358d24a5a469be048adc541b6a7627ea5cf5411715067ebaaaea5cdc31e7eb7a97238585accd474ed41cb8374e65f4ba5acf6a34d)
(br 186
(k 5 8 0x14b5154950452d3768ca4a28a4aab3342d4ba087f516774d)
(br 191 (br 166 (k 7 15 0x2b4b92aac29899ea8ad4985d0b322df3d516d2276512c55fa4b44d09a12c49970692a113da5a469b94b9de044ccc5ade9f2dba72d44ecfe5d9e93b8aa8b512922ed4b9ba8ea2dc431ccf9fa665253f555459da9741) (k 6 14 0xa3cad37312bba8e596d2595895df033d5449eaa31512b515234debec1aeeb8a1642d234fe8eb7d2419d376bb47595454def2344ddc8aaa12ea5b44812c5819eca485a9741)) (br 196 (k 6 15 0x2c4d1918d1b2ae2af8dd94d14a2b0abcd4494d2c1a211d961617f65c1a2eafaef3d14b9ec55331726ed042567a506aa1af3d5e5722e78e5548eb033d506da4f5bb4d) (br 201 (k 7 15 0x292d12529ea04376528aa82a4836e16bdabf3d5b51552545ce9c44ce92a889540cd79e97140e52850d34a9515068acea066ba6440c9785a6635cc34da9695ab44fe96b9a8a2deb3cfd575cd4b2ee6e4de062ed4b27b47516c62166daa33f2ed4b34e462a2db62cbb52e674d) (br 206 (k 6 11 0x344dd95a6e99d2565155a3a9eb2a7e9bca4525a25a50258867d1d17c0cf4bc9ba68d14bc9ba4f702a493d524a4a66d1172389a277588d14894951c85a965dcdee34d) (br 211 (k 6 10 0x4f52927aa4a53b15046394669891c2d334acfe819ae991035be164da4699a964f52995ab49bade217839f9414de961773f918afaed4b99852f2ed2a16a8a549fb8ed1aa29b9fe774d) (br 216 (k 7 12 0x4e9c4ad1b69f99e4cc0c94a83812076f147c5a56c1a46292714acba40d324da5c3767aa4a1491a571520618e679a33f2e73748e164cd235d8b8aa33348d036d8d12e5373745e72ed2a16a89b695516774d) (k 7 15 0x1bb492bea3cf5292925b572505516e84bb1d426ba644292eb7a2a81a46999034d97335e965253d5152995ab455e928a93264af223b815a5025e45c95b4927a9de05622852216f25d8e67cfcd340c5b5b6c59373327e69abab4a8a99cecb6d2e82153495e5552f2b9192ddb896d5e44a9ba238952e96b3da893b4cca8cf5a92a2b8e155513f9da66afd25a34d))))))))))
(k 7 13 0x85dbd8e669766989442d8e669771724c69afc12ec735e1669abe34d0b26e7a2468212363db4d1a2ac45889f2d69194ac724637a1cd7b78a58b9174ed264ed7e10eaf2fd52c309323f364f54148d454cd37a58933d95152ca0a968d2da9b65d5fb5852cce54a2f3d1528bcdd45504a518e87aeaa29a6a5c8e16cf))))))
(br 137
(br 111 (br 141 (k 5 8 0x1291626acec870c79da4d6b26e5dcd52355a594a15889363b3c2b3374d6929d996c3) (k 7 12 0x5453f515390d15c54a3c9024c992619555e49fcf4d18bcd485afe5da962a35552676153490bcd5e926ba9b519b85dcfc4ecbb536a3378a8b12a23ed55792eaa6d249d95ea4b466a1425555b574fd371a6dd9cc8cb89025881f54a4bab73b33d37b08b0cec9dcd53735da22a5812c431cbb324fa588d66bb467a2a2409a2a52645453954976c92a264b0dbb29)) (br 106 (k 5 9 0x272a6a2a94d84b09029ca9b552c294a2ab91ae2c4b8a456167d241f59e2350b6ba1ed1) (br 101 (k 7 15 0x4a52346d2e53b0e12b30d5f6f58c61c6ca8cce6e40ece5dd8729c8da6737afb3d57216c70a8cce729190b57cd395868ccc6e99f2b9e8aad44d15d4aace66b172525dd299b863dad4d998a94d4d39583b98f35536470f) (br 141 (k 7 12 0x16d1867f4d4bb94e34ca4cd68e4d533af8afcad394d67ecf1862aa61d257367cdc26e8db68cf4de6a69b1c4f8a2a8565336b2d259e4d5b611eafd2493595870f137679324f9866d85f96aa4a06cf26456d67a4a7cc336e6a2fda6d7) (k 7 15 0x5c9bab0c5c8ba6b3f27eaf4dc45e1669a6ad71a2a7a922ab355153b8b86bc554945d47293375153b91857a3ca8b12a4a8450d56662aa4f70257a85034eca7a7f49142dd9c92bb089da8b234cc2858e6195e9b8a95f9af39abab46ba2e28450d56664a53351d5717f3710b95cfc29aa1256aa568d39eac31735e72a3)))))
(br 149
(br 101
(br 135 (br 176 (br 105 (k 2 3 0xa5324d5) (k 5 15 0x25eee61d5dc9695635767aa796b5955da2a82a4c2d6d)) (k 6 13 0x13d0ad5298664853d5cad559354cd454f712324559868f166fe526ea2aa61b3e366ab449ea8a0f6cf9aaea8da8467b5eb39ab41)) (k 7 15 0x11d6e94a8ac6d0b48c26e61aa412f451fe9eb74d6361613469f5764d7b5bc6496b0385a46cf26e2955748d15053a86aecf34e164de0647abc4de3691afc5bd3b2bc10ea157a96168db1c9e9726e86795aa90f6b742d421a73d4551d4d4e20f73542cb7c88a2a3aaca6b4f2366a9bc8ea3c8d9864bb3da20f6c72eca298f0b28a9eabe5f88ed3b08dd56ca159c8f33e8317))
(br 106
(br 104 (k 5 9 0xcf11d42d9f03057d5d9f2319e53c6c2de06206b78da16d745d0f) (k 6 15 0x2fccf45d0f25213b85a2f614a55a8aa3a15aaeca6aa35d55a4a441034ed0f56d86524aa9271204226921a666d256d568cd5751d5cac42b5492e60687a2f41))
(br 141
(br 129 (k 5 9 0x2c73ed997b34d35bb8d328f5fa797753e7ecf1475b8b74d59ed715f5b97f37) (br 164 (k 6 13 0x1269ab1d3735c214a11bc9357d1a595412c552699419ab3c12268aae7f5159e53e7e33e8e4fca145468b3c776badc5496e9a90f5e537afb06c316e54941afa6adb) (k 7 11 0x10e4fd4f3fb0e455aeb72344e59ec9a2b352f651a1ea90d753d334fe52ac9292dd472b2a3db4d39e83badc58aa4d352e8a2b6a12e458943550b735d0a34926d19ad5c58867a045c9129127e8799f412c5263488168591152d0a44d0ac50a0c79fa2e6793f33d156badc669628d10a9caa54365)))
(br 135
(k 0 0 0x0)
(br 176 (br 129 (k 3 4 0x1154deaeb7) (br 156 (br 105 (k 3 6 0x276a9acaa0c5cd7) (br 133 (k 5 15 0x4f56e47a949d335424a93d335724ecc356b1d4f0a55099a64b3c63aca9dc5cd7) (k 1 1 0x13b))) (k 4 7 0x5249fca53b1869dcdd4735c64e8b17))) (br 156 (br 160 (k 2 2 0x27717) (k 7 15 0x9926e8badd3518e4f4d73256e4c88356972a4c2c679725d9ae5fc0c35c2155a44b3e164fd37918aaab53d8bac42079119b8150854a06a19e8b75c93d576926e9449e89aa06ad5753d196925c8b11628ba0615ca585adcae9ba99509843037d3355d40e92595372cac0c5d039e9ba7130213735d17859a7812c5039e89e95a4ae04a1706aa81)) (k 6 11 0x13751cd72533f1422db027f19ea38b69752c67b4c25e7e4fcc7374c930e6e525554a5452473f0d157cdd9e34daf0b17751d9e6990b6b9154fe6f0313b30e7aa78b12ae6a284771a7233768b17)))))))
(br 164
(br 145
(br 168 (k 6 12 0xb68ba66aba5e5ba15535d877b54dbb66eaedf1555e567abb2cab99aaeb541c57935ca1be92a6eabb39) (br 104 (k 6 9 0x37ccba6869564b1569ab550f68d9966f90aa111b25d6e5798e4d5beb31be5babe9a8b74d62aa3a16d7) (br 72 (k 4 8 0x54ab4711ae852646b942b716e58952a3b7cd5) (br 184 (k 4 6 0x214afce4589726eadc2b54758b7ccb) (br 56 (k 5 11 0x66a3a9aa8a5b557ceb4a536eac28cd4758557722b115d4fc6d2f3572d56381) (k 7 14 0xab0b4752644e4df5084297e6adb585569725b54f57d6755ca3d7742264df35782b10df4495d4a95a2724d5beb12fa8e9a559265439109d34b424c8cf2369fa72c712a6d12a2849546abb572d563811554a97216f4d1ecdf32c54ce499509443496eac93226742e08b7254ad37dc1588b910bab8b114499bd8ad5d53963a870261))))))
(br 135
(k 6 15 0x4dd3f147859a62cf4752e6a9981aeb331d9e65c2c9f264b10aca149985996c3141679876b26ab6a17479babf1b)
(br 153
(k 4 7 0x11b4fc16f6b3266ed1d978daa337)
(br 141
(br 155
(br 107 (k 6 12 0xacafb6d2dc2f74d4745b682dfab28ea85a55bdac67b2605b40e9b7b33d6f4716f53e9a12e5adbf263562a2848567c2c5ad0b30e9a4559f35) (br 103 (k 6 11 0xa3a244fd6358a8355374b1986aab442b442acda21ada158de4a394a9a81846f439fc4b2456e10eb7e3935b1936a1) (br 111 (k 5 9 0x1cd9f53c8ea82589aa9acec31d6e6ed1c196669629fa86bea3a7cbc966c3) (k 6 15 0x15f51cc34fd4f27cb1085ad6a3b44dd30cc7598b23593f244d12c6aa2aa59b44598d6b1bc89f5153f26c2351dac96228b44b92ecdd2becb50adc5b93e6a9622cd86bf))))
(br 157 (k 3 4 0x17e639bb47) (br 154 (k 4 6 0x50a8268b5c3468ea5b3cdf) (br 171 (k 0 0 0x0) (br 159 (k 3 6 0xdb51d6f1d2a50b) (k 5 15 0x35d8b60d7b5ccbddacb5e1d8151485d8c2dca934d0ba3ac33956d4b0bdd1e3b6f27367))))))
(k 5 9 0x55e165c503a69bf371be8598f3b272b090b6f9969d8b71675bcfd4b28cd532e6f1d)))))
(br 155
(br 129
(br 148 (k 5 9 0x2e5556a87d1b59227ed555da29eadc5bb5c5b99a6589da96b7166ab68a7adf) (br 141 (k 6 13 0x2648d354b127c1f6aa5c9aa9e93b177aad7cd55153d6889f65adc28ab73553d2c5a26e850adcd12c4dd6491766996df0d12cd8f37c5c9a3154fd6e2e50b6ab5c8bb062953f2cd6e2c676bf) (k 6 15 0xb9068dec9b2acbb4ecbf5b9922acaaac29f2fcb7658b7324cb1afa71639d64c689bb7516e449ba4c93e65993616f9455748ad3555505aa15b7d5754d4f4dd9cc5caf956a994d27a6ece62f33)))
(br 139
(br 157
(br 168 (k 4 8 0x3262aa0b7eab7527ac2d8437ef235ac34d) (k 6 15 0x5bd63059d6f68de4dda6aaa29eaac6d5d9ea8a2baa2d345e53da6e85855dec255567a0dec344b160541bdaa49e94d4f5a2aaab33529ec7afec38cb2831bb79ab0b))
(br 101 (br 206 (k 5 7 0x13d4e49e9bb811ba7111b9eaaab6e4453572aadc421e9728cc78596f61) (br 185 (k 3 4 0xb91ac5b956a11bf67) (br 199 (k 4 6 0x63afd6f1aa61c3c8db3d4f) (k 7 15 0x9ade53d704aa97550ec5a928b991454f535bc903a14e4cfab29ce446fa7aaaafe9cd4453d755dd594d6aae9b5eb3d045d8df5195b5ae1e5a95514a4e9737963e046ea7ab0ba637c99b459154463a1f81bc8df4cecfc7087ecd3643b3e266bd8e6a942eee2eca32d70f31f03b9)))) (br 199 (k 4 6 0x5299f1b0d7255458da66b7) (br 206 (k 5 11 0x27a6fab26eadba164446d8419e6b9fd0f31e361631b519322dca942c5bc8e724e5354f5bf81) (k 7 14 0x5450b216a318eb9ac691a66b71ae5bacead306bd8adac454b3d462dd8e2a61e31cb7264b63b8bf33cb713f48d6e4c97b58b5cafd9ee635cb71465be078f1b1352a6ee2ad364d567b1923cf9ae58d6716ed7b987b67d7735cab5ad6348f8edf14129a38932bae06365693d1ba9ee05be4f4dd9cee45654129a428dd4caeb818d95a2ab81375414f5be4f55537673ab)))))
(br 135
(k 6 12 0x55d5115d859529aaa2cb37c589924f99e60d6bab9864d45366b574293db98d527ca0b0d971b4cc57616216cb28d425791b1d)
(br 133
(br 107 (k 5 10 0xb5679325893f1b067916a18da53571429731c5696eaf) (br 103 (k 6 14 0x2368504db1ebb857a15cc4da9a9aaee6d29f5f8d863ab4b74e6466063aa125234539356468eabc9197b27e36518aa9a3235ed294755ecb) (br 87 (k 4 7 0x32d8e68c8c5b8a5659ab1d0c7bc8c7aaca4b3) (br 83 (k 4 8 0xa7c6d3f0b55349f9da7250996c7) (k 6 15 0x619fcee13966278be1224394a6e8bf7b2ce9f1b52d7f29ea316e2de76284b7ab85bc76de5bd96c708559d555b91d0e6c750cfcab83fb44dd50891a3aa16389731d969f)))))
(br 153 (k 5 8 0x173264d54e468aa2cb2beb6d5cbda462dcbf33d2330d96505594f6af1b) (br 148 (k 5 10 0x13935435eaedf0bd95e63b1eabd54dda8ceca89a2cb) (br 142 (k 6 10 0x5bcecdf32d392da604d75156e30c5c8cf59d238aa7ab76585eede5853d5069eb72c2a0b7cbf57e771b) (br 138 (k 7 15 0x15f5853d0bd966b761702468b75aeee2dd774fa842dca957d43415cc2deeeb6986cb2ba3469a1a2b7236aa55682548a0d56bf3b0b9c092268ae2157509a38110b712bcbaceccbaaaba4ed812bc5b986a9d5d9332cd51429db8ad4d36a233add0afc0aa265d567323033d4264e05915c6da14bbcc6d715448de45a24ecd15ad9133cc35067b35) (br 141 (br 157 (k 5 12 0x2c216f5b9bf4d29b773745faa67b7b1af9e89edeeab4157c9e981aa955688d14f6b335) (br 101 (k 5 8 0x2dc5bd04d50bf4f8d26a8a1a0b3c6ac8c68a82c3) (k 7 15 0x27d2333cb6abac28b76e9410d26bb6e4cd54b93466a57ca99c89aadc9f33e7a5049f57d23ab93d2be91d5ca32671ea10b726ef6cfaaeac8a32b69ed5e6a9ca142f6cf28a67d7d42349574f539429454e64773))) (k 6 13 0x15133a5e66b4d16e9d9c47b2ae8526a5c9ba9905e4b7bdad75757b3a2f2cedee7627755276abb466adf1512aaceada61aa7579ab2c2bd3bbda7ed51512a2cbaa9531ecabaf3515c5bb39))))))))))
(br 141
(br 154 (br 160 (k 3 6 0xaa9ae67d5d0f20747) (k 7 15 0x2e429499c4af21a465275891ae851726593b4d264adc0a84c30d733ccb50ec4abaaaaea66a3ab7912ae9d88329d5b508a13895b40cad5cac410b9d1fd5b35c6924eae56ca7508cf4cc14eaeadc5cdf658a6a2b1737e76d1)) (br 182 (k 5 7 0xb11a3811699fdcc5b94d215626dc0ccb14f43d42ab99733) (br 133 (k 6 13 0x77aea7e5b98e6bd5c932ae5b98e6fb2d0329658581b2ae633e0653cdf65c74639aea3a2e81917b2ae653d97390648b4adcb168d3c34e9ebfa7e2e68d735dccb5fc5b99265d3c63d1dbf3b) (br 105 (k 5 13 0x1225054a4391d499324f9921ad6317276b5903a3858ced398bb7cabb5d0f12264962cf) (k 7 15 0x35c6798647206aba765b1be6ba0d7343c4fc41679b6a384fa84cb55e6622ea39bea12c6721631751e76a91775ad57bdaba2de2827fa7cec36d7eb7a9f574e4b7ad6abacf338b9ae0dd9dd3d6352dbe2845852253b0649d955740e7e282bf1bd4f59d9ba3827cb19da722c6ae99c5c8b8a75ecdd67cfc9da2edf35ccda9f47d98ae962a0cec8b99e6bd3c50aca81cfc5fd1f4ab7)))))
(br 135 (k 4 8 0x4a45a6ae52e52cb5854d4cc585971d) (br 148 (k 6 14 0x31e173f10b9fadc55cdd0adb08c768b0258a062fed129c8f30d5f3f85b7c34cc96f9ae9cd3d4732c56cbf14a3e92e6e95bb0c2dbf3b) (br 153 (k 6 13 0x276819731a2a0dbd5f277575b8b7b58b75b55157cd308f1aca168a82a8d34544d3bbacaa9dad962c450e44d32ce5dd59b999e81d46731702d78b5bd34a8ce62f1d0acaa34d8ba2b3f) (br 139 (br 156 (k 4 5 0x40c819bf5353c819a659ea6cb) (k 7 15 0x10353c69cec498ee8187d37676df151a9a9ecb055adeaeb994f818b7aa34d5ae76ad8546b6c1916bdae6639a65055181d5cadabf6b0d3abced960b1ceaaab3d5c2aaa0ddeaf5b57d0351c658e2adcedbf35)) (k 5 9 0x6fa060d72fe06df8ecfc40e7f390c719263b7e1747081c75bf3b)))))))))))))
  · exact (br 134
(br 107 (k 6 15 0x1394a4d106a8fb394ed492532d60829caf5896e2bdb6c156682aa9522c5a26cad45996a21cb6aef1f5b91f679b71927a2790e4a88dc7c8fd5d4f58916d3) (br 147 (k 6 14 0xd1524d909fadda26c9624b94e67b4cc112f36d1f33ccdaab24494da34511324fe3055b1a26acfd22344aa95597ca56aa2cb444457b465a699926cd7c679b66699625d596498a5ed8268a3e5a9b2dd) (br 157 (k 6 14 0xcdb385196b2f538cd46c60a5252cbeae4b8cda792f2b4d1305194395e5055f4663acf0bfa72b6b44d525ac1978889832f57a3ab726d47) (br 142 (k 7 13 0x19a2333d334b560860cad25889a614e4e68eab304c5648c12d451d56c934daadf095c654134cc98f9412654d1a260992df9fadcbbaa64396e95aceb7a3653ab612c8dab6a19cd6327a589a6af3367e282a73748734e9ecf) (k 7 13 0x34d11065b7cc536ca7b3e2258853a8f2f4fd2d4ad1947d926cd14374a5304ac99296a4a5152d496224453d8c85390f6394aac559a65795ad56f86ed051b494d34b4c125a29ea712597a369fd5e82c92869faef29237196784fb25293463ecd)))))
(br 107
(br 140
(br 109 (k 5 9 0x16e6aa36a511e338b52855e47c8f2bd6ec125c8faa6b3abe4bade87b3c87a1315) (br 91 (k 6 11 0x304cf2cd152aea3a6e304b333d159e89bcf70645d1d22e9ba8b3dba937b39e447c6f23e47b05772951533cf34b0a545cde28e8bb05be4783fa95778f841d5d9e87) (k 7 13 0xa124a4f4a168acccd1424c9254252eb92961424cacd693067a4792e40ad44dd47564d6264a566abc6f8c1615772cca5456962e8598a760a2a52d2cf214e57b046aa4ab32948dc559a0f250b04a54567abd12550c27cb335d5e96183572f50e2cc4f96662d5d9a29687a76a1d5e7a55d43446ce52ccd21ebe304873363e27d1f4ee2ecf)))
(br 132 (k 7 14 0x1711aad128492a92a18ad2de3ebbadeb3935a7a8f4b15b5f0a69073d67a2a4bd045792e5a8b5335aa25cb33354d2d53e2c49521c95acc5f4556f370a1264a94a90e565674f44f21d668a84f90e499255249bb4453ad4db4d4ac95a2436922bb9b2a6a5c8f9254f8ada7a7288acd62d3) (br 136 (k 7 15 0x2c65634479515159baaaa12be4ba8641a6e25cdf92cb40969964a4495ac124a6f95ec51663695e44b456252811d65a0aaea4a6b2b19a8e8cd92a6b4367856942b15e8a925ccf2bd4f07b4b95f376dc3c344ad315375245992f25588b124acfa6e47a1d6ed3) (br 138 (k 5 8 0x4b45e96f254dc69ce44de1e69ca48796e6ab44d9) (br 148 (k 7 14 0x11b69cf46f9aa8dd25434ac177a5d5c4eeaf4128a2dec6aaaef1f283172ef375a96b36c2d5825986099d9f4b1458fd5c36d6a39d6c26b775163ec5ab75345c60966344c16797b2b1aaaccde1e0f64b91f59ac44de9a59adda725) (br 108 (k 5 10 0x46c43d8268853ed6b324cd16996a13559926a6b4cb55e8b32d47b3056f25) (br 104 (k 5 8 0x282b534d0f11d679aa3556a10f58acda725053696b534e3b390cf2cd626a967335594ae3b2d) (k 6 15 0x13d12f2511f51e3a9aa5a2d5429b850d248796a3ecf4b912d474cd2b4b55891a43d264c834932b50a9c88995ac3d9e0f24cc3cb55e826502b55bc9682c1))))))))
(br 147
(br 136 (br 155 (k 5 11 0x3f1bc5994a2f4b11bd4f0f0c92f54e7f21d6f57c2c4db3394a36d96af15eb7) (k 7 13 0xad25a69992afb44c513b4d59edd0d1a0a6aabc3c649a211d5665867ac49528b2f478cf36d2e4249daff7923c4bacd4e4b541578c934d6f25141ac92d6d8dd9786ca1f5917b43cd9a0a776795d54a0a56196cf56d2b25d925353551547879a75fd2f57d3c33cdb8792f698cf36d096e992254d52dcc960c47a1e5796eb195acf49)) (br 132 (k 7 14 0xd30ad14d559b6cba7b1e4dd2b9fa9c2ccd15398a58a3cd547c9e9b6928b9d5d5524458ad5a66485598a59cf53b4ac8ec94ad325ba0b12ce7b1b0ab9e90ecb4ad39a0b3c3467a4a92527b5569992534970b1a6a7b1f1629ecfe6e25495ac55929a2c59e5ccf68219e9fd046f61c9fa5d256dadc27acb314cd9b8d1284b1244b56994d4e682af) (br 148 (k 4 6 0xd13145354587cf55b27a6aa3749) (br 150 (k 5 9 0x345414e51b0564b95a96f23e1ec1a08b1504c96882e56ac133e7325) (k 7 15 0x43c43d5d1b582292c1a6a37414e4c9364af9aa6ccac196cf2f4b323e1e5b9792cd566e8b95a8912e55f5546099e5bd0551648aa962499aa6496f49166a69ba5b99e64d05a230467b2672159879a6b14bcdb2fe58a5e6daddb325)))))
(br 132
(br 111
(br 140 (k 6 13 0x2bc9a91aab08ea45352858a68adc4fccf455250a2a1a2eb929cab2a5460e72b46d3947d254a89f2aca966b245495e448b3db49fc75726691ed5) (br 110 (k 5 9 0x2a44bae6568ba3628ccb8f92b514a792b242aecd28c5ca1e56475159ea2e324b94f64aab) (k 7 11 0x19b254449ea7f291425c9625b895a2e8d94f2be3ea167d04c522ea3aae26b692735f2b644d1e564551ba789ecad4b46e9229a67cf4bd8ff3919f2b8f8a74d495d5d6f2af5f16f1f92b4c9fa529a8a3d7d419585199b2b52eaa0b14bace53a8f2b46e9e2cea0a8d4b2c4cd8f8a5ddccf5bc2c52f5f47c8f9ec9cc564ac9)))
(br 103
(k 7 14 0xa2a729ec651d1418caab354a435539ac8d6b39629e99b2b0abd2e8a445519a8cd2c4a7162979d90e1464399add10e66d544bacf5f273419593b69d254553519643c75679ed3c0cf4f17c519677758c478be41916bb96677abace1ab19504a1324d35b8b72c57718a5ba9650562732bd2e4f42be7a95d05253752943c7c69a826e94f4ecb4b4ca78be39a774118a56b767a4ec9da3a9ccf567564db3363317)
(br 139 (br 91 (k 6 8 0x456de4fa7f3718a6d9a6a0cf42866e32e8217c732c563699931f1374d5392df935295936c9acf67f19) (k 6 15 0xdb1926a9b65f1628ca7a6f26a2ae6f4f2ce69aea58a7b1f1725a84d67a4a99acb28cad5594a315629f1468d9566a9b67f1624fa1c8f0b9335565899232cc92c66e28e32a7)) (br 91 (br 159 (br 157 (k 0 0 0x0) (br 155 (br 87 (k 2 2 0x314cb) (k 6 15 0x534955653d1a32e6528f8998ca3646d064fa6c230994a5364b2b2a99629eecd2b129acace17e9658ddc6499673)) (k 3 3 0x11950464a834b))) (k 7 15 0x13b1467314daca9658dbc1e4952c4589cda64d8b3285194559225d8a65a7c88a9a628a38a969514b54babca2a86a0a569ea6e34d37528b136eee52d664dd4b50454e6e9ea96b1b4e9b1f12bb78344d3a6a37374ae3f670c93153e1a69f2f93b2954d6cc9619d364387fb794135464a83692cd7726ea094b2c5a74d8fd5c46d3e578a5265a721d718f91f4d5114769b47)) (k 4 5 0x1a65ab54db172668a332d921bdb69f)))))
(br 142
(br 139 (br 140 (k 7 15 0x5fcc99354e6ee6ed0d6b5bd67177a1d8c5de875f17758e875b15d58e86afc7cbb848d65452c73547cb5abf3da18b72869733ccd6a8a33345a6feb5abf3d6f8a9a8d3d36e733f163b5a86b0a73470c121eea56d9ab3a7b3b) (k 7 13 0x272a696f57e83534ec9c8c9344d9584a12e682494c55853f879bb43141929a29fa762874157cd39cd3c92925a096a146c9af8b9314d1968bbb3ebaa9eb1335a66ec7c236acb04b12e68234e52346733d)) (br 135 (br 146 (k 5 10 0x30aa6d0c9ea934f15da192e50543a7a3f971dc8714353e1c9aa9f77) (k 7 15 0x26d9f58cb1b394166d0c29d6f51e8735033ecf43969b749286a4d2ca1a829aa9b3f53ca194d50e7e464b1545413666b1f28a9fab632d4da4ca453dbea396761d47b08a09bf192e4b128ed1a192951e9b3d)) (br 103 (k 7 12 0xa1a969da7a95a5c4bd9c47a1c96aa26e8a2a5a9ad0c5a6eaa59b7398c8afd0e922fedf50d4d95857b16b1a9c8c9a6b759e7b3f09fa971934cc95bb0e2bf193750e304a1464c94b8dd50519326cf1f192374d152469caca09ba9c9a73d538509574132460962348e65295f114b90f4f) (br 91 (k 7 14 0x18ac150d772954d0a697aa1a08576524c97ac11825e9b66c997691966aa946aace324a4b12e4d19695351d4b4f5a62c74b2f5931f15952e32a491916a489474ba18a3c64d39e897504c916aae9be29a9168a834b2969eb4e3f3f) (br 111 (k 7 14 0x1ac95ac495a874f47c6ea7e60911a6959334a0cf48ca3f4b2b939325194452f470ab2f919579194f91f27b39282c14a5114652f870afa399c50d1947d2e2acaf2f4cf770bc8c147c668e374cb8fa1c1ab8747d2e19257c651fbb9dc2e4ee2e4c54b90e5e860a5c67252a4a328755888aacc965d9ca4a864f49e9f4a6d0e8e4647d62d25bb9a75dca1a5747b38c129669b44c94469ea7) (k 4 8 0x46abc65919234d357d1c975dd67))))))
(br 136
(br 102 (k 7 15 0x559672528f194ac2ba56a3d3d4e4952b53d0e4bd2934ec390f2510ea3d3d3f0f1194ad2d59e86a58a11dcc5161164b369d4e14ec943eee62aaf254ae5e19253c951b4ad6721e9ecf25aa09793166a94919162dd28e52b44c5958dd344c5a78c59f44aeaeafde4c592b7c59a8a52857c94a2d054f344b9a8e56a9e1f37) (k 6 14 0x297375253592a8ea18bd95c3cdf26f2f25ea7a8e2de6e4dc9bc64df52d142be9e8d9be9b16e4fa9e8c92f4655ea38dd2bd196f83993e3465eaf9b89f29c5b8b78cb7d373b))
(br 138
(br 102 (k 6 10 0xab494db24acf2bc50c9dde4b392925aab253719252d3b928aa99ec952d2da1a6f29252d110e4f862573abb7d4e5794352d2b5dd6d87a6f19) (br 157 (br 103 (k 3 5 0x13d4646898269a32af) (br 139 (k 3 5 0x1413255936539) (br 155 (k 4 6 0x4f8de97936505193055eb7) (br 159 (k 3 6 0xaf8ca9ea4a8d2f) (k 5 15 0x4aa5e53ae59269869ae5aa569826297a4f54a57b7c59d3d8caaaa094a1932b4f65eb7))))) (k 5 11 0x14ed10a5a0a6a6a97a64a726ca921294b93e53c3c4b5926ab7c4f65eb725a9ec5eb2b9)))
(br 148
(br 157 (k 5 10 0x8711a5e95b66d5c96cfd3704492e60d5dbe578ad982dfaf92f55d9e17257ade6f25) (k 7 13 0x9fa368ba1e9bcf436cc94f4fa2ec948dcb4ab94e8ba8255917648af9b8c934d1f2830fc590f504a5972a0b4d37c08559aadf0e643b3caf13f6fa3e57d8e322970f4dc9baaa2b25c98ac15c66b19bbb34a8a82558892cd9222f5b2cd7223e5addca72dd5e5748bd0c6695edf1bf6b46c6695f2536a4bae66cd4446d4a57d063345))
(br 150 (k 7 12 0x1174dd3922e67a5e9bcec56d3f3759251d372ddaa5284f487a394b57b7c57cfcacace9e92252c5ccf9dc6417adf22ea733e43b3c5eabd8b21e8fa2f6307f6f9a28ba6f3b8ca82cd05e993612d6a1aa2b0a8492a4632a0a9b45) (br 140 (br 157 (br 103 (k 3 5 0x16745c9aa2ea521caf) (br 139 (k 4 6 0x5d53d13ecd2b29e99b254dcb690e5e97339) (br 159 (k 4 4 0x19b1b297392b266ab735) (k 5 15 0x27caf0dd51ab29ea961bb4ba394752eeeb78d1374c12f50e48ace324bdaf8c1668bd2255edf)))) (k 7 12 0x56446b548d8cf9cd044cb1295a82b5a36915448f9ba47e964aaeab39b626eb5a4b7d5967a3549f29c9f93eb7135649aadfacae4879be4e892c3c6ac7c44b7c4394e5bb3e8aaf092af4a53261e32d2546d3e2acbd3555e8f892a9cd31253d892a9caf60912bd27c504c13766a9ea4aab182d56f8a2cd5171833f46ca8a4aa2a6aa0cad1f23660922928c164db59ecd)) (k 7 12 0x141345491be4fadcd94dc5390f4dca74ba3e2b7391926ab44c16f8c15b8dd504ad967393668a27260b7c9cc5d379dae409729e829bd3d3b6093b68abc53a6e469ba162cf304b30b397a2e87a9d37648a0b7da2cd)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2.main
