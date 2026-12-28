import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2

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
    ClosedState 115 238 (0x40060400000000000000000000000000, 0x124bff82000000000000000000000000000) ∧
    ClosedState 115 238 (0x1000080060004000000000000000000000000, 0x800007ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x1000080060000000000000000000000000000, 0x40800207ff80204080000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 137
(br 95 (br 147 (k 5 10 0xdac5a2c5750930d177b119425174b32cc5996af2ec84986ab) (br 155 (k 4 6 0x2acd322cbb4fc95976df) (k 6 15 0x10f47c48509465bea7815c9fa6cc52f5152d87869caccb2ae7e8f8bb22c6e1874d57cbd2ac8f571454b4d94bd3f47eae6799c8489333d6a61a9f47))) (br 111 (k 6 14 0x2f4570a14b53b5c93b4b56a579315ea7c4f916d323c4690637aec5ea12932769bb3c2a66248a4233a4ec3) (br 103 (k 5 8 0x6ad3f1cd7b1ab64d57270cf4b26a9e8c398935516130f1364a91ed3) (br 79 (k 5 7 0xab51cbb22c2eeae2ec73a5c1c9e839ae48998a130f1a2436131f) (br 135 (k 4 6 0x61c04a930454963091a2516124d47349e02af) (k 7 15 0x34cbb050ce5454352d466ae69a7e2e4771ac9b32cc3131849629a90a4daac55b366f2028ca349c9a25aa9ea19392b2acbb55c55b4c558df279b8c7a8e979dc2dd4c8b24e1cede69b4e34e5e632de39af6939bc9383abc61926236131f))))))
(br 144
(br 95 (k 5 10 0x2622e64f011272d57267c645cc6cc30cf4de023ea1a98a32534b14a573092631d) (br 111 (k 6 14 0xb9254a14f55549d310b2ab29ca7aa5ae676284b993a621733b4c587191624c8af4ed722ca41a64b2ae6322c66309099849a250c344aef2c28b92c6631d) (br 103 (k 7 12 0x13d4653957cec4050dac90d2a8d153cb5348bd39c9c9ca33310411c53d434954c9a260b0c2770141d31ac93229b0194a446890a4dc651c531488c32acaf4c94f41d794dd554c49daaed158c2450d374c5a31d) (br 131 (k 6 14 0xa6d64bd1769912dbc8bda7ae415ed1436b2165a0abd3d8c94d5cc9c346b28c973311a71bd8d282c1dcc93ee45deac559339d3063289ea09a7815793551d41b28acabeae2ad97092f2c2a631d) (br 147 (br 142 (k 0 0 0x0) (k 7 15 0x61b267f0dabacfd4f4bc1fe7e9796c5c9ccbb0c3aaafa0992089e58c056a19659ad61aa08992f460aae3226c50c5319cb7bd895d5aacde12a99468bec650d50abc398aa8cb01255314f41325f0d4b35ac3455c648d2855e8f14fba8cb24f422ca9eaab0113250c349d9564cc655e97)) (k 5 10 0x14f1773b2aa9acc51b2eabeaab0947456d0d50c69cc55e489722be9e4c63b2f))))))
(br 95
(br 132 (br 92 (k 6 12 0x47cd92bc47d6238a024d662630b46c95e1c50131e54288e2808fc4aa8b4d0a59888248a0224d62ab0651061a96f692d6624de0329) (br 140 (k 4 5 0x1cd012a2714c4a0a62d9) (k 6 15 0x2639d614592625a9695f4b51e70a4c46abca244d1947d1123c9636d1224696a24512268b2328fb552824e602b6a544884d2556298a830d))) (br 97 (k 5 9 0x388fa5152a21f014751f5eb647912b190859888ca94e243d1f4752249e02b9) (br 142 (k 6 13 0x2c5510512f5b568472128ab27c974492d4cca12d56331162c150487a8e9ba9e999313ea82d90a5508f2449b25c9bf19) (k 7 14 0x11f4369e43cdf4dd1fbb880a44d92f852a5a509b30f37d1f39a323ecc4aca8294a726ca1a3e9338cc9c6ca663e9564c56d5652786a3e2aca1404d98cabc4dd2798837d57311bf5913353cdf98a56bd8790f0b5879bf314ad434de524f499a4ea796b0f80a3e9c89bb1e38ccc93ad450b7e32b9))))
(br 88
(br 92 (k 7 14 0x2ac22d33264d14a61e80a3e0a31f4dd2784abc37a3e8789357c1c2aca1579662ac6f4bd769f13b4a6665a42d4a4511e483b4e122543792a851e5a2b727212e4aabc8515e6f2ac7984a7a2aa1ec24798fa0e27e1e65d2f4e542df) (br 142 (k 5 9 0x272349323c91f4ee12d109198a24a0a1295139989b2a1) (k 7 15 0x19e8b2d6630747c94a822a894c04d12853998ada23c9b2550dac90d16a999bf079d898c1e8aaf19e2d450c3450c3d5f270a198893c351b949b29c9274ee02a505926e024a89b907312550144a44aa96a26cb30f289868b51e591504a096b3121a22c9b2ed6a3ca24e22153b11eaf27c44aacd32ccbb13659ade020df47d76498515bd54a0c352a47c931a4aa82a288de879561d4691c56aaf19e8fa6da309)))
(br 151
(k 7 15 0x1b22831947d074050f1b25d57cc46ca3e8dd145b9766f84aaad9b56cbb57c9c808c1989526ca44566322ed4b93a361b26749e1e8f9be0ea8d2d42d9be830b45ad356ec305ed4531566326cc744651d5791d8f89510479838ab2f54d4dd6e0d61992a3c9429fa571943dbeb9)
(br 74
(br 158
(k 6 10 0x37d72a0d3c6cc9c6fcec8f9be5bb0c419a650a4c41d7233cb761a3e41d1f37e76a2886aad0f9397c8c93b366029ca5230e8279)
(br 179 (k 7 12 0x12984a3a9dc7c2852d5bc9c96a82379570717284a4e8ec3c47e3280b3c8ca524753b838a0b0d1d87a4e49d1d67e5c4760e9f98627696ade4e4761e8f8d14a4b330501679e4566324660233d1f406737d) (br 165 (k 6 12 0x2ec2ed3e47c1c0dec6a5d3334e3eb70b74bcfd271725998228e8fa5d5749d863b8b94fc3c132c3304b72ce32aaa02cf0a18c9a2df) (br 193 (k 5 6 0x46448c252950493c0480a0e4fd7b8c9193661a554b34fe6f59) (br 200 (k 6 14 0xa0a5319285015550d21e5e50d21a80a738121e9fee487a1bab4a55ece89fb4ac2b1ab6c654f436ae46507435966ca5b59) (br 207 (k 5 12 0x17da8951aac643892309233294046889fabccb8c9b2a6a528ea7296a1b59) (br 214 (k 4 9 0x2fb3b2accfa8a5319404344c18ca0286a5b59) (br 221 (k 6 10 0xa8aab19119556a238923094a449d078cd0493c042e529a1aaa4e6025ed534fe3249cdf868a9a7f435566f59) (k 7 13 0xd0b0237cc35b5a11331da8981546ab1911d408e248c248cca45592737d078cd049ba4ea7c045b541aa8c159929404b2478df8695541caea52a6a7301202598df41ef633ea69fc646fc34664048b2cc4060e87d4c6fe8d9920e33d078cdec68adb5d1bf0d35951404b32033f19e6fa0fa36648ca03532db5d4349f59)))))))))
(br 60
(br 158 (k 5 10 0x8fae5a250c6423cb327537acad30111f43d824ee026fca4939274d88cc9cb737d874123339) (br 179 (k 5 10 0x2125ca5a8ec1d3f1194354b5bc9c8c8c380a1acf1865ca128690d94a5a8ec3d1f) (br 186 (k 5 8 0x549b23651f60c64a110fac959a0aaa5663294c050d) (br 193 (k 5 8 0x465394a54140468887cd5294e6024045ecfd7b8c93b49e1b59) (k 7 15 0x11d2f319364c14e52921b4120e93c044252d6886fa7ea9b44818c8a9c66824dc5996f27172a0c1c5ca530f809195050186d64233595751d4d52d4e5a2869424a44feb3194e603ad04fd7b54e33594351d4d52d4e5a25088399e87d65292b294c653980e7c23b094e5a21865cd651d4e465aca6c97b412b2c18c92717294c3c5cc1e0250a1b91)))))
(br 158
(br 39 (k 6 10 0x34491404d916e57926c1276a7a8a47cd34ccdf578cf19655abe4e4ed292accf4d8d94882f9beab20d866b) (br 32 (k 6 13 0x4fd1f43ccf37c679866b139366b29aa52a09271be8fcecaccdc566f6aeacf472ce59d3d535152b35ec46854daa8a25aa323668296914689b21225c98c87d4cb34acd65f) (br 25 (k 6 11 0x172b526e4ea0c54828a447b4ad729734ca7a7634d3337d0f578af938d34d8a9364c14886fc651b15f0f5c8b720d866b) (br 18 (k 6 14 0x33c348aa20662aca8a22926af2026c97c499cc4ca026c89350a945a9a255906c313e5b9beb91524093a809b26094a205725d) (br 11 (k 6 12 0x2e49b30c67a3e49d47879014660e2e5bfb11a24651b5c97c83a3e6fa4c528b737d72450b95050d404d1365223a90a2e468aac61936b55486fae54a5d) (br 53 (br 34 (k 4 7 0x364d12a48796e9ba3e8c9beb9) (k 7 15 0x43c9b244b930c2d74f5655e4cca59da8a2cca5938b530522233371c493c05362ac836190f4651b5c8a2c1d1b1870f19e879bf2715ec45ba4e1dc67c9e1e8f919838836fa4c689326c952364a9529226188faa71946d725f)) (k 6 13 0xc21f4a23889f8089b40ae5412744057234a444b5724893ad926248a822e556a916a55906d120e8fa1e6795e5e4712cd26c1)))))))
(k 6 13 0x4cc32cbd4fadea78de47c1c659065cadd270976598647c3c689321c55294982aa88332e3230d3b53e02cf18643d1f23e95c6572df)))))))))
(br 148
(br 129
(k 7 13 0x13756c97cf49ed145793637c6fa6638d15731946d1f4345fa5a28e9f172b733e322fd775163e16eb5504bf4b6362668fb3e1ed723287a6eca91943d379988fc3d37ae89ea8b1928f0fa0c9ca0a5a6989e946b52b2a5cccada6f41101544715c97a5653254b7e3250d498dcec958c126495506926c84a9413e9325ab04890df3096a38982b9366331d)
(br 135
(br 92 (br 151 (k 6 14 0xb59866faba0a8a237d4d574ca2bd6b310b598cdcab9b32b12b6196aae9bf3d182a88d92beea9ec649ea6f2d) (k 7 14 0xbf61cc8b4ab4a5a8cb5d2715eab8a28fa32968f229ea32fca72bd27470539bf4ba38f66591f4653d8d9479992d4648fd7ed62036b52c52a9a8ba9a7c14665cc69680ac68ca6635e5616a99cc4a2c65011b32bb58d94f52b46501a986596b311967da3aac196a5d849690451244c19e961544c18c961244c19591b4accb2f60237c4896a4289f52afc48a1e62c3)) (br 128 (br 101 (k 3 5 0xb50f22ad6a51a44bd) (k 6 15 0xcf4bc9f0c12c4622c49a5acab46d2bdc826a5cdf49f561ae939e48d24f19ce92735f1e22491264b1c0a4c30cadc9c60b5d276518658956691668516a488b5589275ad82af1ae61922bd)) (br 140 (k 5 11 0x8d2f41486a20a9495186579ae52aa4690c32558279182890a9608c2b88e2594bda0a6493a3ad9) (br 158 (k 5 9 0x182acb0c4aae6adc9c60d1460b5c388d2429226c871608cb310af24f415a5827d) (k 7 15 0x1624d1626095246e742c4cb38b530d0b1868d926e4415369162b52347938e1419eb124454c24d9989643061a650b1434e232de449c8fcc5824c9b27d1626088d2d45aaa4c10bd47d6a28ac662890792c4bf38879364b12c865cc512364fb61091549124c981544916c96249d8295)))))
(br 143 (br 140 (k 6 10 0x2e4bd1b27914a5c92ac117e979461c5723c912b528ab0a6225e51ac3315aaa48ea7a60af2b2a8a30aa2991365794654932df) (k 7 14 0x224388fb311129ea1a90a3b4932c4bd3e6fae4608b9484b1304f2236b9435092c56a305094688da12bba7eb916ab1367224c54925eb9c3afc98972323314f50d5fdcc848d9869912345cad499b9b4c2d6c242662644994aa929ecdc2d4df5e53f5c8b9b09792c4a4c6d2a9e8d71a3c9a7f4f37e1b2d)) (br 107 (k 5 10 0x55ceeb28d31910130633492f48c97b41232b2ae6b4a825eafc9ea332d) (br 103 (k 5 12 0x588c12c57f3150ca7a87412545a982a093254d245fcf4d34b4978c193a6319) (k 6 15 0x4642935d52f16cfd7d471195c9b2c305c922609b258cc4b9d257e9ea824c53d69a5a2eac2cc6332f14e2d44ba9e32968a7a928cd7d9b1264592a589672f51d7f27))))))
(br 142
(br 140
(br 137 (k 6 12 0x1847127479204950bd8394aa116a89142990c22687229c992d53344949da89bd6549c6b045271a1c8acaeb3144ae44be6e4b55387a0ed9) (br 131 (k 7 15 0x4b441a9265a6e277491a32d515413c8b74eccf208cf278b92ed2c40e8eada92a9a8aa096319e6fd2e765064e9b9314deea49eb28714b9da4e29e5a9b92dd693f49d37cfb224b70609720ca19dd46eaaca542ec8bb59322a2a48f2a12e4995a90f2bd272eda32f) (br 129 (k 7 14 0x13ed733d1f43c2556e5584c9665ab4471224c16791f43cdf43d9c1be95a0ac2b489da56a237d0f47d477504f8bb3f6b8cf8f84b91259ae5be28e6bcce1f4b13f2dcdf35e662748993d64449726c9bebf) (br 147 (k 4 7 0x65d05614b5452eab8adab08d196a731f) (k 7 14 0x14b56459e97515055b50c2fd7a6c95e65ccc5fa663c92b3f0d955aa667cdc28a87b38c15f8c1346b32d2a62676b2ec98ceece37c366db3114268ce460a136119ed097b63d67988959fd4467982d0a7f4917a69d1696277512776d58459d71a5a7f31ba8d9284c12ed7f1f28e52d6f37ea2ac9434fe5a4cc6f9a74b16ca4cecbb8fcbc988dfb3b0630d7e54d8351e965457d5265f2b)))))
(br 104 (k 7 15 0x11b4ad2716f911e42de92909329ca8429665296511e4a183a561e4a15be4e81aac2e60e97a6693a5653d0737e26819494e63e277134cd2f4ad272771b25e58c7e6e565094e4b1172aca129caa258d2ebeb511f5c889a4ab298a429c889544b15a82494e35d12225223cc1c989af13558a8913494e5432d0b52da9d5e41e5424d0e69241d37ac8b22aca14ca734129e8f8cb4b4a1988f22668232ca2c7e130f) (br 152 (br 88 (k 6 14 0x2f21735c9b30fc2ada03429268b369224072852243d5c85850a34f348926b6a46eda51d534ece32d2ba99a9edcb525b6f21022c8eaa722ed2349129ca84ceab29c86fa0e8fa26da38ad541) (k 7 14 0x26c8924541071226d2a0a74a5045afd3e5598623689b4cbf20eab32255c3cca4e483d44a4ed45652252b644b913308e37996887a568da0ed90a7d2d5b87a57515e6d21568920e44895791856ab92a24bd395e4c220f51268a72dd3320e87dc4dc8e441d1627e9e99945416ca8426687b6ab5266dacb41ca851247ca5b030fa88a16c8d9a0b04a4a7225a1cde425135515c8bcaa2b94898321)) (k 7 14 0x7550b420396254ea09164ca84c36c81572d83a6e9da5e95a4e89a86422a28984d245891f4ad07a88a8a9c83a2cc3a495126f796145aad3612e2b0aa34984949608afa5a9baf2a4ac31f49cb0a93139c8565499b8b796c1d334bd2b2931b49e42b9))))
(br 157
(br 154 (k 6 13 0x425134048da0695a2690a3f371314056a90a3493a3690a848da129086b8d260ad62681d2c8494b4de2681a5690aac67a36958579b267c4e3e81b4c83a372d) (br 143 (k 5 10 0x2724e6665d931b79498d9bf191318ca0f4b13d8ca6290cdcd3) (k 7 15 0x25a8329c8c9428727c1e483286322caa19ba5a294c35a919484b969adc52986294d730d6a969a6cf182988c6abc8db3c98b7e325166e183193665a13cab0ec634fc9f33da7131a72b16552632a6a8aa08b59e8d750a5b27055aed3f1769fd2e321a279284a0aad2d055abcd78c972b5938bb4de27072564352d93a3703)))
(br 160
(br 151
(br 129 (k 3 6 0x18b3660e5da3727) (br 156 (k 0 0 0x0) (br 131 (k 5 10 0x13352d3f8c8bb9092d87b5c6d55d55ac6404d92cb19a58b55dc9c87a1a8ccc545) (br 144 (k 1 1 0x119) (k 7 15 0x50cf4bd5153130c6192ad91ae61b449e8d998c3c9894fa4cac8dcb4a49326c9422bcd987a57011ae98a925095e96a570d060aef1b4fccf6b849b5d4a524bd296b22f4d94ae622a55f1905d594b555a66a58d7262589b2bf26254932b54b4a4b1e9fc663727)))))
(br 156 (k 0 0 0x0) (br 144 (k 1 1 0x109) (br 132 (k 3 5 0x651f5555251b) (k 5 15 0x992a4c152cd954d5553d371b33116ea9a67071b32b40d2d0fa689b31b)))))
(br 163
(br 154 (br 141 (k 3 6 0x89ac7213654529309) (br 135 (k 5 11 0x93845dac7d2d4c334626a1cc42e6f230cb522662264d993a5f011313462709) (k 6 15 0xa59a69bc254f35c9b9165d8d733d072ee969f8cf69c4c19f5557d4b89ccc89a972f4b52b131293552ab7d267735f8d9a5c9c89a6e96c7c6ca4f03))) (br 135 (k 6 9 0x37e033d345454b42e4a52beb22d6add553d8994b93c65510d9c5ae6a185ca6f9568e96346b65a6d731) (k 6 15 0xd70bb6ba63194342b29cccd6355d3f8c9a658c5b22cbb34e6f132332b1be69919365315169695c7c56e332724f031b214e5fb0571284d18c93f5653d26f495350d5160258d4f1829fae6431b)))
(br 166
(br 151 (br 144 (k 4 9 0x292bf234a141cd34b43457286a929cc7d27) (br 156 (k 4 8 0x5a92b9b9a696c4d2752d1f) (k 7 15 0x13d436b2d914f5f8b15a9a69e8d95653d56e1e365499590f93a1a1beb13053d3462683869a6ea5ae5a9524d941e3f310ac9b30f989a296a0751137898a798699afe368392b2bd4529695b0cdf4ce1f01))) (k 6 13 0x4c56152490a1301139484b55ca924c54247da280d5417244e848791b41e9668de662346129ca42426a2142a9a93314ad21809942e4c15e55936662a88b96256990a92809a33d))
(br 169
(br 154 (k 7 13 0x24f4b5a55f212a78cf93cdcd34bc264cf2f493a0f5f5a907558404bd55c9d2ba58afa97271429ca4260b5cb5a9e6fcdd7e3665b1340c57d2d89a071f127133accbd794ae022e5015a5516c8aac9e130f) (k 6 13 0x6bc650d15d2d4b7a5c9c182d759eaa968cf4fe328392b2ecdf9bc4c99898c64d330d4537e962d898c65135d91995c7c41e2693a968fc0c93a262674bac95b4ae7aae8b7c66a22b693c655196a8b0f))
(br 172
(br 151 (br 129 (k 4 8 0x89a4e8da1b0154486b6539) (br 131 (k 6 11 0x1314352d4dc6894b44d33b6893d78d749cb95e94e98c641528bb595636696adc3c98a1aa5a424c632d3) (br 135 (k 6 10 0x294892e50215eb333da249d4b4fd83191339ea7e52ea2a28679829fdad339aa1b0113d546ae56d51578a5dbd5b5ecc4baaba9ea1a5766a4365ad9) (br 147 (k 5 10 0x25aab1ac8ca2c5faec4f57ea589fa93876c5953463296c6d21) (br 144 (k 2 3 0xc32e531) (k 6 15 0x226d94e42ee6eb58d6ad9572f458afe36699394fd5bcba7aa8cc45f9569b94b4dd855b53d516370110244952608691f5a2528b72f4bf5ca6218268d253f89c654317ea59a696a330d)))))) (k 7 13 0x15552d3793c4c93c1c678aea66a7c04d114b80b0cd993c3c1a2cf29693aaca5b0c52d5d9bab76b89869c4d4383cc42e49d224a92c4d1989b2346131b067693135551b43da26ccb4678556d6ab34d2d33e0e93a3721))
(br 175
(br 154 (br 156 (k 0 0 0x0) (br 128 (k 6 12 0x49cd74bd6a49c5721d9727e67a9cd75f8ab4bccf4fe6e69c4c93a5f0729699884aaccf9386ca7f6b52e5e686570f) (k 7 15 0x11f46c4fcb4ab72f4dd49898cb55d49959995bd5b5264e27e97b069ec4d4349e0e41e3e172b4d749d2c5b116379344c38dcc444d3721e5b97f2b53d2747c539871b98b64514b4cc4d987a075111b41d0f98a569383eb56cbab731546aa44da24c4d15469309))) (br 156 (k 0 0 0x0) (k 7 15 0xb534ca4cf5454b4555919fa6e5c53fa5852c4d27596922ed6b9ec6441e33510a987a3286a0e89a3e56d3d47ee23646cdc46cac54a1768da3f6b408b12568da3f6b4991b2ed434ad6f56d5147f661a2c3aba4672a4075b1b41d6e15e44eae52d2b8fae5a92e3191455454eae94554586d95274331)))
(br 151
(br 154
(br 144 (k 2 2 0x5a539) (br 156 (k 1 1 0x113) (k 6 15 0xb1685729e85eae6362f6569393f5155b8992783a928fcc42ba9ec3cc349d1b47d4f98b642d3313661e81d444cd3f4de2695955665511bf3118699b661f01)))
(br 190
(k 6 14 0x1815dd27a49499fa87195745253f8cd5420f19a4c0447daea7d454514f5155533d3f8997733e3f3920e8da4f21)
(br 184
(br 91 (k 6 11 0x5f9a696a031b484292b1c6dae27b1b98c64466365d956a5a5a9ca43272962d869cc50d4b519486365dc7d03) (br 181 (k 6 15 0x21eada1a83a268fcc487d153d4b41b33187c0551074c9fa8a7b6d6b93d47e6289c6489a073929f21) (br 199 (k 7 15 0x40c5161e81d2c41d0344d5619e6c8b2ed1b107ad90f40e96575568da4ca5ab68d976272268197640e968d90356d1f2074b46d264b206a5859aaf3645a365d881aac87d6d4b46d265d131365514361e69a5a4b53154632a529e30eb643d03a58d35da3681) (k 6 15 0x98aca80a1a6cad34b575214b498abb3d4e5512d21526ccc5455450d87a5a16399b2ad727a9cc9d134c632a527a86a7296a3215d34e0e87d2c87aad0344c8798689d6c5a9a2aec6f4293))))
(br 208
(k 7 14 0xd75151348469a4c8125aa8a7290aac20f635b5ae4e64e4e626575493a91324d57a71138ca5aa8a7290b3c41d1fa5a6e595334de32b492b2331f40ea2808b93668a5a50186a5a14598a5b134650d49d039c93149e4395)
(br 214 (k 5 8 0x54663454b4366635d2d28f94b47d428ca736d4348caa223296c4d1f9ca4365) (br 220 (k 6 12 0x69cad1b66c4f569405494e5ae4ad1f2bb1b989194cc67a0f658991b40d0743d2da2dac8d8aec6e62a2a4e83a06b72968fa3210f95a86aea0f31a8a5a90846ed26ccc68b8f) (br 226 (k 7 13 0x258ae7515d5172a87206ab15248982cf2f441f0644d565e9455772ad99bc8da4e83a06b72724052d43519ca99ea52a2ccb0290a5a86a72a2848adc932a29ca42ab0d1499d4609128720e2ad2652e9c54b3c5baf6ca69272a8a42544d94850d4e52d5772a811854356d98aca96849c4d0d49e72a8a42b1) (br 199 (br 202 (k 5 15 0xb4b326cc3d2744d0747d194042b70f98a568fa9e81d4444d0746ed2549b34526280a9f0d4b521) (k 4 9 0x2d33d27a99a6ea5a5b1921b4954521)) (br 181 (br 202 (k 5 15 0xaaada80a5686a3283a268fcc48fac6a7a0751237452332d18568d5d4ae2681a7f3926321) (k 4 6 0x1454b4a4a271954433e268fce521)) (k 6 13 0x14533c80919bb919cdaf4ab1514c562618d246539e890f464c34c95b678b2c6c8dd6c69cad262b7832c4409274c56287744bd33d6ecd919256c5a369317667adeefb3))))))))))
(k 7 14 0xa2c3c9bb5d672970756c87ccc4c5514061e81cad2d4fc89c841ae6321cbd8da6696a4e95a064b63eb72268097a4f45c91a4e95287212992f61e43c84c9d2155895a4e8fcc54946d39485094057e96b0c0b584a24a917a57a3eb198a7290a7a4e49baf2b4a933122687c2545689515853d4c539304fa17e9b90987c9c98c8602cf))))))))))))
  · exact (br 146
(br 100
(br 94 (k 6 11 0x4544be66859cd0f0511759127d0a398b98aa8cd30ada25152ceaa44431b487d45d599b8a396aec5d9725ba56df) (br 136 (k 6 13 0x3096228ea430904429324486599624c98c255d0fb78b16f94d2cd774525a550a2e359d469611065a44a1a4ea444eb7ad6adb0908a2fcb72451a9693a7d) (br 143 (k 5 10 0x21a9e9d45d0b9b4a5a69d3496a6fad2aea69a7a12aab4a6f951a7891575bea63ba1741) (br 150 (br 166 (k 4 7 0x21430d1a978fd411dc989224d) (k 6 15 0x67a44a2a8e665696f5b52d39d516b25678a63772d6959527425a571a09d4448b748914b491228b89988914c78adc8c4cc75a44d0b4ef4233d3b45e828d)) (k 6 11 0x2da4fd2faab3269ad34d1a69bd65412de6fa2a2625cd349d5653d42d242da315244da0941c38a6d5d87136d29b92b4dd0b3b)))))
(br 132 (k 6 11 0x4dc854ec334bf2b6aa5aac443e6a869d457a768d21e4c9238926e5faab5910756d774683ecded22c57e5a61e2b48323456e1e5daacd32feab11) (br 92 (k 6 9 0x14d0c12dcdf43e82812825061e698972743d2ed6a991416694141cba9e9ad564cd96ac40a43d4d4ab1e61e969a6bd) (br 104 (k 5 11 0xbb2bc525622c5324fb4c25cd32c5174c9129a96daccdc292992262257a6b0f112b5) (br 96 (k 6 11 0xb511a43cab33e220754699a5ad65628950446851a6656ac6b29a9e4a0d245d94126aa0a3559156cd9b973524852cc66a1ab18796a99) (br 88 (br 164 (k 4 5 0x25abbd653d32aac99b41) (br 76 (k 5 10 0x43c56b3ab6a7a86a5c2d68299a1f6f23e5e984aa90da0b3485) (k 7 15 0x65589214bd15bb4cd437e5ace95a2e97a86883966b4cb45d11acd434b224d645a859a632d2fc234bd9697f554dcb5acb5217b59336d2ca92d0cd4c65a5fa34b55a50fc492d5a4016b28d888bd3366a89))) (k 6 14 0x968ea8914612f579b81f51756557214668c52f375bd769992f0629f0b35d8e68aaf4cf6988d26f691539ba56a3a6b795261e99)))))))
(br 131
(br 100
(br 92 (k 5 9 0x13337c754dc9ed5c98a7a4e9658ea84519a66faf49ea831f05ad846a249854f571cea824c69b2d) (br 137 (k 5 11 0x28cb2a3a96a226c89b25d42bb2445d9bebd14288ac4b5) (br 155 (k 6 10 0x1426ce34ab911b2db499aca6faf4a0c54b68ba688bb37c37d7a50d2ec298a831d0995856555edabaaa33d0b5a595959547446672d) (br 74 (k 6 11 0x6cccd0b2674b27b47142ab9b33f4bc99a7f7309188888e44593463e508a16cd04ab9b3231178889242a9b2d) (k 7 15 0xb4aab3317b230fa2a8e73f4b43e96b2f2221ad04d128e5867a9782ae7f4b4bd1742c97d4cabc8eda27e5d9a66fd2d531bf23e392f51d414c76a4bc98a7e96a8234e5f6dd192351d2f1539fa3e8ba4698a5ea0db7225f22212e43aecd327eb76c97a4fd535351751d23445414bcbe2674b42d1729b2351c999a25acbca6d049b5b)))))
(br 90 (k 6 13 0x1b2811749a9a34d089609b2262d924569a6a349ea1a0e24ab6569244b9a694d28712436e22866a990ab5c9b2848d94251a2e509304d92e891b64d3244cf4cc74bcad2848a147d32b1) (br 105 (k 7 14 0x5693a59124891e4a12042eae426c3ca5c5cabcb33a8499c4352b284c450e2bc973355626ca324cab8bac4d908ab18ab508b64989bac5131c6228f9b2990b98a855ccc7d26696285762c4bb284b96faf43c879b48a1448a14c899a8299888a12449947e12cf) (br 85 (k 7 13 0x1234b54114255c4f9434b55484d0622284b99697abb13553541a5a164249942844cb96067e6dd2d23498abab28489942697375062245cb1504b996a5c8aa824243ba1b335045ca6e2b2de9652e2685a8c68972a08a0ec44524e12af) (br 75 (k 7 14 0x3c9c4952e422e2faecafb1a7ea5884942bb1ecb94f8bb28436576429423b8f69f4c97b45c9b1ed621f451622a3ab29aa64cad045dc5db73704ce445da168d1cd3e52d6f2308bac4f245d416c8b1449732d) (k 7 13 0x7125458ae4579461d48d264bd5d9b7370b728c4caecbd36e6f5512a5c85799c5ea6aa2a628eac2a8d65859bd2c60d17589821beccad22f4b189a85122668d5045dc5c5e9bdb22dcb12f5722f437d62489b28d3ccb46c8b12048d578fe1729f35ccf2cdbe13e992f5762bc7f2969bb7cde2ecf323))))))
(br 111
(br 134
(k 6 10 0xc1424a14446890250a129f21e5aa641dcaf689822964da65115096a96adcc3024a85114b56e6196ac9)
(br 152
(k 6 14 0xc4972a4cb45d292ad4f5590af4bd72a4c754d27a56a9a8ecd42254228572bd113a687a524ba9e8fa585895365a8a9494be3a2769110a9f2857ac915ab28ba9eac23e99309)
(br 137
(br 94 (k 4 6 0x1465da84b944467946c9) (br 100 (k 4 8 0x1111154d94650aecc311d4294296ae4b5) (k 7 15 0x2e4285573890a56982c98794a549c48359a64dabca3b595b30622b1097284b543d1158a4c4fd4615a6691aa14453e990b53455e51899508488e69721c50a6c8f26eaf58866a9aa14b4c188b3c15f5758a22c3)))
(br 149 (k 6 12 0x5ecb44b91e6199ec925a5e91e6195ec39af232465797aa085eac4832e65a2ecb14b4bd6496b1d246b2a76595422853b64c24b68fa6697a8ea9a53592224c996c4428d6721cb56798625d670f) (br 164 (k 6 12 0xb134cbd28419cee429425eadec94b48e91d6145d32487af4762532354f626c4a25a49da67153053f33945aca5b37) (br 167 (k 5 10 0x2469da1484a4c58992a1192bd4b432535565655091d336222ed7a968a0a7b154267737) (br 170 (k 6 8 0x28450a5ac910b5c942bd0ad5ad75ad93542d72b129a9517a52f02b286352cac91746db4bd88a5b37) (br 173 (k 6 13 0x4d4b2a82bcada9aa2a8d174326da7d13e6793261b345095ead22287a2abd172b8a82a68b92c65224d234ec8526aa6a85325e88aa14a12f5933d) (br 176 (k 5 9 0x16b4b4b50f0b3305763599b08d7b4d83d9375351d45b58cf5a53fa5a7737) (k 7 13 0x1575457b54d232228aced4b34496a469da978517a64a122652921f09388a2b2499dfd06324794252a2ed3b51d5724636d2c55cfa96c2c8bcd4b5a7e5daff515c94b296a2dae6f3d1414ca3a5e96255cf2849895d54d6483057753175a9aaea2dec9ea824f6aea2dacab957bd8b63dc8c8acec608ee4fa7f4b9bdb485a8e9fa1ea58bb3676b19e599828acec60d2e6f67))))))))))
(br 136
(br 134
(k 6 10 0x25c4c986998a364d2ca58c261afc33c4baad3233eb25f96628a8eaed3312f4b64d049da5e99ad2678c9a0b4c61a832d)
(br 137
(k 6 10 0x13b2769aa2e99b4c2af33b6a92bcd2c95a92a2a6b5517f28d766996b28e96335755b4a4c745fcd6d252d9e4cd833726645cc3678c95569a609b32d)
(br 143
(k 6 12 0x424848ab986bb09f5ddac9b4ed4b4bcdca5a6657976bf0b6a5d452cd155357633e96505174254653666c9132649b2524c92c5a24ee128b8cd52e66d3)
(br 164
(k 6 13 0xaf2ed552de2a92266a9b0f16d626eec3aab4b30a11a56b0ac6a44cd5b62a336ca1856c476186a0c54a3632c2c6aca5fd2e3aa29335dd4b696b337)
(br 167
(k 7 15 0x14799cb458d7741167b6af296d2d0f14d6d52a33d07550ab3ea5a8b827aac5b8a866b6d3b56eae2b296d5c559866712d475299593eb71363e93284a8e9666cdb4acb75fd6b4bc4acc1339174ed2b17b532754619efe25d6f7b11db49934beb627cbf13e2a60d2c516b68a98259d5d760fca9b0a6755d5b2a71511d559ae5fb04abacca9a56a5a8e1e5957519f2d4566737)
(br 170 (k 7 15 0x5b441e34b3d2d4d51c57915bd84f45cb35d94145cc36d8ad19da72f6b74bcb697b572bca095784b4d0fad8bb0af55d76b68bbc9a2b63b58cf97bc0a12acaecaf61c6dd8cc0ad26ca130fa981ced6979470f12eaf2b659982cfb26bb9595b454c133c67d648a99ec32b2d12daad99f094b69737) (br 155 (br 182 (k 6 15 0x52d41595575452d14b2fef2c3a66a8a8296da452ef2a8aca96a8a49296a9aaea8a8b9956452c6d64541ad94160a2a96b6467ad26ca2ac92b6aca82abaa252e8b09) (br 194 (k 5 11 0x3659956461e751b455d51513284b34a0af6a2b4b1d276aba8b2d) (br 104 (k 5 13 0x4d4ad2745965284b351d5646b5656959a84ab2cab7ac6aea3362a5663b79) (br 200 (k 4 9 0x8eaeb614542b7794ca128bcd52d50545) (br 206 (k 5 13 0x4d4b4cb42f75b5dccf2868abaaca9aa5a52d2d54575b4a2b61) (k 7 15 0x17b505a5595512c2b8ad26c99294aa31516928541476f3355d46491750d149999e608cf8bcb4b2a3a4d57559682968cf26b5b5a45ad32949b315b0f349aa52a0ab2b2a3a22bcd2128ba85a5144c9b0a5bc121264ad296884a85815a5412d3294b6f3b5)))))) (k 5 11 0xb4adaa6af34b29a1cd6553471b6b6a56752bcd050f1872d))))))))
(br 151
(br 152 (k 5 7 0x159364b93248e96264b44579762bcb15b95a5cb0c4d69628da74f) (br 143 (k 5 9 0xbf5ac9bd8d871766da17571828ad2c35d766d8d79da97331425aabc9d976bb8f68a966d3) (k 7 15 0x1412d4ee439af0f2eca5a471d08d5aa6661922608d343da24b4c134652a09592b266ca562504a5ad5231426cc3d3221ed94ec5b932a12c291cb5930d4d4a089a9474b34e3a283154ad5b2cc5ab061f37)))
(br 96
(br 166 (k 6 12 0xcf0ab96a47330de86d042e5566796ee48b9b7889aaccf252b7a5929364b739ad42ee628fc5c3a949224cf46b449592aa78be5c90fa4aaa89a3e99) (br 181 (k 5 10 0x3a96f1d2048d1498e972ab33c9991f5aa2eb123a9910d1d6524c8852bd6357) (k 7 14 0x45c9922a86ca487ad2b992996a931d13f43e6e98cd444d9a5065a2c6da505654a61b57252b284ca2e5acdd0d8eab222b379a88aa8b29595594d6af9d21e4b4d99b9652e4d998a1a8f89bca54121a9922e99ac6af9314996ad24ae1e28ab6c35134c6af890b2c75159ba924b61a8f8a0cdd492530d564acc4eaf7f162c6ada86a8375)))
(br 91
(br 176 (k 5 11 0x86a172d2634b2ca9dab3372175504c9428ead4b9326965faaa2d5174c65b4d) (br 181 (k 6 13 0x1295053712e59a2b1f12d6497b311234ba768fa7e999763f8962a9230d0b553cc3505176c8a12d4ab4c92217657c8cab2d5a265d512557f296aaa836d23f4956d924cca32bd734d) (br 186 (k 5 10 0x14117657c8cbf10b5cd174fd559e8a0c566e2ed0b8f8b797657a6684c8e1b57) (br 191 (k 6 9 0x2ed0d52c5d94b86cec51a665dcad0b28299a5b1f45c679668a93716da5c34a5c7d2e9993721b234555e16a99c35372671f45d7757) (br 196 (k 6 10 0x5052d28296cf5492933125a5fc7c918992f5422656a4ac98a9295c8d925f894cf51f4c6961a36db4a5b4d) (br 201 (k 6 13 0x52d7358d5b48d1742c45d7685cfc98ccc8ba1a8f9fc42d2e4553f6cae698a8c98891a7e9ad2d2b419594a895b25311c4d16a569564a5a82d9b6ab628d734d) (br 206 (k 5 9 0x8ac7d494f464a5b0d1925f9294cd3d4ae4659d5b5552b47cb9a5a5b4d) (k 7 15 0x4b49697a86a144a61a504b1325299e97a9908bac45d23e994ba662857657ab4323235552d505b294ad2a487112ea14c922504475764891d4b95f23252b56892b65c9891f345312fdb42fe96bde442861a95a549da56a5a675b2568fd25924fd4b4cca32bd734d))))))))
(br 104 (k 2 2 0xd914299) (br 72 (k 0 0 0x0) (k 6 15 0x164d92662ee1d6b1b31713e55ad5414a48b96aa0a049985a95447b34415a67aa4a56869b21fcd349a3e5ea64c3))))))))))
  · exact (br 168
(br 56
(br 111 (k 7 14 0x10d91a34435aa436ca9496b41e3a88a9643537a08b927cd54450196a5c435aa2e57a88a962f4595251196a82a1162448b24c97294ad42d562509ae4f97a5c9414a4b9608b96a88568c3c2659a3449528531588a15a8b1619314a57b05) (br 136 (k 5 10 0x26e1aa5ea860a87d248ea246a97a87a8296c94829426ac34d9) (br 146 (k 4 5 0x3546aa9b2d12d2f6e3371625c8b543d3341) (br 131 (k 7 12 0x8d27cb11b257a3e9933c33cc186ada9e9a34122e45d6225c9b35cb34c926344d74f93352d9f2316246926a0a9a4f89eae5496acb49ea5ab8acaa0cdc33491a4a024493268866936b1354cf5796a345b305) (br 106 (k 7 14 0x22e5aa8480af2c127a66a6ebfac4d10b12ccbd2d54286882d151d68a02990bb4594b2ee66619a24cd0552d374cd246894b454bb346924927aa6a929692d25b4d98880d357d4152d2572a4ac48ca1c8a5b315e57f4f5498e905a2b6468a9a808a6c8d4143e1a98c245f94252d6a16a919433da08bd4f66e2caa6cc5615253d968a6cfd6b3461eb9) (k 6 12 0x524d1087415626ccc4224912857a2c9b2a4a0b0118643652b892f48e3aa09294759e26e87abca72d4a15e91d55d0d2f297aaec4cc562c11a2a4a029923aa097a58860a7f492550126e82cc65ea3))))))
(br 77
(br 111
(br 157 (k 5 10 0x2ca8aadb374f54d52c46a9b0510199b4257cb541) (br 137 (k 5 14 0x26e51a250717d765894b4dd825a94ec917258b0c9ba1ed1186cf) (k 7 15 0x2a73707763e664b51d8ba1f9b31e9f949bbaac66d7751d536be669fa1f8b336c5e0c9b93799deca0a6e879014f62e65cbb6ed7766d8f2029ec5e677314755c55c1e664062e4cd419fa1ea7dac59494d267e41cd751e6687894cb53d9bd2c9b90f4dca6d5d4255d0a4995e5350d88a935b)))
(br 136
(k 6 11 0x33cd72f4d514b43d5756e6e94a83551573566e94a664aa3b490abcdd0fa9a26324ab99c942865a829570d)
(br 146
(k 5 9 0x5654d0bd2bd3f9b8bb2bd37968a4a5d155be1f5311747d4f96aab1314d429372d57733)
(br 131
(k 6 11 0x991aa4c96255b042bca76a9826d956b90b12e4b56a9826b85096ad94faeca58270c2872469b9fca75d87f5192354d5b20a55e4d2e1f51ec915e41a0a4e946539565994b5bd5758992cf)
(br 166 (k 7 14 0x4f44c50d405836b24699a7f9327a80897124bb455835726280a1a436ae5d11f5e9924a90d405aa67142649053252d6aa144b8e687a667b262869a24b6026aa3c514d5869728f8d580a7a99192a090d405aaa3) (br 171 (br 81 (k 3 6 0x2ed3b5cd6b44d33) (br 76 (k 3 5 0xc1117935bc60aec61) (br 71 (k 4 5 0x64cbb455411926ca12d5) (k 6 15 0x117968fab6a1a9721b1519250aec2d8d92c4d130549324b95d8bdd295b4cf264ed23b78c98ab54235925e8bd1925caecaf6aa143052e99a1e7b)))) (br 176 (k 5 8 0x2fac91a2ca9732915b5b4b998a9286c749b93182a5ad5) (br 191 (k 2 3 0xbb4cd4b) (k 6 15 0x14161d6f5553311751edec3880a2f232d4c95067e4ed1fa5a664cd476b1467b0be52e028f246ad88f1ce6647ed7931762a70548d419f891a5abb99a9789)))))))))
(br 49
(br 70 (k 7 15 0x1b299334a1132d11ec68a1444eeea3a2e5351d4a4c9b09474dc8797961216aec117a4b69aa0c94304cd9288933495a4859b24c1335423061b110992849d3348506d2153e4b94ec936c689b6ab5d9824cd535984cb34d957c1c4e8b3334bd2d5323084913ad94084912a992d582488956494956499324d95085092a69265a2d5044aad825a89f29cbb2d5a26497adf) (br 111 (k 5 12 0x4faec8392e87a2e97a6e9da56ab25a3b97aa70953552e82acc3b8d24997a37aeeb5) (br 135 (k 5 7 0x4452b16c4289f6f1cc1bd16446f639c54958c135511bd8e697) (br 153 (k 6 15 0x15e41cc15589f2af6e85088a7c8b29c9916d923793750906354c14be46193075596abb17307d92379064b556aa92fa094d3551182882c1d4d4be46cd) (k 6 12 0x6b93eb0aee8fdec6de4c2daf639abc8b07b64daab5a9a5250d8892b4de4a83a5e2ad735ad3b48eaebb13b2836b6a955b0a9a5064a9789ba0b5b44e0f3f)))))
(br 42
(br 63
(br 87 (k 5 6 0x20e7318668a144065a41e463460acd15b4ee6e82a4715) (br 111 (k 6 12 0x1429f1296491e68926ab33c4dd41559ae53972c11aa5cacc59b0c928a124ec2218a137aeeb5060a6469564c950a622cd72bd) (br 153 (k 5 11 0x4ac2cd926194e689295c97a609374152308c574376e852aa9692524b556492f91a0acd) (k 7 14 0x559b66bb0507495111562cd15bd90c6de4c0b6c1ab8d54f69a9785cd6d1383a4b3f0f66d96b4a53f9da2695a8c8b2268fa761b655a5c5ea1464aaaa0a6e82956cd192b5956beae682aaa89dbc9ba0b15518cd455176325e6aa4a889464954d3551110ca358d2e398cbad668b544b90ac1446de21a9e8b3575854d4bd254462b0f))))
(br 104 (k 5 7 0x29daa92a5c6aa2c609aa92c3c5393e559926096adf) (br 128 (k 5 7 0x1825aa65051422d67e26b546093242ac2a69aabd) (br 134 (k 4 6 0x11294b05090994a582b5186d9) (br 146 (k 5 8 0x264c9292951044d1626496a591327d16232509aca2289) (k 6 15 0x1b2c14449ba26478c14549a50505446aa1b355c28c1356f2304dfb6a84264c144488a86da1136dce894a64853050744429aa88242489268b22f4c1354ca2fcc13652b491171bc651f582839ab31))))))
(br 35
(br 70 (br 146 (k 5 8 0x12d25b8910d87a6e2c4d53265b590c94251286c444fd2b8795696d34649a341) (br 136 (k 6 12 0x2136d29244c8ad26daa1674476924d104849454254355142590d550994839827d14b4b541609ab0d) (br 111 (k 6 12 0x30aa12936d1424d1042b7374ad1350d5459113509946a9f49ba5689b4460a1268c3468932509826a96b01) (k 7 13 0x52ccd454a48ca3e8c3284d9809a2991ec68a148e87d64a522f529325412c6ae434d1ba8869a31356d01506d64c4654348b933013469a17d37524265595ea9b013465ec10a11f5016696a60858aedb214249aada2142bb2cd922bd9f0707d6146513602869922663ea2e69264d93254229d37525a2d5)))) (br 111 (br 90 (k 3 3 0x83611326f) (k 6 15 0x9f22ca71334ac5cdad5523d29649a2ab1424c9ae6aaec205565c9ae5d9422ad326ab04284d155b3cc31725099e619aab319260972598812154e4c840d84599bd42bd)) (k 7 15 0x66adf7b64c36d6b48d3b6aa5e5264a2acb344e0f3f0b38ad8c8b2de29d254dd2d48c834159a4dd0548e2aaf0e63549bcbd118a9a54b8853552f4ad11b7c3c08755b24b93050a4dc5ca5244cb4475572320c49556618a1225665cb246aa230566cccabac24b94d6485a9664b93ec9504bbb12a0a651d8394d504bd928c92f55552525436221925aa65aabb)))
(br 28
(br 63
(br 132 (k 5 12 0x47466a1a8ea9a8299ed50c983a644c5aaa32929d926df49511) (br 143 (k 6 12 0x12d4ed6753d2f24b3744d2b0c1354bd30e5a829254be6f6316aaf0a0e6d3720c61a9f735d9166d963b5a27570c32ed925aa0a2d9064966f33) (br 66 (k 6 9 0x25c8d13e6da8494a22ab25288d5450a032d0c15e9aa2e5b30f19e6197a6cc144c46b448fa245724a87b25ccf304b95086f1847d29b2530d66c9) (br 176 (k 6 9 0x13d17a889aa94cb494d54326fab28aab24d53662294cdca692e308e61f4b56f8d54462b0f2626d91d4c6b64bec64367705) (k 7 13 0x1330728c1ab7c64b0464a5aa4c9450a1b1113f37d2e2b8ce4954f8b8979568baec8ba26cd27e97539114bd259b9ae0b929cf77b2acdb838df3049ea274d17a96a932521b112ce9bcbc1925caccf64ccdf459566dc1f726f13f4ced63254127a21b56ae594bad249364d8922e89d5dbe5050f4fd13a69314de5e4ccaf58c64d949355c64d24d98394944d0d888aaaf45ea4d115264b77)))))
(br 104 (k 4 7 0x2e8d94cc1d251263b942df1765ab54c1) (br 148 (k 2 3 0x951f50d) (br 128 (k 5 8 0x4ca126cd35650bbbea9a66b545a9ab0524a449326090abd) (br 134 (k 4 4 0x41c50b54df2f24c9b2c1) (br 146 (k 5 11 0x99204c131258a1288ab2891344111144964a68c196a54355924ca127d) (k 6 15 0x3d98267b2459224d9060a2aa11656164af2b49b21b2a13ea12595054251355192589b2615231767b1451533d422fcc92f44cb35134920e187134dd826a8fb31)))))))
(br 21
(br 70 (br 104 (k 5 9 0x14ebb43c2e90b0723e99132649625db7ca4c944cb5452c43585565996ac1) (br 128 (k 5 10 0x56499609b34d5944ed17524d2849b24cb54b090a265aa6c96b05091214c1349326c89944a4abd) (br 134 (k 5 10 0xc1495072ec50b3c17c6b1f4b360a4a53b0cdf142d5) (br 146 (k 6 12 0x5d9625994ec942499069649628490988864ac537426b2890896090284922a0904325128493419e4ca25925a9644c89964a127d) (k 7 14 0x10936441a7e899f44d13348e6eada568fa2755122aae1482a3ac2941aade44bcc13666e364ee53db433e0e29b1364497d6c6528537609ab31147365428f8d9414a299a84a26aa5159533491c29113046ca86da6357d4b51d222365436d148c12f4d52091f424a12691137d075544d2c8311cc7741ca718288a24ca3566349))))) (br 111 (k 7 13 0x32499204a120e9ba5eb39bc444bd3790c1dd112f44bb59162cc9f22eb6112bd28493559115dddc458e61254653d2f4de664ac24a8cb5a7695ccf6e48cc917b05d58508decd192499947d20abdbd85caf61f8d2224c9026a87d1159a52529264b95ed8430d9b09) (br 96 (k 6 9 0x4dc4cd6f55cb499c8c4b523505769716f428658a96b28d2f0f137134a75084d165311969292b243253743d2eb5) (k 7 14 0xa755c571dc91b0e87cdc9ba8c32542688bd21f3d5554f5ca9213224a926cc149ec3e02244a186899a76b95263e17abb4ee6ed51714bd59648992e57a3252d6a92da688fa5a6aae4c9a0c94344d9828b92edaa4cc4f94e50aeca9a8d93070bb2ad925e9aa4150fa489920464a264a869b311))))
(br 14
(br 63 (br 100 (k 7 13 0x592cd1f92aaa891125e9255a91a4e89d48cc53d0bd928ab276627d182148624c92244a929527a16911354d21573720c9529cfa2ac972cca74884d65d0ea112b30ed61b8c39f895184992857694ae49da3ed1) (br 94 (k 5 11 0x1bd1f34a84911f43051f50a02894a450a64d9142b9) (k 7 15 0x4caaa948994a59ac12cc60aecb52e48ea0ad112e4297288b644c8991668d2d5822e5be92a22c30b9a09292e65a12e8ab04b52e61e82b6c8893261889344a1254a32bd824956acf0a12d532ac8af30cb32ecd2246126c8c324c50a1c5aa6572d5))) (br 189 (k 7 12 0x4a559504be9498ea5361115be97a5661a66a5ad521a26602898c1988a0b05474d0d93565a52cbb336662d5559f8d59b8bb64c1cc4a9aac91fa0c9445489a48bb1cc8b4ccaf43e4a30cd586c4482aaa2847729c8f16466a269255541928b5808b5868b329da2df) (br 203 (k 7 14 0x41495a7642a2ab785fb351557892a0ea34bd8c3797e41d254b9075789725ea741d17b796f2bf563047b41c8f4bf3e2829ba5c4b97f6fc9aec599464596b56d3b5788730c91a3caf2fd775712e57b16ada5689a7691cfc539469f89e308bf23d3f3985fb355e51d774dd1741c9f95ea75dccc264c14bca31cd11d2ade8ac3c51c9730e561ec8b1aed62beb621ca730d76df) (br 217 (k 7 13 0x5acaf15e26d5d134a4d114e57cfc518e6578a0d55134fd293459b330a32650e2b85192a8730cce37a7e41d5e1b27d30c872bd4ebb0a13450a5bcc2398d58ac3c1a582338f6428a722532355462bd3f58e0e9711d2f451444b1448a143501345323459284a52df) (k 6 13 0xa31476f55c16f0e27aae33ccd3f092a2565175236690748ede8aabc4fd4741cb1a7f17478de19cc32bd4e5faec4294b30a2b0f12d6a8c1a6a0e5064a9726e2cc6b1ec8b4b9532cd4e83a2edf)))))
(br 7
(br 63
(br 111 (br 94 (k 4 5 0x53a24992c24ed1337a8455942b9) (br 73 (k 0 0 0x0) (k 6 15 0x11d4a582ab264a31322eae4b52ec5093242b44d71075091741d565a92e106ab2e4b54f89741d462854ec909f2ed726096a2e566d508d559465a966cf0ab2cc9f42a22c3))) (br 93 (k 6 13 0x41d2b55b5e25f364aefab9b242e59241c9f5090755d0425d8245e226aa5e83cb46aa0e97c146aa4a889114945947eae60cab838a996683d8e5f371aa9789f2ae0f23) (br 138 (k 5 14 0x1615352541ef62f48644d23c98e73f58c8b246af20aa30b9aba4aa696b6a9464c53797a230f) (k 7 15 0x13f35d072662ccb669d6b878c95192f41d572bd63192a3b7a1499aae8794655c8b4fede3d1074fc8bb798487ade7327e2573f61d46ab892a22a341d57b7a5c25c61246851ce7e51916156a322ec62e4730e6c199e4c0f657956adc1d174dcd799ade24683abeae20cab51861d5d2e505554153748e7ecd))))
(br 189 (k 7 13 0x11d4a4d11b264896d26d6d50d55da2b751823d90a478c14c947571922830d4c501345824c93144d474d21eaaa6ea0c942264a496924dd13525423561b112ae9fa6623c4f9563d99c3f15c3ea5ca75d866aad5f0710fa38579baae55d233552e405254762e157374960e2ed4edf) (br 203 (br 131 (k 2 3 0x57d6cdb) (br 59 (k 3 4 0x22b0f4fd33) (k 6 15 0x2fc5be56abaa69fa26918d5446769727eb1ddd671be2ed7e44d2e87d1c578df4bcdc5d8de4f91e6fc5c25caf4bd7699a1e2edbea7))) (br 231 (br 111 (k 5 9 0x14f43d7327e59cdc2ccb6358f645a5c5da9c9fb1ea99670720292a0f17) (k 7 14 0x41c4ba2a41ca7a5a8c33c9f51dbc51897b186da5cb75722e6794d41d254bcfc6690b33266a592e8b1774de9625d15ab853b3666b7a0eaf04591e37a7cbf0dea73e880b34b5304d1354822ae8f1bd372dea72fc96224952cc47eae4ba3c1ae0e4ba7cbf3488f51c6f25d1f4dca761847a5ca741d5ebb14228d114b851a22971e911308c93562a4de970f)) (k 6 10 0x2de83abc41d5f574fc5791f66ccc2b97e19caf53aecb7a2b0f0ce3d90a4c9135196383a22971075093b24da24264a8085729e1adf)))))
(br 63
(br 143
(k 6 13 0x282a1176b50b330e661831741daf5db244aadaa4c14166609b3635cc55ea63ddec92ccd135d97b28d169dcdc20a96ac75344d76176a39ba76958a0e6d375cca99277b62d6b44eae97)
(br 75 (br 93 (k 6 12 0x11348c429b234a5ad5293254a464a1a509b26ac44599424dd23284024dc8bcb54148d9f64c91cfc0e4dd072eeb0d5d9f64c83cfc265ad0767d932473f0f89ec1) (k 7 15 0x2b66da769596cab8db4af264329a83a4a156852b7615deaf7b276730c14467689a56a324655d119d8e651a576f092aad5b9b94d4456b9da2695d8ca0892eddc95bc1334e2e4a1ab96d821ec9923c86b18e6518db6aa230f14e4a676b5a5623ca730cf63593b63d1727c9badf2b10d9328d56df)) (br 132 (k 6 10 0x3348f5ac91a6ea0c1c83d3466d5ca313755542a49131121e9baab25123649ae6a99e669665c986df) (br 100 (k 7 15 0x4fcada4699d54aa943492e4d109123cb5284a76f8df5189123ccf30cb32d4a329d825352d6acc46dab65cd760f6bb56e6e524df1be66ccd5656d6d2e54991c1c9d93bb5ac2aba9a3660f3d1b62f511526b64fed64dd1743ec644537556672530e538a143e6f2b) (br 90 (k 5 8 0x3052f355072669f977b79cc356de610ab839aa92aec24d3b379292e6c22f6eedf) (br 130 (k 5 12 0xd10ab689ae6daecaf4bcc344450932d514280a62bd0a15d9562ec9d5797ad9) (br 135 (k 6 10 0x1610b65197b28ede850bd428f4b79845e9b2509a273141609a2978b96aa2315040a62ab609ae6a9724acab5e986df) (k 7 13 0x6f16468a525c9b2ab1426aa0c92a344bd7a56d3b365aa1b2bd505114a5564a4d5418d14c4d91a26a9b2a146cdc4a5496092a5ea022f5726a8bb1cdb2418d52e549584d91642e5be579778d1128550cb4265826c8af24cd935cb92cc579b29f2ec354debbaf54237d063049910edf41ccf3655723))))))))
(br 189
(br 111 (k 6 12 0x4144997351d4282d5451d535b505508b219d6f1449344d249ba5649a26d12aaa0c9460a125d9a26196b0d0b582a9b01) (k 7 14 0x5f487c74869a3292761a34929caaa8a8ac06d6d5098a1ad55dad63556bc9a2b7521225ccd455823d8c1429412bd0f4794156486b55324fd3b282c151d5cb0acead8cd95a262b2dcb326c992c19893144d474d25a4b4aba295756d4b91891956bb33587176af998b5325559f9535f5653266f0722ea6ab2264c9a0c94968c919459192899291d2128ea2525a48a4b24d555542364c33561b11))
(br 231
(br 217 (k 7 15 0x8fa0f630db609aa5b22c9dad6aaa5289a8c4a59a4446741d2e4ee2a36edeaf20e5395e48d2f47d07b7907d58a3a5f6f4c726cf888a4abf5fc98c7d07abaecc9a0e519075dcfc22c83b345bc3815d9a8b10c5baba7e2791141cc233889a52cd5794745c57a9d2341d77330a129a88a5ca3d28db2ae2b0f1a2508d12845d9bcb1448c32c90d404d14ca123452564a52df) (br 135 (k 4 8 0x2b6b9a26918c3a515f15146df) (br 111 (k 4 8 0x12e9b8ee53cac3dd6c5ea2c57986bb) (k 7 15 0xdb1ec8ba5e4556f45e7623db61929720d3795a8c95a7656eae5b20e4ad468b0bf4b4959178766b4a42a2a4aedeaf29a929828390757889a5691a5ca72471741ede5bcafd593725697a0f6fc9b3e4bd3b44d2351d372465741eaebb25629d161b28bc99073085fb355e41ca720f5720e4fabd77331462b6972da664dd1741c9f18697a9d773f))))
(br 203 (br 111 (k 5 10 0x14e3b8af20d0e4ba4661cac2bcc32d8bd458f75b0b320ca7458c33d8d76b0af2ba0e4394ebb) (br 135 (k 4 7 0x4b916518e7a512e53a2f6f1b715) (br 153 (k 6 11 0x5393e5fb344dd072785fa1d174dd07c3a7e7309f29d0a49507309876689e2feae8b105504bf66abc91a8ebb8af9b9118b93f27caf8393f2bd4ebb) (br 159 (k 4 7 0x5053712f5b4ad134ed23) (k 7 15 0x22e53a0ecd0d28514d959b69da5d1525683dbc23d0766a2a29d7759c7725d07b7abc8389d9a44121c7d30d2e5ac8f41d5e27695a2691a5d7725ea72471741ede41c53a468ba0f6f2bf5626f7f5ad0723d2fcf8a0a6e9767c53a2e83dbf26bb1b63db264ecdb5189730d5b2d8974595b4ed5e25cbf20d2304f3722691923b59168741d7757))))) (br 111 (k 5 10 0x344a121468a1a80a6458924589645e9a258a25091a292b2529) (br 135 (k 5 8 0x888d12850a518e7a5117adb16559b689dbc649ab15) (k 7 13 0x16b5552911f6090a4c9aa83894cecdb51883a22d3a5d175719a4288b4b894b348fc56c622cdb2aedeaf20e41d2b4b9075795b4eccdcbd23b788ba476fd58bf5cc97a530548f3e41d5b44d2b48f2611f3ea5c3eafc4c5628f90a8730c61abeaebb156919824bd07579575ad4d41d2e24adb1acbb4ed1351cfc349862fc9f39946579411424aa0292d5453885134fd293459a2fd4715d7745ca0a9d0748d7733))))))))))))))))
(br 182
(br 63
(br 77 (br 145 (k 4 6 0x2764069aabb0460ab455c97649af07) (br 137 (k 3 5 0x2857b374b50f) (br 157 (k 5 7 0x11f146b59bf4117a88cb4569725ec1419e64dedbe57aaf37) (k 7 14 0x4058292a733f41c92a0e6fa2243ea6446e6b5c5caba1e9f87b2ed0737caf55eb65058f45c5e8bd3ea2e96d4ef62b6df28d872bd3fc191149557b98df21e9fd9464c553d272218e64b916579766faaf5bb5cdc5bd764b95f1f141559065eaaa96845dbe47946891730714e7b146b333c5351d44aca194728ab05922f56a21b1118667b7c434b964c1e0b33)))) (br 111 (k 6 12 0xaba4926535415692a4cb0444d9aa140456aeed1ac23790ad1176479466794e4b96a60986c919309) (k 7 14 0x4746c96765d771dc9da3ec3a5d834d23e5dd6147d835715e5d90d325494c51fab8c94388f214ee28c852b54e2bcbb55e6f2f115625596497a17ac92ac64a630fa6a83251b268a1a334d13666e2af37aa8d12ccc1284aba083e8ce8badebb55c8bccd9210ac13665a5052d4bd4926ea0a92a6cae1f1126e33cdb3660aa0901968599eca6a824dc8399ad6bb36d5b64a4707)))
(br 56
(br 70 (br 108 (k 5 10 0xbd12f96c1d3743c9925b1d17e50a1f4d20f0525a68a1b11) (br 132 (k 4 5 0x282df1a31119a6dc1d25) (br 76 (k 4 9 0x494ad58a22c321adf33ccd16256976d1) (br 80 (k 3 4 0x9f0df6793e69) (br 52 (k 4 8 0xb4b1230d49a6a3aa0b051116ad1) (k 6 15 0x6fac49d2f4cd405110bdc490228cc12b4a4b7d25588334ad2d5bf05534816a59910566e260224da22f4ad106228910737d25588a2a3ab18891d505824160279)))))) (k 6 12 0x19e4f9b65e9726c982a11be888f30f083c5d624c86c9b7071b250932a30fa50b05255ead44ed175890e6d8c1162ad67a5c3450d888cf838b32649f35cb530dbf05))
(br 49
(br 70 (br 96 (k 7 13 0xbf29a88a823c9b248caf2d5414c8b32fcb564a5c5692a23caf2fccfab99c37d3328523bb89737eae772ae2fcb32bf0e87192a087d1ac6f90ab328622898d14c63a3262b3706723c772bccd559b66799307) (k 7 14 0xd92f4cf30cd110f3d92e15abb15a9743d1225c4e99b0f2bd664ee2b1109923c85648c98493743d4168a03251416c96a3657e29c776199a2eda32f0db1a2265b2158922990a9f10e66a9d761b6bb2acad4b8cd33d1657c1c334b533da25e853aecb52f592df)) (k 7 12 0xa124a86a82ca8ea2ad2343e9a991be83c7450a5a2bd5687c44176ad434d9888b56fa0f0507e4c8f64793322cbb888b51947d6084f94ebb14e5997297838bb14ec12acb92d5134edbec90a71f8c148cce43c732bd1e414c92ae0ebd))
(br 42
(br 77 (br 81 (k 5 11 0x28282ac49caf4b52e49521e5ab04d911f5a966589725eb24d7) (br 87 (k 4 7 0x996d962c1162d10a1608856895acf19ebd) (k 7 15 0xad23c8514d44505abdec56a239311e8396c2aca129cb16090a5c8d78395b4b13f51537505825064a17b375052d88c3c7311141e9687a2c4296a6088f2b52541d17331425896a569665c8ad618c32cc59a2d9e30dae5049d99f3743d82df))) (br 136 (k 5 11 0x99285b658b04df15a609b2c314e58942c93341aca158992618ab60b44bd) (k 7 15 0x8796aa0b64c31498ea76132a0a5c80e1c51d9c87a69374c53f2bc5a8faa34ceaec1099304852b55e4dc8727860d2c5b2966cabcce43d4b4fce60db80a1aaf9989945866a9d3719c8751cbc192bdd2c6b1ecab518d1458d14b8d957c1c9d864cb50fac901a68d147e832512558850a4aab6096a14292aada215aa6a3a82af2891e49da6456c259e4f8c126456ac509618c16497adf)))
(br 35
(br 70 (br 111 (k 6 13 0xc1334b13250919e6088acde9267d8920656a11854b692651f495a0e9b92b998c1bcb44344c19ba56ad1622247d649a284c94609925ac3433cc38296a87a5b01) (br 131 (k 6 14 0xcd559924fa5d6f58d3f2cd331cc56ade4fcdb01cb367d1e278ae3387d3349b4b8d10d16ca64854faec66abc2b55ecf) (k 7 13 0x475530bd6c9866890f2828fa5d872822bd9c8760d348f8c92f49fd35835711764a764eeb232498c3e9a34683250ad23c9ba7696d5d2e399774dc9bd8c19e6f9f52c3ddbc565539ba7696d5d7655d6f61c4313c5d94e3b96c5d982671ce66305092c4a1364cd578d15254d515414b4a69a32587c44335162d822d4f0f33a7e998e6305151124cb344098258b0c569828ab655f2f))) (k 7 13 0x5eab487c449915e5392e43b0410c5f4c95a2ad824cd6f52d0f2bc978899c4e532454b325e2221caf25d5a25d83571024b96725c87505822d4c9506728893f43c55cce4a8f17a6095626e4192ebb1cd926d99f0711127993202324cf9f8ca2bdec56c3d2e39a667b0ab688d72d57640852e7e99aad0f608b116256b059e0fa8796a42b453e23b2d52511618559827d172852d592df))
(br 28
(br 77 (k 7 14 0xb917610e53aec5aa2caf9ca647b0a76499e6b84ab25419ca8c4b95e878af17a57a16ae2251525cce2f4d9518a343cf71104394ebb25ca364851af5b66b99f071625195e325012c4a12656a59896a3ac95c84394e83a628a8bec95d850ac4b3214c9678b92d5862ecc36bb7c21592345011a280a8450c7d31468b4b252343d4129ab508212926952161a32559143115065a2c51136a3a495011ae43a857ac1) (k 7 15 0xee5390e4dd0f5064a992024aa621124ab264aa315e4b8bb1cc9743cf6344a133850b24bd334d9518a142c445399e5786899266c451f16ad92f4af4c853aecb52ccab33cf6334d93254642c1c11f4ba24cf928cf2be1a2ce02224653b8894057e33cc34a87712a89a1d422accf68b045e98292a023b906688d124d01598b5324bd3e8c91a5494ac6097701508c33261adf))
(br 21
(br 70 (br 111 (k 6 11 0x13725d56c12ec425624cb345696a579668689b50b3c9f1823e94292af444aaa688fa29d4286b244baae9ba2ec3) (br 131 (k 5 12 0x10a47aed4b18266992a322c6f1dc668ab6094d45d92971a266a9c52cab518ce45b3c849b2af) (k 7 14 0x1a26c99c6cc5c971a24ca9c515336253b64937ac8bf4050fa68d1a0c94344c91b4cd1eed22850dad8d11a29d594d9a69374345dcad1f4cd663662b1107729d32888f629cbb4cc48c575d95f571dc3b9cd1e19aa759d3751cbc579134ecaf4fd0f48cc597691ddd2e27e8791f48eee972b93322c8fa4697339634fd23c3931284ad344689425fc44aca828ac952f9b897a22671decec1))) (k 7 14 0xd71322f499a5a82b50bd50cdc58a828e97250cb415a60cb4b558a5c9fade27aae338a74588529c8f5d911166851ec4296aa33052e4b50d4747d2d5bec914b56d3b4455737d2e9989741d5eab0c930ca695b315554f52461c050d6f8b540480ac4ad1b2b9838d152507436230528224d2d6f91d2f5822f5419293753d4d52d415252d88c3c578d75693b535822ed4b1829722caf33e0f23))
(br 14
(br 77
(br 145 (k 4 7 0x192aca2aa6b044c95b39089abd9e5c99307) (br 156 (k 5 9 0x52c2c4bd50cdd4114e21c8f29d46264a323c6f29d764351d6fb2445d92aaa6ea0a3a97) (br 136 (k 6 9 0x17a96a846197b0514e52d152154645c8f1bca75d8bb29cb130dbec92ac1bf5b9ba96a6a82a4a5b0f) (k 7 15 0x5e91564889cb555aca3a3250fa6a82c1096a3e5ed4d5b4cd89649379d93743eb2a6a832517a5c982558976d8ab678ab304b12e4a72cc9fa6e8ba26a310b3310e4794ebb64c1c5896a5c8b128299608ba93292ac4ad1624cb04b3678b1424b96193d4b4449a2539428d4745594e7d4349dad592df))))
(br 189 (br 111 (k 5 13 0x19c7d2bc8755b04b52eccd20a4bb3e56b3cbd162c3186c9) (k 6 15 0xa4c753b5646898659c87505834d29b5747c2c4952649d6796a2c57a60895669b2688a364c1caca9a56683250bb28d0f438ee43d1e30d5f11)) (br 203 (k 6 11 0x43c21d8253d345654d60d5c45d929d90faca9aa0c942bc8b43d4e9b8af29cee55caf43cbc5daae5bd57519054b55e87c4421d7628d2e25d4e5799f071821ad9e5d97a25d9245d86df) (br 217 (k 7 15 0xc329cc397e538ceb7a8c6798619a872fd47570854250e8b8ae3b8de6794f0f4fc8b855a475717e91c5c97ac767438de9f8c353aec4c90a569158894d4758292a0eaf0cd3260e9714258a82348b1405323361229c9730d92df) (k 7 13 0x9737c5fc246892a59c74609933111e5f92e3b9a42494f48d65434d22d192689174dd0725c77349048b9be3b97e5392c6f9a2649f42c69eb28bd2c5055951291b34478de5f92e3b94ec31169b88f5dcee4952e284b153a0eaf)))))
(br 77
(br 145
(k 6 10 0x1092e4b39ae292bd264b132515abb042647e24857a64ce15e9942857a651e5055a3dce42648f35cc15d8c94b91657860abd9f07)
(br 157
(k 6 12 0x9fa4ab7a5c992bcbb0d75d95e6715e1a2c120aad4bd5c2234b649494953da086bc954b55d1196a6e82a8c33d4639a667b1725d92d6792d2344c9f592305aedf)
(br 137 (k 6 13 0x53426755d79694b933cdb0e30511b9b24534abb7d07445934b2623ea7a688ad2f5113054230ccf45d2e5acdc5d99e3aae241d7ab28a18b8cf5a6228ecb44fcdb45d2eab1826fa4b0f) (br 153 (k 7 12 0x4f4ab8ce3d9826fcdc445015e99e50a2e5ccb445c8723ca7518c127ca719c8f458c128c60a9c6f27c8ba3d7614e6ce0ebb305bec911d4c8c9a692d8b87d404a15ead4324cf30dbe524a74362225a3eb24ad2e46caf4cf83c146b9825a93741d5eab) (br 173 (k 6 12 0x1425787d23622df17159623571592bd416fa7292aaf3f26eaba82a6d2cab97a57925645612b53d2e5799bc1c929be17b375354152e230f1376f9375064a83a2317) (br 181 (k 6 12 0xaba7e264cf6fcdd0722a80c3d1712dabc7cbb94db39391826787d8ac466e2f498a7a8a8e64bb24db33e0e614a09f425d92672832d8f93f5061f4b) (br 185 (k 5 7 0x17b2f6df2bc5b1ae5e9bea326e8faec4466e8fa7f4b) (br 189 (k 6 8 0x1412af1f41c4bcfc4452555d76324cf45c7d6fcdc5367f0f2a69ca9ab08a9a5b795966e4c53f5061e5063f4b) (br 193 (k 5 12 0xa388a7253e0e1af5327c776fd2d8726e109b2d651d54ca9e2539536973f27f1714d446971f) (k 7 15 0x6fb973725c8392d27b579b9572be3f9b26e8fa7edb037ca388aae9cde53d2ef659b9554c60e1266da9ed1b3ec9c1d37282a6d9d535de7e12e60a2341534a0987538fd2c5dc87d4e7e0fac292696d2d6f8fa2f8b))))))))))
(br 189 (br 111 (k 6 11 0xd1ac902888cd475628914160a2268a026917a448bd28c9f88962809e4a48ca3e94256845105a286a02991a25d987090d135942868a73e986c9) (k 7 14 0x2931d4ed591b268986276a0a5c28297cbe9d872929d8af6725698a268760d345351f60d5c266c930ccda4ac23e8c12e6c9508bf2bcb12ccbd304c356827d6650cdd136892b47d574ed3386c4445d3bbeb5a1632d44742caab243e9a5dcb16357947e832507b2ad4629c9f458cd3252e22c9b93716eaeb7a1c5709f4a95a6716a55a468f12a348823e99a9729d7624acd3655f07)) (br 203 (k 7 14 0xd9344c30ee9bad287864a5d6721e9ac1159594bd5351f60d5cbe9379d93bac89fa575543e9a5e51fa0c9417aa3b183dcdd4f47d1722f6f5d9771dd3745e665552dab896cae1f1115e0839faec4cabc8b43d4e9b8af22cee1762dd5ca32bd0f2f04bdad135d88bd8d136d8af25d37ada47071534cc7bb589f1864b1eeb633cbd324c39584394ec92f4c130d76df) (br 217 (k 7 13 0x689b259c571dc975dd834d2268f864d948fd3583572ae57a6e324cd3450e214ad539333bcbc8f93b4bd2dab90d44d5e5dade4dd414b6662854987c44215896492d43e2226284d550fa697947e832512e9989fb6d131acab5184fc8cab23e91a5ca75d8ab57c1c585112c579448b1404f22cc7d435014c8a14359250612df) (k 7 14 0x14f52d1348c899259fa477710a84a3e25d824b6225352d4453b92a5f57123bb95311edb22d3fab95c578ce2cd314bcdc5789e45b4e4b9652d66e7729637c6fe1e5e89a1e52d0f44f4e1f4a14c66ea713747e2247d3130c7d929376fc5c2ce7e3d956ada6652c7b56dbe27c9729ccd5d8bb2cd5f07)))))))))))))
(br 135
(br 136 (k 4 12 0x5feaaabacab0ae6a4cdd6b4a52d2c2aa8fb4b) (br 111 (k 4 8 0x5247724c98a6ea15cca0dad1326f53) (br 146 (k 4 6 0x1474fd3712eb7a2b535ad13) (k 6 15 0xb930c53d53507263d941252a090245d6264a5d6f1a2852829ba6315abafe21a4dd418a898c547b575fc856dd93ba8972accf2bc89a634db58d161d534b6c2c1))))
(br 111
(k 7 13 0x10d41d3b117499429dad4a58fa28587869118e94943525beae6285112347d436aac9033e034b524acaa75b9fa525dd07999318b8bb326770516a6493386d04325a280a4a2cabeb446ad2482c05252f3ad2aa82a4b9d468c6d245a97660a84af2155a172af0c9a9a27494463b37)
(br 93
(br 100 (k 7 15 0x13751ca725d2308fa5d1517daa1bca721d825ae4a1433751d178899c44525b58fc3052333ade3543ea9ac14b94e15dfca5891a1cce47cc14e525444c0a152e4f9232229715d5c1726f2d52e4b4d92f54e43489424a743a8c2f8b54cd178989fa3e975ce4a8f07f9b94f4244fadf33a593766db38994b14337ad92d213312e50d5264707) (br 97 (k 5 10 0xa5a821587e91a5c6a95a88c1456ad42d4fe538a5cdd234bdac4b96a8f) (k 7 15 0x2745a90a3c94eb90d5224de689825786f6b88f2bac42e49d6a9ae354d982942811a22e489364d18284b88a53b565a91a1c16ad912ed126e96b05aa8d1aa6890e10e3fb54d73460a5a942991234048f6c94e202d9829ae4956a2c542bd2465a8abafed52144694e5aa2f074460a41d42284b5495a29f)))
(br 153
(br 87 (k 5 8 0x10715685184a3a6ea0a4633e0a41d573920ecb94f6f) (br 81 (k 6 14 0x1ff366f273875cc0ad3fb3e2a3990a47593370675bd934b26f410b932696b790b2d1152150e4794e8d10a438ce2f4db33cfe9fc1423cd71fe72b7a96b5) (br 69 (k 5 8 0x7e3fdac8bafe438c93054e6b99c6796a5393e6c9af070fe8f) (k 7 15 0x20ea735c9fa3c1495562a9ccdd1347ed611f3dcdca735f262ccab156c1156cf35e0e41cd7479fc838f647a7e1e447a0eab2d4fe4320e398a9a6e558e7078aa961ff26bf96c415238a8a14289be7e7217aa723c6db5ce667))))
(br 159
(br 81 (k 6 14 0x292b2a83393554d58411e57ce51525cce67925a39394945e6bd4c9b83399ed551d4da5dac9c9b586a9280a4b3b0c93385f13) (br 87 (k 4 7 0x1130d59ba4b6b0ad3052e309059cd5c6095707) (br 57 (k 3 4 0x326b5a5c599af07) (br 51 (k 6 15 0x50956918f491a0a50c54839845599250a1425aaba925cc1d252148f285926a9ae325b65ac8f4958697) (k 6 11 0x1867729c569aa3da0e9f74c9196ad72ae839414152d5ad4b4ee8e2b5250d68f41dae970ab8a90a3548f2b50720ed74b90c23d254ba0e5b)))))
(br 165 (br 81 (k 6 13 0x25d935fd156a8b5426ae2f57d4747d9c90988cdd0d0cf6a8c1ab9419c8cf88c7c33e6e8fc1c29d924b96b13) (br 87 (k 6 12 0x44d2327256a9a47d1348c9f6a93747e22355110bdac6a90a56a2260d5c6097a6d99c89a3c29ab5265aa5597a608992ad0929d9f07) (br 57 (k 3 4 0x1a26b99e97) (br 51 (k 5 9 0x5a91ec31dc8729cd7192254b9345566a9ae6d9134458697) (br 45 (k 3 5 0x42a229741c8fa268f) (k 7 15 0xfc23b3735ec21c672a690a3554d56861cdd7788a5c23f6b4be4c0fc1f97471215112b52e27cd715d5c968cf8296a918b92acd74bc1c5a99247d2e8f20e35eaeb79395355721458ab51123c64c1d2e43)))))) (k 6 14 0x48d0720a558c2b788d2ad0a33a96a533753ca0a5b1722f1f5ac86a029ba7256a0f2326e8892d5f53792cec5a98657c4d2f5709d96a9ccdc8b8fa9713b45c7d4be1d7344eaea3)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, false), (109, false), (106, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, false), (105, false), (133, false), (154, false), (91, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 155 = 1 := hmem (155, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2.main
