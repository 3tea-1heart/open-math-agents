import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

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
    ClosedState 115 238 (0x810040020000000000000000000000000, 0x2012ffa4000000000000000000000000000) ∧
    ClosedState 115 238 (0x100030040000000000000000000000000000, 0x10ffa4024104104000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 98
(br 92
(br 90 (k 6 13 0x10e37a1621cf69726ca313610d0b4b8feab07d12eab438ba9323628c931fc731867edb24a1268bcfc8baed6b8e88e9769a990ba85a9a6d9fa3eb1c23a95558ea5193645942af) (br 105 (k 7 15 0xfd0e4b98f2f03f4398e3dcfc4861699a7e6f07d438f60ec7d919fd0f06f26c7b19c774a88ca5499669463f842b349528d2e1343ea2e92cfc9890250bf50eab1029092a2421c67aae8f54d10218a42474e25d0a238902429f5329309b2e9414c44ba8471438a11fca925d461123ea5d4b43e42bd0a397a7e1f4be338a3378a33ba1e0c229a1c631bc931f41f50e51aacfe284892ac9b28d5ec9) (br 100 (k 7 11 0x45c4da1c9517443e5e1064246d812568dbf53f4391d4954d4aa5c174954253e1850ebb0a122436a7d0e10ea122497278852a2c0a42891d4ba13d36af36c1c50a0f437a145d1d46d438714b9124a93ea3) (br 85 (k 7 13 0x2168d89990e445192681ae6a124a40e3a85df4a996681a664bd2b4953346e976914b46d03b7897d2d3b40cae3fab685d7c2bd4b40d1b3189a4f531484957e903256d72326290a7a28eb699c3c878bd5bd0b92851bf44d574cd2f6662ae3dabc9740e2e4cc641f6da26abaa68639e97b41) (br 80 (br 126 (k 3 6 0x9f21c93484a310ebd) (k 6 15 0x117232879522d2ca8fa6221c25d3293262db384b79e88490b3d51525ce945506fa3d0ea2289f976a38ed754d1174263aae9344a902909b6519b4279461fc30a5d0ebd)) (br 140 (k 5 15 0xdb19b3317a498bd4484f6d6c0a7e5d0b57d1471d2f4cd4c8994bd214094122ce14a8bd2555297) (k 7 13 0x23685acd530fe5e9fa9f93ea340c5994681a56b5a5e9d8a313d264ed2f2dcdb16f2b4ccdf0f09ab59fa2643ea6aae8a24ca1292da4b59767edf49ead626977414b8fd28c265092ea5e134bb4394666a5ccb23)))))))
(br 99
(br 102 (k 6 11 0x892cc9f16e6d88d4f95a2dc9b1bca32b533231e4469b65696e4c8f31916e4b93e5195e539670f266538fa8492e54d3315b2328d3226c8d45cad4c4f2132abccd02ab) (br 87 (k 5 9 0x90946a1142b71ec27242a7d465ba34b534c7e83f902a1358a11f4c123546ab) (br 112 (k 7 14 0x44aba268da5ea3b1916629cb38ca342de3fa169724ca35997a4d82f8fa8e90a5ea5c9326d6f2304baf4f26d8935190b47d1d4654ea114b4ce4284a1636c9f28d4b8d849a353d2f6324663a1fd2f2969eab6db28e46ab0de559424cd464852f5e8a36094f0f) (br 107 (k 6 13 0x8b1ec7f25ca31469f0435bd5b4cc48e5f0b3c95348db643d334fc2f4bc9f5189727c469123793e8135aac284ab908a11ec7f22c97264ad3c8ba35af45093e4095ac1126bb) (k 7 15 0xd911a499e4db0ab24cf224c9f43d1f48db73b17a27a8c2ce1e28e464dd1a1aca3559a614edb2dd6a2468baa6499a62ec84db28d3648cd32f89b3487d54d3b34ce71d07a1589f278c25d891a6e97132ab1563d9265eb4cb53e899c3cb534cbe1764bc8449b6ca34d8932dc5196edb34ce709)))))
(br 141
(br 112 (k 6 13 0x574cd599365e95b1910319c33a8d9e3faac5595b0f0fe5597aa107f55942b7133559429f28e8c94f65d3f9b89922d0953e1e06f814fef251c98a8f0fb7a4685a3e97) (br 102 (k 4 8 0x4c96f192632343c790be56d334f93387aacd3) (br 132 (k 7 15 0x2736547ca93642f6cabaadaa2abb6115baea8a56e146c933552c23651fa5aea6d8c4266daaa842952c943cd3b098426a8eaa495649654b9a671091af4b52b4b74395616a872dcab28d362b4e6a11b22f6ca3263e3f4ad99cc4324a17e9455e9355693f515358e8a0bf4ad474962b4bd475452a8fd264ad474be34cb50abb28ca973e867bf51d2b4e721) (k 7 15 0x13748c4fd2c5d59c8ca54a30d963d03aca3e4ccd947e42a58b50b48d1b47d5b4fd4a8bd51cc44fe9e585315e67614f9193f9b9fcad93c509569f33d0e2dd4f63c9f33d0f2589734cb512553d3f3f89e4f99e872a8ab48d0f34cbe16aa130531348b733c3fa962799e873992316a8bc856719e879b233d0fa3d2c3090260a629528d371d))))
(br 85
(br 153 (br 102 (k 5 9 0x690fa46b044e54e6b96e9926a9ea429ca62556ea810a34f95e4aaa48ca4695a2e79) (k 7 15 0x152444fab096728d3d52c5f4be8a48d115841fcc254a0745aca4255d3fa7abc3c92a438519145f57cc4aca5e263174bd214967a22e90a4b3d3691743c22c85fa28ca95e8792655b0910f17c671b44aaa5a643ca93997d4d523445462552128d5ed721e819214f42521c793f88733c9f5184d2355ee1)) (br 133 (k 5 11 0x1373f4e691abc70a76669faa315e8b94649cfc14288d155d55c97c84fd6b94e4859ad3) (br 173 (k 6 11 0x19e9fa8c338ee4393f4b111325463073f9daa65bd87117aa8c74b91abc97897c2541574b55193b5157d5be470f2126684967e97a475319b2b52d5e2bc5f43dae4bd2b3354ed3) (br 178 (k 7 13 0x971fd7312b87a6e9f94b8ba8cb30d75dcaf45e56d310f4de964dd7b51a7eb9b6c90a124fe3aa5a3234ca32ea60abccf8b8d72bccf95d4c9b8a32bd3f8ea328bcec669ae29f8b24d45878a3b788793e972dea3a5909474cd35d0f6991760c7edbc5199a7f57c8c426464c62e28b3f45e3a2be322be5703) (br 158 (k 7 13 0x16f53caf31f3f0fe57cdd2f121698cd4c54587a7e43eaf2b1453f52169dac9fa1eb5b6c6b8fd61d5e53e1f2313f43f5627d0f55c548bf0628caf4fd0fb789f43cae43d2667d2c2dd9a48d2b70a121fd6f29d363063fcdd4d57c0c57c7353e96578aea8cb328a49c8e1f3b) (k 7 13 0x1176bd2d2b2bd0f40c9b91d26f1743c8ec469652ee6b589fa5e2ce1ea0d2db629b2121266ab31119f172971d95849aa6c194e3fcfcaf55c59c3e7653ca2a7c669467f0430aca3b7b0eaf28a9ca427eb4c9c9fa9dd2ca597dae95249a8ab7c3e464d55d2b52b1315e4a33ec744f94ecd3846da6c8ba5684abe0751))))))
(br 155
(br 43 (k 6 12 0x19a70c8d2b42d5310c9d99a1bcdb256cf27ec6b7a8c1c2a32cc736796e4f8b354c734bd2c574bd4f61214f174bd234adc266c0c9da966d93e5192f81c3c3fa1ed3) (br 50 (k 6 11 0x4b92325cb54399225d3e4851767c2448cd3ad99e1a6635ad3f9e90fa3c742cd234ba06999034ce1ee10814b96e2dd1a3c9a6cd) (br 94 (k 0 0 0x0) (br 36 (k 5 8 0x16f231e49da3ac92d42dcdb8791a5a895649ccd3) (br 29 (k 5 12 0x40c6348cd319251d0352d6e43a761bc876d8a336d5367887b3e66859a673) (br 22 (k 6 14 0x206c933d3b4c45092ee12471d334d31214bc6b3356e318f616f332650e9d9334fe16334876d8c921298a3ab5679a673) (br 15 (k 6 13 0x43c579c333334324b557a67230e15799b0334c2bc7f43d4fa3abe16f4b43d039790f9d9334fe1621db61e4c92d59e42da673) (k 7 12 0x142af22d0f13d4855e4390f7099b330c93849f55d5e33667230c9579324652b43dc266c0c4c99ad31924bca5a669943a762669fb84c98590f2bd4727a9099b330874b19b0342d6e284971bc876d90b4451d4645ad83a587d9da670f679cc284c957a1e3f8e19999a4e4fd55c66cce462bccd8189b335a609770932874ec709930b0af384cd42ede3eab2b723a43b6c46a324ed3387b3ce611))))))))
(br 162
(br 57
(k 6 9 0x17d3f55d19a26542664c6abb41468db2dd2f1910e84851912cf57ad44994b56d334ed9e25cb36d8a124d6f0f10e49a16d3)
(br 43 (k 6 14 0x1211423f946819765b8f246c8c91a429ac64498cd51a0691c3cb52124c99ad3206ab98253976a0893284c129e1e6996a81) (br 36 (k 4 8 0x386322bcbb29d028d11a2248d328f30f2d4d3) (br 29 (k 6 13 0x1328d328de57c649a90216e819bc7f27d2f152819195e9714e468f235d1d0f309384cd32c3cb51025395ed3) (br 22 (k 6 10 0x40952651fa40909384549328191a845d982548fd4091a66c6428c8d334ca2dc814b8812bca950c3c2bd3140ad4468fa35c6926d0933532d3) (br 15 (k 6 9 0x224a913254c647923a70a12a109f549665396f0f2d47e8da4748d8c92e87870a1eaf2a6465aa044249b33532d3) (br 8 (k 6 15 0x4844d9c26693d90a3b0f2b64e4fd44509aab3a9ec8c2a8d29aa428e9c266c640fe34936bd50946599525391a8e99ad32d42bc9f264c12eca91e4a19193d48632304af29e1e5a9a681) (br 1 (k 6 13 0x484549091b51d385423c87f1f5595bd1b231ae9aa4234a3a305c266c6425e127099b0f212b510e3e9365381fd7aa12a4a36b99ad30a11e470a36463f51d236322bca740d3324e1e5a9a681) (k 7 14 0x484549124750917a8eb8542284f2334e14751b232769aa4234a3a305c266c64668cd99871484cd9e921a88d72dd23384cdb78cd1f44d99aa9c5c3c132848d24daf542519665494ed31198ea12b502eb5acad5541284549e43855e5d9175ba36463f49ec7457a35218c85799aa91f46724c53dbe1e69867abd6a81)))))))))
(br 94
(k 0 0 0x0)
(br 169 (br 50 (k 5 9 0xa743c74d7384cd0d7384cd476324756a649a673) (br 43 (k 5 9 0x16e6b99f4b1fc709ae66c0c23a4dad6968c992819cc8ea12669aed3) (br 36 (k 4 6 0x791bc57ad451a1257b245ac8cd3) (br 29 (k 6 11 0x282730e6819fa9716c6f1ae989c2669e457a3a84ad45b9462a4a3578679ce3a2149584b245696b23132d3) (br 22 (k 5 8 0x2844cc8c3f646a0a5c40d5ec92d44cc8d8c9092bd1d5a895ced314251d649cc4da6284932d3) (br 15 (k 6 10 0xcd132a11418ca343f6329715e8ead43f46357936c934c29caf8c919469194b8972a4af91891a06af648af5a93126cd7335a681) (k 7 14 0x13b384cd1b65b932a11418ca3452cfd40e32970a18494b8e8cf57ad4495194ae7644519989118493f8eb242650e468f685926d312e3f952539a614e878ea7652c6f2352325cd36b837a844aad41b4fd5094e54936c923499a06cf57879285c266a048e9ae10ec92353b33d5e7099a484c185ba849ea094f1909984a3a33d5eb50a35790e84a3ac912685b4ce611))))))) (k 6 14 0xcf4ec9f1426093edbb1897a7a57936a753e064991199c3c4ecaf7ea3b190b6a7b31475363e93308739d8c6340d5ec916e4393340d5eb515e8e932d3)))))))))
(br 108
(br 86
(br 107 (k 4 7 0x4f8f62851ac711b2343ca9) (br 99 (k 5 9 0x1394f9324d9224b5494e51152cec2dd225b5513f54a09c691fd37310a391a668d97f09) (br 141 (k 6 13 0x5b926919592dd2314edb24ca5952bdb5523310a198a94a0a624c64a496f626cafc3eda285fb09131a5ace6d94615250ace8fc95214e5315f91a8785fc9646e1) (br 106 (k 6 13 0x13325a99a82a6a929ea4a90abc9d942a0a929ea42a51215792da597654c939f8932bd232961e99cc49fa66575654856d87a06e107f2dd035f92150531496461335b9c3555b61e4951126d6b09) (k 7 15 0x121212b51c29d95ebf1254852343dc24952b4bc9f45c99c8e1255d0f9d94b4cd0f2969d9b66794a469ce6228c45d2d3343c43dc252d3398899294cf84a76731694b4cd0f16e6d99e25c792d5324694a731d8bf43c3c97e5a91a7324cdd3f26e27e99a0687cddc24de7665)))))
(br 146
(br 80
(br 106 (k 5 9 0x15e70a627d0fb7d5346053b5655e9889519475708fa4d1c12a541a2a769887b2d) (br 99 (k 6 10 0xbf29d0b10699a7c0fabf29dc2930c19794690a644d93e7e9265394660a16db09e474af69a82488e126c914291d2449b484cab7) (br 141 (k 6 10 0x5f9d428ca92fdc24d8e136df434e1298922708e11ed34304bbaca9aa4854976bf564a336ef221ca32fcc138473adc752d) (br 57 (k 6 12 0x424d73849092f57e96424d781a67531c2425951d54da9dbc57d6e3aa2e43a76858874cdc24253b4b51d4c9b73713d4753223a9999475708a340db745) (k 7 15 0x10e7ec253b474a59a69996ee11c215248cb53d3f50919e4caf29ec748ea7ae1a289ea3a849fa2fd1d2a5c345be83f68ae1b78fd5f6c2384c14854123a9da1337a999428b0b2dc5faa4fd5787d26cfd8483f7235316abca7b458e8af11657946bf709ae81)))))
(br 50 (k 6 12 0x5496a7d13460cb53d3f45a9a67ec24b70a92d70288c7423a9723a4db4ca74c9521fa9ea3aa95f982e10a94c8d326d6e6099ed7) (br 74 (k 6 9 0x5f9825a8a92d4fd98a6c34cbf6a93e67abc2d5363ea7a699fb090a32a57e9188746c9369b846793ed7) (br 44 (k 4 9 0x1a6579368ead48538442b0491) (br 38 (k 4 10 0x35d1d384fa6aaa49113657952b531cc1) (br 32 (k 5 11 0x2d42056e47496cc41eb855210e4db4ca32a52d2bd32608858dd3f1e56a7d) (br 26 (k 4 7 0x84a3a70de470d245a9aa63cc44c96a89) (k 6 15 0xd51b48ea5ab50b728caf34d0b26d6a4291b2052225cd34b4c92d55263851936598f2e160870a1654a5d411e52d1463ca828895e48a5a28b4d327d1526a912225a63c90a1f57e6491d5a98229))))))))
(br 152
(br 99 (k 5 8 0x2345bb4c972448ea7a27ebe2975f5b8b7bd8b724da62fca32476f4ed3d47dfaa1) (br 106 (k 7 15 0x2bd093094170a2248a542a4bb3252a352d44f4a4cb4c94a96a4114a849c226ca92bc57b852a4d069cb4c91c28d4a96a5912a1e8d24291a448a24895d23490cf5922949b2345d4856a7d0bb2cc48d5f2d3252a4290944857b252225e4aaaaaf26d5271046adca926ef60f47dd287d2949baf9c217e3091699c8d2b21c5fc7c5fc6dfaa1) (br 141 (k 6 12 0xb711a69946a92ec8bafcb525aa6b2452992489645292270a544b51d649c4244d33869a3ea5a2954507c2d7ea3aa1) (br 159 (k 0 0 0x0) (br 162 (k 3 4 0x13315f8ba2273) (br 36 (k 4 9 0xc911a6496a7ecdc5a9936116a469925925471) (br 29 (k 6 13 0x504d32fc145925a92d3f52a2d46a272429fa7d208af2d49b3722e485174cd239bdbc54d84192a52d4e6b0964a5ae6aa8a92d66e2d7324dec2890999cd9271) (k 7 13 0xafa83b50fa3892a29ca5eaccf60c96d9533dacdcafa82aa8712549692db2a96a8a67b59be2ca0911a5a661f485294b5254712866f991a681a8247ccfa5a662669c8ba429fa7d0fd50922549c4a6a5a959b8b4a6a428fa2e4851748e6f6f282af88bd355d3f66f61))))))))
(br 80
(br 176 (k 6 14 0x1574fd33276aca9e2773d56541515c210f396b9575160a283334ed2f4ae131716aa093d9ca0b1f12b8492f82c3c9d9c28fa565554d516129cc6c425459e91b21) (br 158 (k 7 13 0x4ad1d4848791784a767094f4ed1d43d2139cdc43d1f849c26bdbc474e14266e6523a6ba8235e4226f1d47dc223a99a468fb8521506fa42495a125fa3ee135ede8111d32884996424a9820459c9327e995c2528e130521398a52552140d14296be475414256e2dc93698d7515097e91f4cd2f273232731d70b1c24695a3efd709234ad2f4b68a2be42d5) (br 188 (k 6 13 0xf496a8a214c18d91d4258e7d20aa292d1692d63a9631d4635095a5afd1c4b52663aa0a7684994d5171644d796a82849455f4d74264355) (br 194 (k 5 9 0x2fb1b23abecdd4513b8ea5aa2b1c47e3a70a12653541fb2347d1b9ca12536425165b55) (br 200 (k 4 7 0xaab5ce111b48d1f45dfb0933a4dccb1d) (br 206 (k 5 10 0x686468dce5815c4a2c84e14249bafab7aa6385098d90f4251d638a3ab31d424ca515ab49) (k 7 13 0x4752d3ec6c515bd634fd3ed4c474e1424709fb4f3e8859f43edcce7371414258d3f52d23eadab31d3eb1c8da54236a9ab35b47e3a9699496b547ea362ba9dc8d1f46e72141aeb1b23246fd46e8a2368fbf55d535458486b8da84df44e68aa6a364251571159a2c8463b5e5b551234766e4754d4b63625a8ea127d639aa48d1b3552a15d91a3e8dce4b89af2d12da29af21426aba9)))))))
(br 158
(br 74
(k 5 8 0x11f1826497e5da041c62e90a134521e848ce9f4478bcdc2474f5655e26e7645d212fdc2d5)
(br 56
(br 96 (k 2 3 0xaf2cc85) (br 84 (k 2 3 0xb0d151d) (k 5 15 0x4149f425454ed1d28cb30974850263abcfa15e7d6a8ca9921491)))
(br 50 (k 5 13 0xf2459a6b328c9b1c26ba8a408a2b72ec47dc26b840d44895c5378eaa45491291354c91c2c1) (br 38 (k 4 8 0x474d50896996e70a9491112b0a8a6aaa4c1) (br 32 (br 62 (k 5 15 0x5b94653b1caf51443d6e59946579cc5294e813546aa148924448a82b0aa484a3a90b2439992c1) (k 4 8 0x63906829054752d40a94c93546d)) (br 26 (k 5 11 0x1210c25f90a54922608d564de448982649ab490d320d8e4145120cbb409aa489525f99289) (br 20 (k 5 9 0x304bf0c13e921306f223aab375142bcfa429613854a60b1cd5) (k 7 15 0x264d53f4852a45f9fac12766bcb4385330532445d1f2fd02308b72ccbf43cf29090a6099254d84708a260922649ab490439c2d320c97579665d9aa4897e0e6a5214d554992891aa32461b0952294d5244a9325121d))))))))
(br 74 (br 176 (k 3 6 0x139242bea12a69fb55) (br 182 (k 5 11 0x6129e8b29e7d2659528a82a436b2d4c8d050923e87d2517) (k 7 15 0xe142435e5a7ea2496afa7ef049d8d215f2d5f4fda2922205ae48539534fd70a1271282c6a5a84d2488a424897d529ae70a124b693a91214e5c26ba12304914b509a4e74aa9c26ba13910e135efaa69fa35e5a4b69385))) (k 4 12 0x2bc41604a5185610af8eb84d5244bf324b5)))))))
(br 103
(br 141
(br 142 (k 5 8 0xb35e4a9889329492eef255acaa1169ceb5e3271659969bcc9531) (br 112 (k 6 13 0x1121c8ea4c519268da46845a4d3928d7e5ba8499206449be4c4894284a604fdb288ca448526ab45081fd4539946bf928bf56a0aa9026aca8bab6f28f8ad43cfac1) (br 132 (k 6 13 0x99bf4aa8f2b2b1a7d5a97a648e3311215a97e684596359325152c696a268da2a4b724d7aa10bf0e6f21e4ab242b528512ad) (br 152 (k 7 15 0x26c26edfb50964deac25a9e9d937a10ea45d138315a2ad6b8d0a1327022acd57ea76d693779089568aea45aa649765ad943f6b226d4690ccc5697354ca59168fc0ca348aca9997c448db3ab063f71a1126a96afdbc89bb2921999a45485fd95792255a235925544a9123abf4d55a9cc4891f3a91f26d122d4bd2b71a47ef2136bf26b5936eca999f48c8ad5f92a649aa2556a5085324cbf4da6687) (k 4 6 0x217532ca3a912a321e4a956c190f33)))))
(br 106
(br 132 (k 4 7 0x97a42b509f22e0649976bf1214ce630f) (br 112 (k 5 12 0x1054648c97e8b1fc92a2e8c84693250c64ab99aa22ae427eabc4ce6290a330f23303) (br 107 (k 6 12 0x578fe1e606a10bd2a4b7458fe2a60615a7920d7657c645092a4884cacd522856e2855e56c3c9995eab0bb45e96a9a1705) (br 77 (k 4 6 0x5496e8b1fc98aec82942af) (br 87 (k 7 15 0x484fd1fa5dccd5324a8cc0c2ac8d20c6b2cd2a4b43d5f5355355d0c2908eabca3542494fb450235054448359a547da2db45aa0a48525a2d8c4b57d5355d4f47d508a1488a15495b5916654519134fd2ee661fb33a98854d4a92ee573110b5089521d1a5a9573b) (k 4 7 0x20e770f1fd2b54c549fb33))))))
(br 85
(br 86 (k 7 14 0x1334bd174ac8bd4d3712b42d25bbb164850b494e625b84a5a564cd4b42d194bd2b3270f70d6470d3c4652b70aa73b135384fd5197e22f3d3cc243c9822d8fe4ce1e9b2761e49599a721cc6711c5727d46d7) (br 96 (k 4 5 0x8e9f4590b3190a357a0643e3aa1) (br 90 (k 4 7 0x255194ec4a9920f27d25523312ca7ec7509) (k 7 15 0x42a669cc950343cae91b19474444a6cad2d546aac2af28eada1be57a071725b0f26e8289b1d9e92b4bc9994681a9f174251d4466237c25b3d51d2caf40c4f52b33929312351d35caf8caa4968a38e91d1fd0f4d88e9226d1643594685206829f55e0da8ea8612c9))))
(br 155
(br 87 (br 36 (k 4 8 0x8318ca30c92d49a10b2e304c92d50b7e8c673) (k 7 15 0x98e0d3b3f50b18342eaa10931426d67eccd63266b188c60aaa7ed4c20a87ab499212b5304c9aa8164c5faa314251ac6a9a166325e2cc8b0c63d9177b45e96adaa6262fd2429edac64a5a92a1f5599a16731634ed0b41ae6a9896a4b553f6661935502c213f5462d4c12a4c9398b44a946a98c616ba385e25ccc6fd4d3b42ce63b)) (k 7 15 0xa196a4b6360d530831f55a5a8c92fcb72a24cd4b1bcdf26912ad2666fad4e64cd3b52d0f2b89143cc4b794badaa61466fab573146879be81958fd54667090951f5464f8c11fd2f4ad0b46495a670f2fd5a4c90f5492545d1937d0f19542e113d27b0eab8fe6f8b387831a8d871fd0f37ce71d))
(br 162
(br 57 (k 5 13 0x8e8af8ca344da3a84afc8ec145392a43a3244a129da3a57ad45aa64e1232388fac1) (k 7 14 0x17e3c91aa92449925435d2a928fac1050d555e84ad452d7e25b3d25a40d7f251514f5ae3493719548bb24a9eb5c416329ec75095e8a11338c91996a0a87b5ce160979544bb4256a6523a57a1e3ca0a5f8655a8b52353270854dae709947d609095e8ec3c952849c235ce16096a2d5024908ca1ed71a4e14249b54850a0a87b5ce14758223282a1ed7475095e96a57))
(br 169 (br 50 (k 4 8 0x2325f94281b844194282b5c64c251d) (br 43 (k 5 11 0x13355d031525ec1426ce121cdf425465ba84c90a184ad4bf) (br 36 (k 5 12 0x1cd1aad2549915a790d756c145792a82aa4bd2128ead492a324ab2447606bf) (br 29 (k 5 10 0x1ae8e8f260c14bd15a4c9825ea3498a768ea12c909198a762b61237e3ab5206bf) (br 22 (k 5 9 0x1531915a5395260c1448a124aa62c9212b52fc609094756a485920c99eafa7ecce3240d7e73) (k 7 14 0x48cc53b242a0c251d26284a168ea42c90fda5a064ecd7386671908ba5a16386670529647d1781afc9e8ea29c378f253ab4992a490a86321be3e9c26bab4a715ea93060a4ec3e92331123096483f662af15f3b143095a9034ed7e8127a284a98c8a79aead29cc12a60a4ed096489dabc64aa2a0c256a5f83cab4384d756c14a923a84b2457a7684a3ab52fce61f)))))) (k 5 10 0x425035fa32a925499302b68fa2347d9883ea8612c90d7386329ea4a3eb043f66250a12b5)))))))
(br 133
(br 102
(br 140
(br 89
(k 5 9 0xf2aa89fb59762bc6e2294f29ccc34e5a908af27e6627e36a7)
(br 143 (k 4 12 0x4f5350c72e4434b946cdb0e41cfd1b4b523) (br 107 (k 5 7 0x2bd06698b955ccc99c842ae664ce2e2dca52ada72d) (br 170 (k 7 13 0x891614c984791447111291097a9cc244af2e113b638ca55d443889922642486c2157334fd3b48dc22acc7a89ac8d98e2b556132611e4511c430912bcb843091291544b22322e6f9322944aabca9308c744976350df45d223c9323097647) (br 35 (k 4 9 0x2ec99b2abcad6ae8ad4ca2e2673a6b) (br 188 (k 6 14 0x6141cab42930a411224f9345499457a245756958432d16668da7e51676908992265a2b66a590ca4495a2443065a908899adb585194ad2c88c37d062bcbb6983a96470ab55635) (br 139 (k 2 2 0x26721) (br 111 (k 3 5 0x91aac7331d1b) (k 5 15 0x27d4ae1b2e3ca7e1b85333267950af99d756b11499933aead66123699b2aa7ad699)))))))))
(k 7 14 0x6a932a6b4cab242b889dd8ea32d1c244aa3390bb37cc791a6e4b4224b337b1b214d5a612120af27d55cf469a3e34d2f47e7a55a23614144f48328cb396899a7b2d29d5609439134bb224794f41287226a7aab91935535211334e52f5448990a6b5582ab491ad25585ad234c97a5bb4c2253d4fd328b9769716648ceaab969374b66a236a7de5594cd71535214d591614b5d860ab9))
(br 112
(br 140 (k 7 13 0x2468bcf53b4dc234638e65d306ba14e44a14df5697b330ad574bd999379ed5d1f13d576664f66e4f63f3f0ad2f49a448c2b286ba3ec9a5da537e7b2123e2855614a8d599725053357444c94995697b1b) (br 130 (k 6 11 0x15e6095a5cccc4ce7aa49499cc8ca0a732f0a95be8a9c89caaaaf5be672b137a0a4699a731b23695a5f1f0ab46d5a6a9825157321) (br 144 (k 5 7 0x9aad2e5254f4569729ec8c5297a1327f22572d3) (k 7 13 0x12e6fc8c20e6e31da71747c699be36ca32833dab84be8ad3bd855e8b2334eea25eb3d16de17991abeaad1431e8ad3b1856549afa6ebeaab45ae9230a3bc8c23ad053b0871e6b24a9b7378d89e93dbca932315230b1abcd546d5791d6b29ecde67250df0bd69c5c2f66f251be639272347e7a24a99a5e958b391a3f3d3a8569a737055abd3f9b9a72b46d1fb29492b6a339))))
(br 107
(br 105 (k 6 14 0x44cf51912a8caac5709325e7a38a32c712a4b93d28248cb551485334c897a65262146d31c975296eb91566387f2ec935ca849eaaea892a9ca5aa927a4bd054857237d4f07f2f5592f1fd8ebd) (br 130 (k 6 14 0x2cc2468cd153948532a7a83632822bd322bcff5745c908a55449991a2ec728a4bd1fa09453f6d6466ba8baec4f5354864631cab51e5a9da2e8fa32df) (k 7 14 0xc736c36d8e5c8df2bc97a7a909b6c715ed596a84909fa9c873354c796a5c4ad2d6faae4b8969e46b6395eab1454e521ab8a0a8b635459355c979b7394858e2436355d4f4957631d4518f2d14253e7aaac85be2e4d531c8d15e63aae67230508dec3957339e89eccd0ea894728e8ba673d96856d04a7a4a8b9bf3d4d52d2c733908b798e5dccd21979b719)))
(br 92
(br 157
(k 6 11 0xa79fa99c146fa825e54137e572d4f52f167416f2b08fd59e7b1706fcb5768d9fa99c94978b39eada5e95b191418da7f1f)
(br 172 (k 7 14 0x1331772545c3a976df06fa6f794cd49968a4cb545a08ab1d54d9a94f8286d99379929644b96e6393e57c872ad053f8c941512325053a9f42bc9f99891305219293da0acc0caceb1379464d52d6319265d8c325969336357b5a46aa676355c929ab45137609aa9aac33f9e836de44d4f69aa1) (br 177 (br 162 (k 6 15 0x41426afa4b4da2a4df5ea9a7ea8453d41908bb3f64a8dd9c41461b78b0c851b48c9528d2f414a7cf5252252e549be7d) (k 3 7 0xa0c85514f5333f53f)) (br 182 (k 6 14 0x97c842ee831b23f3f105909b615669dbc27e932250e4a94697a7a971b6df3e89a98ea7b46bbb4c9fe4cafd4ece25c731a66395f6f64c7eaed6745) (br 187 (k 4 11 0x12534d61979b6ba92d9ea6a5256182a3345) (br 192 (k 5 14 0x97c853746d514fc10560b62ce9ab79112bcc951996ac22c3215d52f153055ea9a415fb45) (br 197 (k 6 15 0x11b236a924b6f1a6bb232df2c2242a8cf561464355e47eaccb09be7d398a925eb3dbc44a5cb32ef561b47d3f58248d19415b620b79584b345) (k 7 13 0x37d2f0e64b84b8ff6f27f666f9674f576870fa484bb5089927d66af0db50905b3a6c9f9334fd1b54899c14a6c84dbb791b4cc75225be4f54d2b5774f16190a3699a7e4143697a37e7a5d9faa125a5aa8282d9cc9921b79be549f42cac263ace8b9f090de5254665aa697a7e92f36c7e95a54c169f95))))))))
(br 87
(br 162 (k 7 13 0xfaab2c2a49614867a27a6b27b552ce32a513237c6155896c14954bc39b1ab0cf5211be908c244aac90b1d4aa114246642536ea82ad491a4a8c9424a97512335cbc8cc1556a915682ab2ba8b314e399ad2e56575484489fedec0892cf505ae859a5482a855216576d5) (k 7 15 0x3069ba8c96c149ca7eadcbc5d9be4652f4b52599cf42730527e9ccf490b24b7a99234152f9b96f177333f53f6a8496aa52ccd214fd574f0d52ae429792f9de04a793b9c89bcedfa4de5b771214fea69ca6e5e5566a9574e53f9ddb44e521a98c392f539dade4ccfd4fc495073b6a98f630c9a9a6e4dcbb5b93e4fcfd6a9334fd215588cd4c9f073998c651919a993fdab32b0aac82956c724ad54de7759))
(br 82 (br 167 (k 4 7 0x5e9faa1524ae97b192433d1be8da6f3b) (br 172 (k 5 10 0x96a2282d25610a15562e91cf445e5aaea7b192929ea6a9ba5a97a568894145c54cce333b) (br 177 (k 5 11 0xc7232b3c6d2d35411296a86aac2af2b6911a49219e89ecfd5f27e3345) (br 182 (k 5 8 0x4df06a325b0559d2f4f444a92b083ede5672ce7a2426da7b3f27e3345) (br 187 (k 4 7 0x14e5dd7d7f2664f555a2cbc8db7d1f) (k 7 13 0xdf4bc4f5be4fa5e25ea15e44fc653de3a1c3795f2f93354dbe4fb669b14188aa250692bc847e0a97a8495b08bd4b632256df47e7b3b2424452da492a136b0d167a5689f2cd2f8ca3f9f2422549baa9116ce925763225e82a8579222ad20b494667795111aaa329e8d0b6ac6aa3552c2a88eb852c3792c290a5e91cf49fabe4fc668b8b096a729dd5497a77495095d8c92f4655b81)))))) (k 6 14 0x559aa64d64324b560eaa8f92db3a5429ea4a84952b63695a3e15b1b5463299c141be4fa4aab61d4f99cf464a8d37)))))))
(br 93
(br 141
(k 7 15 0x5ca128e8a52e542aa935b3c8c48d36548bf7ec5c8e99ab714f8c9171cc2c88e35966879d8a14963a17e6f9646fc8c5f9bf1718c9f1034f9bea11beb35c8bf53d1766d1d3108737e46232849fa9ac8c4c9bf835dc9a90e66dcd3e53d8f4fd6e27e2e37cb7334d36be8f3308728c4b4ce7627cc6bb93b40ca7b368e17e82ace5196699ced774996f1f)
(br 99
(br 153 (k 5 9 0x12f2e632a8a4c2e632a896a4186fa951a7b1052354a66a125ca7c66a12b7) (k 7 14 0xad416628c9724c51d2e4a79bed71325fb367b230b935c5c9af23a8cbc4994653cd791c5c1fb4f26cabb5e4651af6598b724d2f2de336727ea1323b1c7c35e5e64e2eaf9094744993eb923ecd17250b5e475b14a5f91a5e9aa12ea511f2ccdf5299a8d264bd3d8b320d732f65e1bf231cc2347925d4a5ea8e2e0e288942a5354bd498389bea2c8d7314a415729328d3f3b))
(br 106
(br 145 (k 6 11 0x49a6cb52b43da5c7f1dcab84c9fd1f4bd263da2ed7132495091148b11a993187b25abc2052a328e2424f264adc9d8be6695e848b94c9169f) (br 129 (k 5 9 0x26695a3f470cd35e5a84a4a99c5c47d0e3193f2f1aeb7) (k 7 14 0x2dcb1adec1a7ab9cbc23e4fd2d26b189f1fd674717397ad6af94ba393f5b12b439265bb4c25f2b69c5c53ca72d65aa2a7e4f64a95a122125ad44b18d66bd6e224fd095953d3f62e3f4b1cfe3f3b2768b89f13e44a346541414d094f95e5bb24b5a59174bd4b2d81ec938ca5690a4a8d325052d6e645d3f4bcb715c5f27e4999caf1fc49b5d0608757a9e49d1d772aa599272f0b94c55e97c5da733)))
(br 92
(br 79 (k 6 10 0x13109549a851f28c50a0ab356c8ba5e6497e50c0c47ca145859a5ca14c9be27aa1a2c8c41521255425dd9114298d759333) (br 100 (k 6 13 0x30645d1fbbb36af8961865e204610e6df9da1c47dbe308a18b98c4b94225e767b2763f57e4ba4c5063e599422cc8bd3d31426de47cb328459a3e84dbf4f23) (k 7 15 0xd71dc9710241afc5f9163b88334dbe1fcdf4c98c256469da2e25c6717c7737c91afd4a7b22e07140a6a91b4c9720dae08eb5246830fe978f841d45050da612c8715982648b4d65a7ea5c3d10659c648ba8e37d2f91895c5d23a0a32d3414184738b88a4ec3d6fa12bf23e599fab552a1c1fa51c5d092d57e338ee1c52e6b8d31fc3fa3213c7f69a5d3293)))
(br 86
(k 0 0 0x0)
(br 57
(k 6 8 0x21c69c5c932dc34e2eaf93d979254656f4516a6491752c83a2ccc5797e2950e2fc4395e838b85fa9745499933b)
(br 64 (br 183 (k 5 12 0x2667b18c5299b230952fc971e54a6096a8722e91a341c4a15299a5aadc93212c9) (br 190 (k 4 7 0x11d14a60b5c92c244653d529825ad14cd) (br 197 (k 5 7 0x24ca3093a5ae73328eb5abe8bb4c97a67030d749851d2c9361e673b) (br 204 (k 6 10 0x465251514cd4a6696b3115d234fd5296aa111f475114a8a9224b592a326b8a5254cd2d6622954361) (br 211 (k 5 8 0x3346bc64a11433d494266a5509338f8a53589ea94c16b99b61) (br 218 (k 6 10 0x1194944692a6696b3111a4748d3f54a5aa844692a5496a112a535895465251963e4244fabd4214244a94c16b99b61) (k 7 14 0xd7255558c95d3f6629ea944f54aa12329ea4ac12d498b34266a5304b533499438b19a699a94c9334f6294a92d4cd5b9334f89b146a509552982d7334af612665a8895e5654cca92d6628c8a52a4c19ea4a24cd316f034cec23b089aa94292a624c6f24c499c66a24bc7b21c9327e7a1a699a948d324999339d9328722e649ec931429f119a8adec3c3))))))) (k 5 12 0x2246b8d284aa424297a66bd6b8d28ea12a12d44fb044a96ecd))))))))
(br 143
(br 83
(br 141 (k 5 9 0x1b62f8db3e8e657c9dabebf43cc42fcdb9da944f9535b9b64bb345fa824ba1f09) (br 99 (k 5 11 0x28d7e8ca0a27ebe2c69ea0a932cca357c9f87ced33) (br 106 (k 5 8 0x13b56c20b3b87aae93066cfe77530de19b3b87cccdb) (k 6 15 0x414282b74be06bf57c4ed2fb19466d91d25ce143e062af1950440e629d9c355485094155fa9a6620b534cf1654cdb4cefa40cdb4cede81))))
(br 68
(br 141 (br 109 (k 4 7 0x324b316a871fcdf31c498e1a9a06bf) (k 6 15 0x14b41464845cc4e14ce322fc5fc3cc917f199da0a9aa4c632128294b43d059d9bc438ff770e6278feb19475f1c266d1c146bf26b0f465059d88c94264acf3b416ee4968e9f)) (br 106 (k 6 13 0x8b9578489b334d74ae5a4ed17297534ae7e9716a6b99a70a130309b2447f4389d9fc674f92733066cec6f1f4994253e19c734996a2466f24d2e4257f0f0bf4bd268b8bf3d8bf4f9b6c7) (br 99 (k 6 11 0xa52f6466308d2fd4a709327b296232466c6bf28e762fea62fca391a5e932c6218a64ed2f499464650f998bed8d791c45c96c2df0c5e9439991a7c24d6a5c8a12a691a949f2b57edb) (br 92 (br 100 (k 6 12 0x9f2bcdf0b51f6a2909233129a7ee0454d3398ddc928dba7db4319261c56f586636321e296669fcec45c7d2d6a298ac31d) (k 7 15 0x19427ca332afc84a5e91df43f64648efa972968184d5f52f5f1b647535484ca48d4736efb0f05193e57c5d9b19ca924d062649f24d2e4d52f4ed1737d7f19091a64bd4ad034b92127c932957e2653524c18c9f204fd24ca5a8ae290df5072d2ba5749987a5a9084cabe670508737d4a4995e4b932b5)) (k 7 15 0x6dafabf0bf529c26dc655f2670514a66851afd522bd922956a2fcb50711bca95291a21dc2af15e2bd6ac9a998324d034cc5f9922067b48cc1a1d5f53d38cd2b4b515e5ab273240c9358d3312e5797e64d4f1611948d5ea533466a12ad2d4c9be8918f64cabcb5326de81)))))
(br 58
(br 73 (k 6 14 0x25cbf16a811464593e5f96f48e1eb9091bf4e1509414b64a4d4e15cb1c1669f19c732d4bf879094b98ed51362333b52972849c29a905c784b90f3bc194b5fd4f59d3ebb94f424e16d8b953e8f1b) (br 141 (k 3 6 0x439c251a12db1b69f) (k 6 15 0x319326d93eb7a042f64637a5e26cb34fcbf6d89b2bca34ccbd38470e053f438a120d054fae409e5f9bc1bd5e270fc4b15e460f6af2fcc62bc974ce5e15ec5c8d3e439b6d513e27db6c7)))
(br 53
(br 141 (k 6 11 0x4ce0a5fa1ee14249aaee549b64ecfd4d4a9528ad244a53044aa628cd948ca6292934612a5c24ed5336e1293) (k 7 15 0x568bd2e5fa4c51a662fca3a99534985fd4c6ba4efa1472343c93b7a0425cb735e965f89e4095c49851d4c7f40994ab8e1424cd2fe061c323879b643e7624697a7c7b14287adc87998424d7a5a1e9da5c671cd3349b540c15097a519634654a5a9673b45cb70d7a5a13530b7a5a1f330a52d726a9b6d26c7))
(br 48
(br 73
(br 141 (br 163 (k 1 1 0x13b) (k 6 15 0xbf3250f466764ed093868282e4c5f8bacfaeab3a4282de52b2a44657e4aa7d771c254b6c2fea6b7)) (br 99 (k 6 15 0x1212fcdb0b72d4f22e4a14653150533828a52e4e14257e5988bd2e422949927ca12d5b7930ca20a5fbf5420d1333f60a4257e22f4b9094b54db77916f11) (br 106 (k 5 12 0x7313c9daa66d8e6999fc2c69f2cd674fe765ba5e1fa84d2ea655e464265697) (k 6 15 0xbf2045f8b52964f55d4b60ac3ade5fbf4c39ae8ca5e95c852e3f8b52a52b4ec7f9f8db4acc09052cd83b0cec5f92b23878c3a467f1cc82c3e66b9))))
(br 141 (k 4 7 0xb3d7d0517f531c3474ec98a7670a12db) (br 99 (k 3 5 0x84a732336d33) (br 64 (k 3 5 0x298e631a5440d7265) (br 106 (k 5 10 0x43c9daa63d90e5bccc2cd3e5a96e5f9334255e4bc8c87b6c4f4db6b99a70a1303) (br 92 (br 159 (k 4 7 0x27c2fe0695b6d3b4cd53) (br 49 (k 3 5 0x1234ec4197e64c0cdf) (k 6 15 0x9da4690a7c0ae37a0c7312d6e1ce5e3d90e6d8dc81a66598e6212064b56639934a98e655cdf4192581e045b93efd))) (k 2 3 0xdb4155f)))))))
(br 43
(br 73 (br 158 (k 6 13 0x56a0429e95bf5094b8924256f5194b4ad63ab86f324839988297a4d294fd87ae42857242932608971e427528e12dd7ac71574b98ed5) (br 168 (k 5 9 0x10232d4c18d6f51aae87a66b91574bb5436ca35ca62c7) (br 178 (k 6 11 0xc154c7e96e414bf70a131b3542dd4226c718cb1c6392d4ae9629666b9073a984b97ee126c98c26360faaaa8531639aa296c728d335c84470a3a988b72d6324a93135c813555a12f4b296c74cd724d) (k 7 14 0x2963f9615be1e99ae4429334d72606a22c712e63b5453535495c295a131b073354b55090264982246fd26c99cd4b75c8db5494b48c83266878d596a370522f2118e87b6c84afc9a14627d2c70a129716e7319240b7ca90bd2e58e5a8b9609164252e549342217ac70de8b2d496972c123a972a445946278e14ed1d4b8e66f9523912de499)))) (k 7 13 0x4cc4f946549825a95a810bdb58872f46e7e8c6212df12e5fc0d33b288710637a644ca776b13e9dbf463a885fc0cdf30e87b86d68dc55d034f992fd2066f98e7a40c4f952b31cc6326ae43850981a1e6da7610a9f246b71ec8799b5417266aae60c8d3e58d6e2de666db1c36dc298a764f90e27d371b))
(br 38
(br 73 (br 141 (br 188 (k 4 6 0x1733b2424d63292b846da433124309) (k 5 15 0x60d634cd531254e67682a829a9354faee4d5b65ba8f9321246676bb96ea3eb4a99b6a3caca9)) (br 106 (k 4 6 0x7f16a92a1252a5c5aa12c7) (br 99 (k 6 11 0x2d4a104f37c8582a4222d4b54d7e6d89c4ecdbc78a5d38b58b93e5996f9320a52d7e9093b54d4b27db65bde498a4b11) (k 6 15 0x5b92e1fcdf25cbf39d4c2fc7e96e8c952970fd2a52e4f19c73a584b96b4bb18fe0b72a69695a5e7e13c671ce6609e3b1cca591699a47a75be1eb9)))) (k 7 14 0x81a66b74ecdb17e5499a6085fadd5a8108716631a7cfa43d3f40e820e66f998bf43d2384903458db6f96ab92ae968d73347d819b69d8b71ec3721c451f6669290f2fe122356ad51094e56e11684c8d3e2de6627db6c726aa993ba38bf4156e4c53b42454b85b71b))
(br 158
(br 33
(k 6 13 0x23b47a5aee52ca38b9b69190f9d8b7999334ec40d3e5bbf48198d3f3fae44ba1e19a70c0d3321e99cecfed50669bf2d4e50f919b60f32343e66c7)
(br 28 (br 73 (k 6 15 0x810425fa3998248a5ca3a594b58eae14654d2d2b9f87399a1eb914a6083ea5cb326c835c85996e7d2f542214bd32b1c9da821ccc799a4ad5) (k 6 11 0x20636c9f4194648509318b74ecc927dfa9fae45b9cc40d4191a7627c7b4ee6692b5422d3937e46999b6c7)) (br 23 (k 7 12 0xbf2a4569828117e2952e5194b36ca358eae52d2b9f8c920e6687ae499b545b97e41966142e12f4ca174bd214835cb1c17f53408af40c878dc9deb484a06631befd4fd724cd2515e996a89f13991adcdb2fd8e7f) (br 18 (k 7 12 0x15a812f44f9b61ec871b905318c9424df7e9539fae440cdb4ccde4ee4a2bcbd4cb5419a6fcb53991a7699b1c2971956a0a5f8ad4095d116489474b17e730b7a594ba9a569da5c84aa572212599825ba84bd1053e9664d9424197ab91325e9958e1fc6724a9731daa93) (br 13 (k 7 15 0x1214b9352a54658d330bf81a1290a676b16e7093efd206634fcfeb909716e6d8df40dfab58df31a7e7f5c994919c25e9b628cbf13f5ca5cdf498999fa9fae4cb5310f3f52e33a66246c3a1f331c2b697f0336d3b3fb545b93e6d85ba85190ceb91423c90a4c9aa5e99526c7) (br 8 (k 7 14 0x6d8b721c6e484c67e9539fae441a0a5f992491944cd6e73584334e181a666da76d51234cd3e5b9b6c70a92dcbf39851d2c731577e94bb5a7e1a54a5ea5ca95cac21666096e5ea8420cfa5eae46563853e9695a769731daa93) (br 3 (k 5 9 0x8114f8184fc8d0f999b69db543d90331a7627dfa9fae418c4b1ec9f91a766d97ec7) (k 7 14 0x2dc9fafc5495a81054a56fd2452e51aae23264d2d2d36e7e256fd4fe1e21c9f2de66b914a304b32dcbd50827a5c832157228cb32dc992f4cac7098a9f4b4ad3b4b8e633a662658ed517eafa0a2a4c12b50217f0337c91a6624f8648f5a3720684a42630b7998bf92916849befd25b3f5c8a09330f0e133646c3a1f331ae5c99a70ada5fc0cdb0998787b21e6692cedaa09922cdf96a73234ec41ccd8e7f))))))))
(br 168
(br 33 (k 6 11 0x1f44652e26638a92ad4c45ac64fed51fa9f8c6518c92d5b666a425f8db2fd26b90bf37e46599266da66c7) (br 28 (k 6 11 0x7d649024cd6e4f9c2b91054ee663e9418496ad531c12e51d2d572828ccfc70c3c5accd722d47f55d3f4cdaa16ab94c58e93) (br 23 (k 6 9 0x2d4bf20d1909356d4ca99942d55a32a324a853264b53fb5456b1c4384a27ed6319217ea7e16a41ab454a54419925a89526b9) (k 7 13 0xd546455499cc5196aab44908cb555a652a6730bf4389fb58c64667e7eae46db1c98a32a494b1cc2e9213ea5ca95c8ca46465b08a5ac6976a9192e58e93262a4a320fed5568922b5493288793b3fdb443cc93fcacb6b228cd05726386c4148132465a99335050915a992d5aa1aa7eced5f12e5aa64e15c8b727cdb6384255aa4d4c651064b8fd9d8c68b93270952b90b5568ca8c9724ab545cb1d2625))))
(br 28
(br 198
(k 7 15 0x4846d8c94fae44911a7316e9d9b64f91b1b13ec7092244a12148e9f4b55c9254644f96ea1638a6b6d056aa4c36c84a66b727d72424b56a8e627d8e1cc24afa848e655d4b4cd722e4a15f58e2d5096ae4c4a95a0d2126a98e5ceb45ca366acad1149d942e47648c3e3574eb28b1a6681ae716be86da5e7f2e6de133b2ae449b0893234e64ed33639474ec9f16ea3a4e3643)
(br 208 (br 33 (k 6 12 0xa34cc3f572409ab2309fa66b946cd531f2631cb91cc4e95a22931b628c8131e463367646c96a370528d2136d2779) (k 7 15 0x24298a72a0a6a96ade2b5353f52d99e4c6390a9c9be398959989c8ba672b444609226394631c813552e1fb4b27909db8ad4b51d3f7022d4e6204736f95222f3126ae135d09b792199de42d5096aa36639214fd35505725055f17a70a129dafc99a768dc14a348496b6ccdbca5e7f)) (br 218 (br 33 (k 6 12 0x36c5257263c8c2cdb636c8131e47791b6136b9284952b7264b4fd2b75a06a568889f89ba5a66b91b6d527684c6c39b1ef293) (k 7 13 0x26d728c8bd475422dd2a3555b9318e42a726f8e625666271724a95b2b44429673a994b4fcb0c3d7252d3b36d8e414c76a9314253b8d884c8d1b36ede4152199de44752a3e92d2f51d5091b31d5a4852d425334fd72256a4aa6a0a7699a7eb919a909b6d509f36dc298a7684c6c5babe4fb1ef27f)) (br 33 (k 7 13 0x2dc66a7cdb2de4098f2309fa66b91b71b2125ab5498b1f2652d232fc4e95a229326695a7640cb328cc76d8a3204c79193337cc746c8ba4663a36bf2126ba8c8bc846f98ed194659b6d277914d52ef2266e19fdaa2e7162e6fa1fc8bae4651cc5ca06de48d634ed33638b751d3b36c9daee5b8b9a3a4e37c9) (br 63 (br 188 (k 6 15 0x103532762dd3bb38b5c1aea4f94622cb582a425346d6d89f66ae4819b666a42d529a99a7e54d5f26e629d9c284c6c5b99a6d93ec7) (k 5 10 0x84a5a90a669fae44ed7236e6270a131b0f64996e7324681a8299a125ab546d93ec7)) (k 7 15 0x1310923998e1cd726aadf9318e6fa723989c8496a8bcad111161b98e5185bae4c73551b4b8fd4647ea334b278a128c8d294b5398811cdbe5489aa575310edb5dd1721323b7de47096e9a85bc1521bca5f3318e5c88116ad5262c7262b9c98ad0693131cb9d68b995a22169484a3a5a7e99a1e5aae481125465c298a129dc6c919b636f1ed3a2e4f96ec70b55fa426db56f3c9))))))
(br 33 (k 5 7 0x1334ad3b16651b6c4cf166aade63c8c399aa284711f58e1cc95a5d7293) (br 23 (k 5 9 0x1326f96ab912e81b5470a131b1ccc70bd508d51c27ec6d5a5b59d2b5722dd2a93) (k 7 15 0x28498ac65065a84a427ea769fa66b916e9d8b9335b6731325aa12d528e4256e385b71b1b64fb1c17e73a98a515aa69fa5eb85098d9aa16ea10e31963896d2d5d067278674b89739e4c8c9fa96a6bad2464192f2b09d7293)))))))))))))
(br 158
(br 83
(br 89 (k 5 12 0x12f28a2965a84a3a4b50992cec54d2f2bd3b8ca124ecb787a43330af87a4a8ecac559aadb15703) (br 152 (k 6 14 0x1174bc67632b2abf3f18f39424afb0e8ca8f214743551d586c651aa73b36c8c8ab96b0e8492d90a1f3312da29aa55a664b6421572f4ed4587a3b2b282157535163296a5687a3b03) (br 80 (k 6 10 0x4ed354ad0f4845b9174854a1cc915497b092664ccd35064a45e564fd038cb8443d529ca071d10e3f4d35293217e811fa4c9bc871eca57093b6a98eaf) (br 53 (br 170 (k 4 8 0x55ccd3b0ab99c648ccbd2d43c51563699b721) (br 188 (k 5 8 0x13340c8ea5a87a427d19a8499464a8296a33250ab99a7687a12ad) (br 140 (k 0 0 0x0) (k 6 15 0xe143cc148482a1e90d854911d70a8260a1e9091d486c24772243d2d4848226681c5d0f474e232921568ad5864b8b1334ee2e969038ea420838b928db40d5bc1)))) (k 7 14 0x12f1c2bba9e9d95b1722f0921e64c844091d35525709229088ed4482b85214491d324a2c1460c3ca2c86c24b525a49334ec70c94b4993092071d0a39da0699c3ca0a5a99c86f24ec972769328c6754a489925499ad321e90cccdb24aa0a5a95a1e8ec0f824ec934cc81c752d266819a6afa8f0f141a9a67211a725c58a799a9dc5c5799b2d12b4ed338ba6b090d3a9a5699c86aa7d)))))
(br 135 (k 5 8 0x1355345c9af231194d58e6a951a2ac33b28ad5a772f) (br 145 (k 6 15 0x21c439fc4f0a918539214fe27916b70fec767d8f055a1c9b378be3f85c9fc5f5bdbc63a7c6bcbc35d4f0ce428de3facc7ec5d562958edf) (k 7 15 0x9f90e34cab63a97532dc9f14b4f9bf3b19d6b98e262ab28b4b15670b4dbe5b9194c4c99f9053253f170d74ee332f276978d75144fcc53b8bcb49fc252b06faac6f61e325a5a628adf53e964ee5b2514b4b662b18d3a79313862f21))))
(br 153
(br 68
(br 83 (k 6 15 0x70a1250d557923688d24386aaad1929ba5b251c2578bd6689db34af598e150c641a93b45d2ac1a72c3aa61bd1754c9e2e9594395351e4243d172be0a4650543cd36694731) (k 6 11 0xd31428b1cc87a8c4291651a7c559665a8ba5c89f9093b424b997946c70b519c6d245a639946871563998e4d82faac7331d4a152ab31c63af4ad6b91749519485c2df))
(br 63
(k 7 14 0x4fd0f4708169a6e384cd5bd4c698cda3a1f8328e7b24266daca3a7c4142ce32cda982ce32cdb5aac485257091966a132f25e4f90e334872cd573b2721f5be54884a76ab2ce4716722edebf9bf231be2e6ced343839eec4f1a68710669e7c5ce4469e0c56d9d2a27d0935d461732327c91adc84946ab0b9919578334d6b1a747908e10faad0ad575c3194c421c9f7e87331c9b4eed6b982854ae65e93)
(br 58
(k 7 13 0x14f0fd3f4bc7717c4fcbe878cea308b28c733787e2f8a3214559ce7e34c71544734665e8711651a7c2f5ae7094a2f662df12d46d11a4ac23864a98b1c385422a5513f4e1988af3843f52ace8cab35e5318c8a34be4aa7)
(br 53
(br 73 (br 168 (k 4 4 0x955246aaa6ad14aa29af19) (br 178 (k 5 8 0x9ac253b38470cc4529ae70c649511b525c2989aead) (br 48 (k 6 12 0x8c91a4f98e69952a50658c96e69b5cc6c2498a9292a3254b846b919528bd514a970a13b51be4c525a58e1b38b590a0b79) (br 188 (k 6 15 0x60952cf8ad1b502e135d092941bf194d50f4252d4451749696b38e142642829348789e39aba28d0554854982e135dbe25) (k 4 8 0x27c6097a56952e118ed729509))))) (k 7 15 0x242951c4a115298ab490d845792319494d08e22a4e1164699c662295092bd425652f33521b0911a4866adc4f105669214be5a7ee863292890a5b55615492b2baa0a90cc4aaa624b5053f52a26882508cb1915f25da9841a96e2bc7337e4222e87b84af828aa89b191947d524ad669477912a56866b4ce198a92242a52bce18cd9445d2ab095aa4a1e888cd17c7321c912be3351))
(br 48 (br 83 (k 7 14 0x684cd2d4c1544b234d0f414e2a4d54aad84354cd2d52a20aa5254b52f4f24090f7095234d0f414e3310855b9a69d9528495ea10991e4c166a7645d3b578cd134aa9838d5955d709fa4ecaeacae12bd661c4e135455a44b52a4959889da94af50c649090997af325) (k 6 13 0x7ea85251c31905a9bda61bcbe17d1639a7e285196fa1c6f8b96b88b2d56e4fa5431cde2f8c72145f13cd39f93e6fc84296627085f2dd0f27d7305152a8a332f)) (br 38 (br 73 (k 7 14 0x414952b4b91aeaac64699c2ae95d8ccc46991b31d9327aba2ac639bc5f2974f4bd0f3988793f936b52b4296f585534454511755a1e7331dbe1be951e5538d17a3ea5a7eaba34ca924ae11568d9aa5cbf5351426b9c25cc671ba10a91c66256972b093135e335105097a5ab7c7322d0e2b53116e4fae60b79) (k 7 13 0x96e3470a85515e44a9423891a335a6549c27e87143ea33116a384fd5450308e625ed971c48d4d4fd385512c905bcab48299a2f55d1ab8d685512c9511c437a1ead118a919a5924355bc8af38543192f325)) (br 168 (k 7 14 0x22f555241a6af4fe2e84a5687cc42546559aaa156ad6149598c64b08712a66235e322acd5568b731c9f5ca4c988958c8d5568fd5c95515f1912a31ce231cab56cc4b3538bc2a6628c95a52ca95c898ac295445492b49896719538e4b08719898e8c95a5c95521f312b457c654e432c22a6628c8d55694f27d6b3f5724c43366259c654e57) (br 43 (k 6 8 0x10542484c84cd28c518c72dcdf8284096adf17d0e930c737a1e52d5d2153e384d36f870a84ad16e70a54529c31953d952f) (k 7 14 0x34c60953052132112260952cd28c52cb56fa7eb38b54fcdf43c9f5196342531908e14c4b92960a930fd386aaa4a623885f43cdf1c6324a8b73f55a27d720fa5095a4ad64b79be9cc84a341469b354e27670a62a11431925437d052dc95559aaad0de9f93eb90e15092a8c89540ca3568d366a9c7219a5bdad472331722e55cec4652b485177087d2b4a3255ae256125ca4c8765)))))))))
(br 141 (k 5 9 0x8cac6599555b44baba81c668aa5121568c1277551beb38cb3453ca79022f8e652d854234e4b1d) (k 7 15 0x3355d545392629ca5f034ac5b8cd43d1728d2f819b69590f9dcdc9d8958d38ba069da5ea51ec95a4c50a3292a6481adce745087cddc24893615b3766a7617a60b847d26c8c86a3eb368a65098a429cb4ea6263595d4db4bc98c76062233154e5627ebddcd8358d379da048ba6e9288cb364234d7b0d3439275724b3f95a1e2cd1727c939d9b6d5))))))))))
  · exact (br 107
(br 68
(br 131 (k 5 7 0x49af4cd2a2bb176a497f4717a63871c8a930b17663891386933d) (br 111 (k 6 15 0xab2fc1564ea145d3549941852268e11e491a489790e90a2a9f2fcbb13a3991eaf264e24c49eb8471484c753af425e712457a5595e5faa4194592bd4e479364e94654849a9daa6397ecd) (k 7 13 0x30cbb31c9d264e133440c694e8a5268fa9692d2646d14aa4cf44f5c2a294a98a7576274a54b58e4c49d28c98a94a966821d05539818984141cc4aaac2988aad868a349c43cb857a2929d33494a2abd5fb544a4aba9696a1e998712152290a3d7a25a82af5aa0de43a42bb29c5da94a32a485abd9a2266a947291473d4857f2f)))
(br 50
(br 94 (k 7 15 0x14e4f8f2708d22da8ea9d715053229d714c5533d0992a54f5114e9e8f24d03eb04714c4e153ca438952558f27503ca5271145524ca4c3053653956548f248471095294c93d42aec2bab6a8a929e4e2494a29091d4c835215c29d) (k 6 15 0x1465b5aa42c2ae96cf5152e9034fa9d6ea927424c89a9e46c0d2d5493abb384c709d09d2ea9d6e5db34549152ec852665a3b82dada66a9e761864ca9c4c96e61aee06c1))
(br 44
(br 96 (k 6 12 0x25cbf266859763362b6122a5de2d7d0738597753266859774514a428ba3e93d8ea0429c93428f2408bb29d0b4554a51932d511545d0b276c3538fec7) (k 7 15 0xbb17611f0353ac2b714e5d97f2f1765fc1c11d4e94a7938b024bd41a88822166214a558e69316d414e24c9416064a9d45522bd0bb5ba0e858791a4915e932e11fc529331f4a54f5023488138a6227abb2fdc213a795e846aecab30cbd4cb544f6620b753883512da3e9c45dc853216e639565fa747f05d5ba5ea745522cd))
(br 38
(br 56 (br 138 (k 5 8 0x494df2aec11cc8124a6fca4c72ca27481a8ae233682d5) (k 7 13 0x9d2f4cd02eede8f53a8a2a4a76a9026392f19a5faed3b472a6a294a1cd9a6a849a3d4514e4d8eab2a4ad55e98e2a4a531d762a66aa8a8ea4abd1aaa2b853b31d3b3308d214a52a51e234a9408cd2dcc34e84ec945ec1ea663866aa4a5274815c4e16ac2c538c11e4915e8ea2f475548bd4b4a96a85ecbcb73554a3f8bd14b5d4b61637cd50bfcea0a6aaeb2f4953b29)) (br 78 (k 4 8 0xb729d02d5334a938491) (br 138 (k 4 7 0x494df1cc812acc718234902d5) (br 133 (k 5 9 0x16e913846916ec118642aa46090270a94cd14ad5) (k 6 15 0xcca3c812acc75167a3a837ede8f204ab31f1a54c81514c7a3890b06ca16eb2b06a214ac1205aaa712234897a9d825494a295ab29)))))
(br 32
(br 62 (k 7 13 0xc1354812fe4bf4631cc135692355294564a898c13a8c1354cd2b8a930c2c5b93e8a952356527f04ee7a8ab0491334a942842b065a1363792ec10ab5b9e431cd59e84a94a64a95e92954c57514732060636d5ea7) (k 7 14 0x549858d595511d4538ea3fca45e99b0b12315036a5abb30aa2b29031b52d2ba96a9e523f8cd252bd85a2b55052aec7206d4b6aabb948bb30a2a1ccc735481538141c8d5308ea2ee528a8d48a922409326a95325))
(br 26 (k 7 13 0x1453ab7304475254e8eabd31c4c9aa5494a4bca34953b2917a28a9297f474e82fe8e932dd17b7889d1eca226bd948cd35481214c12a6a2bb25ab687a4e8da6685b0f4471444e9aa8321e9b5ec2c18ebd2a522b699b151825286a8af3d18254d44391aa6692254984639aa7f1d61614a5ea4e5218e608d2bd2a62a0b63b9464c956d5294e12a53a7d) (br 62 (br 133 (k 6 13 0x10229d524999a6aadc5591e6a891384ae1c49b384a9538eabd31c6a96ec30b75787331c9b1ac2f0944315c755e8af294b7498c73550ac1) (br 138 (k 6 12 0x33455a526aaf4294a36a8bdb08e629cbd948a763b046912931d826a91a4ea046693a9110a51982a9) (br 83 (k 7 15 0x354cd0e4b72f4c7102558c1184912058ea28c15c4e1205ab3d10a8195e9d0d5334ab152bd31caf9e8ead093b6f13d5b9be4f5826ad945e8bd304d50c47327e7b5117a6999a5798e60ccc52a760dac1499aa559866395e2a49eacac13857b29) (k 6 10 0xd5204399aa51b04a516e638d5215259ea74488f2478929beaf28d824c9aa3052f3554a0713c9c2d52a53b29)))) (br 182 (k 6 12 0x2a49d234813042a4a7a88c23a8fe205262f54940ca74ed1c17e9da3d944d68a274cd908d531e5b0b18315) (k 7 14 0x1294550b4bc669aa4550b60d2442d15bbb1a4bcd5378d542a6a639155fdfc4a4c7609322a5aa97c4c2756e519be6098e384a56aa9c18ea7308fe1525298576152618590b1fc40952bb1229893ea7a8aca234551fca729499354a90a9264a54994e5daf6524a5612dcdf8ad541d51d11a8eca5825484c95248ca4755e83ca43452a4a0a429117b1d3553a0c75ea4595304d51562b25)))))))))
(br 95
(br 62
(br 143 (k 7 12 0x6a9fc8d9026aa4c5b9be6a9229d18e94b12184bd144c9386c26a89da4d151d583490e1b08b737c5d2684d6a849a94b72cca928d835b08f46d293548149952638638dea528ca93f83cb54df2bccd2a51d2453a710813551b4992f45c9f3987346ec6518db818a3354db2bd86a7) (br 138 (k 5 10 0x6095e3059a9dcfd4f2dc34e36929aa24d8257c9c62c6d2f4db6aa870f19a4e9126a97adf) (br 148 (br 78 (k 2 2 0xe2d5) (br 68 (k 3 5 0x2f4a32a4a514ad5) (br 63 (k 2 3 0xb5244a9) (k 6 15 0x28d4eada92df50d1b4956105195659a4dc25ba06579b663b04a527ad50df354f22c98e3a8d248af4a9)))) (k 7 15 0x7126238a26a4b5454c9424d2d4ef425e86ae84ea4e94537cab274c73567a3549d9263557a96d1f1a224d525a8131c6aa4ea2cf49d40f0625a31d7b8d0ee6117a89274639564e9ab3db790728cdf304d5145988939aa5617ad52dcc193a3696d1eca46cc75246aced2d2f46a9d49d97a96a2493a3696d949d16e518ba929822f5ab3dad871584c11825eb56a2a7))))
(br 44
(br 96 (k 5 10 0x23a2e9d44b55d475264b90222a1ea4d1ea524453aba8eaa2b5) (br 106 (k 6 13 0x2752d4f44914abe8da6691f64902611443c9027127a5291f2f52d0c33d448e24b53d40cc464898a75024697b410468dabb334a352853db56a5eb8569) (br 176 (k 6 13 0x5954924d3b0813849adaa92388812d4e103421b6840a74891c46aaac7c23592708a35296abb17a4eca46f9b715) (br 186 (k 5 9 0x8aa94692248a99a910e26196e1868a956912259a9d0354e8ba3894a46a2ac9252a8976b5) (br 56 (k 6 12 0x63c1cb7539768aa9430c8131d4a9d0b2a7662e2819a639873d4eec44998663c7d15488a770af4c9) (k 6 15 0x47d155e9072dd1b5296a913245118464a048f94e5299a29d6a5db848f902aaa2b81066a5b072dcdf9ea3e8ac844b51d1754a5a8e1144c95e88441cb71c229ad9292ed152fa2635))))))
(br 38
(br 56 (br 93 (k 5 12 0x1364b94e57b048911f234b8cb5aa83a3aa509329c7522c976a91e608f2cd274a9) (br 138 (k 5 7 0x304551529116e9da95132bc6a9be6089d2a56ecd) (br 143 (k 6 15 0x1074bcd546c9d1aa8d907354b746ea6274d546c8dd4f6635529d1a4c4e8e65318c46d2631e0c37ce631d8c66c0c8ea7f231aac3) (k 7 14 0xb74954530cd531cdf484ab926c78df384d531d7a43ca949e769692f2dcdf274d51b6c79e89d31c49b1eaba7696d1ede51441182a56551d386ca2776125aa9ddd3531cbba6a63cf6b630466b56a2a7063a7caf274a75e870c6cb73554a37d521b66aa4d8329)))) (k 6 11 0x4b4cd236b0a26bfa86244e1a4a3c2a4b547c941ec8f8f9770717a5a99a2f5c2df0cd544c24f5022346691a9ea95c2d5))
(br 32
(k 7 14 0x184754554a40952949fc6498248952408611d56554515b6a4aa701683a46a95aa6691d6490254aec29cbb4a5aa081539740eb46c8b542e9aa70d24a3851c6cdf3563e37ca3354a994a2a71ce91522b7f44ec233a5d25e479bf610ba5eb570a33b1f455131a9154a64a89)
(br 26
(br 56 (br 138 (k 4 7 0x5b93a6d95260a448d9825b9aacd) (k 7 15 0x12616a94d511252af4a912f27cb7494c331cdf3567a27abd2a48127cd5a88244a95eaca9dcf68e9d0c746d4a2946d1d5826a9925e8f2409522f42dd223cb349f30cc73553a13b075852f46cd54488ea94bd1e4812a4669be6aa74891aa3697a44d56b71f1926a99a126cd4754a4e952bb)) (k 5 7 0x46d0737c70b548fa2b6117694a2a70c944a64a979158d8f6455ab13))
(br 20 (k 7 15 0x11f8da5e1c25d6f91e334bd6ae14839be18451204bd385ab3d1c32515e2768e306522f49d2a470a3ba323aa78fa2a25e6a96ea51129d204529025eb244e8e640a8aa911f454a72ed4a54b067a2f49d102549833d5444f5655297a3a90254863a36a52a4fe186a94ec7c608f22368ed94755293a54aec6695f15b68c12a49d183294564a71) (br 56 (br 146 (k 5 9 0xa917a5b986639aa9d27a4493a54aec30cc75e9aa4750360ca4488ab15) (br 182 (k 7 15 0x13b4b48d0fcbd1aa41d2f102d537d3b3d10253a4c1aa0ea4d1d5297a236479aa935451a354ea409520c752952cd4743d14a3c9b4fe17a912a4a527cc3204c73553b1f075609aa0eac93859a3c8c112d6a98e97a366098460a3b651aa9794660cf4755293a54aecb09465856e2449d6f8cd44e3715) (br 170 (k 6 13 0x4ed2d17b4546c29c895857a6a98254ca42f4d553cf470a7667575355b556e62a7c7c1468d0b43d384791559a25ad54bd1b41d4a3358254aec89a7715) (k 7 14 0x6a95260ca49d5955113a294dec6a6a63aeca8a5e9fa6a304d52769235498c6d2fe38c13552fda9274ed1dd18e14754f1f19a52c544ea526389d9789d205294bd6e23c8131c639925e95240a9c932ec639522dd9a9d83844a2a5398ebd324a916e17a9126d269d6f88f205451bf2931d82282a5155451262eb85511d4184796693a89204c905a0e9022a99a3a87ac10451d512a0af5ab3d)))) (br 146 (k 4 6 0x1c2a71c2bb0df5857a6aca42a52315) (k 7 15 0x6aca49d2ec2f8df029296a92f41c409c2d59e8e15d494b56ab5b0cd2366fa3e21d3a949742edd52205d48af575288cd2f5c2b09ab4911f31d756f85d555758394627b3119a512044697ae16a8d50e16f9464a51f6ad56c2a714628ec247a5e2f49d4a5156a870b567b13)))))))))
(br 89
(br 68
(br 111 (k 5 13 0x4bd7a6d952d33551d091af49335429a4893ad90624d4e515b6cd2ec55922c7) (br 131 (k 5 9 0x216cd14a4c8de85956c73845154f85b4c85956db) (br 146 (k 2 3 0xdb2bcc7) (br 151 (k 4 8 0x24ea72bc4ea164394e4b95ed31aadb) (br 87 (k 0 0 0x0) (k 6 15 0x10e8581dcfe47a3e4fc9c8fc6d864c9b669a9c0a747d2961a37316046693a46d85516a93225db70f2a228a8ab357d276c2252c348cab8d932c70d542d8ea3))))))
(br 62
(k 7 10 0x354c331cdf21e63c548f96e6198f0b1566a93e16d032bda62ad29355b62dcaf43d8630cab63a9c2a5a60d242adc752ad9a294cd2d49163870b556b1058fa528ac6d252bd869d12e578c12649d2d49095e2e99abd1224c96adb13d415c2989324db55be23eb729caf43d8693)
(br 50
(k 6 11 0xdf15230cc78fa527f18f0b1aa30c73548c760875235924756a5ea9c5e86ab35b62dd2561a4c42d4e3360e26dbe1e4b563aec24cbd2ac856f85bb34a96991b265256198e9d)
(br 32
(k 7 11 0x5a8a938a527f10f6996e6198f0b10a4c9826a8993052d356aa304d5b68d59e929294a8a6b9126aa2a57c725f1311a5ed543558663cf46a9825e9536d38a9c37cc7378c7858c94386399a529928d2145298e992a4e2bb)
(br 26
(k 6 15 0x17a649869331cbb1fc90aa248a74294c12a4fe8a86ab7c57b0d2629499304a95d820d9adf06faf53b16c852bc76289aa54b4c5ba4a57b0c6ab1d3a71)
(br 20
(k 7 13 0x1e6c26150421545211a4512646a9b66199a52932e13048f92d5753555c63d4d51c88e1474a55392f31e261d47f1a69d5444f926bb25f0b24260c56da4a5150e45711a529526122666aec7faa8c33864a71)
(br 14
(br 56 (k 7 14 0x4bd1f23697951516c255d1b4bc8dde48ed87462a2df2a32f46ca8caf8ea725aaea6a4d6ae3052fa991da8e445798e97c4c308ea46d2647d3a41caf37cc75d92d8592d8adb4385aa519822dcafb58cd31cd555dbe3546accd0f4b65e2ed453549d31e0f3d2ca9ea5263a2a31e16264ae308c737d76294ff551926a96e6d9be6198f25) (k 7 14 0x8ab7d2f25b1f1ab311225293b3d2369792fb0ed449977550fe5da2a4edb45d8fe4893a1fcbb4549db6e444e97631caf19adf0b8a61fcbb276c35b066a149d264b5488c72ed8264a9c2edc28e9872525e57a1e43d8f13))
(br 8
(k 7 14 0x17499354c11c26492260db44e84eb7eb6304df13b2f2fa273d1923c91a4893b2508d31d4e37cdb49863c7d3a0e49d18f5b5457643d2f8592d8a8528ba5eb55535141457a549aa669869d1cd2931e7a294751fc9d18ebb25f0b454b59462a5be60a5e4bf6aa4a273dce8af41cdf31e4a71)
(br 2
(k 7 15 0x16a33499114a52d52246a9c4c982bb1229d0a76aa8a6385d985654ce3629d25948c718ebb8fa2a31e162943346926d1a5e90a4c94a61b5461c6c6687a4949817b3d66976df1aa54b4cc307941d514c5aa8db1c5e9aa4cad6518a3415be97a379d4953a71)
(br 56 (br 146 (k 4 8 0x2bd072dcdb1824e9526d9aadf30cc7) (br 170 (k 6 14 0x594699866114f3d4a4335311cc9b6a8d5619926dc7cc74546198f0b15e8398e6faec4898229479244c1668aa4287a7f) (br 206 (k 6 11 0x8d2f4751fc8faa29d1be63aec97c2d15131544e1625aa51982354a31a66dadcafb58cd11f53a936b625576f8d54a50f1ab334b65f3d) (k 7 15 0x4694a5ea9c355be6da4c48d8e69a748395e6f98ebb23e87a5f0b24e91a429aa761687aae93a96c5469a3e63898b12b8aa26dc3cc76a946608cd277576f86aa9ca31276a9a66dadcaf05eb353a2a49926daadfb58a72649f24cbb304c954cb716e85b4c85b6c53976c7838265768f2264c9c252b546985ea7657b4e1e9d2bab48e196ca65f3d)))) (br 146 (k 4 9 0x1c290ad4852f44697ac910ac1244619aa9d) (br 170 (k 4 7 0x304932ec6489960885264b530522a718f13) (br 194 (k 6 12 0x9924e8e8fa167511b8d54565275150e16aad62449d6f8c14cd5143d2d9789d2a270937495b470a9e0f3d) (k 6 15 0x52a825ea64d5085311446911ae1324baa2a91304608e16aad62449d6f8d52ad292765e2ec9d2a270d256d1224ea9e0f3d132385aa608df13a5d666b4abaa8a1e96cbe7bb5))))))))))))))
(br 71
(br 83
(br 68
(k 6 13 0x43c4d1d37ce1244a509322d7a21d76cd2bc859525d96ad313ec70d3494c75795255b6c214932f5aa23e8ab34a53263657a4ac3)
(br 50
(k 6 9 0x32443956cd2be85b7c66adc548e12ed9a24d0344d6a64b4c66a16c710e70a26db0855e9024c8cd265224e992c3)
(br 56
(br 109 (k 3 4 0x2bcc72dcc3) (br 111 (k 3 6 0x875e982932bd0b) (k 6 15 0x21cde64b342ed824c91f8da4a25cbb1fdaa64b0c8592528d86af10320dc26490e2ed86b7028ea8a7acd819272714a8710a819265f5b95e3558664b4c2bc85618de3d9134fa16c7)))
(br 38 (k 6 9 0x13a5291ac91e44996e528f25ab046198e929825aa44489aa469922ea045499a6495e3052535586304793358e24cab42caf6f8a9355b67d) (br 32 (k 6 14 0xc9304d525aa8aca5ea528ad548f95e8197ab2881a8a2b6d1826acf464c943da161463caf48540cc961956579be5b8d5325b62bcd5215a67d) (br 20 (k 6 10 0x384a53044cacaa8a2a5e93b6d0c294a2b55182408f24293b3d192578c12dd1b35586214af6390b6f9b67d) (br 14 (k 6 10 0x6a9265ea647914ac910a368ea3c96a52b046198e579825aa4440d6a578bd2bc6ac5c6ac7d8613a8ab4d6e1bd0b1ec9f639472acaf42dbe2a4d5295b67d) (br 8 (k 6 13 0x4a4bd5955145431cc32f63e2f616b2881246a24e8c18adb4609aa8a86aa36ab852b28e9c248c9430cb53060630cdb498c730d5e384a92dd7a7d) (k 7 14 0x8d4b5292f51519a5e99237d826a85d2f5c33d12d30a2a30521505311e4c92049117ae19ee14109c240922246ea2f53231d82274816adb45790e61a3a709232503ca4d032756a2655e2f4af1ab171ab1f6188190a49b4d6e2f4852bd8e51cab2bd0b6f8b730db67d)))))))))
(br 137 (k 4 7 0x1769f2ac929828dacac743caf) (br 146 (k 4 7 0x45cc31769095f8aa67272671d0af8ba0ee1) (br 164 (k 7 13 0x126c13848a90430982709224d1263a93a7d1924e96a529328d922709aa89182708c1384912685c648f21e48d6093d275c2488752ec822449a2949146ca3384d54497c2ed6e49d453058e699b6579be71) (br 182 (k 6 12 0x2ec5ba2e63b54a312749b06519a681b7c639a640cb5a8f235da17071763f8ea4ea2b1b0c76a946146bb36cd38390b2adbe275158d8a4b0ad62bd036fa36170c745daa2ecdb34e0e42dbe456365f) (k 7 13 0x11b37c6f9ab552068fa5a5e99431d176aa366f9346a9be890b6698f26489aa5abbb346f9aa94cc4aeb8494c749a12d6695f4f1ab31243274773a41ca3304df3567a3e86dd0c9934ca31b6d546c57b7efe71))))))
(br 68
(br 83 (br 97 (k 6 13 0x31c20a6f0ee969fc9f938852f52d8b93145498902a8cf494c4c8713aa38788798e1fb350536ca38fb54414cd939318fa1f1b2bc8ba8e3564f25) (br 109 (k 4 10 0x8988547d9a4894a57b1cab2a4b5) (k 7 15 0x14ad516a549765eb7c9ea5a44d7ae110b1643852645906d5085324f645a751b5e90323f0b03f6a9464ca1c6a9bd1b5db346689d4a5beaf093c1c9937d1b90883a94f20c64c8e687a3f0b51c3d93239a87170f641b7d1b66840b551b898c935546c708db34a95d9926396ad3))) (k 7 14 0x3547b264a31325a871205aa19a8526290af52d8d91713d46c71926d861a4e9893f1b638c74bc7c8d9b70f26293a3a3f92e21c7f6685252591a2e85aecb5639562ecc7699b7070ab34e0e5d9466dabc6489d5d9322752d4c4914856a5499adf))
(br 65
(br 83
(br 50
(k 6 11 0x2ecd322ec736c3fb0c609aa5e9744d90e899860e53d1d49d4a4bba71866998e6f9cc60a263991b2dd8643a7c30952409226a982b51224756a5e91a4c93ae1)
(br 62
(k 6 12 0x6acbd5f27ca2c2c8fa4e20b1f4a63692b0caf19a6a986b715e61a7a8ab4c0de6fb04793257a27e3e304914287b2d95ec7252639aadb)
(br 38 (k 6 15 0xdf102b75857517b25214d511f6195e5b8d56f98ec119a43c972ed1f49d1b49586578bb5b8c92449d69840add0b6f9b6334db2458e71) (br 32 (k 6 10 0x855d4c1354428bd4b532609296ad54454816adb442a526acf46496b251aa638e618ebd0c2cd456aa1cc8131e7a3551b31c73b68c12a64a71) (br 20 (k 7 11 0x1ccc32bca5384ae99a5ed54429aa2048d1b6abb50e6579c2528744e90252cf4528cd24cbd4c9aa1b5836d1c236d4a8e8bb2dcdf16ec336cc79e8c317aa51aa638e6cd386aa3549d1ccc723f1b456da71) (br 14 (k 5 10 0x485412947916a52b046096a911aae10e646d256195e5b9a6274d56f9b62458e71) (br 8 (k 6 9 0x3045eb545297a4c9826ad543699a71206578c337cdb31e3e2ecb730cdb37e164d53b8adb4578c79992f37e1694a2b25) (br 44 (br 146 (k 3 6 0xaf30d5947494b8491) (k 6 15 0x17485264c122ad508d1146d324c12d4c212acaa88d594a2b550c92f5564093a37e8a37d8e948e16acf45ba5e8daea42d51456c24c8c7608c14c4e1205ab6d)) (k 7 12 0x1b48d18ebd10aa8b351510b5d96e3549d6f8b7619b663cf45e99a8a89d1bec7262529c2d59eed485a5227ea2b2a2a1325297a2eb54811be9d31e7b9d0cd1b48d2f5aa3993a63863c7d158ddb4608c1a2a3a489c325)))))))))
(br 62 (k 4 7 0x37caf8f9fd0b16e57a4c639869d) (br 50 (k 4 6 0xd32ec60976df176c70e153c6f37d76b7) (br 38 (k 5 7 0x60b1caf1b6df1766dadc6d9766395e6f840b7cbd2ed6e71) (br 32 (k 3 6 0x10b11f1bd6e579bebb) (br 26 (k 4 6 0x5db1cdf18eaf2dc5b95e6393a71) (br 20 (k 5 10 0x8124c57184751fc40a74308ea3f93a858b74ee2a2dcd537e7a2bcdf24c571847faaa4a71) (k 7 15 0x47c611d4932750b0da4ea77150b737c63e4513a189d31c6394e0f3d06f2bcdf5d8ae308ff5524e83c9448d51595764993a37e168a863c1cd513adf9e8af37c40a4c571847faa92942d159296431caf37d7627abb184578fa2a2ecc336e1621caf37d3a05037d7751176611d493275651bf0b13b15b68c146f3a41cc12dc5bb54df9e86faed290c22bc7c6ac2d151feaa11))))))))
(br 62
(br 83 (br 109 (k 5 9 0x81264a52bcc718e5495ecd30c31dbe38a4a97956c90612056a428cd2ad32d5) (br 105 (k 5 11 0x8522b034e9028d9aab70d546e1e9f8d58bb0c61abcc70e142dbe5949d5450b5b946205aab5) (br 111 (k 6 11 0x5d669c2b709d64946a92bc97a0a90ad455a3694af42068a16f3d9492f8d881add56c110e2659a2f5c251b543d9563349185946c7) (br 91 (k 4 6 0x1ab0f57c9f2bf1710294a366a9471f) (k 7 15 0x22e8fb04133273f92e8f946214bd14a40a649387b541d49d8faca49e2a94a1f1b4945bc8b47eae3dafe44d575fdaa0799eace9090f89b0e30c9ec1a189f93f1392894b0cab8d87358d0b47d3310e0e3049d234d52b2bd51b1c494a36399a83a5eaf))))) (k 7 14 0x37cb746c24c8d325025eb5437e1649b041926acece130e161fe2a16a649aadf34cc3498ea384914ed2441cd537c6185a2a3a8b71bc7f21cdb2bca54986194ab731cd32a4af4e9c44ea52384c3858df8ac946395f13))
(br 56
(br 83 (br 109 (k 4 6 0x839be92b1c5b986d51ab29) (br 99 (k 6 9 0x3246312c3999a579ec489bc529225790737cd566a270b1612f5824c9aa4a63692b0ca28c99892261a269f) (br 105 (k 6 11 0x5d8b7428b781a7649a9410a912756ea913220642a929d46cd55bb34af09d6a94692a36c328a8d9aa4094ac9) (k 7 15 0x89b543549d1ce2e47e16cd102c912d0ff2725b1f09366a7a43c3daa43cbb49e862f4654c89d4a51f51869c738fb34c90cd325318fc3d298d8c992b0c3859a4cc636a9920854ea36cd354c961adcaf2361269146ca920582578cd5e9762047346d9226c60849aa47364b35aadf)))) (k 7 15 0x57b1cd52dcdb30c132b734caf6f9b661a4c3058e699be334c35495e7f15e6f9d40795ba94bd639a634d5e06f25d050b48d66a4ab728cc734ca96fa742fe89b55432652521ca38b89f182619924fa43271ab1f5b8cd324d38384ca949d334c92f58e5795f42dbebb))
(br 59
(br 83 (br 38 (k 5 10 0x8130461a7c7317a1853ae1122b5192408852f47524c79204b56092259) (br 32 (k 6 9 0x995d45db04d5182948816a8bd234cdb0d54609ab6d102949ab3d1924896b251326690e30d3e244e6205c22456a65) (br 20 (k 6 11 0x324612744c8a5609c227551838144697b551aa4c9c23c9836d09d39862486ca70cf40847926481305368e89d7099a1cce127d8665) (k 7 12 0x81274912d48d0e16691a5ed545d4922f532384816a915608d351c60aee0f6d0c7608e16a9be97945354e183cf416a3a2f5c248c946698231c3fa3ec3398c336d3e20473304915a8cd234bd275c26513a4891a2f48daa8d530469a8e5dc1eda384c32464a1869f1cc48ad45eb84ca110cd294bd4c8f26498248873174b51224c91a4eb84ca1d)))) (k 7 10 0xb737cd530448d246a9821e49930491a4994309822751b48882244c126885b7c6397669c1c8fa2b1bb685dc1c4eadb1b1c343c897c94a2a4e8bd304b24549d149151029d1a861c2d294548217a60b1cd330cdb26c946393e8795f13))
(br 83
(br 38 (k 7 14 0x1be490845e98e6197417522648c95a97a5491ab711a7b2144696a308da429c2d51aa70a04244816196e244cd6f882b0d132f58ec108d1b47524d925e96a5290a7086aa94c9408c3275252d522334911aac32bc61adc3c922c712e5eaed8259) (br 32 (k 7 12 0x2049119a9697a9916a64dd46396e6f976c13545a97a4288ab34bd4ca5a608992f4c1324816ad54409222f532608c12f4816adb4639563050a949026acf45a9aa64c944c91a5a891264c12d45a982318f899968b5304998185baa4e11c2c13350a37cc9132b70e14290e4c8eac30f25a91a64b1d7a65) (br 20 (k 6 11 0xc9204c117ad52ba455516697b551c2125024c9aa60db422c7966863b05313846aa054a648cd354c94e97b3d09d2f4c14da3a324bd2751d61831184732147910ac1668c12f4cd2648d275c265) (br 14 (k 6 9 0x2d46696a61132a09aa513846395e5aa44355865796e2649163976c116a52982c9122245862a4793059a324918e8d5264c12f5c265) (br 8 (k 7 12 0xa53549d2d4bd234ba8bd4c89120582384c1204932f5ab6d0da2eafaae91a0f248985155459a5ed546097b251866398218c8e96aa330c730da4e8c63e2a4999689d2a4b5264c18186a8dab5334c930c99498c13857a65) (br 50 (k 7 14 0x30cc718ec10c799aa62191d2d546398d5618a9234b5274631f0c131cb62a481234632d1865d9c2184792a461a459a34cbb5a93260c0c244e160a3a2dc91174e11e48d6693a23a4eb0cb73055285192469321b4d55aa4c90932288428eacd609c2bd) (k 7 14 0xa519a91204e12f4c92d44b58e5b9be5db045eb54354c196afaae80f48e11ad5708e66106d30922254544291b516697b550813849124821ba857b34e124cbd4c840b7cc331d156088d24cbd274816adb45ba5e1be5bc84911e59a7097a648c328adf10a83aea2f6866fb1d82304c920531385ab3d2428995e439862f6b28e8bd7092325)))))))
(br 38 (k 6 9 0x2349d20f1d2f44e96a5ed24249aa2ed836d13d5d8c385a528a93b2544c6f9828d8bd6a891384d50fe5db069241cb737c274a540b54c1b68b5324c12f64a2be2659) (br 137 (k 3 5 0x2762757ac743caf) (br 146 (k 6 10 0x121242b5354c12f44f57685a528a93a6510230982234992f5c2291926097a1b51d2f49d328d49e93b30e1694a2a41) (br 182 (k 6 11 0x17a5291ac11aa28e5bc550b2edbe24c9d34c3564685aee0e1d49d13b65456365f0d51953d1d4609bebb4551b2f9042f50b2fa7a8a93a17) (k 7 13 0x2970ac13843553a2bd265d85db1c5da1649adc4e9465a976df20eaf1a97c948bb30a2a2f5263fd5483ad66acf430982384d52f4c11266998e3f92d2f4cd5d8611e4a92453b7f115818c331e5a9d8c15e8913053da4e8cbe650fe30c5eaec7f1d53d0cd5d8bd3a994be2163a9072bcdf5d97f460b9042748a8914e8d4be41cd55ae7b91)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, false), (140, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 75 = 1 := hmem (75, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2.main
