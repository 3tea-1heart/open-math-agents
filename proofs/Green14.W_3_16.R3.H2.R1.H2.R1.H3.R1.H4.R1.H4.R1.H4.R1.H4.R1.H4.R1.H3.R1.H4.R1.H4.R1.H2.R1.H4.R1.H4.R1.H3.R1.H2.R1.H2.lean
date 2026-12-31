import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 115 238 (0x40040900000000000000000000000000, 0x13ffb0002000000000000000000000000) ∧
    ClosedState 115 238 (0x840040000000000000000000000000000, 0x13ffb0920000000000000000000000000) ∧
    ClosedState 115 238 (0x40040000000000000000000000000000, 0x2493ffb4920000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 106
(br 133
(br 135 (k 4 6 0x415354749ba9e9ac451f23f09) (br 130 (k 6 10 0x47424512a894d56c5bacccf9e9431d52b4ec96d463b4912d50d3ba4a3a93d64a4a5e93a765e559a185aaed2795c8489a6e8da3a95a4309) (br 90 (k 7 13 0xa6a0e6f16683aac83a0c6f837ace3e869494352183d2c9ea86a7a3e95a0f87242ac859c7d0d41e977d222a8a4247ca8c1e97730af89a0e95da48f86f5ad594454796d7ca88b326e3e2ce5683d54157131567944ab64e55942511598bb49c7f46caf6784dd2582566a337) (k 7 15 0x10d50d3d44cac8d22a92212b214e5111674950d3d099246429ecac49ab290a231355907525430af55c4d3d41cb42bc3498e9da228956c578555daba8db3cb355cdd4f055c4d2b41c6124c899684ca22a8acc5995654a24222b322c9ba4ac2a8b066ea1))))
(br 93
(br 129 (k 5 8 0x2d4bf1524ac448fa325fc74274b95f91144d6aff149545194c8992252a5a91b4657305) (br 137 (k 7 12 0xaf4454b23e7f9111464ec7c5191a549a66eb50a23291a5a9475955b4f6d23fd3545e96bf1494c5125271abc92f45e66b2a3e9ecb445d3ac6af2b28cf4c4c1a39179ec64519562ac84abca74a91a2351960846902a70ab9d8bea35a855d253305) (k 7 13 0x26e82ced4f4f5430a354d4367a671911288a7657a9a60cac9796e23a932af434368e8b88ba1b5156d479d849a5b2f25f3b45e670716e9d9074ee2e99c7c5596e15286c462f1b13746676224536567b8b8ab21d3b4ce0edf13d8289d2e57e47d6a22e88c148ba3e88ad67611151e569da7a83c15412d63625449a74b923e34a22b526666ff)))
(br 103 (br 129 (k 5 11 0x47d4149d1909d2d8d64e4f645a371d16f3b3fc4651351c5c54a264292b11) (br 137 (br 73 (k 3 7 0xa349ca929cab2ccaf) (k 7 15 0x889ed995b4651ac4f93a4cacc2d48d2149959a9c43d195993ea91129eb041ec9d2369997c8d43d46bf2bc25a88ad546429324892a4f94e5f9116083d93ea357a0c348ee9da22264912a495579115997eab)) (k 5 9 0x11187a9283ad4b71129e93a8ba8c7fa329b1354461e4651f445078d8bf415feb3))) (br 143 (k 6 14 0x17eff8d85fbfcb727656b312d959fe932364f926a345c5aabea5a5a2b8d657cfe4e97e878a5a1f3b4bcff599052853b52d2d49c4c24e8e20a934e56e525374e5fe4e62f03) (br 83 (br 168 (k 0 0 0x0) (k 7 15 0x2ce6651c3d2745c43cab3a90f4493a1573b4d4ff45e7a3fd172ad3dc69194ccab24f0645ef20ff59cf4932aede212b32e4af53490a333db28ab4150fadc4c97a7e9993d879094462e44dfe45cffadc6c52c932ae264da366f9ff47)) (k 6 11 0x11d8ca5aa5c4c5fc0cff12f4ee268d91324dfe8ba062aca92bc3a8964c93e2fd194989355ace6640ea240c45d1b1dd7eab2a4af31e8e9d))))))
(br 103
(br 133
(br 135 (k 6 12 0x40c87103a09b296a54559032f0d95763a4b50ea59114a9732ad9354cb38288895eb35ce5f3720a97a4b431374c8a4c966a82cf48ea6a84a231f) (br 130 (k 5 14 0x12f135475b284aa3375554f26a9b95e8ed248ea43434f5032369b9031f17713) (br 90 (k 6 9 0x42492a6e869fe40d04a0a6e96a3e579033529689a3e3febe496820d3494ed1f2be6f1d09521d2f9ba868fa2711) (k 7 15 0x4752a43a6a97cdd4347d25435131114748d4aa264750d445393ca7a08b1dcafaca645666ea1a4289c753521b11969571765998b2d2bed22bc888d98e91b2daf857a9b2d4d511aa93759ca1b06b3c950d1ac4ca6b3d26a88c852fa0883aecad3143b9b2b350d3d1328ea6a2dcdc5d98a93c4e96ab))))
(br 129
(br 130 (k 5 8 0x4b52727e89a4e8788f8ecc45267a8ea5a938ff58481516631f2faa2a3719) (br 136 (k 5 8 0x12d12798afca2c3d4950c23d0e20cb55197f1923313) (k 7 15 0x8791946d0487a64499162dcf643c62c645da34bfa285d9463c90f190f24ad0422c532eeb24990e3794b46afc2fcafac8df0f4e896cc525145a5af65dc651e5e49751d2d8dc744368217b98a4b1d87824e9616e59cc52587c7492a7a86d057eff)))
(br 137 (br 93 (k 7 13 0x2bd1125c9a8d28ba3a88afc1464a92f119bad44c8bb886b0d646f24e3a888889ee6b2d0938e89325d532fcb57f8a927499206db4b09b9bd8d4cc9bd2e3a9790288c642ac8d205462a28d25d5a0d228d2442d64a590a8915ed94a8a88bea32b58305) (br 73 (k 5 8 0x2cd5646a1b2d0a34452755afc2ae3a88c6457a4ea5902559ff05) (br 89 (k 6 11 0x9a956a6a648d11b2acba274b52a4a32588d2666a2ad1b1fcaf37c749ba3a4dd328fbfc5490a56933110ab4890e4f8fe578915190a4695b05) (br 65 (k 5 10 0x10f3144a922af1ec990559748d8ea6a2ae0a4c9024cd634fe22a3) (k 7 15 0x21f3b20a40d2c9291a409331b095204775788d2449529cce5188e9bd32568996282d9dc9f28d7eab0691dd11364bf2bd56631322b90286888a8c67146af264ad13240a22c5559ac469024c9059aa2e88882a3a9acb4969dc3b9124ab65112b4991124aabc7fb1556731112771b5aa1e264915797e264690652acd28f9b257c7412c8129cab2b4b52bea22bcbe87c14aea72428a3c6cbeb39199dc45467b))))) (br 141 (k 7 14 0x2d46b166bf4f682a5cc44ee83252662d89b318d647511414e62fcab3d905274a713d4ecc5a1aa699aad164bc4e9314ed1a5a93292c751123f05598a4adea1a328fc4496a7692c750551c3c28cb3969b226aa30eeab2ce0a9d8ab7fc1ca09252f262a4a9ed065a18a4da7b2db9a1217e86aad092b4c11563797e82a12bb6c82a5464d977370c551ae75553c5dd0e2317) (br 130 (k 0 0 0x0) (k 7 15 0x46922bf2d47f057d64b78ea829a9fe22c9b4ecff2ad2f88c3c469ff071329aa3a146b560c9325a8692daaa7a4b5112be6f3314635a429392644666b5c64464b59dd4c96a7a9b93d465379dd2c9dd0e2e45e3e2d4ab11d4457e47d6b3323a8fd2dfebb))))))
(br 91
(br 133
(br 131 (k 6 10 0x2d8e657aac5bcaf55d54505254c90221d219aa3ad311a408d38ead446d0d2e53225e8da0a6a2ce3b2d14b49d1e20d832ccd38d88da6479559213657305) (br 96 (k 6 15 0x2b28ead296a6aa8cdc2552f9bc452123a9aa22909274f11d4b5354be6f4926e5a9022a25ccde0b3d20a90a231f11da091d4d61e5256a96c950d) (br 89 (k 7 14 0x2829ba3e86d2c475b2a889dc3c56b4c879feab9ba1b590d328492a570f4ca2234d1b2f2228ec840f2752aca124d333d212a8848abad90758da3e96a14a72368ea5a7f22c6cd2c84a832723f039b949424b92ae5705) (br 166 (k 7 15 0xa590e82a5f3755421d054be6f4953c36cf42ece62bc952845c9eda6819271f1a6a096b0d2aaa4a9e9e85cc15354463e868d45c94b21c6d4152f9b86d5067a8690c2e4951ecc59ba7a8fa1a5114b21d054be6e9e8bb8f8d35061a5f) (k 5 8 0x36682811b29aa349ba3f1121e9ba928fa5690c7505)))))
(br 130 (k 7 13 0x3d9164dc0cab46c599a65053181cf55107fb4e761fd0f22e3646d464d8b2d253d584bca7b31544612627581c7c2e4ff11981cad3b2ce3e93096a77075190f55850aacb947d0759857c1c8d14e41a65a6282304b98ea3288cad274f44653d60a7e49d1b59cdd1f81b645253d4ae9a11f0325e8fc6c8fbfd824ec93a768fc6c255322c8a16ccae0e42662bb) (br 136 (k 6 15 0x4b45251b40d768692640d8a8c8d38f9b27b10d51c3510d4e3d85f1edb240d8a46c9b8fcfc314d9819563fc6b28d763fe5697a4e4ce368f91f87cc4254a7314d9818a147cff5db0453a06499b2b3) (br 142 (k 6 10 0x1335092b49a06bb126a71a695a6e83b6481b146997e9bc7c8191f4dcab46e7e4dd4f4ae9a46d2b34c81aecc52569dc7e0e24a8fc0d334ad2146d8317) (k 7 12 0xd98bc1cc12cc34c9f8b91b2131746d34b0aaa86a5611a4fd345f305334704fc5d333b12d22e8da6cbc5391b48576629b20995d9b262c1c6c98a7b176c10511ed76465b253a362e2cc9f932839831797d0446d76499b234cbf4de3e4fcc113360cd3495768fc1e2f35)))))
(br 127
(br 76 (br 85 (br 92 (k 3 4 0x12e931dca7) (br 89 (k 2 3 0xa124d11) (k 7 15 0x9321e89222a712653a744fd0f4149789a1ad921a364ad8e669444f624d1129285da55f55482cf4d31433743512226693646324d2e2255122644d5182a4d3b0752092aa183aec2ec9d1e4f61dd2e0ee9d448aba4c692853b83b1491))) (k 4 6 0x4eacc9709d599b262b4ca9)) (br 73 (k 6 13 0xa5c7e0b1342c26d4b45d335fb4c32289942bb4cd0b8e8ad46821e0ebb25cb3a09112ecc72e5a62629ea26bb29cc72ce0a08f95aec7331d7eab) (br 85 (br 130 (k 5 9 0x1134a91a569179d88d9a447a25095093159622bb0b989a869ea6ed9) (k 7 13 0xd91b2224a920542224d934cd45d89521cb32fc84d95415088934892c2cee2ed4d2fc2ec9798d05b28d1765c91262883aecbf3145d97e599ec8f50892a270b24b333b834e6289a56c511b98a568985d448f6bf226c72e5b31d11b4ac9bc4d795bd655d8a0aee6646c99cad0d44d8a226bb31c8da263dafdb244c46d6a36d6c5494256ace1711)) (k 5 8 0x30531494414bf8fa66b344c3056a59a6f0b13d4cc88b149d5f89d4fd6a42c8927566d3))))
(br 133
(br 131
(br 130 (k 6 12 0xae8eab2d245954d96a6a93de57123651d355b6429dda5612b6a9a8ea1a4e9dd649795990a3b51057a65765a96741) (k 7 13 0x225592a5412a286a724ec2ccc749cb4a89a4afac8932b2c6a969d9746f17637d1e821124eb3e5d25aa5c4c6b9aa64585559a8791a6828108f4a90e8991324d8e5a9668d2b2a391b49c34efaa3d7c69ebcde51d1b49cbea8f5f0fefe12a43aeca922cb92d51e22c7331d3e4ec63a4dbe2b32d5055f1d))
(br 89
(k 7 14 0x2650549c19e4e7346cd30d91b2a6cb535284934c89346a0a2a52788cbc31eae44513938995f51197d7c0bb254d51d415434adb21325ad657d475353b94210e97cdd4388c3c4d46f445a68d888c6e4e9f)
(br 166
(br 54 (k 5 12 0x2be97cdd3d1429393a69abe97c4d0d1324bcdf23d12409115093aaf2442bc774cafab9142c5) (br 47 (k 4 7 0x9ea2686aec2751263abc8eb14266929ea1ab9) (br 40 (k 4 8 0x4bc43a9657a5f374f42e94b3dc4d0d) (k 7 15 0x4147b2fe59ebe224d34cd5e97cdc88a4e95d2452d2f9b9bf434f4a1abe1f93e1a5099789f299225bd5712d97abe4b55ebb52cf7131225cc3490a5e8295951d7d4d5119b8af234c52743c93a489745da967b899418686457caf5bcf66f89c2de7b57caf4be6e9e83dabd2f19e26868d46fa5e0f69f5fc8f20aaf4be6e9ea1a43))))
(br 173 (br 54 (k 2 2 0x414b9) (br 47 (k 3 4 0x2227b31c8ea0ab9) (br 40 (k 4 6 0x11e6fa2437cf6c711e1ed5e87b14b9) (k 6 15 0x2bd6f57d0f23cdf0994d51d92a922be862be229ea1a1ce56899ec5691e5798a5c89c9aa3a82a22350af9b926a48afa1a7a2651d92a1a43)))) (k 5 11 0x12d46d2125a29254cbd594e66e868c75850989c449b89f4bd6352e27350b543e5705)))))
(k 7 15 0x25d8e5c966adc4c89c6cdf43d5123225c44a9a36893ad4992252e98cbc50972bf1325092a368a6a64954ba62af8984bab65fc4e360bdd1e568ba36bf4bd3b12145e5689a76af5460e41d374bd276faec959a69fa3215e5f9736918f5b1733f17250ace262b659a7f138d8970ba3aace1ed9))))))
  · exact (br 109
(br 83
(br 132
(br 157 (br 110 (k 4 6 0x33c2e8eac52824fa5f3d51d51) (br 140 (k 5 11 0x4bd3921d31314a918a5297a54b3c6297ad924e9fac75b18a2b97a8e9aa5bd1c8da8b3d) (k 6 15 0x67aa26ca7b4b02dd4a4ca84912a4b13167a679b2adaa34111b27d2f2c67a25f3d475396295f257414e61a4f64ac9))) (br 154 (k 5 9 0x93127314954924a850a8cf525649525a962a124abd) (br 127 (k 6 14 0x8b5f9ba931625996a5d98a24d7e28c832cf562048d2c4994773a50d5bc7947316e6a117e6e9ab490b15f92f4750d64b64bd) (br 151 (k 7 14 0x61d4b1b2429424c50d4f54b632c66ea86a5c9d2b1926a840956989ab1952c4c4c99254941475424352b47527528dc4c5b24291d5090416689a9542268b6284eeb9850a82989f5b2286924b0b2a9542596e6324d5295b2286925e954a29aa2ad453550d529465f27a8c8ee465b24671e5084edbd45356e63569291) (k 6 11 0xc52aa8dd05432cb3d1732f4d9a09419ecac95ce4a4af2b694b62a4abe94b49592496d252682496331d)))))
(br 108
(br 127 (k 7 12 0x4b53d25a5698b414fd2b4c4989312df41a18c712252a5c674985097e631428324ec7271765897e2fcbb5095a62c5c18e9bd8d4328d174bd2b64c345458a177495093798c749792f47531bd897aec3719c82976971fede326c6285374147f9f91d4c63713) (br 77 (k 5 8 0x92b246ac648c98a92a6258c7498a56928c527e3b4109593a3b05) (br 82 (k 6 14 0x1412829e83ed0483190c5510b72f63281244b10610c4593ecc4a08c92ccbba491327282c9ec220a47b1cc92dcb38ca62a1142a890248a62891aa6999e589669518e8da76ad) (k 7 14 0x8c9495c5515e5415085d92a6262919285312c4c548c74a090325aa08c98cced1d1665bc15232710247461206e2234d5b0905476a2546b2988b32b4b1315231326e8da5a928d59d85ec645b97e59a844093a285419ba768db1450aa3258e9030feadcec89927059388d93a9bc766287))))
(br 140 (br 84 (k 5 9 0x2768ba5f130bfa3840aecbf3e8876299f1d192569665b97e4758a9113d9b8cf2b4bd409aa9b) (k 7 14 0x5857154471484fb131253e98aa8a8240c7493a3a9b19e1673b40ea2544ddb893b476825048290a94324c528e8bb54bd4be2628d2722cbd2d4c93547d8e886d44895e4224fadab0a86d945591e6a8d5214fadab0a8692b47171326763262e829312ad47a0cf54aa113b25e62c9d1d64a4428c9792f9ea8e67a94919d88d27c7b3546aa774714a48cbca892305898a124448cbd414164e99)) (br 152 (k 5 9 0x147205713153d0a526c9144ad2276a526e7212681a6c91294f2b128e9e922a9) (br 100 (br 156 (k 6 10 0x518a122eacd0cbe59bfc21d4262c4c28d4292889206a143c749d90d314aaca961226b240c82102c51c5492263a9b24213bb0e141ec551c52e3550889a4ea19e8ff40d3b869baa5) (br 144 (k 7 10 0x1670b2f49b21c49967354146a84db1cd5858244a550cf5259ac4c598911236326f132cca3508b327aa149448942c51670d9689b154a55ebfc4893aa89422c2a15f4ca3e9121232d24cbdb68a11f6931d) (br 168 (k 4 8 0x1354162696a3a6ea4b49) (k 7 15 0x4352508f2ce3a23e7a6ea4a4b61b6109d9f4711ad7923e7a6ea1a910b313a54c4cfa2a90e49d221fc972454a51d4f27d656445ec2e3aa108ba573d52aca05a93e499f6769acf4a1494c51670b9383774328cbe24afa92cb49e93ea7a2e4bd174de1a92a8496a568ba1a9299eadcedfe20725167492863b41)))) (k 6 11 0x49922ff1269b295270aabd028cbf816a5fe3e93d126b98a62f50659bfd4a10f5549443e047d272a4a962648a847f9221fe52ce48950947544bb506931d))))))
(br 110
(br 132 (k 7 11 0xbf07d2256a548812a56e244b52a57e28cc72fd92cf2ca0faa52749f9d95214a5ad95124ec8bd048ba774d508a150692bb050cbd173fd3b64899133651337d276285322d2ca39276498e2549149daae509444c9525d0b74c95248899509a682c5) (br 144 (k 4 6 0x52458947648c9a68b591885dcc67cb66b13) (k 7 15 0x42cbb10b93858c2c49533511ad5965a86b15fe1f49d2c4a126c914f4c55449aa4a48e7a85c9c45d259eab6a3aa22ad174ed6228d9e33e16ff64d049391749499899272654a146b17fce4564914c93b49e82828a91fcc728cbf648504fa8bb2527515133057644c91515275058b19)))
(br 98
(br 142
(br 140
(br 74 (k 3 7 0x9134d411443917481) (br 146 (k 5 12 0x2a5715046059d4ed0e32536a142450a06c133ca0b64514d950a83790c76ca0751) (br 137 (k 4 5 0x262a93245aa84c1b321c922c1) (br 155 (k 5 8 0x48d52bd4ec48d944ee8298b642d65ac10918b881458de2056aa1) (br 200 (k 3 4 0x14655d6c489824d) (br 38 (k 5 9 0x649cc812acc712d5851e19481a984d9b248af481a28c1639575b) (k 7 15 0x10945d4118eb50a99a66f9d4c9398b7409655598e5e45f98f631025591e8711755b26b62ca812acc72a6505562468758e8a63d6f8e2d4c937c45d5647a1c7314550ae2a0aa30911e91da8649cc4fa045d9a6ab31f465f0a92dcb517a60aaeb629)))))))
(br 132 (br 146 (k 4 8 0x5ea76b11c49ca8a2a6f2a15c450d44d9) (br 74 (k 3 5 0x171565615456d) (k 7 15 0x594d92ca2c6ae5a50f5057a9d9b228b4b0a12c551a2adb2343d412688916290de591284499125097b6102923504b2aae9d9b23b0bd6cbcb2209131cff5eaae34934adb66da29276a28515435b9c95bb3a864eec22872343d3f5a6f228ebd12365366da5f0ff2753ba8a429ca82c8b0a324755c6c271))) (br 144 (k 6 10 0xa0ce4b8a837922449879102592253626279225feb11f42d4f244942912b69ba261269697a5f6a4aba5b51b6b2444942c1) (k 7 14 0xa9665892842ed855964496a4e2f53bb696d4ee6e4b53bb083ba2f57284bd4ee4a60722c9122b8a4a2058219325a88536465e9224de9e4fde4a124b91081c893f6da0b64a79415668e2d4acad3475884b6d2b1566a225c7928292afcd3285b3312825f8850c361544811c513648c91e495508a11023894289b2552988d3102c891250a6c26e8ea8cc56339))))
(br 100 (br 127 (k 6 14 0x555955954d2ae4f525508b6a6e92cf55b9d96d5349196d048d9a94956d1f643692da4893b3ed84b2a5a4b4bd90d644b4a190d445fe36a88b2a14a190a4a5ec2484a1ad9) (k 7 15 0x56c4de82909432307d2d6462b66caca86d05715444b9be4f97a81284b28a1a0aa29bac6769b2a64ea1a5050d4652193a445445acbd2345e32a68559556d1a639ada69163591778ba1e7242d1b90c4c928a12f6724e490d94b2922a1364bd9790d2aa868e254d0db6c8e8249c91a365f13471237132e3259d97d5849d2829ca7b0d46e2f09)) (br 88 (br 132 (k 6 12 0x117071498857f9224d893348b53bd941a6462552524d375715ba0871b2ab33b32abe890d6c97e44c89c4a2a4313b2a84a19fe9fa5e9d89b9ca42a09139891b4ecff26e4abd) (k 7 15 0x92a1aff49c9125e1bf2343d2b4952f3fd13a3889d1d4d56541bc959534899e8c8d66a3310992242ad65fe3fd361415b5feaca644ca6c5a25a5aa833717a5a92642c4d22264895664e98c841bf234be6339)) (br 94 (k 6 12 0x5993719123645714bc518cc4c2e319536269125e9d943313fc3fc914c5432109d489521feb6d1d65365912f8b0d05212829f9fe9dac34516550ce6b613b8cb02c8a85214c6264be4b09) (k 7 14 0x2268c982915449b4e5213fd091838ca7284aac2cc9189a7290a12d327226ea1c65424e552264696c8d94e5194864e485222764950d6a59550a645d3644c8bb217f84ecd92f944509814f57364633a15a4b29b36d2762d465509c42ea561298d04899222c2acc9cff174756ca634d)))))
(br 95
(br 108 (br 132 (k 5 8 0x35492b242569ab289514682a127a9894238a4ab1474bd) (k 7 14 0xff41427d9122551989428cc7493a5e3554d989fe1f4525793eae2a8a72a10ff549425ecc63b5d0d52f6462b4a12550520a7d4be4e48d364c4b1a864e6a7274adfe292ad9f56d1233ec663b4105090a44952608a122d627507d1bc8b5098287282a898258b3c38962bd8e867c74bd97c9456a4a354bd2b6322829ca84ad2570d7f848a4aa12c63b17)) (br 103 (k 7 15 0xbd4b45e44d4f682a8aca16a8ba1aa8a9513476062ca9ea3b41a4965505058cb048ea4f210bd90a7211689a4b032f662b12828e91d26e4a8b90d7f893a072589b2486848a94b5a48c9274b5499254657b09) (br 93 (k 7 12 0x1052b444a9445cb55054b1907d8e9258994156dfe4651752b0450a06ad92d40d3d8caa424a449a55949d1d90892bfd039893137d173054ab1119494fa13a5490edf899134354a2b725575177f9414964ec924aad9925fd132552524a8cd6ca6cf5424650d2c418d4d45ce289a86ca11a8ca949d2d4a90ab5295246a869309) (br 88 (br 158 (k 6 13 0x84a72aa96a64a24ad30252a4ea2844e2e7fd942aecb41534afa9a55b3b3584a62a11fea69138b8ff44c9142d5c90a8a98cb4a0a7303) (br 173 (k 4 10 0x4243fe1293a8a9c92192ac2a1254ad) (k 7 15 0x29b31565414e4c91264352550c24494ad43526474a532486c248dbfc7f94b57509314765a14198a6c914257b4728251d419890d4c486a84bd84e0c0715eaaf474b5032262f8e2c2a8662aa9315654549d1d3fc57d425ec249899290a128992a1a262ff49d5b790aaa8495435515a8de4c513474c96f8aaa1aa12f6136f10949eaa425278695b65))) (k 4 7 0x509fec92a5310a14950d64c2503)))))
(br 80 (br 89 (k 7 15 0x39c2531295a629592b12f4c123a2a27f37c977f83ea125aa7c77212df52aec8705290f1b28c650ae51cdd0d21a42a5d920fa8725c996a8d55b892c7484a4a4b8ff2f69976d907d26c912946ac4d1d9095258a7224b1d6c83eb02ff27c912951d44d930b) (k 6 13 0x1212a489ce42dd3137d4a232a54d5414c4fa28c9710b2fb7c98a3dfe5488f60aec9d1812f5fe939365294754662b122e10f411768b2331752898a9214906a5288a54c8a526d62d9)) (br 86 (br 108 (br 94 (k 4 7 0x63a1647a6c8ca62a511e912728ba62ff) (k 7 15 0x27643a169b1a6913fcac843c8d0b23248a5a9ea9298cecff2b6a4a1e6990645a086315b639765bcec874593d4662ea509b3fe823892299117494914c626146cf2dcd34d85da5c98b4dfe4f56d45d4ab1)) (k 7 13 0x1261557a96bfc9b244a517b27045a09be4945e976dfa39419eaa331052aa37912e32a1e59ac8b4a4286b3c5eab30b3c91209a9e8ff5dd0692039224b1b7b3d514f43eaee62c10932f5fe4d92293a6467ab69ea16a906397a9989a6253d2f25e63a648952889a4e34d4a990a8a7a48a967613d4ccee4e98d04bd4159e184894f55319)) (br 133 (k 6 12 0x1572952d24c3ec4e7a49c93474bd26e4a26c7d244a524e1ac92a486a4a325265eb048694a4963ad9) (br 108 (k 7 14 0x1052631d21d2f04f6bb3b64a5e4c54a244939c60a5c4c11824ecc63a7d23264a9a4349591a3b09069a94c1356621493246152952609f4529825497a37cdc5e996324152b412e2a0982d4af24a895328954e4e212f9ea92c1449094be1a99141a8a7b25) (k 7 13 0x91cecbd848d54dcff494899fe3fd4a84cf592232649f5412653d609520a59e91286b243e94a99306cabb0ee9d90a499765e8426a24cc36cab11235291d0a2891131c512a51225292642a661226289265255e96150551424245512669290a241de7649a5a5ec649dc34a8c95921370d49498cecbd4b4955885b23264a4c64a1552cf)))))))))
(br 111
(br 132
(br 137 (k 5 12 0x2469ba7290b1426ed39192b4dd76a6a7a9da6ac929c4dd3191a9a48e769aa9253b3cd5) (br 145 (br 103 (k 5 7 0x83162bb2ac51a4258acc32546a58f290b7422c6b4ed4b51966c5) (k 7 15 0x11f090a8c93629768fc5c9d851a84b92fd76564bf4e8a12ed6252cbf8f89ca871f418bb0bf47d7658a76c754d26314b147da6284b1162b955b245c992172bbad9ba2c4cbb06bcade69b24bd56d8aff02555e9daed722ec8324d3b8f91f2c566d5)) (k 6 12 0xb14f42f62e354ad315fe18a49b24ab284dd9d91d1ab3ba1aecb30b928e535218faf4d533e2e18b172accf8e890cf5390b952697354c5634752524a86d6c9ea1a98d0dfed3)))
(br 140
(k 7 13 0x1130d362a3e55ae41a77727c8d8984f6b2b90a1a8cab5cced270b9284bf5d9265bd3762c4e46c92265e91364941166bd32646cf057ace461132fd4b47e469daed7253b5491864c8e3e24cd348cbfa38bf40d138b85c9268193653b25474f85eaed5627689aed1f6a848952b326ca71032ad4ec967c74142af475762451d918c929d332f4cf899a705)
(br 100
(br 160
(k 7 14 0x10b3fc2adff0d10b48e769384361692a8c85c8dfedd1539184b55f33c9951c2c56d5e4b56ad30a796aae57942bb7f84e9227fc2c52dfe329024e927239da4ec52fc478d34ed2b2ecc387a1c57934c2d8a5fa931d)
(br 164
(br 95 (k 0 0 0x0) (k 7 15 0x286cea3e9ed84899469e86351244414ff47d13211518ea43254344ad764e848a8cbb15990a4a95a4eab859aa9da6a2ec2872128d570b47e3ab90b9436c2216b9a890b488872accf5351d9093d82a6c1475f14e3fa64ab5c56b85aa6a68ffa39274967622635c2e6a82a844952b47d272b2a7c861682a06dd))
(br 168
(br 156 (br 142 (k 4 7 0xacace898b6ac2a558ae4bf1365da76c5) (k 6 15 0x4f51f4949188ba76b2aee264b67a53a3e5653d85885db5614f44b8ba9d58ae40c74dd77134ecff91a569aa4a82a3edd226bf095c5d5333e269da9ec5)) (k 6 11 0x85db5353752515f8599e21669ae64682d3c9b8dd2e616a9a9a9a99e315738bc4c495769e9125895b4ac50b4c57942bb62955314a11dcaf53bfca3a6ab6b224fd616458b1d))
(br 172 (k 7 15 0xb9434c52fc6e881d0c8f5c869ae58ab11ba8694423b0b4ed1748d8a8694323cc52f47d435728116716543b68fa2165f1242c9127559c85d84858923aaceb0e7499ea58a15ec524f0a48d176a567aa91325a5cc2d174d64a0a3cb5730b1725fc8e1a267132ad2351d0517293c2dbb21) (br 176 (br 144 (br 142 (k 4 5 0x15e96c2c64da959e16c5) (k 6 15 0x53ca7d7ee2c495f376fa5b449e969ea7eb91731353ecb0b1ff5318b4d0a77fd1c42d5f8999f350b92fe271714305)) (k 6 12 0x27b13276276b94955589a4e9e93d62c2c2e4cf51efa44d27b29136ebfc6ec1489a060fb0b2771f5c8d32ec8728d676297f1d)) (br 180 (k 6 12 0x3146288f8f29d23e6d31572b114462a044f51789a9e2e4dd51dfea121642d5333d4d17f1748e26828892c4b68fac5226a77fc843156292a431d) (br 144 (k 7 15 0x42ccf1732322eb5abe5c8cfa993da6a6e42ccf9a863aa69bb74a9a6ec52e6462e5ab134142e4c537616a68c524e4682c9c92a7a4f5254496228d2b15f0b27c9ba6c5c8fabb6290b0ec5eaec89a6cab53bfc595395358b1d) (k 7 13 0x3749eae4bf314246b6c4d4f4ec91956ff6e8bea77432471f23d7213e53936b91268f4dd8ab113b59d8a92aaa86a045c57d54d4d89a9e9aa8e42e7627b138b8a32748727a92ac455a9c5194ea3b75fe374a742e0aa1))))))))
(br 144 (br 92 (br 127 (br 98 (k 4 6 0x9690a57942b121695966bd) (k 6 15 0x42cbb1560ab264da4957a5292aa159c99cc4b358959535914485889b2d2bc58a8576d30bb2254a9e94e5897ac7)) (k 7 11 0x29cc51422bca147da663862cb48334d7a1679695e8697a50b4d570b1596998e55862c4d7a42e3b170ab53da6898acb4cab2272d858bb44c969a65ac2c9f8e889a7a98ac43297e5a9564faee4644e2ed5)) (br 76 (k 5 10 0x5ea4e63ab44dd1369a4ec5059bfc9b53d136397a3fda62f58aa1) (k 7 12 0x9f29cc52ac1a5fe42d2352af455c5c5ea9e7fc14d50c585a0a6a9053564e2469ab3cb0aa663c2cd58985d97a639a7053566210a3bb3c1a5a6bd146a9a26c725a5093652acc679aaa711224c85a46891246f1e6b2c57f826cf24dcb52fd129cb163ab117a4f94a2f49347cdd589aa22ea6ac50547512374d217a349267924b41234ddaca9291))) (br 92 (k 7 14 0x1331a6c547ca3c7448c7328d42514a112d8f942b16987b16253e9628626d35e81e5a6b11632317aa12642849b58a7cb562c2c85a7a17b0b2c6463d936599764196a12a56ac4285624ea94bd6984952358b4ca76ebfc2fc8791896b4caba391d2ec8ed1c9f47d332273b0ab2f6de2bd3b5d84a942ab6952d2ee8e9993b2ee3f236a8bb4749ea66b12ac48d3b2d57653b54bd31c5eb15ff31) (k 6 11 0x558b32b6469ab3c679765e96a639415094e4ac9b2ccd362bfc34d765a97a539421769bc8d47246ab5f867c4d8f0511d0934d94ab329d12ac952d5))))))
(br 103
(br 98
(br 96 (k 5 11 0x4742d2694b4792a63a408ab4bd1daccc42ac55c0e3b190b12bd4648cff474af55857aae1741) (br 132 (k 7 15 0x5052f057a1e63cec6b2774b518bd2c4b34593b17a64a8d264dd250b1648f25fa8cdd4d828d2f4cd05214c442ac5572319255d815953ba08854ed1f5885fa1e64a4b235e9412c4c92f62e4dd41515654ee3b1b17a0c3572148ec7cbd485322655726d1f2f4af588bd24a98a828ba3a97a148f97a611cd22139b2ac490afab2af512d30939795e2bd624c52f5ea762f62f13) (br 140 (k 5 8 0xa09138ba6481a262b2b8aa291505331d1a649c9dc4e461a7138b848d45615063ac9) (br 152 (k 6 12 0xb49529c854ad539a697a4b4bd2bd7340eb22d48b4954f5451f8e89b2f4afa08ab2d6762668ea8253aac3c912d32d5fe44d3b2ae5eb1) (br 84 (k 5 7 0x208e2810e2b1584b0c7428e464763626cb34ccaf28e1741) (br 156 (k 5 13 0x57c744cc934bcb340d3b5790e91838abd4b4cc97b4d038992309d4dc2e4e2c4714863ac9) (k 7 15 0x772f51f2144297b1349c2acdd449a6af12d434aba77257f9254ed4f578a5c952d4ee3a46d0b938a334d1b12d2f51f518ce3f94b6988d9a72d39bfc91a168d9a969c7448d0bb790aaf21689c9e4224a2be42ff4753b25b1340ea2c9)))))))
(br 110
(br 132 (k 7 15 0x13d4851f4dd39132b896a64889308822729bb24e24092290c8c594a955c54abcb38fa2feaad991d04899712af512454191cec54a965448148459526579b254a934152d762469321aaf525562b4895467614a4896b654854d505a6125a8a729eb254d89cbc48d0d47d25519235589ea94992b541565a6ff) (br 144 (k 4 6 0x57a16a4a3f270a6c5e5a4b4939aa1713) (br 140 (k 6 11 0x32413351326cabec8c4b523899239ddc4c093b206e2b0aa3590a321c919d899ced4557864c0d3b3664f410c924448d662693cbc16e57a94a9a2ab264a4e122af2b457aa62705) (br 88 (k 7 15 0x13320717494a725a3b95e81d04a0d444bee2a68bb968a1c8d174bcaa90247a6f2dac927546c25661a44d2f29e0a08f8995e93d664a15e4da4a4951789b4c92aed039c81365bb4d0b28dff234ed174945dabd2740e82d9) (k 7 13 0x24428d2f21e76938a31470b7fd047fd451309b1fe52a8c28e831b1fe4eb4d6e2454109ed3125a89231349d5e5f8a4a8230a948d2557656541494692355ad9122b8ac22fcaf24e28dfec9a090b40c7fa0b412169ad8692a90b2504c2388415e561544511c5923c828993514487118438b25414c9415855339)))))
(br 95
(br 132 (k 7 13 0x524d947c569b3174d41174b97a829a93d4362e8eb4cab086a7aa4cce5ea685ce5f33a0892cce6a8eacc50498a2c3b5ec4997a8facdfe8b9255063b1b13641916559a62b4c949885b28c92251d35438ac4ad6c9252b50d4c63e464ad5ec8c2f6462ed6b56cab97a2f13) (br 100 (k 6 11 0xbb4143e9132312f54e322ce4a919632ed038bc4c48d178ca42a0a92a543419d220c23eccd1729d1246d2325b41928bb86bfc40d13141526f2ce8b159c6e4a1570348e331d) (br 108 (k 7 13 0x5e9622ba9b6a8ada08fa2f64a1f64f2344c1673329e2705054c8d76a19a64c44acf489434ad998d32b50d44d27ae8fa48cad49e8253bfc2b52589c5c5e889538c1a0a2e0d22893ac8cc4348a3413222cf2334e8291282bd304b1928ad9ab032071315b26d3ad32ee331d) (k 7 14 0x2471d11d45e074141451af425525939fe8e91b20b334f491d5c8dc7c52a6a1776f2ae3b039888fa0731a885aaba8fa8ea8c7446dfe8ed069223e89c8c91d051702daae0689c75058cb045dacaa4a3a93a268fc845292312b4b2165a272ff8f97a2f6268e8a52448da26828892d20aa72952b6468ecb491a668dc7c4884ad053329d4a9aa262ecab8ec0c89966818b256af6621351f40d82b1))))
(br 89
(br 108
(br 130 (k 5 7 0x38962a0cf48da268ed241c6a2b08a722d22a0c648e88b1f52238ac289) (br 133 (k 4 6 0x10d24a8ea1ad3161504b192a1ac9) (k 7 15 0x1254b50db59162c4a55da96d31aa5ec6452ea663a6e86b24294c9a88c2324bd4892543509588256e25eac4d598c8c2aa96cc53d32458aa298c36474d26681898aa29ea542452b192bb37496474110d648b1504bd2951924a58a1ac9919236acec14932e44c90bb97a8b51504b19290f4dc795052d162d39899112264d45714c4a8d06331d)))
(br 100 (br 134 (k 5 9 0x24d1b2bd2725ebaa7aa0962b0ceca096290bfc1365a3e8ee5295f0b) (br 140 (k 6 10 0x488e3131394de1293a272312384a4f4126e31cab4de5f3b1a68188f2aea24dce22ad2228e831d2a22bd1d48a4305) (k 7 13 0xa4ac2aca7a91293510c3414844bd1d8491da08ff476927113547692b08a2a0a4242497a7b41524e24d1644d50bb08a24bd2221e8224e89d25612925255d4d50538d45091044152fa4a44424d63c90e20d067a7d14b184311c4b192848a6a97c951d908414fe97a06911227111d48e04416267f9133fe5a87a4a40e3b511337fa2693a3a92c869289))) (br 88 (k 7 14 0xa9a6e9ebfca549d1d20a5a47fa7b592a54e308452af791124ac7d16564a992881d655321a4ad34d54ec429525ec16673113121503449335125a5ea3a15a795a438aa6634117a8fa3a4ecac9594764b234bd0598ce41c44d91a3a4ccab4f67611b42a770db290d2b48d43e3e11a28c957b09) (br 84 (k 5 8 0x13321e795e51f282b54f4ab09e95f23a09315060a1565dc0caf47e3b19) (br 76 (k 7 14 0x16a6a95b51055d0669d952f5296a4bdaa355711ab3b2f4e214f5e5ab51274294e2b52f63b1927a15e5ecccd30ee295258195e5ec8c5a97b1d8cd044d55a5297a24d230e2208b2a52d4bd476329125e9185ec8e3285a3b21) (k 6 11 0x13523b2118490923528b2afaa54ea3a2949d6a97a510a26a93a56828af29ecd54d988e21c51d1cee48ea925697a6aac35911a8e919119ceac298a7a89529351fea5569192b57a91))))))
(br 77
(br 86 (br 130 (k 4 6 0x21644e3298b05211313ca72b1) (k 7 15 0xb14246ca124c8bb3658f07b812632d47d6227cb15e8c12c6cb2305dc9caf17a4084558cc44c5b3092a647410bd2c51b44c58aae461328d246b15dcec5e53d84a929898254cd416241a8e4622eb11624ca34655d892c8e36131ac8f284ac458a645892229662a0b65a62c4c730556ff272909570b)) (k 6 12 0xc94151943c8287d4959215f174c5474ec57c76322771d87c4c5bce69393a4296e878c94258e58aac64a126a9b22250d58b4c23ea191fa4a24899f4ac94658a430d648c1828b1215570b))
(br 74
(k 6 11 0x812448ca429910e389b298a424888360a94265762dcc769956b141418225a4c7b8991643d2f81a162c48995a57b65a62c556a7)
(br 71 (k 6 11 0xb6a31ac31d471b1ec8b116ab1b28cc0c639325596a64b4c4349a2d97a42c2c89a2e4d47fa27052f430a95824c5031ecbb1223ba06ab588ff44d1924552465b228cbb14aa0a6a91b4cb52ae12ad) (br 68 (br 83 (k 6 12 0x3fcb69313120cb73b1ec45cc751c6c8b20a5883ba768b9cc932145b89aac6c91b8e9399a8d98bc0c2c62698a1257b4c4894669921435622ad05609530b) (br 130 (k 2 3 0x98b04b1) (br 154 (k 5 15 0x4c42a2a3963315e54946afaaa8523c897a04995ac24a90b598a92c1) (k 6 14 0x2124882950230c65494e4d9485326084690a9394b21425315889321c9f2ed7b592a2439b25e9229098222e4cc856365)))) (br 86 (br 108 (k 6 14 0x42d1710d2942c61a8d5d926425251f546264bd328a324cdf232b2b2a833703ea8e467908da0931529315e87f94a48a8c83132bb236a758b4c4dd1b31d4a18ea59797b1907b46da70f) (k 7 13 0x81cc42c8a798d643c8d243da45592598ce4559463494a5e846e3eabb4c8f97a69aec9daad6309156141a891f9e962d31a64696abb292ab84a0699091d642eeb33b0f243d0469a272f4c97a82c6444c1f6635916a9ec84d2484ab5a51342d033c8a53fd352f69206f116463094ea522717414bd8cb045da9240ca38ca12a9)) (k 7 14 0xc14c496a1f252763d852e2e97a76c749c6498a331b2328b434304fa989138c81267d89a3a7fb249a86962ab21215d59355414151d8c897b24a0b664a3666258a1ad313134e1aa29562ac55c663a4e5312c53d9a8d92dea286b55c662f031926086490e55514a58682d8ee69b24fb0b))))))))))
(br 105
(br 100
(br 98
(br 127 (k 7 14 0x57ad5174cd250b12cc85ab9255791d245425b52596d0492892cb485286836922e92a664b51da0d843b97a579572bd2da0d648eaaa92850a3ebb1428fd2e435125e86aaa99933928a1595599e9572848babe830913a5197ad9) (br 133 (k 5 13 0x242978d2398fb394f429d624b64359244578fa4b6431d14258a43133648ba3b41) (br 139 (k 6 11 0x584b1486b2566c654c694bcab2ed638cae497a9e55cbd3650e2e55e2c5414dcab46d4f092969094b4aea24ad5346db24bcb18fc74539464d9563792f2c52e1572f13355ac55f13) (k 7 11 0x4ac21e96ac9628995190d1c52d139c92b8494790aac909531a4b1a7951284b14863a59c8fd2d592ca8fac5218489296a8f53d0f16aaf89c8c554b297b6d849592c491d2d218ed0424a8f2acb92830d4de12a78ab899091b351142a8ce448a7250aa3194863b2f))))
(br 92
(br 132
(k 6 13 0x12f45c49a431f4f450939535354953d428aa2e9aa4f50d52ac4b98b68f9262acee44c42ac55e284934790ebb055cbcb13562e51d572bcbb47e3aa7)
(br 140
(k 5 7 0x97ab3052665da3f231762eeb31722e91c4c4bd055d92f4163f1d)
(br 144 (k 7 15 0x42ca5a731f216b12ec4b616b6b0e8f8ff9ea6453c992ae1697a0ab68a7c2d4d21ec65b59561e3a1570b21e26a728e9ea3eb528e59e168f93544e7b1709b15c6723c877fa9e899059c8ff56513d29134ae9733096d6616a996244e6a978bb4e5ff25) (br 168 (k 6 10 0x14d5656353c5094e4ea8c5d93a53c4c9994e8710e4b67b2f095a145d8ba661ce4a53850c5d254cd3ab12fab291328e6a439aa21e3b49) (br 172 (k 4 6 0x92a676127b71133a196686ac4496c2c0ae349) (br 176 (k 5 9 0x13520ab2c74ff1feb2a6a82830943792169d5949294e59ac4a5c7e3b39) (br 164 (k 5 11 0x4d52f2eee34f123815b5632e2ff11328e167fa851d) (br 142 (k 3 5 0x8b94e92ac481) (br 137 (k 3 5 0x9994eb14f525) (k 5 15 0x14b58d439ea8f1f535534bd3322f354b525414859124e94249562ff))))))))))
(br 80 (k 7 12 0x12f59d2128e164bd2125d7658bfc6c97685a4258c742be165d96221cab99c4c58a3a48d2f6c8ff5dc2428d2f8590e4bc5792252aa2296730b898bb10f395048994654643495e4a0a732510e89947198e91912f958b65da3655c5e12a7) (k 7 14 0x2c2d92ec84a9c3fca515f1347616184b5495766c892c4ca524b092a2a0c754e7d2267fa12424d92a2b0c75412c484a9e4a710b76c8af23c975d9562bc8bc4d0523e2dab64bcb75d94755c754f191175384f4b18ba82a78484896a52c2cbb23eb17fc3420a4cc2d4ead90b2ecb122e2be16a78982f6430b242bb2c5fe8923e21abb2c5fe55884a4a89c5d0522f1d21286aad4e9b))))
(br 132
(br 106 (k 7 14 0x93529224b96a5ea24d91554a88986ac4b7897a4c618f91f4d5120ef49123a8acabcabc499331f5d848abc9510230a62a526db20f2bede4a2a9a90c7d0d2469aad21ecc562b90bd589234752f2de3e1ec87504b7475b2b323e90a56524a6a930d171224993890290ab31923f3197931a08bead25aae45665ea0c663a4c66aa7) (br 127 (br 98 (k 6 12 0x2c6237b74b88ed5d7323b652b68dc7ede23f1b26f2626cab2631bc08972ae87a5ac424ca147d629928aaeac24ce4a90a62bd) (br 108 (k 4 7 0x142b72b2ad13158a9abf16240ae498af51d) (br 93 (k 5 9 0x179204aca253d2548f96eb108752962b910e5792e47a36b32be8b91721d6221cb1448b147572bf) (br 143 (k 6 15 0x2849118e611ac7f2cc5c895594adaf9658bac4752045c5171d562b723499242162b9b88b9b2af45997e12a9e912a55c8b92cd7b4d0a5264b72c5722c5671d) (k 6 10 0x2bd1b2f56556ca8ada92a1a24aa1d1e62b92b491a5ea18eeb30b12fc89308a0a623aac50a495594be7245cb1435314bd23a5ccc605416255915f5c967652bd633d))))) (k 7 13 0x50d957918475246259265c90a4c847a5c8518522c52828fa8e9292550ac42c5725058a32b64bb03da5635a85652bd6225f3d4cc93538d395ea12b4b15d8a0a84992c4ad2fcb9475b22cab12965dd3495c763e23e6c91f58ae45c9625da84ad09347542488a158a42a0b157b17)))
(br 140
(br 130 (k 7 12 0x4749ed05210c2b282de9f1f4c67a5943896698cf54e485316353d264a55d9612f53ab905ecc5615ca2414e4eae4b55b94a112b92757a9111d58572578b72cc8ea8ab0ae54a2e2b0ae5aa4bcbf4cd175057ad9) (k 7 14 0x52ab34514ab914e17f4b8f9771d2962cac52ecd95de26a7862ae4bbac8a156c9922ed916e3597f1f2ee3a1671da0941142988c52e68e8f9771d9792156541132b294f505256c8b58f9771d91af42956e156c72bd422268ea848e94a795f8af1e51309d2f5b25dc756645d122ec8eacd322ed132ad311b3231775954ca7a4747176544a1a2850a9e2717091d455b5d8a78f94f29d176cc7572d5))
(br 108
(br 106 (k 7 12 0x5eabc98a1ab12dca8a929889323c915792a4c5514cc96ad3175888bcb57d1e54ab9116868fa82a3aa091d48c43a2d729b1fe4d95e89a2e8e845a9e99cc5612ba99d2572a110d28531506462b8f62ed4b4391d5b92d4750d85acc13189a1aa5a1e5e4996ea08b74bc38d2453e5ea18e91d44e2ea7) (br 94 (k 6 14 0x62c752d194274855898a31503392255507f972b19cab525085a0ab99ca4b610916057256a4ab0d245e63a56d049991f535165acc551c4b57262d3c5e6469796e8fa8f255063b31) (br 91 (k 7 14 0x1396ec5cad4bd494f5232bc928b106ea5b0d58d662e2b3179788bac440ce646b90bcab2b98b942a4c753123e4291a3e87d5293a22e46d1f4cac5414c55a4784c9398b8fadd5089ea6286942b15357e15946e2eb15c831a9a8bae4a12663aff04e5baa5524b32fe8a48891b75fe8e88bcf5614b51d4e4b0d257305) (br 127 (br 98 (k 0 0 0x0) (br 76 (k 2 2 0x2b2ad) (k 6 15 0x11d5e53da8942b0a9298ae4af2b407731e9f5f21d055c92a9989ca5a8eaa2b59768dae482a562e45d1d4c542a09174cc8dd05ba4c5414cc4e6b2a0c5d5ab1))) (k 6 13 0x29a24aa7c34352ceb2b911749572c7092a72b9376b3132bc56572a0892ae5412bd431d141584915993d42cdd273615c8b309dbcac2b9272a7b7541588892c4dd4cc1531)))))
(br 92
(br 152
(k 7 14 0x494a794b26e4b1f2662ed1f2a7331777123f1d5296e08b51cbb46ebe43d3ca9a3e8dc9443ccd6247c52e3e8b2a658ccd7aff1515d8a78fe5db0e21b2d286f28b29d624b67a1427d2d4a78f9475645597b2399b5421f472dd4e10f53e8e8b5bc43d13a3aae57a9d622d4a75d897a464dd2c5252f52ad45ba9e3e4e49695ed5aaf234ac5bc7d1343e6705)
(br 164
(k 6 10 0x4d54d1571d2dc85a5e42e3abd4140bbb2d3d596a97a2f5655645db55fe354b729e9fa8699d645dbfe0a12ea5a72a7c2ca7aee3b21)
(br 168
(k 7 13 0x92c7545176a5899df52d10a4ea8672b112d9c92155a94aca6a4e5258ea8ab71365591e16262cb56547e9604acb4a15f56252a5ca5c7f2628e45d2e5f90ea512e5f90e57ad24cefab15d8994742247f8f933858bf25ca14f5764ea944eadc4b62e92a664b4dda3902b19cbfc5cc99ab691bfd765cd47a58caa65172e34f4b8a72ed4b8eab2d5)
(br 172
(k 7 12 0x8294a5ed8440e7a62dc45ba4a86a468e96914486cb4b385ac4a390d50d2662ab624c49d2e662fa9341569b284ca2e92a9b0b10b2c6f22c64b470d52c4a71dd7733162c596905266b73555e1328ba4ac54cd7b21)
(br 176
(k 7 13 0x28f0523e11f8ba9eb1a5a1645d252f54d6297652e66ff21615e5db562e30eb17f9562854a5ec4c2ed4ba398a85c7453c2c68e8fc757a9a847d918ea5a53d33bea6ab11175e54f8ea6aa509aac62e5c64a99af616133b2aa685a94b7474bd11f2873d8ba4a99ac5fe0b12de3a90d1ca7a2f0b4f60b39)
(br 144
(br 142 (k 5 8 0x96ada95c2c969fe5eb142ec5e98a294c558b43390d2d29769acb6f347) (br 137 (k 5 11 0x4ccc5b2a849ecb4af7fac45097934a9462a5a92af49997655cbb22e91cb4af9eb0ad5) (br 177 (k 5 8 0x42cbd35505352535059cb6e66d6b56f2651d3d3169645caf21d0535443a9576ff) (br 182 (k 5 10 0x42cbd594163719ca7a16234cb4812fa5ace4bdb2899af4a5a6bfc4cdfe5da1705) (br 127 (br 146 (k 3 4 0x4e5955f49ca5abd) (br 134 (k 2 3 0x14d4e4b1) (k 6 15 0x2971f56d5754c45d4f9ad1d3f4dd332cab8b2a82afb3914205528d428fc5d33685624c8b4d2cbb6a84e976a155caf47e6aa6cf4b2a0a6a88ba66b12645db554d9ee142cb2d5897ac5))) (k 5 9 0x535954d56252c2c92af49a932caae2b49352bf4d5c67a86b542e2a5cd4a9ce6f305))))))
(br 130 (k 4 9 0x51d5b4ce865e5432c966b1216a7a2681162dd) (br 142 (k 5 12 0xbc98aa120442d43a782ef22b8c7e2e45d8aa390b2ecc56d4858fdad2fd1351ef26857151e4ab1) (k 7 14 0xa2ac5255b4b6e458117d2fa92c4d629a94b0b2660a189ac5654d4bd2948185adaab0a142d62529029a97ab70b8ac449a845ea0449d34a6902994d458a961626a92c2d6f4f17a1776526447c99bca4a26cd49d2f542112a52f535409330512f4998fa6691899cf46edb62e51d0b9683f92dc447d2dbcad292cd4284515a52d25b85156dd25b6d8bd9562ff)))))))))
(br 152 (k 6 11 0x53535474d50ad504a38b58fa6679166628f35929e99ab3392a29ea6645a6a5aa25fe16a99a2499a82ad266a0acc63a9e0a11f5fa6653a244a96644d65aab1) (br 142 (k 5 6 0x10b9c90b2fc6aa9e92a11fe488b14c8912657ac5) (k 7 15 0x42cd52f50524a868309a4449558117b5925aa5569395652a22ea5604b51f4654a558a665dafd426048927452aec1e4aaac94ab15983c9592f512b1628c51cc415628906f2352e308e7591ab494883493648ab49509eab70252b2aa12b24894d50b1532ff18a99857ac4a52f4998584954956a8414aa12bd625eafc2bd62c57f8a4a85ab13))))))))
(br 129
(k 0 0 0x0)
(br 99
(br 133
(br 108
(k 6 13 0x2c5232842bd1d44d925290d6a96226d2e282a115d5ac8b508e2a0d260ab31415455952a4e898c94ed2744d1796a1a92b742856e6e97ac509cc5e0a7f8accb51d25b3948d055897a2c4bd3764ab9)
(br 144 (br 142 (k 6 11 0x1055397950692a11929196a828a1a5c4cc8d1b2d505bc88bb249ca4e95c16c24154b324b5a4ae450e5a5a97991a82c5) (k 7 12 0xa0a4b49564892646eb24b10fa649ba3754e5a8dd928b592d92a2ec924ab719291ac6b2b9059dcd9b48cab93abc529aa294692bd622f4b55caaa4fcaf08f499465dae44795eb3648c7adf6b9182ee2eb5b25bb13166164529e469509022858a49512564af1a4528d22c55a62a853214234d04b516f4b8e6a5cb5236089929d252d572434599f492a2453a6c2eca353a4aa11325eae592ff)) (br 96 (k 6 13 0x15eb328c8f21a92a6c97946aea4aa13749da8a5e8c51324091a58a4c46992a11a5fe2f4b32b4c5578a15263a4349b2ac86a92ad52d04b9) (br 160 (k 5 8 0x1c415f3d598b323e5e7d1665793647c3457936b1a4e8ea847fa4edd) (br 88 (br 92 (br 130 (k 4 9 0x15aa70a9a771d4d6c2959459ba7b17) (k 6 15 0x15a1ec935382152e19a9d16226978ba4a45d2523cb4126a796a2e3d0979687a6f1425105195b792cd25969e4429423795a92c8c368bb8b85994639a164ac9)) (k 3 5 0x2bc5295e932acb3)) (k 7 14 0xb71255e48996af4142bd92c8c52a7aa48a1586f3051feb5082a4ca35c92543444d7341672b914953a4a8b9c451b092723b250fa5aa4ab94094947525204898811447b2e88152546b9a885dc4c4122f0528c106262265ca4e8ea4e0a12e7d474d617a4eae49cabaaf51956a7508476f33923b5d494575259c8a3712e26123a9dabaa4a4b61142929135ca768ed44a8d65663fd5949dbac9))))))
(br 137
(br 98 (k 4 8 0x5ca84b115f214c5093649ea625c931609b2ff) (br 108 (k 7 15 0x4ac8b2ee5ed51926acec9591653d2f5ad262cc2c566aab16939dc14142b32c4bd8284ed67252fd0964931285ab230b9589321f5250a549906a12ecdd6497a6ac5c8bac28da565465a0a1254ad8ba9eb126559324bd9ca3a2fcc9a4a62ff) (k 7 13 0x97a8690a13174ec97aac4bd3b64a42ff1724c95617e4fc8cab4ec53895ce54daba771729292a42ff648b93053124a4ed72c95888b96a6eb25312c4c182d445885ad4e5db248cae5313045c98264ac60a2ae9d89f55d3b5d8a14ec9dcbcaf538b958b262e166409652bd495393ac9172b12e2326caa69552be6b211625cabb317f8c112153b24bb2c5ab3d)))
(br 141
(br 143 (k 5 13 0x14d29ab2d25534953d4d642376126c8bf52d2d98bfc6493b2dd5f8c8a5a929abfe4305) (k 7 15 0x5c8a764bfc90a1228d6f1735453a3260a830513d7fa3a1664cbfe42354bd192b28bf325ff3d84a628c8ff1fe8bcf5055caec3494a2ecb35657298ac4294c97f97e5b97a6aa3a2e4a78281edfe8b96e8314d7324c2c57e5c9bb231925ed0d762dcbd3252345d1d22f5b1927fa147fa0a8ba3b811625e96ebb51852973053551d59b643fe823fd56a6a3a3fcb9589092c531464b93657ac5))
(br 145
(br 85 (k 5 9 0x98a4e8ea12598ff56ac4485fe84864bfca54257e6eaec143214c5097f97ac5) (br 89 (k 6 11 0x284714c52130484a3e62982ff132284851dcc547c4ca0ab9295feb124a5c8ff4ee7a24a8ea7739424c18f96215e84c9537295b2c907b6c9629ea3e424af137223fcaf41931304b1b6a6ed5) (br 77 (k 5 11 0x2b886d947c7519289314132a0a126ca95fe5b90522e84afc9db75925e9aabb) (br 73 (k 6 12 0xbf0d95c994459dc829f489192528c92c5055caec8f1626a96e95045c7cb1365723e8c9294ff2dcbd5da8416e52a76d947dfe1469db25055db747f902588879feb92ed7ac5) (k 7 15 0x4149f5c97e5e95ad910250a622e4bf2f4ad6cc7c20ad96ea7a7527a528b9284bf64a242a264a431753c9912f090de8b5c8c94491e096b923eada2d42b10b92bd7a2c4bd7fb14106979464ab6509485fe8286c9aa49592ff2946c89f50c257e2f58a12184a4ec9415ba1425a92182a9452a64508a14197e2660ab1142ac8bfa89622d517908a1c7d3b84b2572bb)))))
(br 89 (k 6 12 0x4ee4ad947cab1092be5e47e3ad523a908b78fc14355059daec84a4e9289d9ccb91629c94964a131f19258972bb11f649629892d5ca133d316562131f316a6ff06f9596255884cf51f315ff43) (br 93 (br 161 (k 3 4 0x37676c912f25676d5) (k 7 15 0x16e50535536e6c98c92fec60ccb72ad461626cafcb949bfcbd07b519265b9570515653b547f9368e8b1946a13651f2f6125cc5c3593629cdd2e5061ab5f20cab3986297231bfcd5b987fae4c5498c92f50524a8fbfd473b20a6a8a73759258864962ff5c8ff26d1d1fe64ae62e3649908328d4ec92c4649627fae6774b)) (k 5 7 0x24ec94c5093048488e9cd4e56ac42c4a0b05317fa2ec5)))))))
(br 108
(k 7 14 0x11d3244cd0998af44c6661cc8350d23a094e2f6124148d212c92f54652d4749c7328d271b236578a745d6215a8b46d7a649172f5471318a23a8d1d542868a0a2f231172b0ea8b90e82ccc2862e98c4d6221b17498c110e46a9c93087538d24a91e49ae4c925c48d2b44d2a64972af262a0a128b9095ca1ab16a88da5e96a1a415378ba3f3314649d1747e674b0fa229a345a828486b8bc8d3ebb)
(br 110
(k 4 7 0xc11269ca9284aac32682504c984c6d13)
(br 106
(k 6 14 0xaeccc90a633d2131f13148d1b5cab2a48c1448b545d62a08af214a4a62c0ac28921a5cac612292b94348964aec2ed1f6096264a12b304cd4745cc5721335bd2657ae542608c1a499313)
(br 100
(br 137
(k 5 7 0x13325a9ec5d251175d9622f54e55cbd99ce4554b3157255dad61432b27d4f49)
(br 141
(k 5 8 0x27b3327b174949993a23b2b27d4f4924a9ec241575b29d429293d2c4c54965a29e9341)
(br 145 (k 6 11 0xaf55d4b49c6713d8baba928a13e90d496824cc9e983179085ca1a92abca6c7e12bb12542576448a158a3eb311f8b8bb848a6a3) (br 93 (br 165 (k 4 7 0x5391ec1d8c44a1a8328c96a3ea4a5f33) (br 173 (k 3 6 0x82b068bd8c8328333) (br 153 (br 160 (k 2 3 0x10949d17) (br 132 (k 1 1 0x137) (k 5 15 0x8ba5ea68ca59c8471304b127aa4dc5795842e6429ed640c4652ce435120b39))) (k 4 6 0x24a8bd4493cf453a128bc7c2794747)))) (k 4 6 0x96a93332bca313350d8a2849747d62b3)))))
(k 5 9 0xa758d654d5042ad132cd62a91132acb358c842acb358c242cd254c61242642bd)))))))))))
  · exact (br 140
(br 92
(br 111 (br 139 (k 7 11 0x16b1875b5a49ec8c93a3a6a9038f8d32ad7a8923a4c93e3251d24586b08916057a2a2b0af49927ce250a7448d466393e5b9369584da5c8f9ed234ad8647c8326c91b0d2b69b1456daa4f890b564648d86bb) (br 135 (k 4 7 0x26695a068fb54315851ecb38eb0c4a6b6c9) (br 145 (k 7 14 0x64a753d192c52e2409479d8bf4f481949515754527b294c82769697a7a21d2f4f4bf30d445bd432fd46699869114681285922044bda68198ac91931d5b8c360d4b13a64cbc43a5ec52257a2a2b32fca31329daeca11fdab1f) (k 6 15 0x9d276a3cc63e1474e8d71f9f9665db0c9f0816192b5658a53adcab2765b9564f9764fd869996595827d3b8195661cfe3ac918651c9f1c51f4f606d50b399931355865d9932f23b27)))) (br 144 (k 0 0 0x0) (br 99 (k 3 6 0x13b94b24b730d17) (br 129 (k 7 14 0x9b94e5bc5c192978b94e45d315bc7d0f13f5993e47a56354bd324518c934d6f1d06c9a6915b98298c163e0878fc753b12260a63055394f14a3d982a70c1a5b1625ca7416b71f8b8539313063e59c753b2569db551787b0c29e2e29c3054e4fc5d86bb20a24cb76a88f943174957a5855159d5520a5e9aa22e2e2463a971920a24bc7c41186a2474c948c8c47ea29ea664e94ea50d98eab294a4e82cc586bf) (k 6 8 0x1ecc34bc6ca7a9993d51652d50d530d4e57cec5657a6498630e869dc7412650a9cb75dd4a4ee7f17)))))
(br 89
(br 109 (br 145 (k 4 8 0x1912556d93a5e9bafc2fe4e8494acf) (k 7 15 0x30c9593153d434ad4f274dccf1112872929f2f4964e528d94bc9309394a7b2761a12bf1373ea4a266a0c748ea834f4946117a4ab0d096c92725d264dcab46d9e27ca0b27274bca0a66a89061d8be4aa4ac325ea097b3111b5152298a8264c249796e21c971dcb7478a0a3e6e244a9324c19483b20d37329372dd571d62c3c30c8f1851d224794249b91ea962942df)) (br 111 (k 6 11 0x30c932dcab0898fc248f976a104163e9ea74ab61aa48f85bc75091f49b09150652a2b0d3224c9f23a9926caf0bac3122bd889094484eac21d52594b0d52c5) (br 129 (k 7 15 0x255110b7518f31d4c4af0d98e847d0f3cb02a892a999497a88992c32ec88b4c54912649412824fc452316a458d655c752209146a3aa923ad99882ecab8ea4ea923655b254a254c513a2fadaa4a4a5b549494fa4947d4898a445054ab648892a53d9e87a3e62aa46c91b8f91d48c5f4958ac9618d9285a6bf) (k 6 13 0x64a22c512f999868d846d925ba45514c65210e97ccd1b30e2224e6189b2743b8e956365aa94893a135b50e5f3334c97a52a9c6d7ecf))))
(br 86
(br 95 (br 111 (k 4 6 0x17aa14c4af42427552c3) (br 129 (br 97 (k 4 8 0xcf36ca73142f51123428a759e6daa4a5) (br 87 (k 3 4 0x17653b6cc5) (k 6 15 0x8a4698b110224cf314e6db2ac9f23623270524d24fc9e22a291b2911612250b6e4ebd1316795224512509830520ad314224ea7b3d82a5))) (k 6 13 0xd32ac46d9e628bd2355284b0cc70d34ce2e2f52913f33d435598f179384891b114a4bd2be622ec8929d4a4a4ab31caf296462f48d0d94a5658891a828a75ec9c5094ea58d8878f2c529d86db))) (k 6 12 0x67a62c324e91a2e4444b8f667af48bad23da649dc8c5ecc53643d86db0992c263a6e95af44ad8693ca62e1294cb0e3edf1526097a4a53210f45d3b6d9769b30caf28e2303))
(br 83
(br 111 (k 5 9 0x4c97e5bb4c5b8488e71d13264a6caf62c0d271032f58b0f) (br 109 (br 141 (k 5 9 0x262914245b8bec30891ec9733e4e528cf4be124fd3129586bf) (br 139 (k 6 12 0x6a8a6c91e45eb64a2a4e8485324d8e55a849108925d6933e52a913661861d0d3b5cd4f4de7e1471d15d2f30cc72124d92161a5eb626cda2a499424a13d89926d1d4259ec5) (br 95 (k 5 15 0x1874da4eadad62996f3f52cadccd4333c4494a67aac94cdd4f) (k 4 5 0x12261a632709923d22cf)))) (k 7 14 0x152bf21230d094bd7f1b111489b250884b3c6d4c58ad30a32563a57851c7499132913644092255c5c55c44c96197626511284c969897314c92448892282cc494a3ea5093a872935929bd887294c3a593a4757d2d329458a1c753149cc3559298db3c628ea5291250b4d7f03)))
(br 80
(br 111 (k 6 9 0x8bccd031a64da071f1925a5b698aec47e22a0a4e45cb70c78bb6e12126409324fc44c94d8c94450327d5ec5) (k 7 13 0x11f174c448cd34cc499a699c745586f57923274262ed911d49c4a8e2a54262ebb2122dc5b89b4b9831d17f271064ac2447a462ec51b26292f51d1708d8e91d3a91d2bdaad94f413f3b4da6217e5f224973063a1a5652e2b29d445af4c9488971b4894c612c56dc3c43d3749c9f6d9925596e5d95e2f416e478fb1d24493a6d316c88f5d8c962b6d7f03))
(br 95
(br 111
(k 7 15 0x3140f64bb0e226d89d224db2ac3f93a44957115e8c35aa4422f2325d3d61929458974d899b0d6e55891a06db4f51213ac38f8db40c48a6225cae2832325d3ac362976a92126d956274c54cd8649c9b4251d5d822d5e355872311d91aee3e09d9fa471d23ac547cada6d4f0e299923628bec381a1ec9)
(br 129
(br 105 (k 5 8 0xb545d3731425d7a9884baf4c58e89f43cdb4dd365d898a756ed9) (br 97 (k 7 14 0x116b086714ca39482ea2d4b4e91f8d956a904590e710ae6b54af412aa4a46222e8ea4457a22248aa63a3cb142a47962b6cd525295a1e274d523e4e8f84ad4b4e9568da533f43cbe4fd4f4743892aa0c9d1f9188e9c45f256620fa3a91aa927c505524fa54d5045a749f28ce2bd2ad9ed91274feb64a51f3169248d4192854a5c51388d92529d23691b150f2f87d2743893a2cc7d4ac9) (br 103 (br 82 (k 6 11 0x1ad1b2ac47a364c5776d97655aa48785b1acdb2ecab8e917ac8d546e9e2ecdb2ae4ec103ea3f2946ce22c85947e4ec9) (br 142 (k 7 15 0x494fa4aaacd511736e86ad85a8a73f2531748f168f92c45906359766d8929f4c5255572715b20cdb4893a6ad3c6c9566a9544f94622cbb4e91749d566a97c5496a5e9126a8ab6c9926914616cfa20cd612e9f2dd162ddb6146a19f4c5255567316a418d6274d51cd162a4b527db62757687) (k 6 13 0x4454120b4f2870f47c6097a4e89f6489d2ed1b23c6b1ccdb54846c8f549264e93e8b1ac8316e4fa36db4888f24a7d2555727))) (k 6 12 0x8f1316090f45d924fc9f93fa1c9ca8d149bcc513294f423cd53063a5e8399ab274d96e559112acbd5c52947662d924e98a6e224a9579172154abb1278899216b2794a2e16e735148f2ae3ac5))))
(br 105 (k 4 7 0x18a428c31148c3c5b9362749526cb72be1ed9) (br 109 (br 141 (k 6 10 0x97adb672dd371766792633c932826497ac54883ea44b72ad256cc9c4b4fa5aa6698a946797a918c52f4b76cc2429592444bd424c9629312ddb2c3) (br 145 (k 5 10 0x2a4972acc71525a9569142484a6ca51435d9b2af1b2c3) (k 7 13 0xa9444c14c46320c97898b04c994a8e934f421552468971cc8f3e9126a89f2ad921d48d3552a2ad82d926297a825ea124c454a5c89889924749126d82c51292ad5b14a93cde664986497aacca4ab29493cbd45a9b3c8e92e5b96a11293aa44492aab2d5222f52d444cf24d3624c49cb4bd528d9224532b6730e24a94a1c4956ca4d3d13fa1ca424cfececcd5e2d4c52f4af366121932923ca53558717))) (k 5 10 0xb5a74a2d2cab3552954d091aa94956d926261a5e4c6531b)))))
(br 129 (k 6 11 0x57936a36fb24ab132b72ec5ba2e04ca6c779bade4e22f4f24e4fd0e3adb23a1cc8ed3d1e23e4e07353e96b392b1d49e3e47d5ecf1b237c6fd3d36262a34f5492563e4453148e56c3) (br 111 (k 7 14 0x5052923d525b96adb187332ec8e894a8a992a5865796131e124dd0c699365d9b73712961884af5574ecaf446472b22298894c8d33242979452f929276924aced8612f48506bfa924ab0e5612b11475294d832495424790ee9951b0c4859288986af15e90af5a6262c32dcc95dc7c0975496e9b2128f4adb64c48fb3d870f) (br 109 (br 141 (k 3 4 0xc349d4324f37) (br 145 (k 3 5 0xd918e9bceca7c9cc3) (br 147 (k 5 7 0x17a5db1cb753d2b16eb1963107534ce6e56d31a7a570f) (k 7 15 0x96c7531060a6e3a84d6c61c442ecb71829b59e3a09b4bd6c7b61c5cad843b1eb19935b87acf3b19e5b8b7a7ccc26e7e5a9a65d9566399f431115053f33cb0a921ca824db063a4ee8a1b24d8d31d27669a1e2e19f1d2d49f21eb1a7eb7488cf999114ed2d2f6633716f48a7661a1e3048ec3e6f2f23a849861371d608b74c4989930930e1f2b)))) (k 4 5 0x1298fb0c8ea626189b47d9ed3))))))))))
(br 98
(br 149
(br 143 (br 127 (k 7 14 0xbea5cb7554b34b4518b5175775a4f62964191eb75f5514b90359b249494d98c8c2ce522c2a8ca50948586498b330cbb8890e28451a065d90e97186519ec51a2461a12b348d92152c32252340cb35e849d2ec348cb340d62bf1294c6469697e2fd7ac7) (br 129 (k 5 10 0x2525c9b20b198a7a4c5732936646c31495165296a7297a46c927247652609b30b) (br 99 (k 4 4 0x42d1d45c858a358966df) (k 7 15 0x4a5554c6465156152469ca42f5675c9625bcc63a26323878872524a55240b0c61a64b08a794ac44ca4659976b710f61a46538a6a7ec334d234e94994b26224a5114244ee224f653238bb7c146972a6b9d6d3f64a5a87a464f5210a737d72b124258abc8ba1e57af51d698d914655d9f5bda65aa5a93a1e970a76996a96a1f3f48cb3619830b)))) (br 129 (k 6 13 0x919ea8634d23a28bf50e3a4ed1db0b4214987a6eff4770329048e8ac917e69c7653513048eb6539) (br 111 (k 6 12 0x19291c25410d0ac2c984a3a5a6524e4511b68247529506470b14994a830f2529cc5c5a464d061721) (k 7 15 0x4a44a4b15448ed05925c89bc758215e5997a9db253755612424bd90bfc31f5184c8c7f91d545825c889648c349db29cc5c58652938a496f29505fe504d945c7facc6d252bea5ea0cfcbea826cc8d865058f0f2828e8c91413061e5dac699bfd27475b63252910f2ed6758dff6956c6d1ff2361c2c58a8291966909295058e538c94fd23504c387a3a8da2ed3))))
(br 152
(br 143
(br 129 (k 7 13 0x2a65c85887f719197a97a9a21f1d6c92324654afcc5ad70f94b0c47562509b2d317aa68b95aaaa9688eb64a1304a59368dac57e1252d6525eac4a1534d969bfc5fa460b561a4f294bd1d2bc3dbfd1b5883dc7582cf) (br 135 (k 5 9 0x2c4b34759f231092c445966b5b7e469db0cafa76a6c6c8899e61a36d3) (br 141 (k 5 9 0x6194ed914d5fabe4b9424cda711152b11735a57e2f4c3495a729) (br 105 (br 127 (br 136 (k 4 8 0x52c5b26cbb56c44a9ab54ed33) (br 142 (k 2 3 0x94ac4d9) (k 6 15 0x9d89dc26964d826f2a2e88b09248bd34ac54917ab9284d920456d3b26f4b5892530cbd5c9b3291434d))) (k 4 5 0x1224a56311222c30b188a3acf)) (k 6 13 0xb3589115ec8c88aec5a97e2e64625248c8e221625cc8e12c317625e30e5ba5e9657a665dc8d869dbfc48dfe59b1c3fe469d9234ed86cf)))))
(br 129 (k 7 12 0x4e56260c8c26f23589726cd653b4bc878bf30c91922d3247917f84da6f0f6d90f244c16795352d0f2255d244c12e56a162ff48e372904db0cdb33e1e0f2b1244c13657e4a569304b95a9422f29cac458aa4a12e4d991837cf25aac49129ca1365a71d) (br 141 (k 6 11 0x94a8291b3c2fd4399af2ad95b4ce3a28a5ea77231674fd6248b4c9fa9eaca93912869dad65256d29a0bfca08ff2765ec2453aa4c136652db) (br 132 (k 6 12 0x99aa691a761635b51d7a3abfcdf17a9da5ecf05ea76ff48d62db302b886cb6c55cbd919b69d87a5cbfed21526cb6c26b72348ea4297a34d379dbfcf219eb11d56b29) (k 7 15 0x5c942d305eae4a169ccc2f4ab98696ac4892845263a979fec123a26e8297986d96d92915e5e9426cc766651d2f506870f157ada66a8982c7858d5caf4b494b42caaf42fd6753e5341474a1304b93661f2349d21)))))
(br 143
(br 129
(br 108 (k 5 11 0x91983294f42ce5e19234ca4bd3fc48c757e4a51d4f539918bf2553d87b0c4ca3a5e992d3) (br 96 (k 4 7 0x21f1d2bd2309b5fa46ff2ecb9) (br 148 (br 92 (k 5 14 0x16a61aee91bfca343c9f192879a6a709561accaf192b72ec44a92b0a7adf) (br 84 (k 5 11 0x9f5a99287a46c319241abcb3166918ff4759ebf2ec6192f2fe3adf) (k 7 13 0xa4afd2f1fea3c89715764a91165104a348e047f893a3a915f89151d841f4e2146856199152d2f48d44811be5f84aa4a9ea4464e04d4a7a6912538b5226c5fc97229ed158648cb313659afca1a6e5aa2ed3064c968a97ac29ea8ec37f848b250f116bf26c892aea9a9a37e86a3d84245928788252d7e4dac244c963a4b53d43d3793ac44489b204f2122c326d4612e67946539665b986ff30b1d49d6299))) (k 6 10 0x285512c4588f2811028bd853717aa791748cb56197630cc92f5a6b933c18650a3a67a8cff1bea699f2f12d7f8a18eafd9349))))
(br 111
(br 133
(br 144 (k 5 10 0xc349d1e29e9da5c7b225726558594b245357294b4d2d) (br 132 (k 6 10 0xc958ac288da423a9ecfccf64d2c4f593550a32c592a112abb93d678cfad8bd44c3c5898531d534fe224e5458e8b1446521a664ac4912864a4e543496ab23) (k 7 11 0x4f52d4743253db88519029eb26c25088f4752712e918dac313f56d92509a691ae563391922f5720f2c92e50221ec217261b2461c3c8ead45ca3a2994e29d5ed35889ecfca6c3cb534d2230c30c87a2922b127ab991ca491854b0caf5188123d2349d3931ca6ac329589234a8a2a9294b0e5f11)))
(br 145
(br 136 (br 170 (k 4 7 0x2eca5a8e9fc254f4ec4fe8ab7aa6c3) (br 200 (k 5 11 0xc297eb2abc649f48753ca2acac328ab2c754d16329) (br 97 (k 3 4 0x116bf4bd4b) (br 142 (k 3 6 0x272b8adab2a9b85) (br 157 (k 2 3 0xa32c54b) (br 167 (k 0 0 0x0) (k 5 15 0x2ccbb14bb692aad84bea2c1e14952c4bf45d536666e9f8b32ed4b9ca5309))))))) (k 6 11 0x475370ee44a7ab9284285715e8712845cac5516489cac491193518e8b1284c9929955f565aac245c5252e696ba902a88c3109c2e4456c5d6224a3db0d7e45e7b29))
(br 93 (k 3 5 0x999ec4ecd364a24b3) (br 89 (k 3 4 0x13b2225cccc4459ed3) (br 153 (k 4 6 0x10f61a6f114bc8897244a7f1d) (k 7 15 0x9f89fc7511b4b245ca1267d5467c3c88af645cc333d3617a58c748eae467c254fa583e9865ca134b5eec624c3b8ca2e50944a7a3b1864988c17a9bc85098ba3a88dcc9494c485098ba1e4dd49888c933e3a9b12f678c6a79d8136848aeb188cecbd12188a96cf0bf88b0c30cbf88cbeb6d322e4fe3a27f1747586292d34859f43))))))
(br 135
(br 99 (k 4 8 0x2e51d585630b3651113d84982cf) (k 7 15 0x2bc8e97ebd3645fc449eb2491b0c85858aeec31633b21669c7485c9c8ea4ec994aa25846497a4f5630b30cd34cca8a7ab0aaaa4ced4708728cb18597e999a71d252a895355563238492728a5ae6e4265293c2c84b0e61cec61a6e40ccca2a532334c8493361c6e2242d3346d82cf))
(br 127
(br 145
(br 132 (br 170 (k 4 8 0x9dac551a2dc5955f565) (br 148 (k 5 9 0x1c5b1684912869bb62b12a242c9b56cbba2a96b2a6f91) (br 146 (k 5 15 0x5ccd353cad8593745b8b429dac589145b8a44a11454cee351) (k 4 10 0x12b91105c14ec64a76712468b712e2b2a3b51)))) (k 6 14 0x64902489522bb45245620b185ab6ae9525d983454dd3b928b91a6a5a44aea8a254b970696b19eca51d))
(br 105
(br 103
(k 6 14 0xbea4a8ea5216a3ca5b29b889726ed245cb54b6c227692ca6a2b124a9e99152c792553d94a3aa6a6549252a6c849e94b94aa2a4857a5d4b90b24a19179da6711)
(br 89 (k 6 11 0x1ccbb1628897e909dc1cd5d9baae5706f1d49f27a9093ec9848fa2768d977094c929ae9294dd515252192a5c4cb0aa7a12b0aa290a22c7) (br 166 (k 4 6 0xa4ac2a8ca42ed9224cbd5cc845197f11) (br 173 (k 7 13 0x8ea2258652b11378489ba798692af425e4258a5ec9126618b13253b3d8d44852f6490c53cad9792a4a561544c9485620f690ac4bd5f94430d2e6397c3d92664986a78fa99a4a6d125584b594a220c7095754f24d335e93218d9289) (br 180 (br 61 (k 4 10 0x4b8a6c386e37ac49957458ad4c3) (br 54 (k 4 6 0x16264c247d22294b0d25) (br 47 (k 5 10 0x13f29364c9444509022429ec256154562494c36de528e8d930e2297) (k 6 15 0x9297329364a4a42c9444409424ed1b2fc9b3256154412c856230e229704dac4c984932ae8b1584a1545494864a5a98627212aea4a5a9863522243082568bd2c5122988d8fe973b97e51)))) (k 4 5 0x2231b153b98764dcef0b))))))
(k 7 14 0x11b1534baf6324b58da8d3324c32636b31628892948511a588da96a1ca551524d99687b29657a4ea995327e369713657e36858c9c2dab16c58abf1b4b95eb364b0c3d84fa36c92a6a59b32d4baeca12165d966284bb3665ac707b26d5e5193328c99abd8619361284c13642cca364983210b364c2490942bd252b125290a5e99c463607b6496660a3b3324d76bf)))
(br 99 (k 5 10 0xb515b25d232cc2be2291b3e128e884a2eb15c8fad3) (br 97 (k 6 11 0x11b5552d272516132322e0bf3f5383b24c7d4b429a5e51c5c9f25e47abd2e2229f91851c448dac59ed3) (br 93 (k 3 4 0x5ccbc64c8495) (k 7 15 0x5cac42043ba9a32a4d728e96642532a723c909252d51729d622c526af242509b2888b1848fa48a3a9f1098b8b14851757af441aa6a191b5188e98c5316222d5e8323657acc4252225d174d95ea3648848fa3490e8b166af474326128ea8d6a4e5219684a62212563092731d918b124549485110c988ac2488f29e8af90888a46a9a6e7346d63091631d69b3c20cb328d92969093051191923474af28d6ab7))))))))
(br 129
(br 108 (k 4 8 0xb90bf29f0f45d55a8b024a6c2c3) (br 156 (k 5 10 0x22e9bac437d2345d374da4e2fd5e2cd86c922e5ba4659a6e9397645da6b9) (br 96 (k 4 6 0x9bbfd1d151525fe57afccf) (br 164 (k 5 8 0x5648ee45221c485a46e223a511848ea46a2c928430cbb34d92b9) (br 92 (k 5 9 0xff4dd0f45ca716229d436497adf246b72ec26d3d5994ec3) (br 84 (k 5 8 0x11d2149d9718e8c9a28792d67ab123b610c92d54ea1a6e8118658571515924f56a91) (k 7 14 0x189592d31dc8959b08188a4692d4c9d8861d653b0aa45d37451714dac31d07b476f2693c83a862291a4388d267ad702b123a6193628a711f4bd275935114ea1a6e8111da89024d84d96a34bfd1d17e67abd62890bfc8a869b971225912e2a2a77233c9712769bd753d5a88da474554d3f4bd4b4ecb8aa3434dd9291061ac5662449b52e861625996e5dbfe6e99)))))))
(br 127
(br 144
(k 7 12 0x3244dd93ad169306b39515965592aaa6e5d12d4dd69649827519296a6e8125a4ccb4a5b3b4deb2b109bda4adc6d17acaf45556964885acc9b69a5a5fa2f711b66994756c64982bf8d8a7b24a13061741)
(br 132
(br 80
(k 4 5 0xbd1924c9637d12e91a7f1d)
(br 164
(k 3 7 0x795f5692acbf55559)
(br 157
(k 5 10 0x2d4c92e5890825c856acca738dc413d59a6e4db4d625aaab8109f6497b61)
(br 94
(k 6 11 0x895c4b92889d64d44428db34c99a8ebf4dcf22869bc2cbf4cd51302a8a24b928ac48da1656545584f228c794bcdf2fd9291)
(br 87 (k 5 7 0x2445f8bf489234cea2b0b2434cb737e6e539234cd7eb1) (br 73 (k 5 10 0x2e43a932915845f9c450e1e29d2e559695f9a6aa9792256ab12869eaa381) (br 52 (k 3 5 0x3b8e371544b8aa381) (br 45 (k 5 10 0x56722b4aaa5aafab11691e562b0aa24896b29181be96ab4c742fd69b8b42b0aa2c9) (br 38 (k 5 9 0xa2b4aaa5aac45aaa42a4eadcb42cab24b4a6f592d31d) (br 31 (k 4 7 0x1d4a264d447124430e1e69abeaaa6eb1) (br 24 (k 4 6 0x16ab117494a64b4c74c88bfb88c238aa2c9) (k 6 15 0x4b96a9ead2428472910ab48db712b29494f2fcb9b89445c55958a3a6126fa11595885aac6528ee045a6525aab28e96f37d93512e2aca52c0d844a51d2673a1365fb257d5550a91))))))))))))
(br 148
(br 157 (k 4 8 0x5059e5d9b6c908dac54159a86d34dd23) (br 164 (k 4 8 0x11b48ae2c954464d04b9282c1) (br 94 (k 5 10 0x64dc5615442fcdf64952912869b84b953455655d70571584f2b1) (br 87 (k 4 8 0x14558d7e9ba1f234cca1a6f0b) (br 73 (k 5 11 0x9110b4ce1e558c331e4669ac469ae487b04879a781176c09172d25ad749760562bf) (br 52 (k 3 6 0x3ca14df302a92e4c1) (k 6 15 0x7112e438712dd1e4f92a186972ac9527c8742ac44d906a1a6e812246197e2cdbe2c5a6912ba215625da6487a46246c3266bf3baa499a46a1a6eb9266c1)))))))
(br 92 (k 3 5 0x9146d1d28551) (k 7 15 0x36d5b53d3729caf2ccb7136c72ec36eb6a3afc918cf48e16d0ad236c62475595a50a349234fd4243d0b57947166a1c2e5a42d1b9db248e9774fcaca3b612c2710fa4895b5deb25a58d8ed04a110b34da1488aaa2ab37164d24998bb0358b9578791796b268351)))))
(br 111 (k 7 15 0x166a1c8d410db48eaec7b02a4ca43254b4b484afaaca52a0da46da188f26c478932f4db53858943694da5c6da784ba3c43a5244a6c6da9ca09b6b616a4dd6c893d89395ec92724789b94ac4a991e63c8417ac95393687c259e212acd0ca1ca54191c2c54545a197e9b9720bf32559abb02c32ef1d2e6524ee4317) (br 109 (br 139 (k 5 8 0x3d92e609411632930536364fb1d136a1c9c56d236c85acfd23588bf10c94d6c5117f2364a42c3) (br 135 (k 6 13 0xa914964903412841669ba0aba948b3606a2d92c4a49426cb04274b7204a9224c16c9f43657e2fcb364891ca562c349c2d5895c4992f428b2461a88599369317e599864daf5624a6c223b4f2fd4309) (br 145 (k 3 4 0xcf84c2cc3) (k 5 15 0x2cd4329cb759e529993fa398f1d4ed3749c5fb0c6784db264e849870b)))) (k 7 15 0x4bc91c75170bf91b0c9495e54a9261a4e2931b4bc5fc8e1246caf49d82cf31c9ba4659857acd238790f5390f23ca72cd8e8b86195eb126c4da04589024da246996a9126425f41578a2d6652a48fa52522504b18e857ac5494be4ec906919285094d766e6394eaf2f56217b915245693771488bdb0c2453d5e9398684c8429d5e96a9290b059f0b))))))))
(br 129
(br 152
(br 111 (k 5 9 0xb92dc2529a9c495588bd4d44ae47295cb0c25256ac489458d64d94305) (br 105 (k 6 13 0x2553516a9b94e92ca45ea3aa69e48eb12a6ce482a6a5925282a72ad1fe82a248e863588ff4756e30d7a0ee97b0cb529c61ade0ab919e26aa6d3cc31f5fed917aa69b2a1) (br 103 (br 108 (k 5 10 0x12953455dfe5bc752f15b25525ab895496ce5b97723127474c394c3c97a6b55) (k 7 15 0x955258711691a1ec3186a72472508ea6a82bfc4f2f4b4a0b6d388b69c6b63fd1b30d4e2965dc8d0f4b64a11e7fa2cbb46d2a52d1b2ed5ab10a51f6522b8ca2951eb08b4a5aa58d6c4a2ca32ed557fa36c1)) (k 6 11 0x14d14ea6cbc48dfe978ffa6af430ca7525377fcd44dd165385ac7e21c56299465bc8c4b8a65bc3d872914e495232e586234a1588b91948d2856e195692357a4a61f1d))))
(br 148 (br 96 (k 4 8 0x4f51d0a4b264a4a95a6cbfcb9) (br 100 (k 6 11 0x7d29cdf0a8b0e7e1867f91291a45810ffce89ab1bc82ddfe6fa5d694fec2b913e4ba465a458acc9bc8dfe6f99f25) (br 84 (k 5 9 0x4944764a4a95a2967acf11d67d841772567986b123ab0962df) (br 108 (k 4 7 0x58cf425ec29ea46b91fe93ab42c63b25) (k 6 15 0xa730dfe3564f3d0b4b525a8f269474917f90e3fd36578ad619bf252460975897a369172d51252bfc4594ea4aa292d142dd2e52c75a613d919aac3475beb9))))) (br 156 (k 7 13 0xa522562ff116bd14258b54ada7e919aac30a54bd35619aaa79238eb7c476a2208c24f49ac948d58935b0844bfd42d91368ea9e0e2538a74ce9245ec2a107d29d2ead8a3528b2d5646b905894e51e0d2e288b159913257f8296a2b0ae45b435585255cac5863fc7d2959ec9) (k 6 12 0x10528562a6cf5352b4509aa9aae5250c92864b1d26a354cf5353d7fa4e1c5a15c4a18e896a3aff37c4b51d7fa84bea3a97a6b2564864a0a9720b692953f5cd243fc495fe9ab2692c1))))
(br 111
(br 105 (k 6 13 0x99c149598917929174dc9d56ac482a72262aaa4b2384a2e90a244ac94a1ed59183fb556e424b74862e22c7f16c7b0f74b26d5b1ac26e3a8ba7586b92844487129d62262a526caf4254311) (br 93 (k 5 12 0x10953d1d44646c9084ac4a12a5114a64664c144c53d324b991b5441647430a16492345dab2b) (k 7 15 0x485314442e63a6aa4254895888b9648ea4a5314f488a556256cac8ba4e2e4954ba9a25a87ae4952b54b430bd5c9aa6494a3a8c94492912b87a4a47662b911d5ca535114b5c9528ece4b48cab693aaa98f4ae6256a4b091295ca4ac916311618a132458a2264b0d27231055ba3a97826ea6a9eadcc61294c151d14a57c464616e63c8e5624a4aac51122258aa586b3)))
(br 127
(br 105
(br 108
(k 6 12 0xfb312244c5aa82a52950af2667198af42e69725662255379eac428c9b6aa52828972756e1441dae697588489468b56c9b46d7a44ae4425295891a1228b56d1b5e90945d3388ab43e9168ba12a1)
(br 136
(k 6 9 0x84adaa53549d11b52c8b48ab4a5a662753748cc4a5aa69989cdb55b2673756ac4448932ecb1849093e9164dd6a5562ea1)
(br 132 (k 7 15 0x67ab4654947d2d49513d5254a2362491f494957a4155a4c561555aa892da9b9232475f33c94a264a2b68da66710cf414e36d266834dc91a66c4c966225282cc51d4953d4a8aadc492a7b292630556ac45292326c6d2b64da369729562254862b691ac49a26cae0dab12dd4d2f4d5294c222c9b29446d2f4ba4cd64a51718d0553458aee97af4d5448932c576b90895296e2ca56a257a58a3aa1) (br 80 (k 5 9 0x4e4792f42f517588b14e976b922492d242e56a235168b8bb929258d94b2ee6721) (br 72 (k 5 11 0x1252549895a2b64b2925e48d774c48525d624493aa4a42b9) (br 144 (k 5 9 0x4e53d494954a42952656d2546d2e9c8972953a2c576b920a9492545ca5ccd6289) (br 148 (k 6 11 0x5ea4ca5236b72ec9e95b48d3d5c88b30cb546e6248caf95ea18b75b26cbb12e5999e9892a5cc6e4ab1097a868b2ae3da868dc95172d56289) (br 164 (k 4 6 0x24aa8cc5611aab0a24bb) (br 168 (k 4 7 0x82a25390b12f646ada9a4d496d3662b9) (k 6 15 0x2f4f2710f29ac958913338ce495061a4a5114b172f56217a9aa0a52a745ea6a829853d35413a4ab2371355352889b5ea0ab114abb9895b5a4415625dcc6c2b911758a9a414d526a82ac66289))))))))))
(br 97 (k 7 14 0x2b5254c52315aaac452142414f1b48e62425299295ab10abc6d3348c9512d5492a659893311a95a48a6a567a23b315553d3e891d2d875bd6316d3349cb1a8c3dc6d72d905195e952f5b2908951e6121b2a34cd2746c51a9d72d50b146d274cc4ea2c6b28ca75c899a36b129e4ac9) (br 89 (k 7 14 0x84a36a9a8612a2a91241a2c45212619594ab12929ca424cd6226e91a2612d52a44cd424dc3e86f45a8621d2799d243ecf51248d5350d1b92821d1684a842250e48c9562c90ee5b84aa447d26d1b4587b26d1b39946192874dd76242a8b26a6a18a32ee46cf) (br 93 (br 149 (k 6 13 0x246b94444188791926b12842e662a4814573514c6721a642888b9255622e54945d82d52a43049748d3358b643194691929535212c61ea66a9947612c5235c95323d1b4bca348d42c9) (k 7 13 0xc9364649aa52a0c679cc53a8c31d625098267a4c84a22a491128d5244517608312e28ba9a679826553d1b6491115acf262b1325b21826c93758cc53d0a7c98a7306a2beae5ab3313158a5226297ac4a584898ac4a9679824744d52998aaab123456a7acf6c89eaaa589425c5954764b392aaa2a4b0924a9eca5922c4d9325091733112e8bb05ab23)) (k 7 15 0x4a512c9304d51053544baf5724a89b9bb64a5a4ab1b3c4f4a12e525a182e5925b97aa7274d909ecf5184f28e6642499946d9494278eecf39844972d52c4a914628d723ea4ac90f651b6506106c9304cf1cc6c99ea9d0ca9ccc6796e1ec372154e3b98ea345c6c509aa1125ca12d518e278e69b8d99e93)))))
(k 7 15 0x594d5475534d44d87351c8c459461469b22e46a1b0c495636189eca4d54461216b618c35ef071130eb5ca6631b20a6aa3a5152528f3147498a3b692528ed85515ca9230caf28f31475b2508c333c8dd1ca294d515916165292c8d1d848a3a127312cbbadaa526caf162c3131526bab7b034547622d31113660a6a8c64faa6c7))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, true), (97, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, true), (128, false), (104, false), (101, false), (107, false), (131, false), (110, false), (134, false), (137, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2.main
