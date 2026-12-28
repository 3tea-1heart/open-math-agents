import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 115 238 (0xc00040000000000000000000000000000, 0x2fffbaa00000000000000000000000000) := by
  exact (br 103
(br 137
(br 139
(br 153
(br 108 (k 4 5 0xa732ca13743768aa8a5ad1) (br 136 (k 6 12 0x23253d0c56d9d9d644515594d55a53996a1614659937928aa3a9a354ab29e87312869a98d5f632d1137a1ada9aa32dd) (k 6 11 0xa889b2a4bb2fd6265cc4dd31eb9a6aa8a5ac925a5454398a6ad106aabf1e2acbd24ee609b57976a14c5961363097629d5ea1246cb19)))
(br 150 (k 5 11 0xc72bc7da8de51115f6707da8b3a88939366c2a12b53d159536c6b3a5731) (br 165 (br 156 (k 6 11 0xa526c4db2c4799a4da9c53953569356592628d4324d3a55abc499561d8922b93a4799c42c932ad4e4d95a6e9cc5591e6e9364dd964455abb26a46a164792a284c94d911569bac7) (k 5 10 0x5ac732ecc79ba469ac643666e9ac045ae324da869aa4711)) (br 99 (k 6 10 0xaca84af2f51136426d199bae62ca9b24ea65ee9f39060993394da176304d5433980a22609b253d746ca7351) (br 93 (k 6 14 0xbf48e8b434ad5b4dc2ca54ab345535559b94d97a8eaddbc6597f5d137bdada4dd2fa1a176316750ef6ad8ad346c751) (k 6 10 0x8ca6acb42c8312a68942ab24c44501659ba5cc8324d4f5d196a3b76b5a164195649d445180e77b62602a3ce5365ad5ba8a1763))))))
(br 104
(br 141
(k 6 11 0x12d2864688d5b4a6d0e5aa297b5b6565ad4799856d4d892c66b4924e1775f96c04a4a86a9973524cb9aa4f19)
(br 93
(br 67
(k 5 9 0x3292b37216918988d72324c7ba29cc811528591ad5)
(br 87 (k 5 10 0x651ec5890a569064a9433713e49a04499823daac5493ed5) (br 52 (k 5 9 0xa2ccd15474a5a3a8acc45491b2d28b2313f270ad8ca163f8a1469527d) (br 47 (k 4 7 0x2ea3a56cc4591ac449426495a515527d) (br 42 (k 4 5 0x27ca92ac248c1a8a8c4291aa1) (br 37 (k 3 6 0x4093f190fa7f0ad0b) (br 32 (k 3 3 0xa910a8d11aa1) (br 27 (k 4 7 0x31cb3126174d5469022a4a13aafa7d) (k 6 11 0x23227e16254ad3f8793651a11b452ad527d1514695a248ea5b59d4b4fb312a2516968ca2b1d089548334691942c8d2a4fa190b31ee8a2b6628e88d2b4c926e55aa4fa2313e3651a42c8d2a4fa2d)))))))))
(br 81
(br 135 (k 5 8 0x15663d2431e9369143a4d8444acaa8d645598e95cc450e5b01) (br 153 (k 5 11 0x8a9928ca2298a8a6521665a8a732a2812164c53ec7a56ab14985a56c7) (k 6 11 0x4aec7370cbb1a56add14ab31ca18bcb5ac72ae1691abe548988bf2357d472bf930b19aa8654a857da2d2c52e6e558b2a926cd2ea6bd897c2d2b63ac715)))
(br 101 (br 135 (k 4 6 0xab156409aaaf102a50a9448ab4a91a73) (k 6 11 0xd52ac549664995624cbf0ee60966ab99ac62ac49cce96731aa40956266ab2cce67f1b299889304ad21c95a2856c9c64cb53340889112a923a85a54e62a5aa29693a249f25556af)) (br 73 (br 99 (k 4 7 0x12726a16e4649ea74b56c9a91a9385b60aad2b) (k 6 12 0x2b616c7d2bc319cd56219454d657270ab1567356e4f8725693ab7630d54894a20454b54ab5792d15fb393ea9c9ce74b0e619c732bcc15594b4adab33)) (br 133 (k 6 12 0x8c8a11519a962af559026accd630d599d2c9691a64d56292809b32da5853d2ca4a9aa8aae66c72a28a9b327) (br 85 (k 6 16 0x31c2cc9f39a66a598f2d63c4ae043fa4f731315465b6513352cc79696c639dc489823f93549d8e19c7f3054aa118f111825494a0f66a9f43d9826aa0d220e67b4492aaf) (k 6 9 0x12731c2b68a1ce6e43daa234910ed8e1cd0f354c725d2ca29b2579333f8a5cdd453561e7b25ea28ae6a98f2b))))))))
(br 90
(br 86 (k 6 15 0x13107f3e83220a620f68d1fce657a24409c4790409f4878ca842ae0291196a4850a043962602a914248879224913893735553111319c8a18ca22c1) (br 101 (k 6 10 0x13d224812a4a4a8438953313042a5474d662a4c441dcd6ce93398911598a550c6421646a0511a2839c9c7fa987f28caf5590f6a9472963701) (br 95 (k 4 7 0x39acd2b43c405671b236a320258942bb) (br 83 (k 6 12 0xb313d3331d0f2bc5aca954e968d85b46ca9499cc2cce65790e7b11a52c7b4ac8d59a0d0b11e87a362f93a54c9342ce64ac9d57a8ca4a22ab) (k 6 12 0x7d29447a8d0b14a47aec0d27d4e8479aa891c47980828c05225486a97663a8493a44a988835602390d580aa3890214e94aa10938089d5094469445b22c24492a712449697b3144592b3)))))
(br 83
(br 99
(br 77 (k 4 7 0x445012b435232649f5792d731) (k 6 12 0x54e9695a364ad1b49c9c0cc9f49cd452d3349a371919215d1d4be3226b534bea2a3135324c614249a22672b4c18caac2ae326ca3464a324e5454b52f4ad5b2bb4b4cd46465670b))
(br 135 (k 6 10 0x2ac2bca3575122b4f22053746d53011364999655aa2c115238851cdc9d1822d936ab98b244067aa4aa296a3ad9) (br 141 (k 6 10 0x8cb2428632a9153392c41265b28e32c119621491304a92d8cb278ce4dd2b4b547011aa8e962244a550b262c4bed9) (br 81 (k 6 15 0x1538cce68e85aee26f5342e2a95abe969394752dc39114b6ba57e9f4b1374bd0b328b339951408632cd2b42d3a2cd5b09d2b42d1f33) (br 87 (k 6 16 0x13a7b1ccd51ad2b26e3791d4ad314dd5d51d4f5ae964dd4b1b46a96d2f939894bcd599b2c325670b1aa832f661ea6a3a560b62f8e6632d64f4ae4e18c775ed2b99a6c6a8633990293) (br 165 (k 5 11 0x4449332c48a8abd9536c89b1ecab32dcb09e4fe9c9326b4742e6673) (br 183 (k 4 6 0x599ed5b4ac1cd3793b2cd19662cd534ae4eab) (k 6 11 0xee598dc4f99c8593c2754a4899a2178f1226cd4c9f1226cacce7271568599613c8599ab327ce7930eed189e5989326c1cccd3d95685acda31226cd4e4f8705993e7342e4e419377b))))))))
(br 153
(br 41
(k 6 10 0xd518c3b0ce87a6e93a5e9f1477b1494653146d92292a14662228551445b22378942d82cb1352c5519c939ac9275b559545358895126aacc4632dd)
(br 62
(br 108 (k 5 12 0xa9171a2a7296a7a177beacd718c9baa12048ca4463a8b511bb11) (br 100 (k 5 9 0x13912d9bade63cc44ea631115e638ce38a84399564093a8db2c4d622dd) (br 84 (k 4 6 0x1492f44dd124dcea4dea24c53b11) (k 6 12 0x1ab6513d8ab32d8b5aa2ab44fafd5115a5e9aa6e943545351465dc64beed48ce7579375431128a55af24088aab5474bc56d945694a5ec45512fe333928e5f8a2a5aa18899731))))
(br 34 (k 6 14 0x4645d93165a844653154a7260962ad1b29cb7498aa2409123558919a5e98e5797e65a84dd88851c452226cbf445624ac44acccb3759251469245b26f) (br 27 (k 6 12 0x15e66a6aa3a846a8cd6457919b31509bb1122298a442ccdd32cd21988dacccb3da16c92220d243acca326cbf98ac45097e65b6495af6232a12a4c12c55a3248957551464d94e5ba2859661) (br 20 (k 6 9 0xc9204910cb64cc46ea62a12ee3daca6ac442b4dd888b398ac4a896288b644c596555420a9a4c45195688cc44d94e5ba61) (br 48 (k 6 10 0x1b258d2465c648c92258cc43f8ce559764c51965a842254912266c65424089b46552565114e51960962ad2a2444af32d65516326c858a9672dd) (br 108 (k 4 7 0x149464dd2a3650dd50922a8d64a8d1d11) (k 6 13 0x544519262f5655997e65a846a87b59466aba96b55911ab791456aacb31509bb1122298a4444942bc9ba2caa3e5444de4bf98ac49588795f372acc746d661ec9cac50b6e90b46d96c9))))))))
(br 152
(k 0 0 0x0)
(br 167
(br 48 (k 5 8 0x14b56aad1b42c52d1b31d5a9b139558fa8da1649b74404c9364facb) (br 41 (k 4 8 0xbd24e4e636dd080abcbd306c68da4ecb) (br 34 (k 6 11 0xab28c9b1832f54244accb4a929c96288ab4a5a36cb0c7509ba2bc9332d1b15ebd31e0228491166a92f5b2284cb6497b32d5b5bd4b28e227d) (br 27 (k 6 9 0x26c579628898ead142549b25897b88acc2ad39578e6a5a36cb236938bd32e02284819c9522f5b246ccb64a227d) (br 20 (k 6 11 0xbd0bd50a32b314359e0288ab48daf685b7457a9626e36cb0214d550a6c5e99a57b74cb808a52a4bd6c8b3284cb6489b9ab275bd4b28e227d) (br 13 (k 5 9 0x46c2cccb93a9696a376d152589926c828e32a11e4a9364fb151394b5378da969395e26d8ebd) (br 62 (k 6 12 0x14b46d27051a855e146a12257a6e9970117a2f4af80aa42847980b06448bd60d533914248952809ba2ccdd638b35eb648d94265b24514d95ed5b93adea594711) (k 6 13 0x162ab42c93051c6542449526c9622ae22b307f28caf59a6c558a331cab24e3685b745a493c676222569ca8b35491542d839c96252e22ad1394555ea59374b636cb))))))))
(br 136 (k 5 15 0x161a2c9caf58ca352d51525474d52f4ac4ea8a55ce52d) (br 128 (k 6 14 0xb331c932ec21542ab14531caf50b541ecd5509026c91257af42bd664f9465d97aa915263a3c6c9aa5e85495e713548550a6c15eb32ed526aa54578bb549395e99add14554d1b549b26a97acb) (k 5 9 0x56551585662c349659bad905d54632a91831ecb0cacbd6c9715455339))))))))))
(br 102
(br 133
(br 128 (k 6 12 0x24f791666922495a3629e4f595a4918de58e2ea78832ad4e0de8ba9ea14d8a75685797b5d5e5673925697a722254e287398bc842be6e5ea428f8a12bcbd48e7297c645095a4e54f2d) (k 6 10 0x434891246915e48a3e5e93345c38acc474e24bdaaa750c6429cad3756944ac45691f17a8fa9e32c11ba266a737632c90a12254e142a7648c92c6c225b0d6088d8a9a2a3aa78c86f29cc14655b39))
(br 93
(br 139 (k 5 8 0x2b49ba32a12468d97f01142589354e4a15662280a32dd) (br 153 (k 6 14 0x50916308d24085344c851909b6ea62569455645526da5625510796ea1b274d51950c445b52756461115ba86a32204fa98893ab2dd5087d1148359b248c95ac1) (k 5 9 0x1011931b0835097e46d668b2228ca0210a33a84b130516374bf30c8cad)))
(br 141
(br 89 (k 6 12 0x23b49565614341a61a56a7250916539221365ba6b3329d932106aa9c8a9c54950c649388faa4a114eba1455090f54d74de576f25dc7317a96c9d4f01) (br 85 (k 5 10 0x2729ba4650d234564e29e5b0127234c84539276eb2414e56d3c4b2037726cb5a4727508ef19) (br 69 (k 5 8 0x28ca52a4c72c451a9c50a92548a38089b8cafc9ca32dd) (br 61 (k 4 5 0x28d5d5ac8cccc4e60317) (k 6 14 0x45ea626f194e6669196c53b1ca998e10e4496246a8446af485538c930453c66661422a57b018b8468d24fc04faa329e11a3e90aa35389ca8b013262e6b1629c97e5498264a3273)))))
(br 145 (br 89 (k 6 13 0x2c4a94451924e284b190a334f135465422851154898d25692a539588a1435394648a232a12c4ab29ccc28622449527d14950911286329cd742c53654475224fac90af4648990a5a4b6bb01) (br 86 (k 5 9 0x31c3f8b6878e622ccc7d1563ea56a318e23245156a59bd4717) (k 6 11 0x2ad4f45c32501204a92c48ba6642a8437a2ea591651a3d56dd0b111eab6ea6c465394594687846a6c4da4eab998ab21b63086a6d6356d0151d5e2ebf))) (br 89 (br 153 (br 140 (k 5 12 0x137274a78886f2355e8faa479224bd0f64d956c90acdaca59b90628d4ea1) (br 100 (k 4 7 0xa5cdcc72ac39a24aa98e55a841f53655a570d) (k 6 14 0x2a6a39e4915456924e892a486897c35522c8faac95a0f21e74ac494a9ad250d544a9508549f4a12b52311098a850d2a62339052aa34950a1a15a50d24e2284d228c8b26e8695aa14490d8892321))) (k 5 9 0x18e53514ab0a93264e43854c9d16578fb6b24e88863c0672869935d)) (k 5 7 0x1f51722f0111199a2edd29228e2e3eab44e45b93a1e63992a7))))))
(br 142
(br 145
(br 104 (br 140 (k 3 4 0x1370e26ad1531) (k 6 13 0x535b1624c121616ea1c6d892e8b2ab665d153746ce26a8a1c6e9b4924e858b11c49322495578c15294948c8487a9617743a294b4be4e354c196d4452d6e2ecc1468d55494932e1f31)) (k 6 10 0x524d9464c926264a323eacc8da4e3eb2c50a6290992489213669e1f460942a52ed961f4a52457eb50a15461a516329c88c9f50d649835d))
(br 133
(br 140 (k 4 4 0x13747d4129631d4e55d9739) (br 104 (k 6 12 0x1592965d8bb2bd566a8b36387317d77292a09f6368bcb4639ab1f0a35cc832ce928aaa656686a0cac5868295c9c55d4b46e9246d5750ec224ed92a5495668337) (k 6 11 0xa4a1aa1256dd24445ca75092a14f5d2d54fa496149cb1869ba90b2486949294a79165aa82b35082490a1be9b4145dbad914ea08a0a9e1ab68a75067ac1)))
(br 101 (br 141 (k 5 9 0x29e53a2ea11c453ca526d4237682d914244993210a0d854286b0445682b087d4dd2ba4a42d1) (br 169 (k 5 12 0x12716d57c8d464e6bbac6439365b519579515064f4b) (k 6 13 0x2e75749c4eb3655a2e274ab4dd4635537275b33667b13a932ad66544caa828bd1ee64dcab3544d91a54abd0fc1d2c5172aaea823553751697632ae9382ad46b19266aa84b1e2d1f59e975b))) (br 140 (k 0 0 0x0) (br 93 (k 6 10 0x374b33448b8a949c49a1caf6894145dbb2b08dd05ba4ada35b28224e4395f2b6895d68d674b07d5f86cd052b6e8938d557cada343) (br 89 (k 6 8 0x4548aabcaea834b1415b91a57936c7283271b248962a09412d642505610739ba9e95d2439c85a31b) (k 6 10 0x52c7d12c7f0a968abc9b31ca0c9c2850d6c99214f0d908c1558a12a451a2eb12ac3ea2ec96e89694195a8d610a197561518a395a6f491812dc9151c85a31b)))))))
(br 152
(br 101
(br 87
(br 145 (k 6 10 0x29a9ed4d2d2a696dbc8b96b0d13637a6b372ca4693e97a56ab10d64a32889529d232a495268a02d5) (br 149 (k 4 6 0x4cd532a651aac235530d08964a429d152d5) (br 169 (k 5 7 0x46455a1ac12daa8a32c914aa934422d525b53d2ad82648ad535a34b) (k 6 11 0xee4fe0c4eacc4568ec1dcc5b84a8fb55296d1282a55588c96ed155468aaba745cf62f6a92dc6adb487d470733167b9919524a0cdc9d2acd5998d5275676b0d151cf6516d6514d52769763))))
(br 77 (br 145 (k 4 8 0x10117654a222ad8264ccd4f17717) (k 6 10 0x4ad16a7d8d830a306f20d7a8ba5d4c5e88b215aa22ca32ed5213a869566aaa489888ad4f52d127a9a04b690f5ea5b370bb54a7293c343faad8231e8b93f3717693c3427a4e1f4fe51d4d9333)) (br 57 (k 6 11 0x23e1533358eee19839183334551a464d14068297a9468a02649f454471224c922e8faa66632486aa5011f64e3f8a8ccd4753) (br 62 (k 4 7 0x3250109d54912435a22ed922ae02a5) (k 6 13 0x54d61297371930d35453a74b1a469985a95246a9a8b28ea6346c20ae4fa833326693d4c93977239b84693ea0ccc939475310a37c8e1a13348e4e67153a5a5687a8d5622d3aa5)))))
(br 145
(br 89 (br 104 (k 4 9 0xaf14a48a0c488a5b51223b5fc57d244895737) (k 6 13 0x2c5529ca4e9b1528089b1152b2f49121d62404a91cc872bef28b24e4395e638a913655ac6666f0a12a4435362d9565db26667d0de3e91622d225ed3c2f5012854a1548d2a5223255eb5)) (br 93 (k 5 7 0x5fa941f49bc5d7e9b2bc31d0d4d8fa5aab49b87d142ad4355ed1) (k 6 10 0x2ad172d4514a99596d5fd49a588d434869f42beda9bc9c9791a96a9556d116a959534bc39a9645c7d4295993a4556ad13345d5643afc18f331f4a3095ce4a951c5d5a0a999a8d7e9b)))
(br 93
(br 161 (k 6 9 0xb545c58acc49966a14043eab41f50d68a0256abc14249ccd412da9bc5d7e0a12a666a09847d56a029b) (br 165 (k 4 6 0x2947d2d55b3308cccd5ed1) (k 6 12 0x14117e55c5c16254a6cc2305112855e438fa5a88696ac92c56612aa946460946479199b8b16aa6c649f44596a8710e3e936b68a12fa6ec1c9d7f33137998354814350a58a3e8cccd5ed1)))
(br 89 (br 161 (k 6 11 0x564c948c9c7f43ca313aaf26ca588b2dea3bb96b1eec62ac7b52ce652e9e1231124cacd94bd9386aa8b4b4ac8b578a92149143ca32bc9ba924514264a327d22d3733) (br 165 (k 6 15 0xd126d4104488ebd93ecddb58d4b6b247e9a46682354b6a4e8cd15375bed62dd0f485195468e526a733) (br 169 (k 5 10 0x152ac9929cc9ca0d8cb2a928f8bf45919cdb16163652f4b6a1aa8d251f4d9279595733) (br 177 (k 5 11 0x3ddec9badf6b17b49d424890f22d62909929b06ad356b4f5555654599945a09a32b) (br 181 (k 5 10 0x366b9c9d6f22296a5686a3e444a0a7b59222b2d355147e4e51e2a49c55c66df33) (k 6 12 0x2cea3b454116ea3b364984e98e57ded9b60d273d9455554d59d4795848d3c4b316732e6d3aef27558a921ac90a96ae6e959566f26ebda56cd8af43e8e5322d3733)))))) (k 6 15 0x13352cc743c8a9524d4b72a54a2a78ed997c8aa86549a4295a2889927d18ea588c99a1e638c711e2c3f96e4b049a236d688893253953a02404fb2718e9b0a96345d5350d68936af)))))
(br 147
(br 72
(br 133 (k 5 9 0x404d10a12bda260a5b59166ce96348cb380aa490a5a4da7ac9166d9) (br 141 (k 6 10 0x1f4d92874129c142d1a096a0e6b753acc7b23268a2c5385a98f0129d66932025898264856a8632ab) (br 149 (k 5 11 0x304d11e453acc8b047558bac8a4c88a2480ab288aa468a7ac9364a09669b) (k 6 13 0x68c65412a4c92c4d90c9b2a3f210a78cc4411aa9565165b53d25501a5844b44c12c501202ccc44809e44b602b8ab258a22a91a29eb245994227c4596b2f8895f195586c91680acd3723))))
(br 87
(br 133 (k 6 12 0x1124b50d225a260d641cd9358d232ce022a70d609633914168a7258cb380aa465a821756699886a8280accde5a886b2cbb68b6429e72909a2c9) (br 101 (br 145 (k 5 13 0xa92989c4f1455656daa94a5da7cb3222452229ca027d26e214a9869566ab449ba1a6aa2cb5) (br 149 (k 6 10 0x16f0ec9ba1eb9dacab13358cb3b5b66318a0a0dbb18d578f66c304d932642b0a6a157339c8d947e8353) (k 6 11 0x5ad2f58c4ea5eb316629b669788cd156f24246a83371b2d5b590d4dcd5199551176b3d83b07daa9a297aee9f55ccc8aa5ea2a829a8aaa6a2b4d1acc84aac6452a6ab5d449ab1b4126aacce66753))) (br 85 (k 5 10 0xd1224485a29504594c8311d236ea849b1624499254889325a32b08b344b59197701) (br 149 (k 5 8 0x8693a8316cb5b1ec1cdcc19274b0a16c912549a264a02b3) (k 6 10 0x2034b22c404fa45a6c6c9526496b3d9114848d324b5a8536458c722da33315d6e966569454dcd5688831f48b106d126c275baa12cc68ab666bb)))))
(br 67
(br 133 (k 6 12 0xa7065d4d2320eaec68b3a2879624892a56b011129cab321072565013c91254b4427c294de41a466746c549cd66344dd5d936d9) (br 101 (br 141 (k 5 7 0x24d23143012249ca825396ac12825a94ed916ac9) (br 145 (k 4 8 0xdda2a6e4ea1b9521a4e9752d) (br 153 (k 5 9 0x599cc7f2ec4bd598c9599090d88a737b23288a425d1825e9924e8fa554a55095a4e61b95) (k 6 10 0x4bd77b9d2c13b2b27c4fb98e6831162826314c9395d8c44a72809921cd37a5acc60a0244a72648539cc809a260a2e9753)))) (br 93 (k 6 9 0x14116a68a0c931a245b66b31165995a4dda22f56b231514861a9ea325688fdec86975a3331162b56b1b) (k 6 10 0x18c93273230e6878fe484b1126d14588b4d8672d432a2c2ba027f9582c51633cce9625a8b5ec9b23d4b9186c953411934f1cca09425499239ad4a722e36b3))))
(br 62
(br 77 (br 100 (k 4 9 0x5c561ae94e99ce49cd445997719266a794f11) (k 6 10 0xb35297a4eb64890d53cb125754f9c91210abb2fcb36ca84428e2246bd2ec50accab80aa46595d5e54f918dd99c44284a98d8a159976142364934aacca72ae6719)) (br 133 (k 4 5 0x224a94e42556665b649c9b2c9) (k 6 13 0x9e5e9414448b2ae66b3282469115590644516235272b053d4c695048d27d663991649c6c505ba4a9665f8ba5b95abb04faa489808b5215421564faa489688a724c9f6c850ce4d144592cb)))
(br 57
(br 82 (br 145 (k 3 4 0x1565dc44d9) (k 6 16 0x9b22c1d57d2dd6645c6c932ac999165aaeca0abe979262ee46a5ea0dadb30cc932ae66b1ab64049ad451547c44a326e95a86ccea658c93163a0a6b538db2c688c9404a7344b5658d16c8a93663f0b)) (k 6 10 0xcb0b36ca228f84f54d962ed0b32cc333054a3f33405664b6168d9bc8d9666e9968b2169989343d96a7))
(br 52
(br 77 (k 6 12 0x65d4c8324d43145355762189e638bb31cc21aabb10c4f31c639848b330c34f1ba80a562fca944486b0501658a1c04b1504a1c663614301858a159a2c9987f48c9e8793942d33142b320d166f) (k 6 12 0x63aa757116558d6b30b51bd56479062ccdd458a0a02ab275272b1665a9171b07f2d48b5990655c2c20cce3096a1b89e4dc494348127516cb053998c14596abb))
(br 47
(k 6 13 0x88aac55a0c93083338b627516cb08324ccb999165a95abb0bb49a860a62eaecab43cc72da459987f31e9e48c176a11650d91a66cb2471b42d1624d43538de9b)
(br 42 (br 77 (k 5 13 0x23d0d35576218b627a1e63ccc3f9826f1aa1c57a4a859c0511548d52a51158a2c8da86a7) (k 6 11 0x2fc458d655acc1fd1e63a1a44556505272b0b5598b345846acd271b0bd3f92d47cbd459064b5570b0b320c93338a72d9532048d4bc9f45b2c20c9332cb3999162dd6abb)) (br 82 (br 93 (k 5 11 0x27d4324c498ab174b726ecb2fcb3298931bccc50982305214059659a2c22cbf24d962e96eb5) (br 101 (k 5 9 0x1270f0a631a46255662149d255562ac9d4990667166404c18d8b346e1a20c9f4093a8b) (br 133 (k 5 10 0x4d8bd3facc4e9362da0c9c8f2449522da5a8f97a8b079224c95092316e5aab) (k 6 10 0x8b26c31c8b2b9014e5622d49da091b2b14b278725ec8ca094ea1a46504d12d4a7598a7232b345846acd271b11116b4195880a8659a852d24e3614242a5a8d4be46ab)))) (br 162 (k 6 12 0x46d0b2ec5454143cc7609628883caedb33312354d966ea0259a2c998b342d16879bc2026cd4da38d9568590699a86a7) (k 6 11 0x22d4129c8c8479aabb43cc79986c9fcc13794e2a454c65176d2028c8bb43cc72cc8c98666216a7a667f43cde08cb2cd55e966a13046eaa51620d3350d4f59)))))))))))
(br 162
(br 77
(br 87 (k 6 12 0x4194654c2cbb1391cc80aa6164ad4115288ccc7d5dab455976dd2321aaa1275b28891248d19445524341bc7c47156a160a02cb07b46542489332ee2290a02b30892a616a7) (br 83 (k 3 6 0x272c1444892c4d9) (br 153 (k 5 12 0xa8a844f4bd8c8d254ab2a889eb2e72c12c45498258c445191e6598288966d9) (k 6 11 0x2dcc132c60a235d1525ea96ab98f4f09328e36b591b28eb646ec62beb6a3e9ac6ea654d638590f95d045d8e63f8cb519018d98f17))))
(br 72
(k 6 14 0x152d122c399119195295aac2dcd129cb5a58d1ae8d948ce654acc16e8b16d3331cab28e96306ba464c1364e6309530b0ad2ce46116b34ae662b4b385956548c2af)
(br 67
(br 87 (k 6 11 0x8b1398ca5a8f9194d4b7a594ba9b2cbb166518b7c64b74d56d65c8c448d254cac23ed9484c123f0165952568a12a5015994b2cd332a54f0b) (k 6 11 0x45acc830632dd6345aae284c157636cb0a92c512479ba568cb4ada2a316697a4c0f2d9225965f98256aed0f))
(br 62
(br 87 (br 128 (k 5 9 0x354ab28cb30ab28d424492a224a9539670b1668fa8e87a228ba96cb) (br 136 (k 4 6 0x22e66b32ecab149436665b646cb) (k 6 13 0x42cbba8b64225a3490b0c2cb7184bb545b234a84baaa25d566ac8689259d6c8ba3895aa91526ca174114985a4739142409a2a8926544bb91946558b3224a8ac2a0b661719))) (k 6 14 0x2cc2d51232cf23897523c954e4712cd53010b79c95a388ab2ee32a116e4f906519262a4b76591e4a9662dccb5094ed9062692a91fd51464527128cec59d24ac23895ad117655933658aba1a4711))
(br 57
(br 82 (br 83 (k 4 6 0x2cc930aea0a5e5bb2d0b) (k 6 11 0x37496b44a5ab645a36498b55d9534bd96376164f15624cab8d8ad5d91122319919771a58926a90d4d2f658d9306176d13358d0f65856ccd76182cb4051f4b4d98d871404dd2b61741)) (k 6 15 0x688c1444d19990fb994bb19334d52f47d21346a6cb196a324cab11f2ce66bb1664994655d0c47d964594e59c2c112ab28cb3689ba42d5b23))
(br 52
(br 87 (br 133 (k 4 6 0x8328c5498280b2c8097651ab454a02b3) (k 6 12 0xd1272549392a666b32ac15b432a5a28b8dd2ce66bb25e546ae9ca1e22e8faf6a928319327519989cc8ec64cd2f4e521a98449a280c6419966a9a5b2c30501549212aca32ce872b)) (br 167 (k 4 7 0xb309d65a2c7f1665e95aa32a25ecccc7) (br 177 (k 4 8 0x16a9991625accbb13a38aa2cb1970b) (k 6 10 0xa0c65511c50b12b55a3628c8b658cb8588b2d5763746f2c4c716abbe38611bc8b2d4d1d997c55976658ad344bf51850a2cb5345664185da8c459a26320cbf77))))
(br 47
(br 82 (k 6 10 0x2a455c8ca08aea9aee2b5471b1124588318d022b847285562a61a3653acb0c23751653c2c28319366664596abb) (k 5 9 0xd12ac52d4652ea645c8b2d4d1918c1444d199b2c519964a95a53c2c4588fccd2b48da2bb))
(br 87
(br 133 (k 6 13 0x28c50976a4a72449812ee42605392ed8245d5280b2c449825d91940552ad0836096228d1254a9c285b21e976448a754a02b3) (br 101 (br 149 (k 4 8 0xa0a72a49a280aa480add35) (br 145 (k 5 9 0x445574e46ac648d0cab712f32b32abd4468a5f35222a4a436d) (br 169 (k 4 8 0xdd52e33334d52f47d21) (k 6 16 0x23f194d49d053a83194bd2d4450f5090faa84b1ecab8696b59a3f33135a5a8c2d7338ca5e87dcd63)))) (k 6 11 0x2a4894e4d9152d114390cac8b911344dd2ce661a26e96733a59171bb33a1aec6895a2eca9112d159c8c68a560d74b2969cdec9ccae46a311968921465baab)))
(br 167 (k 5 9 0x24c54acc9192659837275968b0a72f51733156ab9fc0e6960e5529c90ba097aa3246c7) (br 177 (k 6 11 0x50d330a957546459271b15abb2dabdabea896ecb1016e95a65c2c32c8f2fca15a8c246ccb688a320e2e0f16691aa2658ad32e164b) (k 6 16 0x11c65e6c711765599659a57414bcb11770b15665976a181e9a28b03d8da565b13d6f4ccc71fd0f2a4bb5991722cb5345461a245a8c63a1e5dacc55996ab8fe87a0c9777)))))))))))
(br 145 (k 6 13 0x294d154a96374cb308a9304e7193654d1a34919668a9b11065986dec0933398ab31cd5a5c84365aa63a1b2d) (br 101 (k 6 13 0x4844b5214547347f06456e63549d59d2ca5b46b5ae75723e85d8d5322a554d12954242d663ea3f33) (k 6 11 0x26a4b2a6498fe8b0c6466aa9b14b119485173353886ccd216891556963232a4a4253ccd3613b334bd394352147d670b1354bd4d4354145d2168936ab)))))))))
(br 95
(br 101
(br 91
(br 153 (k 6 9 0x3996a45a6c24cd925e9db589d1fc80a326cdac9a27cab68ae413f014c5115489d27d7222c8727c81214b968b342752725f173988327e1e29c9f1ec9ea5) (k 6 12 0x2beb3c9d6f15b47c93938d95ec5a93e4589f0f9d93b10c934bd8c3457266e0c3664e2ce7f22d7b9dac6a3dcc6896a3664e8bc8c1cc8b4ed4710ec64eee60dc875552726d260ff01366471b))
(br 100
(br 139 (k 5 10 0x466273d36673574552126226d46356265c88757ccd1b) (br 104 (k 5 6 0x3f9271f152a70c68c8fe54aec2a54a438d55797315) (br 83 (k 5 13 0x1534cc073a9c9e765da368992744d2b99a1c95cbc4b946932363faac5290e9f) (br 55 (k 3 6 0x25e8993e499b333) (br 48 (k 5 10 0x11b08cc9f2ab688cc9eb333266a508799abc48666b925713) (br 153 (k 6 12 0x732ec46e76a52bcb92aa529773144c49893a9a56278bb4f9f4306760ec4f27e6227e4e89a561b25e2b9562e53e29246978ae09c3b1ac931f5563709f4d893cc4fa5c95e45) (k 4 7 0x9eae3391c54923aa9d4511)))))))
(br 94
(br 92 (k 6 15 0x8180a8480dad1f454a388b9d8a647e3741236639bc1569b21c8b22493276d6031484fe30a84ad2249d1649a2754a51d494653189ccc4993a44c5c49a728a9127d) (br 84 (k 5 10 0x8dc648dc05311572711b80a231347433602691124ea947d) (br 136 (k 5 9 0x24eafa8431e02a3a2b395a54913950c648994a89) (k 6 13 0x22b391246952493a268e8d247c99c559a52c641553649d39408a189a622059a2054a26252ce5493089cb026aa853144ca523240b35273486921ca50a54c4cd9cad2813893144c53a2ecd2951301))))
(br 106
(br 92 (k 6 10 0x1495048acc5212375f17da9aeeb5a5e5594140676406472708a8f45d9899a8e8515159e9351d5091f3661b19) (br 104 (k 3 3 0x21c3ec4caf) (br 108 (k 6 11 0xec6327d1b05da4c6348c7b9d93e9b2324dadaac93b48e4eaf1195088ca86aa525113ec4c869128c93b1d) (br 68 (k 5 10 0x9746c4cc6f29d5d45d9a28531898b56c45ad45694dc0450a1f11) (k 6 13 0x28aac95b192d4af95f2028ac9cb2203593491b11a86a6c99a46af2025393a5691a8ac4c0f6abb073380a2a4e93346c7318d1353a2ecd47632a1)))))
(br 79
(br 85 (k 4 10 0x10ccf272030f31ca31ac892744d912a7) (k 6 13 0x54ca918c404b9224a91984f4989311940c048c8d2c11ba86aa463a6ab929ccc2e58e4cc9e2d9464ba3717093518ce4058e6f17250552889f480927334854489749b44998c6498b689a365d912a7))
(br 73
(br 82 (br 68 (k 3 5 0x3456a7328cbb) (br 104 (k 5 10 0x11a93a367324e6d2328697293a368511ab513c2e476c6ab29710d4763210b334051aa3) (k 6 13 0x18f1918e87c448ca22b525c93a6a26293d0493cbc8d4763228288c648dbc8d215d1d23469acb04639560a4594bc8d1a583010e21544f18e6a26ebe2d533939172d632b9))) (k 4 7 0x93a1ec12745ca8c26d824a9a23e93ac7))
(br 85
(br 83 (k 5 14 0x2b4938c73351b8ca8414a89c65271fc8ca6d694e50a4092726c899fd0ec134489) (br 78 (k 5 9 0x2840261dd4d2b99aa4891128d91b54c5c54a7a7d) (br 68 (k 5 9 0x4542bca3a987640657331bc1fc6328da2ae9f451a3717) (br 63 (k 4 7 0x5090e46947331f426693b348746942d1) (k 6 14 0x2e446b0443b4409d2b0ecc72e4a911a50946811825091a459989b37861c1f99a8e7328caf31e2e68c0428a98ccd1b21f3b0a9999a327146af24e46a1e026b)))))
(br 145 (k 4 6 0x5ca361ed8f0117766d1b8baec5c9529d) (br 139 (k 6 14 0x13a8fa8cc702b98eabced46bb0b9ab9012ed8e96c4c2d63da6ce6358a08b62ec9eab95d061cd4e1eca7379574388754d374349d5787b1bd8e276a0a5e5dd3ba995d473314e54cae8e90f1b) (br 67 (k 6 15 0x11b2663b44d2b05a9ce4e1bac68daae1b35b57b5448d4aede73a38b62249d5792f53176630c6579764ba572f) (k 6 14 0xc728c454bb14ec6404d14190d21a5c8ce3b13cc74ae6618e2644ebe31c6b2bc57a2444a9ea644d53a39ec9d)))))))))))
(br 137
(br 85 (k 6 9 0x40480a22405a35916268d248098258ce4989ba68a4e29d154db24608c1ae89aa9315405a2525775955156c9aa929fcee662b6a9a9c9d1a2bb4062f19) (br 139 (k 6 9 0x1339da4c499626aa2d2b172589926a9192353ebb0c9445514e8b9538428ba51b24b93557605095c939ca66bd356029b) (br 145 (k 3 7 0x6c9624f9768b2d4d1) (br 79 (k 5 6 0x26ca308d49919235762d4a74dcec49927235772f) (k 6 15 0x64d44aba7ea4c6458cd432e939360defcc3e9d8f538de2c51626315365016896b532a2b7a4f6b099ced2610f49cd6560e2609aa932f5163248d2f5465d84cd2651ced2b2ecae11646676932ccc72f)))))
(br 141 (br 147 (k 5 15 0x23e6cd04b5a9ac62d4f641a6d6b1263da733b48c6f24637acca9a46406d6ab) (k 6 11 0xaba9a471914e589768fa7a2668aa3ec10f6d94d86ca6d233b09f2ee32388fe14e5aa4d2345c9f32536b91a253aca8aa3e45cab1c602cd0d94da7b1d)) (br 149 (k 6 10 0x19a46a6a4dacc3f91a24cd54daec405363266aab12641837a4d661370144480a2ac134468b253b2769ece55727) (br 145 (br 85 (k 5 9 0x27693893b24a14eccc4f519267393464e1373345e63011a28e94abb15e93a3ab1) (k 6 10 0x1a2c92c45899a8b0b127d723248d3459a0fb330dd172d54abb1264694a5a9161f4b52045d2668bb24d55da6cbd2024989b5297634592a3)) (k 6 13 0x1aa9314ab107b938919d99a45cbc9389d1f536ab19a2e4649aa9b8b850ae4814441ecfa539a24d45d8bb24d5172b19d82668519ca350902809a2cd09328e324562240a02a555aecbd))))))
(br 93
(br 99
(br 92
(br 88 (k 6 9 0x12345ebe7f13b4c66a631464c939568993463a324d14e59a9d88f27e270b2624ecada08852b666214ad6890b4ec9f48d3327) (br 79 (k 5 10 0x9529c5317c91a6c7b0f65d0f242cfa2d92ecb28c409196893345e429888123d42c9) (br 76 (k 5 10 0x26c5f14e2fa5c18cfa86a8443561565195090268895a929aa7299c2d174be42c9) (br 73 (k 5 8 0x4bd3f16a9fa2e4d8fc858c68c9364f1363d92e429fc4ed319990b8b8815a9a2c9) (k 6 10 0x22cd114b171a22b8ba518a3408c657d3f4bd1f27e2fa3e31a14cb28d4b0b117184a73c8b65a92e1a30b4bc98ced927b)))))
(br 77
(br 100 (k 4 5 0x88c5c9fccc4fa9c85926b3) (br 108 (k 5 8 0x11f52c2c8fc8c24d3348ca752a7c27dbabd11f13c46a7d965e93322dbab7) (br 80 (k 6 9 0x1fc4f18c2327f47d4a29444d4a9980c2c4063e9f91e9320249a224788b8a63eb2d4a1e5ba9f13e47c4f23d5a889ba247274c602b7) (k 5 8 0xad17a4fc452129cb32464996e5293e14ebd2d4a54c89f24cd514a4f9aa89a64f301))))
(br 102
(br 104 (k 6 10 0x12f475069925c4ca34a325e20c85a5f133f84c9170b48cbeab1322495650a7c47d6156d0b404f24d4b7236920bea116e8323d32b1) (br 88 (k 3 5 0x1168b9114cab4b3) (k 6 12 0x29c8f0b72ae2290ab47d13985a461fd2f17d562953e525195e8ab27e622ac9f2f622a12626ea0430a2e5282853247ccc8328d1353966c9106479ba42c4ba948114a47a7c3394647af54301)))
(br 82
(br 88 (k 4 6 0x2dc9994928e828bab447d16b3) (br 100 (k 4 5 0x4c66689a9c978a148616b3) (br 108 (br 89 (k 3 6 0x11349e5e8f8ff0b) (k 6 12 0x12744c3e8c24587349d13298b21f48b117332fb740f73328d136e9aca0a6645a3a899dc14d1349ca36ea543b8d628e3e1dc5e2dc9e57cbe1f48b14c5f1ac95475274fb2c13f3b4de668ba26a7)) (br 76 (k 6 10 0x938771944c24d424a8facb11999a26a708fc2c931ee32b31155694e59a271107d2f5424a8659cd3348d5a23f0b48d662cd4e1fd3f2ceb222ea129d3f09e3fcbe2701) (br 136 (k 5 10 0x205968fa2a5991f49cb72c8d240632a1091c9d4544e023a93a79) (k 6 11 0x8ace4569a5490ea7911322659a154e0a631a469f24d965b88b45d5b19097a16a0a845096672a48a149c8b9264fc4e3229a56a84d22b49510a1f67aa6a5a3688b56a84f301))))))
(br 137 (br 47 (k 5 9 0x2b826616ab3987f3f23d2321623aee575771ce469f) (br 52 (k 4 8 0x1171572f0fe1f0fc4f1173f87f3f23c6e9969f) (k 6 10 0x156469f455868aacfa1567d15658906fe7f1924f22e1cc55c2e5e2cd264bcb324d171fcfc3ea3c344c93e91a9f0a14c4d95e89f649620ee88b44a13755655))) (k 6 15 0xc909314c6320c106992567685a36a308f47d33235b923559aad10b7564696889f24c85234d56cb2ca707f18d92b3))))))
(br 91
(br 102 (k 4 6 0x13922e7925e4f91a8ca6425d3227d1ad1) (br 142 (k 6 16 0x52ca29aab0a6e4b92f57d1f27c4f94d67a588b1cc86add8c58d5e3fa5e8fcad0b46c4ed374ad1742d5e4ed0b3fa5e8fa368311f3e83f9f4e64da4cae857d15374b487689454b70e484d193a3723) (br 77 (k 6 9 0x29c45d31918a624e9884723999269f099ced231ba624b91b4ce4f1f117648a0a85b24cd2332532af) (br 82 (k 6 12 0xb0a1a4cd23a2cbc48e5e4f0fc91c7c49ca631ac69f202a4952205b24cabc2026eb64995793f591332662246552236834cd238088348d3746db33b23254a0331) (br 87 (br 152 (k 3 5 0x80aa48ba844bb44c9) (br 162 (k 5 7 0x2224ce02a9152d113e19542284d546b6495a1652d1f99a4621d231fc6d4692e99) (k 6 10 0x3e9aa4093b331333e8c641a4727137274d53ed8c8a87320d2393e04938c96aade49ec224e992561b6d2463566658d234ce7759))) (k 4 6 0x25c91d7c418e699a472f2671f))))))
(br 94
(br 79 (k 6 9 0x10e66a8319247211429ea326e850a6c7d334cb371824cd418c917908a549d1380c6c54a7444a223c952d5) (k 6 12 0x1aa87101304c943cbc304a1444a9a29194f4c92a5012853a6a927336371f099237013250e7f0feb7a3e1f499a1c639792f47e1647e2ea7))
(br 106
(br 87 (k 6 12 0x1fd3268a2f231668b8a745cc62cc9720c7f0b10b4c91742d4e2a51a2d93a1f49d649064b9ec12c814c94e649064b856a023ea651a8720254992364a94692e9f) (br 79 (k 5 11 0x48440d064e8c952b92348da662362658cc6870a78c8faa0a6290a228091a9b1024ca22cd) (k 6 11 0x93a16870552350e54cbc106688e631d8c46acc235279da5f3343c7c2cc8e4da6e2d87b21c9b4b9fc18cfeb7a2e44ccd97a3ea7)))
(br 79
(br 82 (br 83 (k 3 4 0x332cc631028d93b13) (br 139 (k 5 7 0x86d5d1b05b4dca7331239d9234da4cbdaae99c4c9d8faa3) (br 160 (k 6 9 0x54c349d46d372e440972549f45091a9392e0c78768c508b64b94ec64ed2f42ca5a4e666111b4de668b) (k 6 14 0x4442e49da588e2da5e11daf85857d1e6e26d0b234fb3308ca168f8c9869024ea369bd5c8593c7b999848c982889b21ba46e7d1f69c23a478f2277751d2f4de668b)))) (k 6 11 0x1f4b910e4d95e5cd743e95e5ce1d3117744e6e49c871f61a8d97298ccc5c95e98a3a4ce268dc5c9b9195ca1a8db4489936a7))
(br 73 (k 6 10 0x76a51f485a3a64a1c648a0c2d2e5f13348e3e67117858aa3199216344d2752c2c8d4bcbc979dc1a51d4bd0e7f) (br 76 (k 6 13 0xc6a50cd4763222e4e2d6163191a870b53252f4397c3351d55d6f49c793250f1f23e11352c2ca2cd5279791a9710b1ed42232549ec9b45c91a2e6321d9246abc2b92f438f67f) (br 70 (k 4 9 0x21d1f1b29703e95a813da6e438a98693aaf) (br 67 (k 6 10 0xb529c45ca7858f68ec7c998c185a6a938aa45cc72f1b260abc46d333f9338fade578d191a2e267190ab27246999fe5ec9) (k 6 10 0x12f0a597a6f0b45c99c7c324918e7173188110286a842aa666894ec93dabc539fc2945f47c7f2bc3f8591949c32626b1a470b11d1f1fcf697))))))))))
(br 91
(br 101
(br 153
(br 102
(br 92 (k 5 12 0x68845c051542cf29f214872ac80a6c68a64268e2145311c4f29d) (k 6 11 0x222b8aaa98ab2790ff392621164f93b452de87c6c52906ab808409064f91a7929622a913e4688d55919125495284fa5e8b20cab2948d54b4423e86c86322742acf2a7454a588835c551f29da299))
(br 92
(br 82 (k 5 10 0x202a4c3c808bf4114f80cbc9f2031f42c1f4f241942d90fa9d) (br 104 (k 4 8 0x42d1f13e4290e4c957010fe45a4cd9) (br 203 (k 5 9 0x2bb0124739465491174655e5bcfe4f8c987d6521141565b29ca3261c4f46d0f2be033b) (br 181 (k 5 10 0x11949d59205915c4c917f3fb1e59d5e97a1e8fc042beb3211898091f4991f3253b31) (k 6 10 0x8cd0571282d9324a2ac693ab2a7c0445d3a8aa03312b298c8423f194e682649455355953e021b27d436e2909411ee63c3)))))
(br 82 (br 152 (k 3 5 0x63c04d129c9d) (br 157 (k 5 8 0x7327487aad0d46c29c9da289f8da1a8b202859564ea1aaf0732cdb28593ac7) (k 6 11 0xab27448d1b465b24e8ab28247eee97dbdb723e2b91a4fe4c97ce602364a954495a370185d149b8834bf66364a169cf64bd564ddb32af1e3646c93aaf1b286c3d1fb589d26ed99187327c6cabe1727))) (br 77 (k 6 14 0x794ed42889930f17c6f27c2e2d93261e2f8df592aa93d3c87d14264d521a6aa34c92d5b2134c93a8c94eabc3c99331) (br 87 (br 104 (k 5 7 0x54486cec809b36d2db4f203590b5808a92d5b24ad1531) (br 203 (k 5 9 0x4e519505114041318e8311950571545b29c8aaaa53921c4f80a2345) (k 6 12 0x10149d213251910f80a828cd1464cc45489d6483928a4eaa4d580840a848b21c5090e8d264c90faaca75b35519f5448cdae8a516b2a7a62648dc508a2ab2a12d5b24c49f2d5924d))) (k 3 6 0x2ce59a567f47c8b))))))
(br 145
(br 143 (k 5 8 0xb94344aec7450cdb18d996b1c22295b6531a29274b192405b2889a30f) (br 133 (k 4 7 0x12b27c4f92eb39672712f4c9a25ab1ca7adf1b) (br 128 (k 6 12 0x262c9b1c66abaa8dbc5ca622e4c75793666c3c98a77391164c96a14a66d6dab1fc93638b35594f4e53b5c93d4652f485316ac9c3557266a4f1b) (k 6 13 0x264b910f46e3a4e4a59da9e2951b1fcbe22c9746d0f4d93b46d0e22c87a428cb451753d7260c7f5bca5d1c5ce95195784c9a3af102bcae230a4288a322bda3992d45a9ee4ed9))))
(br 89
(br 102 (k 4 6 0x14e8aa16d11566394a46d53012164f93ab9) (br 67 (k 5 8 0x9722d634ac3648b265725294f8ec6c07e4e24c9e1924cb652f4b) (br 82 (k 5 10 0x8b0e627916b9ac70f13a80b1c87a4f2b0ae1991a8e93f1b18e8fa9e8d93f0b) (br 57 (k 4 5 0x9eb64d1324285b222d3a2149d344feb9) (br 37 (k 3 5 0x12eb91733b49d0b) (br 42 (k 4 8 0x3646ca1645a0240539ae8ab68932b9) (k 6 14 0x14950a7ad94c454a16d1216c911f456c61a28a9fd1f93822e825049980992989a30f4e445a3f279d93728f4f49d5f28e8fcee3630631e3ea3cecbb8dc4ee3f27a586f5ac533449731e16b9)))))))
(br 73
(br 77 (k 4 6 0x12b46c9f0f21e8585c8fe3e4fb1d83) (br 67 (k 4 8 0x2568ba5c4f5cc4763e8b46c46d2e7f) (br 92 (br 133 (k 4 6 0x1fcb1a364ca2e9716b45d2eb9866c7) (k 6 12 0x24e8f91f364e62fd2d6f18e4f9330f139638c7a59065054f0dc9987d8c8795f4bc98a3e4cc3d4bb1cac47cd9af87f2ad0fa3a2f1b2969d8fe2833b53c9987a378309f639163fa1e21f1b80a8f73)) (k 3 4 0xb1b648aa16d121773))))
(br 65
(br 185 (k 5 10 0x1274ecb7886c1ab69db646c95f2b20293adeada367f0a56cd4427e4e49ec61fe370b) (br 133 (k 4 7 0x53d2f57dbc0ff2b1dd5e49d2e1de3763) (br 165 (k 5 6 0x263832dead8b94ef06d915b60db33d1636c97b1f) (k 6 13 0x6ca028fcec9dd6d6f14556d1f2bd271fc4c61e8fa5a8ca7293cee0259d8323a8ca3e93cec9db075b6c86aafa939279bcee2b6323e47e76337071b))))
(br 177
(br 41 (k 6 15 0x6326266e0c31a3f5f0aac3d454e511465b2809371be2a8f8af1ac7f4b91f93cec8aa3e4ec95a1e9398e636cd2ca299a8e9368f9af5ce4f0b) (br 33 (k 5 12 0x60c47d5e2f98f46d5f0deafc7d8356ce62d53666cec1ce2a8face1728b1dc9f59db34b12f0b) (br 17 (k 6 11 0x19b8323f6b0979fd1f5790f56d1f9398c256a3af6c791673878c1aced947d8f3b276504d515d1d31c6c57a361bc9b6392f56d474ed1f46c8f0b) (br 133 (k 5 12 0x57e1d1b2f609f8f59e4e95a8e63a368f96c4bd5547e56c789e8d91d4ed8e6f24e578af9598e97) (br 165 (k 5 9 0x1cd3b150632f53b1f2d6c1a7615e8dd148fc753b49cc623ed5a8e359cc26d9) (br 141 (k 4 7 0x4ed830d58090f5bcd16c94f8a8d153e3e63) (br 173 (k 4 7 0x12f69d8f60c203795561e638c711d9b2f63f3b) (k 6 10 0x2026ca2b6f1b38325ea2c7c3067f47d5e3651f9398c465b22e62a808ae6390f15e93a1e731728a9be3e19a5cc3c2bdb33725cc747f064dd0f25e8f3b))))))))
(k 6 12 0x6b28ec190ca749e961feb629e5645d3b60e36d924eb795e6390f8dc044ad47a2a9e53d3b25f8f25f7b2df674ae4e0ea6ca64a2a7693a846ca326899a8d63859c9f4f17c7f74e370b)))))))
(br 133
(br 89
(br 77 (k 3 4 0x13299cfc45a471f) (br 102 (k 3 4 0x1fd3f4ed1f) (br 142 (k 5 12 0x528e66f9ba4695a976f63c95a468da968f24e6cce69dcfd1f) (k 6 10 0x3643747c285b28f880b64c948c9c47d4b3b1329987fac93f4bf162576f1fd7f4beee0ba0d8e69cd04d12973393868cbc68a673f47e76b9))))
(br 86 (k 5 8 0x2c4571ac198e6958d73326c9395e4dc8c68a46ab) (br 104 (k 6 11 0x6f277331274ee66ab12745c8c4fc432c63a2c4779da02668ae62ca1474cd35a8c29661cb67d2ad238e93b49c8f579632bd274ed7293) (br 110 (k 5 13 0xa348c505174cd8b4ed26b90e69da2cab49c485012554655a9449a66519234f93324d2347a6ccd) (br 92 (br 81 (k 5 8 0xa509d3ea1a21b3f1e5428fd0458d3bada5658ca64dc5c2bc9fcba5e9f94b33) (k 6 11 0x530b6a59f48b45c4589f1fd270dca697126b5c8c9187923d2b14d173312e23c3b25c77499cc9993349a467b2024b9b22658745d264dd4b99a469b)) (k 3 4 0xa326455c9ca5))))))
(br 85
(k 6 11 0x26cdd2bc4c9929d1362bc9cb349fa8a4cd329cc9e5645d2fad83d9aa97a73274c4cd918cd8dc046895a4ed661fe3715)
(br 89
(br 141 (k 6 10 0x49c9d3908b499633d09cd7d3f1ae4e66c0449cfe4d87f9db471509ba7a1e9fccc5050193a8a6684dc66771f) (br 145 (k 6 13 0x4593268ac4525911cd378e8d153d7252b643468aa794f96c7c93c048787e278fe4792797a3ea791fb594f49e9653e77330ae45a669b) (br 157 (k 6 13 0x7f4fd0f4bd1528298cf445c7c2326f264d15ca4e2c47f5299a11c8366ccd0d8b5ae44aa94cd458a53593733) (br 165 (k 5 6 0x2c71f15d2f0af7723eb794f24ed9bb8cd49e5f33) (br 149 (k 6 13 0x93dbcd7ae71f1638f83dd8d6b1ccfe11f5cd8c9162c9b4989347ee75f66c998f608a2b9623dc9d7249d4a4d9339893366e0c0cc8e9bede47858ccc6b274d98787fafddc346628e99abb8e72f) (k 4 10 0xcd53d2797b3649a2cbba4f6b08b529ac9b))))))
(br 81 (br 149 (k 4 5 0x45c406ba24d0168a2f23) (k 6 12 0x474cd22e7b0d957a2c9b0b13651524d1f5c99a172d9345158ec6c9ea3e1175c9424db64b11b2d191d2c8d8d919b1b68cec2fab64a8ee4186cabd1653e76509365144f455393363733)) (k 5 10 0x2022f48b6ca2a53d0f9996322d338fae411d4cb65268ba028aa66dd13380a3e8a8d6ad))))))
(br 101
(br 100
(br 87
(br 133 (br 147 (k 4 8 0xfe4f50d2e6665ace468a1b211338696ad9) (k 6 11 0xb1a1b493648e9539d8b589a9e9195d1728ca1ab553ec7391aa4eac65caaa59c549ca5e9aa9f211a591a421a2ab204d527626354d1306765ca1b330a4cb49d899394869f6f)) (br 83 (k 6 11 0x24f532cc47ea7330333551d8c8fe21ad94f53347e4e9aa1c4b9124acb33d8362249d13899aa4661f8964cd0f2f1aa4663a9790e1f8961f4c717) (br 108 (k 6 12 0x1774647f16689a672f277472323fa1c4cc431fe4e8cc8c9790e5a92c4665e4647f439bca390e3798c93a9e274a599a7ca89334863317) (k 6 11 0x54ce52712f5453527c8e27cfe4453127d520eeab48d174dccc5ca1a95a6696a424cd214ea4e24eb9275131f0ea4f9311327f559aa344995c87b27c9aa4e8c936ab2e5122653a4d5512a62f15))))
(br 83 (k 6 12 0x1cd0f21e8dacc932668db1e93abe9792f2ae1e4fc4c47e3646d0f49e6631899c3d260de7d4c50f27e2626690c2d469b12f46c6f398732cd333f91d51a1c4bd27398b5276362761e44c7324d2ea5) (br 67 (k 6 13 0x46c2a66aa4cfe37893a4c7f9793f3307f9989f4ee4e8dc7c183191c47f26d27998c246cd5274b94c8b968a2f1511b5a93e5194a49c8d9fd66d9) (br 63 (k 5 9 0x1a32743cd947c379560f2a9236bd2ad3e9b1cc4e89da3691c7ca78f25aad70b4548fb452eb9) (k 6 10 0x4ea949b2e46c93a5cc3c8693a5ca8c27d1f8589d42d158988da4f0b47c9d3654a4d48da4f0b121286169d5c86f2ac8dc5d3697)))))
(br 106
(br 92
(br 87 (k 6 12 0x54a428ca4f1509590c2c9092e48e4e2b6324f4ad4dc04254a91028322c9726cde26cc625c9b3d90b1fd6d49c8b25d0e18d3ed9) (br 79 (k 5 8 0x1fc8c898c051593a2c465493cb348a9b2a90a797523938d98c95297) (k 6 10 0x5aa667f1366709924e66559cc4dd2c1fd27270d98ca4e4da2c465268a927455499e8d144855a5e91c9d1926e020f29321d176c94f46d2745e1697)))
(br 102
(br 76 (k 5 11 0x29c9791531c56a9caba892fc0b22266a742c9d45642b0c64a9) (br 84 (k 5 10 0x133456a2515659160485dc41d54e4ea2b112b2b89152762331) (br 68 (k 5 7 0xbd2668bc65490b38c91ba4a9c53ab44f92e5395b31) (k 6 14 0x46527545210b23c93361d795ac56984554a7d454999a8a6f8ca2f0113345e32466931f0fa45a2e9d266ae8f245e330b2162b23912e439bd1130288a4298ac2a29663214a92a7088abcbd348f281))))
(br 87
(br 108 (br 79 (k 4 4 0x20cb323293c8caa95333) (br 67 (k 5 10 0x4ed59516a33344c7f14286a3a4ec641fd1f9da6689c9c93a670b) (k 6 13 0x435325a89931c2c5151d44cc7171494f5014668ac0ada12fa2c2ec64451989855501a2a9f0baca3a6f24614e3f89d53d391123323bb8de43c9748e8e0fea128b014661646491d151d44e2e7b))) (br 84 (k 5 7 0x48c68a331515a4aa74234973d8c64ce2ea704094345456330b) (br 76 (k 6 11 0x333274cca8951acd15152469ba0247e4e275132aaa2a2f0199a2b192465466696d2493a3341216a290b48e4e8ec841bc758590b4660242d27538811bcfed1) (k 6 11 0x9d22d192d42435134a4e4850d16a3a94f4985856afa46c045aa74185a52166690c2c3a98d4693b1511a86a3aa78ca844351d8cab24669240492d1))))
(br 77 (k 5 10 0x12e638975e9564fa844f94e25d5688a24569564f94e90a64538ab4baa425d6a4f952d9) (br 137 (k 6 12 0x80a2327365191b28cc2c378f68b95685885c0515475494c5113ea9c93a6288a7c4bcde3f88e2da6e55a16404d14c5113664e16f459bd5f27d27a591949d5f3663687) (k 6 13 0x49d0b599124e96ad94c45ab44a5a3611b4ccab509122ada3192165593e449a3590b58084ba4e3268a648592628495265664f94ed993a1ca9))))))
(br 94
(br 92
(br 99 (k 6 13 0x26c21479938c638adaaf9318c9369303ca4699a7d270b09f4be0218d238f92f8a9414ce167f2161353d8f8b2989429d) (br 75 (k 6 9 0x4da4e90a3315262a089f4bd1790c7c29513a78549374f459274d5194c8a5a08a38bc0453e72a4a428cad61868228d1346e2f0b) (br 63 (k 6 9 0x93264791bc508deb32aca08f2558de4c87999a8ca0a3f1b06fa78a63091f4590ba0932464909e498c4e669f) (k 6 13 0x21d3a464714cc3e8e29f1e52644889378ee8b0de20c6706e6f8fc6c2a6026693b0f0a143850c650b27d26a3))))
(br 128
(br 99 (k 6 9 0x6942c99216810fe2853e8789f45e9e8fa6c918714992f43d0b27e26a509b9c9391a5833124e4bc9720e3285902cd) (br 141 (k 6 10 0x52a7c7f0fe6907158d367d13e27d1f4da1c09a9f42e668b92e224a953b34bda3e29cfe5ac9c43e76a3abf13) (br 85 (k 5 10 0x538b324d61439fc3fdbd4b09f93a5c4fa8cb799a5294f0f) (k 6 12 0xb72710e669fc93a5c98822c9793a1c9f34889184691c4a92059a25d4a284992249712ea727d0fc5a74518873f8874e94e2752732dbc4e4a5c4d273350361))))
(br 84
(k 6 12 0x893353129424d4e47d154f91b2ac9d668d22254b190cd538a72953a09dd5463a2994a3334a52763e2762b11)
(br 96 (br 102 (k 4 8 0x42c85a3e8a9158d9571944531) (k 6 10 0x42ca747c99a2a8fa172709b5590263cc4466168aa3f1d24e4da661051d8a93349cc785a6288c4c46cc78a921859a4464999e87125f19998938a84c95a938f8ad4848ac6616a5)) (br 136 (k 5 9 0xbb9193749a309124649b225312953b3318e3089a4e8a544c7c93956638a14e91315) (br 152 (k 4 5 0x4cc6391f4095614e66ce53b19) (br 140 (br 68 (k 4 9 0x9720413b390d4492659a8e94aa1) (br 64 (k 4 5 0x49c85c7485a67131a41c4995393aa5) (k 6 12 0x329274689d4d94b31d278e91f14e4d4549d6694aa11425119b2108a9fd1f50a424e9a41bc771fd9a439c44f5152754a3485293aa1584518988a93aa11459a79))) (k 5 9 0x9cac2aca92cd0995861656a2a5863e6ec9c524dd85a2b1d))))))))
(br 79
(br 85
(br 83
(k 4 7 0x1426087f4cb3414c6344d8244a6c87)
(br 78 (k 4 7 0x57a3a66a64792246e91286a623e91322622a9) (br 133 (br 99 (k 4 6 0x15ed14e51913657c04c1) (br 147 (k 5 8 0x2665b423a7c04c1267215041fd1b19e6a40a46d1) (k 6 14 0x2b9671348c4da0c1a333418c6bdabc2aa68ccd9318d5e266af18ef65990c5796c6719a405213e913aa8a92e47586a8c9709717d722734f4ed9a439371b))) (br 68 (k 6 11 0x152569f46126457b45171ec4c86346d272a5a28bc544ca2f3d0b9329462262697268abc5c9fd1b28e2b33) (br 128 (br 53 (k 5 9 0x1fca1234ad63cb31a222aa99fcc799a2ecd18208a7d54abc87) (k 6 13 0x5198e938f268ccd5b0fa69487689327f11b3f8bc939335787f4d90c4689b08d411f4d13f9346392e5189b1f541344993f95c4cd17265831ed4150941988fa61)) (k 6 15 0x2a28c9366f1751117d31d3772e663194659ab6167332bd274bea64ce268d9fc20c633f9842267f45d9a8e8955790e6b))))))
(br 83 (k 6 12 0x24c790a542c719a45b4418e6318e45a1e8da4cf2378809e452c1136468c6136c749b648921a4ea1eb3) (br 89 (k 4 5 0x2e4858e2469f45195ed1) (br 86 (k 5 8 0x185171f4d11a240852284813c8975cc0434a1a2494222d72932028897289) (br 87 (k 6 9 0x609a30b1842a6664de4623546d92265193342d0691c048090b18c8d6cb1c202a9364893e8c29d13b0d) (br 96 (br 128 (k 3 5 0x4ccd145c96b1cb9) (br 108 (k 5 11 0x8d9ac2347d1a85b453d11f4ac6463a4e8e88d1268a4f52747636a123e13542b9) (k 6 10 0xf242b1d0f11a68a8c8b18e5cc54464691a245ae420d728daa5271f1463392e638379ae664ccea4362e4cc6749c97309a30b))) (k 6 12 0x6ca024ea161bc9745c832428b3463e0f24bc9c6f2024eaa47110637880895214bc2cfa4543c946894045b2744e9268322a80a5e621366f20c9751d3d42c90a761a1e49742c2049a8e8fad91d542b9)))))))
(br 76
(br 82
(br 87
(br 85 (k 5 11 0x12d49da29ca4260c2c610da1f47a3746d30c046ea1a15231a1701444fa9d0aa89) (br 78 (k 4 6 0x7312c870973d90edd0809ece243912b5) (br 134 (k 4 6 0x13d1d48ca426124e85a66c1966a7) (br 99 (k 4 6 0x10b1bc318ee3d9baa7216d9) (br 36 (k 3 5 0x5ac2c611d489) (br 29 (k 4 6 0x5ad4c224de44d2e5ad1537) (br 155 (k 4 6 0x23293a9c890b38c9830b07385952d9) (k 6 12 0x85a336344ca3216c6a7a8a8c2454ea4490b2a5b35307b1a5174be021c51949d4e6c8518e66f06b3791d2316cb50e691a5e161c4a912f0b1b2539ba630890b3648929c3f45))))))))
(br 83
(br 75 (k 4 8 0x89c6527093c7d4fa9b0689c2c31d2671) (br 135 (k 3 4 0x55c9c7123a9b) (br 141 (k 4 7 0x2ac5b22e4993c3f0e24d8e66f5bd1f) (br 147 (k 3 5 0x333753716cab) (br 45 (k 3 5 0x3196689b1d57) (br 39 (k 3 5 0x319264db1c99aaf0b) (k 5 16 0x6f071379573326b4b97abe1f8be8fb1c15666318e36f23f5703f639ba2f84c1f25e1fa3e37)))))))
(br 67 (k 5 12 0x10a0e2b9304b54b8574bd1d18c5545838ae4b551a4c858734b96a599acd919a891195c8c69d) (br 68 (k 0 0 0x0) (br 59 (k 6 13 0x232389373306393a3238937010b7150de2fc2cd9024d56399024eaa4471c60211e2a4bc2597c6f859b297) (br 55 (k 5 10 0x38c2ca9364454b7abf0b4d428616631c52618c609a30b3a83eacdb2c7) (br 47 (k 5 12 0x22c9d3642a4b52e5268a93a6c828d2630902b931cad2a61615b0b2585531d2f43d5697) (br 135 (k 5 10 0x24e318e2930c68b28c7b26c48e4e389529718eab) (br 143 (k 6 11 0x22ca30da458fa3c8b92cca15a9ba9313b48e329a9522c69d8f60fa42c755e168d8832c62a4550eea6932c66cc2e4e97) (k 6 11 0x97126559464587b16a9328c9e2172728d4b07cd94bcbc6c8c744c732cc830bca3858c7a7d7c40515364465278093a6cb1e5e3f))))))))))
(br 83 (k 5 9 0xad43c1bc8d142869fe66284ad89a1ecd11166a3a7d21e3ea1a9b) (br 99 (k 6 12 0xd1304668aa8e936578d14e4fa7f0af4bda29c857c649aab2d1304ff0b4f43e9369319a3ea742d6a8a164e9f4a13fa1e4d87d2755f01) (br 87 (br 78 (k 4 10 0x4655543465091aa4631fd0b28e02909f489) (br 128 (k 5 11 0x155152858826e8fe51972449f45c8c640a8431afa44d2342d52509456ea5a5a8da6b) (k 6 13 0x1522aa4ed128539304b9464285725a95249da260893b44cd4e5212d4c135c2c610dd35936345214f4fa4ad425c81bda290a467d25631a86167f127689721a220a427d2861689))) (k 5 10 0x11b49e0240539185193062a85c4c2aa3244d2f85ae48593acd)))))
(br 73
(br 82
(br 99 (br 135 (k 4 8 0x121404c113348d3b938e24dae446936d9) (br 143 (k 5 9 0x38943194446940451a16d1524278a9c9e9652c5e9192eb9) (br 167 (k 5 8 0x44d330cd732ad230e2a8abe3191a6c9bc4742b8ca4e319364f) (br 175 (k 4 6 0x15b4f52b42d3b0e642cb331b1b4d6766f) (k 6 13 0x10b4ac3461713217630d9938e29ca9236539a89113763227a99c4d279a917344a78587352ca32273358c1e1b29cc9d191828c9424ccf26e92e91c2c63278a5a226ec64346269dc2c89cd4df2f))))) (br 83 (k 5 13 0x2d466288f32725c6f2b48f8df3343c3992e87c6c4456a25c7943d8268c3497a1e4292eab) (br 75 (k 6 12 0x52d272a4ad43c1a471549158c85154f8fd5e162432f47e4e87ae4509522794f0fc4f80a2a2a4b942e3e87c6c37a5e465492a4b9475278fa1f0d11f4650b1c572889529d0de97a1eab) (k 6 11 0x2ac2d46197a3eaf95611c55379cc1ce3e2fc6c1bcb52b4ab30616172869bcdd38a8c47d27238ae2732797a3a318aa8b))))
(br 99 (k 3 4 0x474d13049b) (br 83 (k 2 2 0x21497) (k 6 16 0x21c5ca4e46c5549d0f4f24e17289ccd2b0ca509cd9f25ca32a695d5c1396695c6d0e1a2871f4409664bae6de7f073938a399cbd0f0270ed574ac95c6cfe9b))))
(br 70
(br 85 (br 83 (k 4 8 0x266cd3fa1ea11e450a24222796690ed1) (br 138 (k 4 8 0x224a1578fe63ccc549f42a55f17) (k 6 10 0x2a48131e2290a847f21c3f95e2bd825492f2943fa5e51a1da30b2daa0b0628e5e2ce1e334399664b9468da1cfe143330452a50b50c5c445526694ab09f48cad55f01))) (br 83 (k 5 10 0x2bd0b15d1b274c718e868ae8590e3321a5794c42d8e5798c448f2b3) (k 6 14 0xd12241a2876c88780b04a92b444acc3e902548318da45a846e91c7d12a3e86f22d42812928c9ba448fb376c81c4c3450999ed1742c87a2a26023653a86abc28418d423b92aaf6c93ac7)))
(br 67
(br 85 (br 77 (k 1 1 0x7f) (br 83 (k 4 7 0xcd59a3a89aae476367f) (k 6 11 0x2e5271a215e51ae4c1344eb0b0b915e51b46162845f2aa24398469183eb34851bd1b5988dade95c2c3b5192e7f0a15786f2bd464ba9642e362be4e2bc5f1466f238972bca33fc0440616238fe9d))) (br 87 (k 6 12 0x6894e8a94319097a047301203490e288a325147b80a2450a4e15902238c62245067260a0616d91a28898237447154631423ec2db2491a260840c64b353c349d) (br 151 (k 5 8 0x6f1b24ea8c27a665b29c8c88693b1999a2c9712e2751727) (br 55 (k 5 9 0x16653c2d1d2deaf8aa319368ea2c97085ae511364b3304eaa3) (br 143 (k 6 10 0x9729c85a36a59cc6322e8316a459a26095aa31168d946a3a1641acc2a6a0cee962dccca596d1ee6723) (k 6 10 0x3648927456c2ca7216a084bae4ad8a94e4e85a9670b29d33279271cd3329ca32cc5f4f029a2c972fa663f))))))
(br 85
(br 83 (k 5 11 0x2946312f0b18e466672f25f2743c44a1e7f47421e85509a2cd08180a227d0892f8fe44e1e9b) (br 99 (k 6 11 0x6b3442bc52b050a519064b90f2bd37011012023a9f5426096a6892e7f0ea2860228497214fe29583151015046145d428c8812d6229d) (br 63 (k 5 12 0x26ca31121a4816dda35ec63509370b0755093651c5459a26518a346e0285a5c2bcfa9d) (br 78 (k 6 13 0x10f1028c9ba52912133c4a5e85a9ea0898ccd1348e2f01098924538bc65525aabc08180a22a905d54a255e77) (br 133 (k 6 10 0x55c3f49d2f08ca8450c04d1304ea2148b8c6a11a254a549735901149585a280a427d10146553550da95a8512af) (k 6 12 0x232d13041f4b3548d62a4c243e369388e4dc0425da2608a128c972669b808c10a918d425192f0135abc4d888aa5510fa6ec0499a032746480a6d5e89))))))
(br 83
(br 133 (k 6 9 0x80a04809e42147b2549750c645aa66aba4e57a2442ae6409533c840abe66898c6c11195250a4a912d1) (k 6 10 0x12f1913b8c9ec40912224f6710f6630636c8b51c5432726c0afa9d2c630f697c4c89a5f338c897c4d1b4ce6a2253717))
(br 75 (br 133 (k 6 13 0x1170518e65f5c95a7d2d43e96a8bc7c28d8e93cbc2e4fa5a8ccaf1462e626398c71aca66f09e3795e7b) (k 6 10 0x15b2bd1f51c3465e5794ba3d4c3656a68a0c2b8d71325e579018f9132a53a2a5b3172028bc8c31c399846b809230fa35aa5b26f)) (br 87 (br 78 (k 4 8 0x1526c8549b2532026c9f5065a9ec63) (br 134 (k 3 5 0x30c64d110a34b04a9) (br 99 (k 4 6 0x1830b117010184de95858f6d9) (k 6 10 0x6ca3290a4f0b0a918d276ca2a484c12a447c63418f6d91428985d4c2a5276c88fcbc97d1c630a9998c6c9a27178083e8ea30a849515250a2617450a9306160ee3e86f18d0644c2db337)))) (k 5 9 0x428fa6f1dc6c93a6ea8c7b13347c6b4549d8ca4e8b09d8ba169b)))))))))))))
(br 133
(br 85
(br 87 (k 6 16 0xc794b3349c8b45d412644047b4c96a48916244fe308d5405261fc4c9827550876284d6264eed114a264a1555a286a549b) (br 151 (k 6 13 0xa1324d13054b3b0e6589829dd145755145632b4933576922ce72588b3608dd649514654968c4c2ce82908c19c99327) (br 79 (k 5 9 0x81324d625ad13e8d148c4c4054e6e95a4eda2cd1235091353c7450a02899921d5332d6469b) (br 63 (br 183 (k 6 11 0x5dc59d159f4741aa4cc054258982599ba4ad2d14955eee8bccda3132025898259992689ba24f3727) (k 6 11 0x11d17ca4ab73b272378ae8bc4d27136bb8ad2ccd133676203332cc93938931a2b38e8991e55920259ce4556669cc66277f19ab9a4e0fc574daee4fe27af13f5993f898b349a479f)) (br 47 (k 6 9 0x476fea15252d2265063b2b23a2026e9835d20259e92d1898b2c4d454ee662fe9d85ea1595572f6a73f) (br 55 (k 6 10 0x1ba599626492b68c4c6891d4a95a334b115d667316260a0264a73270d12c4c1246764ee8a4ed9a405492c4c946429d9258ce6265064f3f) (k 5 11 0xc1232a4aa29cb7f1313989d654520268b34576271d2a727)))))))
(br 89
(br 106
(k 6 13 0x344324d137a96918a4ac280a326f52d2339c4c2b5a209d378a29980982264c11449d6c8952143e90a5391699508c1214a16491aaf101484fa5a87510c9315d3245a6ccd)
(br 88 (k 6 13 0x14b9994f01324d927e3fb44a2a7629cd12685a5067a265413463a21495869335053ab91b22766fa0a6624e6f22ca62e5a22e54e4cc7f22ca73c886b459246a943292e469929114e999a2cd) (br 70 (k 3 5 0x48632d127479) (br 76 (br 86 (k 0 0 0x0) (br 100 (k 5 11 0x4891e19abc770633ea8457d2fa584748e668da4c4d90c97a3e572a24898268a427529289a3ad9) (k 6 11 0x1f4633992645cbd1f1b245abc90a3224e021f4a1255b211cae1dc855393a274e26f202276320da956c9e44b6024053ab5))) (br 73 (k 5 8 0xf3011c4d12443c922b513638a842d4c19d9214f64e8e8434ce26c9) (br 100 (k 6 13 0x1fe6e286ba7d13350a42609724a9464792e6f1224a88f528f6a72e260a42b50fe2b913474d6539425191ed1) (k 6 13 0x1170120251082b08624cd4129d1f808e228ae41a50a5191ed1244379a24bc289b31919a17866359fc6898d0a0de1c8a225a149226c3793631a14a62bc7f14c6f3895aa108b23d7248942b5)))))))
(br 77
(br 106 (k 4 4 0x484c124e66c042660226632ad) (br 100 (k 6 11 0x14923e2ca1b175e4b54cc464b9318e62bd4615e0b0cd26998af89a9c13b394862eb5a66a10fa8b94edd) (br 79 (k 5 12 0x2673548c933642d51929d720e24a91e459023cae4a7608a1809b2a5) (br 76 (k 4 7 0x6e96b013642e4808c6ad508d96e880ae56aa5) (br 73 (k 4 10 0x16a7f23d3345d4ab91175c982dd2bca7) (k 6 15 0x1352d49996b2308f1c4ad5c8fa4896a5d0b55c94e6e8f2123af9fc3fcfd1f23c6b509b20d64ea3cc6a51175c982538dd13aa15ea048f9164796a539d4539ba4056a3c9226c9ec5694e8d))))))
(br 81
(br 100 (k 5 9 0x5651f33047de50d9ca33171728e93f4bcaf8987b66a9c4eccd99aba53b7444d4e5c962d1) (br 82 (k 6 14 0x13250579674fa5651345c8b5051e869bd1f09d9be825b0fa4ca5c2547723d262b8af3591a58b44808d15cb74609228b8fa68962344aead) (k 6 16 0xb1aee27e26b914256a44a09226c9833b2471d11a56abccd0486662426f2bc5f24e2ea0a850d47d7209d214de8ea824bae51e23d0d21b2130466c054e474b923480b35a22e4913355ab1)))
(br 61
(br 73 (k 6 13 0x119474174bd2c8ca3e858993270dcb192ca61f51f4354e13d3f1626f3bae41bc336fc3c96b671d5728f14a2c4b532572950b91a4731f4912be76173632bd238eb445153b5c97add) (k 6 15 0x4b8deb91e4d124447d3b5cb64172aaa548ea3cde214775694e4b96ab12344a95a6ea645894e9f1234cd722c55a53af4d5))
(br 57
(br 73
(br 110 (k 4 7 0x4741c54a509324fae4c1) (br 92 (k 6 12 0x1647d29c5d2143f876711dc91833174de435428f09e9f50d4c87d194e242b243251e38a464ba7c0922289a6f348aa508f23891d4353229c71134c91950ab1) (k 6 12 0x132a6a947d2c44e54932519528a5356b21738ca967621ac95794927f01466264654944e3aa70a11dd4a264d51e4c993857a94d5ac8fa488af29d9348e3a1fcaf27ca71de26d1)))
(br 106 (k 2 2 0x2b4a7) (br 79 (k 4 10 0x635087a5a8f246a952325c6f) (br 76 (k 4 6 0x1d423caf25a462b4deb1) (br 70 (k 2 2 0x374af) (br 64 (k 4 8 0x15ab11aca757c2b87e5f2bc1855a6f) (k 6 13 0x364569a2b111e2ea9c4788f5398c7516349d0152d7cb984b176c691c7c2854a2e8d21d8c63a8caaf0975894e5f0b525c963f0be57050ab4673048ea268f588ae2c4af6c8ea6f)))))))
(br 53
(br 73 (k 6 11 0xa5064a967623d2f89a4ea737416aa5356762c43789a4e25b44691273545d2154e5a9a27d05b538fa4a91eaf) (k 6 12 0x93a76a514f1d1f44fb34af1275dd3b5295e3459b7315e4e64e9d99b3313e5e90c9394c1bd4a469aa5e8ae304b13453f13))
(br 49
(br 73 (k 6 13 0x4364e296768ea26a723cdd14e58a3a89b44690c946501539a27d1325886f27cf22793b1d4492e982428a147ae422ec92351e1bd4eaf) (br 106 (k 3 5 0xb1274bd2b4a7) (br 94 (k 4 5 0x47ae4dd2b458a0260a66a7) (br 79 (k 3 4 0x6f1ba56a94a7) (k 6 16 0x12325c14e611546d1a4851f5423c9134ba942b5622e4ad89913479bc2e453529ba3e94e751223c92e53848c8d7b4e4a752a0453a34568ad588a699)))))
(br 45
(br 73 (k 6 15 0x8fa08de182a5689164fae45c9a24792ab504fa3ea59d86e09f47ce24291ea9a964e8e89f89a9c04a2c91ea529d7211338a9d425a9f45cabc8ca0244dba25e9fa648b29c8f5c95ebd14ed5) (k 5 12 0xa509cbd27c11e1397b2f1195e23d3e6ac4c8997a4788f354af538cc4f90c53))
(br 41
(br 73 (br 147 (k 5 10 0x3447d244504b53454a4c9162c53e64ae43792e8ea2622d72a7) (k 6 15 0x14504f8de47ce54b13c970dd72489ba0fe1f89e3793e1bae6b363027c8f258721bae427b46c71d14a182a15c84fae4b53e8b94792a304d52c5a26e89f23d4f13)) (k 6 12 0x9f56572489ba68d8ccd0b9346c71d13e1392f1987e6ac9c48f1e8b8fe978a73453f132665eac6899aa57))
(br 73
(br 83 (k 6 13 0x13b49d1d44c47ae47d116af15ba5d7c11e428ac71528aa3e81da94b15ca3a57899a4e9dcbd3f52c9f899bc13c6fc9a2697) (br 110 (k 4 9 0x23c0e2a527cc9b1a7689ae4c1) (br 104 (k 5 8 0xaf194b51f464962b92847716a2949927cb15c95e8f) (br 92 (br 59 (k 4 10 0x44cfe278de990aca096a3f1244c9741fd4a8f) (k 6 16 0x6ad913fa94b14cc89c5c450dc6f22c379165e9629917a5d0b2851424a8e289b0449ebe49d133784752c9e8f)) (k 3 5 0x608ce47a9491)))))
(br 137 (k 6 12 0x29c23d2f5c922b10471dd173f8de2f819c04c114f193651ea517229f1ebd068ac4a517d42af0de571424794e9f) (br 33 (k 4 6 0x48c570de19a6e4749133646b12768e99ad5) (k 6 12 0x14a589bc978ee7f0b13554286abca715e8f2de3b24e66cac3f2565e95c668b99391e49c762b91d244cd958d92746897256ac4d52be47b1e8f95ebd0fc2b4c15893a47a7c4723))))))))))))))
(br 137
(br 85
(br 128 (br 140 (k 5 12 0x355652dea5a922ce7e9ea6a9bd4c8dadf83127a9a92b2ddcceb16aa9672f13793a9723) (br 147 (k 6 10 0x265594e453d4253e224997b53131a9e0d772b22cb59b7b3ec7a9e878d52c55f6b13a5993353e732f) (br 77 (k 4 5 0xb32ee4f93fa9cd4b5aa751) (br 182 (k 3 4 0x15b1ba59cd447) (k 6 15 0x4cd2d48c99dac96d6c6896634692166699c8ad04a51962a159d552cd321fc913c9311f4348f2a52bc1e1f4a52bc3a48d532c443e929ccbc7252459ce456272a487d4ca84d12cc8f35))))) (br 88 (k 4 8 0x24e46b44888f24ca729391aad15e95) (br 158 (k 5 10 0xa7274bd2b5421aaa73759319123509025848149d93391aa5195b3109b53926569bac1) (k 6 10 0x11add15ed112f8ca4e2651a4fd0f4da9c689ba751424d9665ad2f539fc6489ad245907f29e6a99325276893f2769fade7f2bc3f8b66ecbca78fe57a5e938cc54ae9319993229d929d))))
(br 89
(br 145 (k 4 6 0x2b8ff01364c90c62b8feb1) (k 6 14 0x106af23cb3aa63f045d4d4a8e91a589aa6f14a649aa570b19a8af9b06f4fd0f9de3c43d339d9378327693dac49933544499aa7f23527b583fd44499ab199d88aa23359588c9ab3b16cc72f))
(br 77 (br 145 (k 3 5 0x24d7a6ac04d9) (br 139 (k 5 7 0x2626097288a9c9d13ec793f2629f24d335e9ab01) (k 6 13 0x2d4a7a98fc5c94e5714e80a678f1325a94e41e0c49d114c6a76b18fa98d28ea7e47a1eb587e2bb24d504fd3793a9687af4d546d3180899324a717a52d75318a8b92b43ea9e769f))) (br 73 (br 92 (k 5 9 0x375614f4c1344a5a57014c49192345e96285319d89f4bd164ee3719080af4c92c4d9a9a5f27) (br 110 (k 3 6 0x2d695abca1294bd) (br 104 (k 5 8 0x2bdb280a665aa941ace23e94e5ab24938fe294a14c66a8e91ab1) (k 6 13 0x4f8fa48af4d52c456e5eb293e589164449122b314047d9a91a5e425f878aa8a4567e99cec8b0b6cd9169dd2c9f91e4f9231b8c9014bd8f26297dae4ea7)))) (k 5 9 0x2333b4ac36592468a7235013657a18c8d15d63170d965cc61626ca576f37c8c3a9629f)))))
(br 141
(br 85 (k 5 11 0x1391a2cd0a7aee4fa6ca533633151278ccf4b1081668cd8c8fe27ec793f5312da7c8e4f01) (br 89 (k 6 13 0x8d354b10a58c91a9aa3a2964eb59155951f406be589aa9313357d015288ca4cc95c99a6f1b280a6723) (br 77 (br 139 (k 3 6 0x22a99ce4c948501) (k 6 13 0x58ca34cc54ca52d5335c9ba43d4e2e4a7649aa930a75c95a1988614f5920535325061f4a71725a8fa53e0d26b1a6654d634ceee24c753643248343d26a74ccad9da7c43e6656927334d5809b323)) (k 4 6 0x9d93e9199b192768fa7b35))))
(br 89
(br 145 (br 85 (k 3 3 0x9d2c48793701) (br 100 (k 4 7 0x24e9b1aab2cee669329e26d274cb64b1) (k 6 13 0xa53446f037936458fad952922689ec4d901244d12d4a152a4c5293a8d09d13a4da96668f8a56c821e9315d4b2780a645c88b939a224f4b22e9e8e8344f645a773353d1f6688b48932b1))) (br 85 (k 6 10 0x29e97ccc1fc9143e6727093cbd6b99b343347ec7aeea7a9687a6d1d05b6324aa948cb352726e673b) (br 157 (k 6 10 0x1fabf152bf3d16349ebf1f15d2f11a11c8d3da1e0fc6363d7724f2f648932969b335aa2e52758ccc93852c566a468c914260a4c52a648d9989a97293ccc7347498b35626f) (k 6 13 0x11a3fad6a5354a7a8b4b1ac545275288d669927b0de5783264e5ca8b2fa592725f4bb5936931453366a468406be3261e8fc9c4064e46aff8b2be9b2bcd5122b14bd272b))))
(br 145 (br 85 (k 6 11 0x669366ea866614733648ad4ca74d11a23044aa844eab457a2296b464e23293a84d16689b25663012024a92224e80b355ab1) (k 6 10 0xb92744e95abd1725694260cf48c937011724d89b5eb644d9d4689b2c914a479424f501262ad19a57a866a14aad23ca12bd1ab1)) (k 6 12 0x4cc14a57ccc933f87f4055b454af43ea69dc9c539153f92658a7a5515a68a344049329d774ee1e24d3d4055e4ce7e9b)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, true), (109, false), (105, false), (111, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.main
