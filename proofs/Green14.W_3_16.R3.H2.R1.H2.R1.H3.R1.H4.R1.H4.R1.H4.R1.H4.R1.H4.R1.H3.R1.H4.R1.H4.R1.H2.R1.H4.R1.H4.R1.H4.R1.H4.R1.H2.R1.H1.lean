import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0x2000040080000000000000000000000000, 0x6fffb2000000000000000000000000000) := by
  exact (br 102
(br 80
(br 136
(br 84 (k 4 8 0x14f22cdf4946f9166294656a0422d0259914bd) (br 140 (k 4 8 0x46c5ed4f9b9859c8df9dd146fcb4a7a4725) (k 7 15 0x5754d4944889fc36a2a68dfa2a4a28a86a6f2d52ca7cfc6fc3ed223693d04a0d154d2d34f37d2dd492520f2d46f1231cd546ef26915d2370d25f45acb92a68df96945dc9454b7324dd69535595748dcb4d5bc9e4bd21a8da8a6993756d434ae8226d2b24f5d41d1625e95c3489cdd4d52d5da78ab1472d34d4b5394b44cd346dbf39)))
(br 82 (k 6 11 0xbb0af5e5aa435825e4792250a8b1aa41cd55990655a9ca9a862184dcdcdd466271711945d5b410abd355b090c143ca65788394e53558c141a26df) (br 94 (k 5 8 0xd531c2330763919185ab2324a45867638a38d91222daa236a34961281) (br 106 (k 7 13 0x569ec63156692c460a3459ac6518b3698ad3dafa318c13490f5892c29ab28b1bece56924f599b9252245b7121e513556fb398c8895ae1e6f1162ac8b9caa2a6a1a90a3248519a790f53e4b230575198e44d230fad343d5e81) (br 88 (k 7 14 0x4e4b6aaa90a8a42a343c9121be819c96b84969425393786509c459be811166fac90991d3463887a1290d655686e5446cab194de4848dd3595ace245155a156df29c91c269b7d11737c8b40afa2051b31cab3788daca462146d0c8569466fce569348ad1a6df3c88bd34afc6d2f37e134107149523216d22357d656b2bc959434f371) (br 64 (k 6 15 0x10728c9babc6faaca931418ea334c5190e45cacd61b4af31cbb314ab07f569be51aa4b2d64d7886559bf090f66f9e5363b828e72ad42479419af41) (k 4 9 0x29a65166ac94e5498a60c6d23084c8e9aab)))))))
(br 110
(k 7 14 0xad44af23ca125489ea8b4dbea32a508552acb590559868d2b612aca322048d54d04a1a3e2254a1dc854a98a584771131f2151a2949f0a1e2502ad2ccd214a4f95a813c8b0adca337d8b57c6fa4651b14ad54ca45352f5b9136fa36568b7236df2b5073b8b737d073494d2b462ca54196820d5fa6ad246cdfaeaab294b50d15b418fac4564d230895314ad9492d8c8e22b4a6a5a913c85694a36ca56311)
(br 107
(k 7 14 0x85166b72942cd5e8d89b2957723166418fe578bd444a550577191625289ba523da36869038f25a42d4c774d85b485411132d45a5c2a68b9ccaf5b98248c73888a91c48522446c6cd559c3c48d2546e8294a22529073556244483cb48548857add52ab)
(br 98
(br 136 (k 7 11 0x1391522cab29c94d4e52d496460ea40aa559a0a5c9c869a0982494c354aac56893a2c9754843aa5393889f25d024b5414fd2b48b4c32a36409562576934b12bc945496530f0951a41697bbe8ea91a2855d158221e913064b19) (br 88 (br 172 (k 5 9 0x15a6f94642a0ed32bc304a341e76c0ae6ab18723) (k 7 15 0x212752128d0c11be42a0487adc96aaac8c8d1a2dd231a4854ecbb2905d25aa0add2394eb44251ba10af47ed6a090f5be54ca85d94e2437e72b095a3891f2bb3b0ee34d550d1bea295a9c9832d2be537d087b7d2541c712b4854083495687a777d2e89695ed343ed643d6e4b6474d21a2049d9e6523496b2052354a1371)) (k 7 13 0x12115630d03390ab09b9cab44d90655986569e44d916388f64b956a940d043b90a13689906af21582214b2244d2234f210a8d2b4ba54869b7c951232470f4d842a6d2eb712d5ba36ab0d313f0f6faa4878af6988555ab50329)))
(br 89
(k 7 14 0x53b4cab164ad2948d069879169f8692c4922b95946529698b4a831106994cb4496223a94a96c6556186592b27d46a4446883235227111622296a528f89a3bab5865389f2448b136c329c5909a71235627917a1be1e968bd8c9193c83e94ea3468b11d48d10ad52f5a689045922d388a322c6525285bc3cf215c691dd071ecaf469112343ba2284adc8896252c1d56a9)
(br 77 (br 86 (br 84 (k 2 3 0x10f43497) (k 6 15 0x12743cab0e49717541d0d62d431f55625b1f50c7d87a4625a839ad8b47d0dcc9e421b111dc853cd644b4408fa792c5564bce45063e3ec2519)) (k 6 13 0x792448894a1ab7d15f59444a59b8a5a0a5c3c8a54492254c642c48d2f6a6d1906b198647ee654d1b31e860d63ea3f294dd4331e570f085488ee0ea86c4562ab)) (br 74 (k 6 12 0x1391e430c614891212b44da6558e503291220afbeacb2940944464794895240c443c92e44556a51228c87944b5412f29225aa5291a1d48b2947960952a7) (br 68 (k 6 11 0x4b5191a687a46c8a5ab10399495237a044b946d510687946a50d32befab58d343eb2232b5c7c69cec856a8d52c4af46a525e8c32354aa7) (br 83 (br 84 (k 5 11 0x4b8f61f54645c444b9463d93e43916b10c5a0ed350d6e3d9466195e8d11abd) (k 7 13 0x15656a14a516e1d95624a34234ca5595b0908d1c8925686b39272194ab4694a5922215ad343d2d1172f0ad9d86588a5aab9486196e3ac448d296329115645846ca5a6444a5236326111a879227101f62296a45560e2b11d485234488fa4193e42ab5a603f1dd224fab48d619e43c888a44a51e6324a4792bcbd2161e1227d20c9f22c1f6226a8fc3ca1556c1)) (k 7 15 0x41d568c840839a04f241c7c7d69a7c7113e8ca1c8f91f3590697041a06722488194811d0689a0612424e28ca8c5192e8cb0496896c7d13c49414b4720faab3c9114ec7741eb24b461c4559222aba3f412963291043cf31f44c7d146916992ea9))))))))))
(br 132
(br 88
(br 94 (k 7 13 0x5198a56df4810c5b48c5328a32312f46e4741136629ae59c3c0a32ed66ad26c46e4ac513242b5e464bd1b2061e8d0a347902a989ca9a92c8e362ed8ea118a8f8d589881355064491b5988146d42d30bb6b942b5) (br 86 (br 80 (k 5 13 0x2dcab48d0f055aeada9e94fa6d041516e2d12e450de5be544b94655a6c59a1c6391ea5) (k 7 12 0x8f2cc559a6878a524489d288f2ad1a4ae820deab24ed348ca6b4b0f12e87994a6d04d34923647869558b3aba14a5b3a4d525628855048d2ad66166d3b3cec2ecb7177234b89cdf4b8ab741195a65d5a552541879495c54129b7d46921b680f6fa46a824e4d5c788d5bb4c1e465236526aa830fa284096f454e64b1f)) (br 158 (k 6 13 0x9d94252c6c5a9a6b737c518b335e362864a2d67229d132249b345be6d14e4d9ae599422cd8e37d561d142699562d075674a54d48dd3541509a22ccd135e1e5a9a64d15526e765d) (br 46 (br 166 (k 4 6 0x1dc8534cab17655b5cd1) (k 5 15 0x5251f1a61aa8dcdd4f4fd454e4d38f90a46d399d8d543e935d0d3524ee9de346d)) (k 7 13 0x30c3290a52a84419a650accd11231bd3246d572056e2ad1e6f8c52ce764953912392a737d5046b9a34d5b63e26cd72954210255a84c535d5e7153912953eaa329a34d0a1a79a295a73252d2a6eb46294220a5668e7455db50a8d2aa929352945794aa126c1ccd53b9124dacc4895ed7246d1a683469aa3156df0f2d5be8b51aa8dc8c6fd04629064494259b4eda6d)))))
(br 94
(br 137
(k 6 12 0xdd2351f2cca10d3bd89ba84d36396a42ce45092329b379ca8c9cd848ca465ed355be6f2f1ae639218c8a329c915a89128d192cda6d513f6e894c8d6a50a32cb)
(br 81
(br 80 (k 5 10 0x2ef5e43886bda046512f9ba3c26e9b1f49921d024de465bc6c4b89e53976c7) (br 108 (k 3 3 0x37434892ad) (br 84 (k 5 11 0xa723c81282a4ababaa9a9eb748ca46409ba6511e53a34539bab511ed3) (br 72 (k 5 9 0x9713659c3c87ac29e966510cb4bc6459a3465a3297b741f50a8c92ed3) (k 7 15 0xdd26a65174b514a6d11f2567d1ad4e1f4873751e4d8dd234d35688da52dd465230e642a370f65a0440826c8e3e85246a05ba878ca2056a69924599ba6594e43c87a9cdd409441cd666594e4d8fe1ac8ca9c8f26cd327add409645288cb2d0269)))))
(br 144 (k 6 12 0xd529c535258f89b2ddae59c3c47cd7a993d4d58659c646b94f9a88da6c8c584c797a929d91b2dc899e93d94b74599bad324ac52a64f5258d98ea1) (br 151 (br 46 (k 5 8 0x288cb235a4b4c3d191766594eb5083a4a9a176839488330e7add) (br 39 (k 5 8 0x3556b1aa9b98f230a7245aa63cd494a6e638b3286363390aa511653966b7) (br 32 (k 5 8 0x6b2c6b72cc8da6e6a98e8ca4b2310f21eb39b98f35) (k 7 14 0x585394a45aa1e31c81545bb7516e918a4b7465bad34a6c9432d6a87cd426561a0a52354c79a94f52e4b9108f1eefa4650f4df665f4724dd19286d632c8b2cd6e9acf441976285664d4a5618d531e46090bb22e4648d35295862d4dd364a15985c29d6a1ab35469236e9422845bacc7b30c39b2cd6250a7c6d37354c7496462d48328450d354a1665dcdcd531e6a33)))) (br 158 (k 7 15 0xa11f45a942b335c92a9a9cebc6390c6e9a7610cb5a90a0971b2dccb6e9424b88f4acdd2cda66b06b619a628566170ca6e942375a6b0865ad45bb74d328469942a935894a6a7210669284915b89ba1f2532d4d9a8ccbe95aa6a4a1a4a92456e2b4cb5366a4124a294b38d8d35b91943d964f2d230c838c8b732ca75a8cb1871b2528dd35ba375a65d) (k 7 15 0x534aeaa2a7a9a9dc9469b546ea4650b2c9aa724d5239293550539ba94d4e52563d7d48ca5d68928916acd4a5c89354ec9194b1b19cabce47b27292ab45693653b544a534d54e5250adab8652869a9ccd48da94664d5292469ad351b26a9dc948214b1b19c7b4e44d94ed52786996b2529b1b1a65ace44493653b54bb4b))))))
(br 106
(br 86 (br 166 (k 5 11 0x3449194947cd94ecb36995647cb3879e443d233463e3591e59a3448e3e5251e65) (br 174 (k 5 10 0xaf25c4a53991a1ea59e43c97463966408c7204caa31916991a55c4c87) (br 146 (k 5 7 0x2bc8f9672f23287a1c23502449b248a8c8f91a4d6fade9452371b21) (br 182 (k 4 7 0x1792cd5e2e2c4c65b265a1f35) (br 186 (k 5 9 0x57d0f52d9d2569cdf5910f48fa9690a731917d674652d5b2a4851c64b5195792cd5e43d9735) (k 7 15 0xc89918c8f3592d77113b4e6b2a8a8a2e2bcb12abad5cd695910cbacaf2a2a9319cecd48c8f3951575e54991a6e1bf575e5498ca1e25cbb37e8b8d1511c902466e237d3b46c87cbcacce68b7d3222bd6b85)))))) (br 90 (k 7 14 0x125134d91553b9558fb6a9295e6c8cb1968923cd72cc711e44ba44aa8af9ab44d93edf45595e25c43a64916589928caf598579963ba04712454e28c48abda225ca3344d9146992441a1966b8cb59a3e89132538fa71344913643a1e4d92645a268d11aeaf3651b6d) (k 6 12 0x5347d24655a341546d8cb4a1b445216aa32c8f26cd7328519567d3c9550f479ae8ab34c79a682bc85918388faaf2166ab30855995e6f16637a9d1a990235a26594e7dbe8ab25d0f614351369aa5)))
(br 148
(br 82
(k 7 13 0x56b2d86578cb598b38d8cb2bc8fab5022bd8f0f1419d94165a6e57aac6594156c8c28b2f46cfa32c9a1f44d9c9321973d29cba1f45d2671a3691ab51062ed0a14f4508f2ceae53cf53f4ad416589ecaca7504df1675746c8dd548dd167655ca74ad69504408f2af95264533455563edd)
(br 76 (k 6 10 0x4b9f48d25ec8923a0ab44f56e234855984b95259b2d3b47d5add15944d1a554ba2dd1b2cb2f6e9915055ac50cb2ce7a6293d5155a25f65605bab5) (br 52 (br 98 (k 4 8 0x11a912b456b4cab1e456b3a3e956a925edd) (br 104 (k 4 6 0x2acbe9baad15a8d2244695691) (k 6 15 0x15d4945790b4d15e8fa451a32b223834d5753da091f4ec8f94d46a04f234c9754ab443d2354887a46ad48b2cd711e46a244793d25e8995c89e2d5f54912dd))) (br 98 (k 4 9 0x47ebaa32d48524a42a44495454bd22ad1e4dd) (br 40 (k 4 9 0x3594625c8f1e85a2e8da469bab5) (br 46 (k 5 9 0x2a4b533ac0ab44d176638815a9dc0a72a6ca18b756a56b2c85) (k 7 15 0x479ae8d0b3a3f0f3c88fa76429e5a65590f34caba093b166c7976b592e5ba471f2144be3e23966af46ab42bb1f23d022344522646e2d5f54b74569121bb3b47c8546b441944195e31be8af636ca32c6b22c8f21c7a168da146af23d1f5684f8cb519c4ad6e857c953911f2be8a9aab51ab5)))))))
(br 154
(br 70
(k 6 10 0x284d90ad97afa43e9a929beab14d429426cd4c6f9179c94b97a9b450abd64cee0571302a8e34364a1568bad8df65e59d0f52d131b2a4cbe9a284af5649d95ea34be4b37)
(br 82
(k 6 11 0x32ca323cdf174a09911ce46878206fb2f9b8979977d37d79e6850cbd5737f1a1571921ea1ceab443d37979966fcf41ce464de1f4d)
(br 58 (k 6 14 0x1121488250ad4c519638922549422a58a4c8cb689f46c9a24d1742bd5244932429a26c9435d1565091e4be6e639a33d142549a34d) (br 46 (k 5 8 0x1dc4f56a56b2c853644ed5a5a8a6aad5351596429b299) (br 40 (k 5 10 0x32d253e8714971ab52445994e508fa9913250d744d16b3d) (br 34 (k 6 12 0x5067aa5a5e908cb8988f20ab4d1364b516a62a9a6c8a14e4d9368a9cf48f1bea6c4d211424ba1c5ab22a09055a99) (br 28 (k 5 11 0x35a0716bcace59ab44cb644c89a568cb3ead456b4432d5ac5) (br 22 (k 6 14 0xbc8fa47ab4d70871e55aa136423d5a42b4456b1ab6b7ab51b40823568437d813c90f2850e90e35cd0ee4f9022d4336d10ea5a275d5688f2869a15ead2867a142b529c7d4f4da99) (br 16 (k 6 13 0x14269ab49e95ab5364d10284f2408e23d184314ee4f90265152555690a142ad364da15e65ab4a119642b14fa99) (k 7 14 0x41074f248841448e2364a132caa0de772a49f32ab48528a1dcaf32c8956843b1d4232c85629f4479ae508439bc6392d5a6c9b41f455549b232c51c944bf7a929c5391973d5a90aa689a0fa1a89b3b214a10835e4878c8caa096a50abca08ab8cb2d5a2da9eb2cceaaeb391ead4ec8515aa116ad936a0419457942c72ac0f45799485359428156831cd650966ad18e508a140ad4da142ad1b49a15))))))))))
(br 82
(br 166 (br 145 (k 5 10 0x55d0f5a5632373f04aba89e3c9362b49b51a974126ea4aa69fa3f3925f21) (k 6 15 0x9b95663acca1059c3e5e9c8acb5aba93b55e7ab360cc328e6e4dd7354e971b25e9ba731725f1314b44d42544a7d05496e94b87c7c584a4a8a9edf48fe1d5f52dba376aa59c63c7e1f21)) (br 178 (k 7 14 0x34489ab2a5ce589584509a27114e5d0811466faad5331c6596653c6e1ea58b5166ab286824bd398ccf58d2c24e5555845dbe90a8d11e2ccbb142ab23ca32165e5148f24e51aad964ad1f6f949465415545994ea798baacf636dd) (br 170 (k 5 6 0x14f93a6e8ccf49c9be46d199e91a4ed234ddbb59) (k 7 14 0x10f50b223ca3252c8728e820f24394741c6ab421e5e66546a586f9572b52d1345d1925ebac8445e5f37acb74c895343d1350abe265395aad24dd276e8bb8c8cb25e9395e65aaeb359c8f2b2c6aa2c8ad2a1a09134e52746d1907d23ca18daa695d07133d25ec8acea58351b4adbaa724ecaf5258958459ab4a19e82ed4b56cbccb25edf46c2329bcbd5746d5b3d6249babea5a4739273612928cdd6b37d))))
(br 160
(br 70 (k 6 11 0x2d4d90ad5b67247dbe48d1ba6a8c4e4ad51e442c256c6cdf4ad39aca1c6fa9b67246beadaa2a7248e9b4b18d2b57d28a47db56e2a4d923ead2d56d4096f91851add7d15aa7c8e9b2f) (br 58 (k 5 7 0x2acb3132d90e24f5454c83ea0672b50faa91bac5) (br 52 (k 6 11 0x3e8aa42aa4911b4baacea5a5eb6a7a1048f5d4b6d9c8fd2d3da688aad3641ba7d154851b53db28a5947230ad97a7a51ade9a2b2ad5352f28f2a99) (br 40 (k 5 8 0x1b55d4cb64ba8e2b2851a96dd4f5321f44d9cad4115ba1eabac5) (br 34 (k 5 10 0x4652b07d2b54d5bcf4d68ddb2a9b2f52d8f29697c8c6f95aa6a964ae7a978f281) (br 28 (k 5 10 0x4be3eb38faad04be3eb38faad18df4d915a9ead436a7a6c90a37455166ad1b69a5372a99) (k 7 15 0x15d5553d27b590cb4e45ba472f3e90a28c595a8d93691b31d619ed943295d56e54296ad2146d918ad3756f4d0a147d5a6c96a36851ab4dd36485aeaaa4be7a312baa72b52443e9baa92961a650aa454f05512cf19a2ada9eab4d9be8d9244284fa6eaa48d9469e8dd1b5326d53dba96d35e72b5b2842b74549224d1b452d2f8fa7a1a71f4bd23b39422851ead3669a81)))))))
(br 76 (br 178 (k 5 9 0x27ac68ba6e91ab5119aeada6eb14a2aaaa8a42d90b75ad236e9b34d) (br 184 (k 5 8 0x1455b55d2db250a2a4292b4ca4a4b235688fd15bb4d) (k 7 15 0x3cadaad1b4509b242d7450cf4dd0d94ed4b4ddba92aaa11ead2167a524cb2153b366ba5d236a892f46e8a9cadaaa89db14af2b64a8d2ba1767a6e9d412cb748c652055a11e59a1eadd2891ab51a06591a1e2bda6ad50aaa2b45d5548d5492f46d1f25eacd248da26aca5f3d6ed34232c5aeada5a9395451923345615755b525569455b5556e897a26ad174dda6e546c90a364baca8dd3a9553769b89))) (k 6 14 0x92acc16ed343d238f9374fd39a48d39d9232cd5ead35c5163e42a76a49665255248b748f8d647b645d95e5b8a31ad02a1149495399191b485bad1)))))))))
(br 107
(br 135
(br 89 (k 7 14 0x2dccb0b1aea9652d525745e9a28552ca5aa4921223f93c8b2d46152cbbaa4ac8863fa145b1b0832d64a2b3238d893cdd29516222c4dd364bd2a56e29ca9364bd659cc97a4e9b8d1364b52a636214a92c495bd88da1525a58b5214a91591b2a57b52c6e2d4862a488ad4d12c4e606f4c8f71b495112424aadd16ab17a22c99528f24a879255423f9624f5214450a284bd2355ed5) (br 101 (k 6 13 0x49d2302ed75875047924a77c7927bd9438bcf42e72750d239ed9c418e61064f618449cc7b53830ec6d58e7676dd7b4b83b57cbc495068b917a18a725c9b1fd8630e4721) (br 97 (k 6 10 0xa1a6e1dd9d8f5ec8b0d26c97ac7af62d4bd458d98ba645156f584ca0776722d179488729c978db0452a3e4a9322257a2f54e44556d5) (k 7 14 0x9298a5ba6c5398a5a9ac7b1aa5395e30485495114d98c2dcbd25ca12bcb545888a6cc625e909125aa2ca7430b12dea68ba222f49b13654adca72bd167313d5b6362c4b7306a6318ef23091214af5b86515d8256622294a726cc50d94c9365292ab7242bd0d6af45a0c4c879224694292e54899495113556a265235791b4458a14a549433d1aca1a472f246954856eab))))
(br 141
(br 145 (k 7 13 0x17f15363d365dd8c56e7aa1d644352553543acb024b6c757159a092956e961a35b52e7b27282688bbb596b506ae5ae965eccb2eec72f27a2ceb33710da099b5ae5e2467a50d2f141526b258a429798c31a5e35996618ef4612a3582613cf4b11774b4871e26cb12ac4bb2d3e17b3d4952927aaca42b4d2527506a74f) (br 89 (k 6 12 0x6c952468a937c640ee9932d0d3554aac92f25622b50da46a7aa5a5e9092a58a84ba9370de9bd5e7a97a4229696dd159a594bad848d04a72d4c31ce5ea18912428b1ce0e2dcacaea9e92a97a2e6eab) (br 97 (k 7 13 0x52a2223c754957b0b68b27e6e970952c5414b8b622d4347d2737897d3c894f66e4f65a14aacd6c8b93f43a5ad44b91653d173b88b2ed1e4b54b50cce52d37445aa505214b596ab26e50e9613c8717a43cde7a29eaba5cab52e5e90c640fe3998c7722d174784aa958f2c5115ad320774bcbd96dd) (br 161 (k 6 13 0xde4ba6e8b19c4b8974dd165318a5e962632a68b9cc9ba967b0c664d07c795952e9290a2ea98462c53d484a639aeca6aee4ee0e3662e5656f52c4fa2eb19baac2831755e7acb) (br 57 (k 7 12 0x2ac3795b55a2d7b45c1b3594f51625cab26d3e29f2f564cbbd8bd3646eb2e2f73116bda2e20e8b5ec4da7d17b9ecc8f8ee2ac9b4faf68b893edd17b1e4c4dd7f5bd1f458ee97a2e25cabb1e0c5aa964b9ba32cd92f6328f96b2dd214f65b53) (k 6 12 0x588f647a42bb19c8b187a7a4e8fa5c2c69e83a4eab12e197415592f6e92f9686f23e3d9769724e83aaea64852d4bf4649d1f45d2fc98ab37519c1865ad4a0aac9ea5edd25e83cb519b998d37))))))
(br 147
(br 145 (k 6 11 0x434b730cb32aecb15ba99579495d2f53d9bce468a6ea7aa29ca5aa0c44a0afaa9c1ca0986a79a25252d4f61b2f15e2bd6a30d2e4d5294e51a2ad42d5) (br 110 (k 6 13 0x20cb327a90a26b5b2c6585d4b97622ec344cce388f65990a18653c5c9f2cc52a6a4f09e974c8b35bcbc30cb367d9160d754a89b2ecb358847b0c672ecb397a27110cb2aee6c9a26b1aa707) (br 150 (br 137 (k 5 7 0x32c9495365ce4b59a32f2d6beaca5297b070a75ae8b11) (k 7 15 0x22c4f27cb9a1a5cc8b55942b32d6222b516e6c916ab28567931665090c156b397a7a5368cd1a7a631672733d16aa0ad72f52ee64353723f468312f609329ca4a15647cbe2265b0c978b1b390d9ea976327292925a599753)) (br 155 (k 6 15 0x1130e65d8f645966b516c2c586a9a26652ae4793db59bc60a22791825aa4a0b15ac34bd88a0c5aa7292a34b70b1256a659a26a116e9288f2de22ab) (br 160 (k 5 15 0x272949074e52555a3446a8420e46a4b8d2926ccd56197a964a96250df4a59635d1433d16abd) (k 6 13 0x494929672f12a899394ed3d37889c1d4f345214f66a30d6244e3e514acb555325f29a58839bcb3aa694ab29ecd4b147c6095383a7b4bb989527292a0e6f2c49dc7c83a5e92d2ebeb5))))))
(br 93 (br 144 (k 6 11 0x375194b52327a6ea5a91d8c97a463f84f1fec657eac91a339f32abc9a292a2f9316d436465093d8ca5a22cc36ed5c4bcc36e8bd3763241e5b6f0a55e8baa6a7a41d2f4965a41dbb4b) (br 150 (k 6 13 0x1134f54b17b5a9a2b5a82928b5def266dd675eec6a5cbc28373a29570726e94a1b1f32a2c68a4bc91d9d3d86a6e1d9635dd1f57) (br 165 (k 6 11 0x354b14a5254d5410d252af448daab09576d24a91a533d2834d26a9ba3e94a5e928a14784b91eb52bcab464996a98345) (k 7 13 0x44d351bb1f465231113765e89a3e8ca476929ea19259babe45d29496828c897aa6a7d053737519a2dbc8ba4a8c91948ef75d12f41d17226a9c7d5d23f5f5a92f0b1a0c5d564a5ba91d8c94a6a272b5929378f91f509ba516325656d4be475711f48cdd4aa7a47d2343919375235ee2751)))) (br 165 (br 87 (k 6 9 0x12311348d321cc8344cf6495374287348d216aaac4a92d2f5a360e423582b41c71215068b0b528532428a1345aab3) (br 57 (k 5 7 0x8f3b93ec326c356da5b7024f521a7877a2ab28b) (k 7 15 0x3b856378966091e21b0c5b44c6b1aa47a0c7b1aa47982a9a6c6a9824786aad46cb04b6af686c98bd3052db9820c970dd1eb529ca931425d1ec12aec619c9ba3c55c1ea61b28f97a34a6454c947111ec11565a97ad561855a650728a90b55668b))) (k 7 14 0x145b9cbcb350c9bc4cb108b5a94f55941afa47631a327c41a868b32cb397a7b2d27a4bd1f4ee5a8ca472123296a424b6c68993759a477b0955aa329196296923285194b4a1dbc8590937374a1c651f17b618c39cb66c98d5b98ddb1cbc8fd45230bd4f632436464bc856ec844d51148cca48d3747cb52f57))))))
(br 137
(br 147
(br 151
(k 6 12 0x2ce9faa2cb254c5284b30b361d6ad18a4d9d5b619a26f99bb5cb49e94556d514fc5ed265b5f17d9a935a2a1a15b9ab0b512c4bd9694f665598893d51652dd1394ff2ac3939546d6355a25469f23)
(br 101
(k 7 14 0x13d0bd4470f2d2d6151aaa9c7f30caf5adcc54e5a4b6e6a10ae987614a4a2a531196a5c889535f5714a51141e5aab27a595714a56b28aa8c465b5f0a9cd52d8393f4b6222bed69cc8c2e761157075ad239a97a86a52514bd4a65a284b39e92d48e7e2ad3f53d594a622dd)
(br 111
(k 6 14 0xd115294b742bc911cd4e379063d8a121462abd0e29c571cd294353e2a4ad47976d312d5692d565116eb0c514c750894cb4a1445ba9b)
(br 131
(br 104 (k 3 4 0x137135a4cb4dd) (br 90 (k 5 8 0x23ca731c4dcc7889aa5eacc4a95a50aec1ba91889112048d354fa5295eab) (br 83 (k 4 7 0x18a279665e58ed326c398b654d8eab) (br 167 (k 2 3 0xdd2ecd3) (br 181 (k 5 10 0x2666ea148cdd06ab64a1599525e9625788f2858ed3) (k 6 15 0xb3aa35d18a6e9715653757d53aeefcdf85e9abbfae9146e9454e52dae984629663718a531426e8c63d96621caf69e8c6e9113752daee54152b32bcc5ae9bc48d2d374d331aab1bebb87))))))
(br 106 (k 6 10 0x18668a739314e508a7cdd239cb268f2ba8b9ec918bd2bca72cda7750b369a6f6126e14247acc57a9da615e3fa6e47ace46619376b) (br 136 (k 7 13 0x14f30cd11425a94e26ef256d865e54f30f4e8f0872956a4db0ea79866894c285322b56a53a9e56c91d4587bb1665cd614ac9b2cef213256aacb35a8a72cead94d8668e4c569a25394f4ad376e857ab4a1374a2a5621ca6a76989bab4ade5d85584d14ad66375376b0508ff5dddb2634c9b376d6167bb64d6b5a94e7b) (k 6 13 0xab1a626c7e2e96b5f4b1565292996b3896b4292d2155548cce4dcf62a6b5a532d5f4d3554b5af261c8d1e18f355ad2911e5ea53234dd8339)))))))
(br 144
(br 131 (k 6 10 0x48ca2956af2926c8995e8b5355612ad5f4b0b38c899918a745d566e8d52f56ac729e8b9a2bb25617735356325a9ba65b7c5aab24b53db594e6f939a7a2e91a56d3) (br 139 (k 6 13 0x4a55e4898627a56ce4c13556150d574b2976926ab2b1abe8df29e56ce6da295359e8d550d6b5ec6452d5a285aa284c56fb4ca693b6f996dd) (k 7 14 0xa6cb53d2cebbd0cc7d4d2b286b0cec5ea1a9689cc652d34d4e2b2cad0cacaf3395aa9a2326ed6463e3c32d3d8c9a66eaaa96cd4969baa56f8a1a72b0cd565534d568cfc9cac234d4b1ba77bb8bb52cdf34c6e91ca595c6f99677b39234ed495952e28aa9c64ab27650b4d4f4f2aa29c619bea6a5cbc94ea1286b5968d52737d63d356989ab7d4332dbb1f)))
(br 150
(br 131
(br 111 (k 4 8 0xa5a76958af451cc5be96a1ac28f136c7) (br 104 (k 5 8 0x26e0c6a32cd574b156bb58c14e48d2ca5aa248e1d5659976c7) (br 83 (k 5 7 0x14b2ac5096a4d839d0d7352d56c716b63ac2c7a8a15f7b15eafe4e6ed3) (k 7 15 0x9da969bcd511052a84dd2b695b4da763895a5ec7558cbb08bb34d9318e6cd2ca59b94da28598de6e9a6c758d45ca8ab1426eb1d45c3a64265665e9622655e2cc9f26d8f6b0fe9c88f2ac31532569833715659976c79ab1214b35be857dbc9dabea1a97371a745122a2b1e52b1e22588c732d7ab5))))
(br 155 (br 151 (k 4 6 0x13970db76ac30cc75192f6f186445a2bb) (k 7 15 0x1e94b2914a9fd24639765e46395f6b5769631f6fe18bb35f4bd58bb52f2616294ab44914c5d21458b2a94a670e153585458caf26ccd565534a59fd0c61d6b52a9a5ae522c5295347b23efb3914ab59615aca294b4d9ab04aa852922a126cc52cef22d57f15a53c38afa72a6aaad331ed62cea1a1aad26cc52cd8625caf296c734c5c58357ef2c3cfd4e5855f10252d35a311)) (br 143 (k 6 13 0xd30975195e5d9676f9a7292ce4d897b0a3c50d2e5aecf532529facb0d0a7a193557d65b0997a6d144c8534bd4da64a750976599862cdba5a9a6c7) (br 159 (br 166 (k 4 6 0xa7344ab14ac0d85532f345) (br 136 (k 6 9 0x15d37cd11beae94e8f2ba6894eab1a64b9816a4a5b3b0e28ca553c34b0b7eaeaaa50859a66cec71555a9bf45) (k 6 15 0x5e569052ce4ad3058e31dbe97841ddda14ed8fb0961a99614be8b351655755554cbc9bf619ae24bca8ab118eae94ea9935294a7b0af42deab585459a97a584c12f71e54e4771))) (k 6 14 0x15328ab5ca4a5594b48fea2d34a5a9a95c44688a3b1827387539a2ab156b312ec3638a515ac321a63b457630ed5afab1adeb0a1b6768cd198cb394e9f31dbf2f)))))
(br 156
(br 145 (k 6 11 0x2ba5a9a661cd1575539f8b5346dec70a9d767e9716b6393d4ff0f2f15d4aede2eef6574bd9f8ae8d9b5a64b530da7370c72ad7f54c5ea9b37ae8ad5b5874f55d5a9371565ab1da307) (br 140 (br 136 (k 4 7 0x14b34cdf31d2f4fcbe97b37) (k 7 15 0x8b96ab5dbd4b14a142a59ba5eb58d331cc329efabd2fa5e92f9ea8a2db4b2fab6dbcdf4becad52c2ce82aeaacb2ccd111a3ca84a298e3d1a24d0d562d45509f4c591e5992f4fd4f50ab6da1a74f54d2fbe8b7afa8f27e83d4c4394ed531d7a2e6b29f455516bb35)) (br 105 (k 6 11 0x81564be8de2046fb2a225169b1f0c736545a5a7e5ce3f3522e83a22534b7ad6a7a7f594466e0b1b7cdefa14ca75ac6737d07b9cac16b3756a7653d3b5396729) (k 7 13 0x59a7f2f47d291a222e2bd4697a85290a1bb94658ad45098a97b7895a3e2ee2e53a84b5129cca5ec194e95aac28aaa2d8f245ca7509594a56ab5e4c5a888a8cbb50ded8e2ca4aca56cd654d4451f9fcdc2ad45366da2776d6454f5cd5aa697a5f54d5ccd916abd9b94f4ee5217ab6ad63f4b))))
(br 165
(br 162 (br 143 (k 4 10 0xaea77110ad3551194d356150ca137537) (br 148 (k 3 5 0x8babd1115d88d3d3b) (k 6 15 0xad574dd16d56d5d9aad6a9c1c88b36b5aa7675bcacb7c5d58f50d6b9ad3c0d5535438133a6f9aab5aeb653666b1709ba2307586333b182becf55f))) (k 5 12 0x6fa9b354ec2b3373546a95edf9aa7aa9ac29dc646aaa72329b1f))
(br 168 (k 5 10 0x12f5c54d14f9ba5f110dd5366f350a6abb2b30eaea9f234be222ba97adb598c8bd5267a48e6b3f) (br 174 (k 7 14 0x57d3b45d4948ca6cdd550d95666e16f9bacf4332cb3d3647352473d26a444c1639be2dac3e4d67b0aa69e8c72f5619586ccd5599bc649ba7a3326ca3f375ce6a4345be6f355f65620e6ca86adaa6a7cd4b0a6f3f1619fc453d4ae3223ed353cab4654d5ae5345) (br 177 (k 5 9 0x1294d4aaabe4f529a2b7431e3e8ba569e95f9fa0ed3135b398f23) (br 180 (k 5 8 0xa7923a6c4488c646acf44453d9ba5247d29698a19969dca5076e92b234dd5b63345) (br 183 (k 6 14 0x29b234bd5557d0d4ad491555b488e35530eab3dd66aa4c645851126ab5d3d5b57c9b9bb4354c2866aafab288cfc88a873b8c97d1aa659beb5c650d9589aa23373765e4bcc745e5345) (k 7 15 0x1673720e88c643e96a61b7415a5ed654ae1aa6d9d435ae6e47d296ea32c71aa2d7374a55b4ee224ae0ed31354f494df5baaa8d3af883ac2a1cd4a1a229ed3cb3cae32df0dd8fa5e344609aa9ec5ca6a8a9ecae6e4debe15b6a959638dd2f56d5d6c250d11a2aa7351539a911376b2a4a7b374ae325953529aaaa6a8cde49ee1cb3d3c436ce3ab46473f)))))))))))
(br 97
(br 147
(br 101 (br 144 (k 4 10 0x2b297aa2a4a8a9da570f26a86a525eb7523) (br 151 (k 6 15 0x6bc59a9c878a4a827310d7bb988fd188fb5a7626a9e93c8fb1a47670bbc3cab12edd50487b9a4797156b9abe5453b6ea475b167554c56ea474f) (br 158 (k 6 15 0x29e43d54b388ca78d52465db390e7d092912ab1fc9f21ece1794ea79ac2ad23b3a3c46d223f95257acc96e750d) (k 6 10 0x12b2b4b327c4956a9711e86c8ca70ad29dba919454ad4f2ab3548c516c28dd05393cd64879ba28add48d0f75)))) (br 89 (k 7 14 0x17ab548cab256298532b4c7ab864ce76715cab4ad0d3384db74b52ad1f1116a879572535e434abcb94e31cabb383f97baf15686e5c2455621d8e5ed9d5a47cbc2ac46ab839edc9f9ba3f1b16a36556d5) (br 83 (k 6 13 0x18e1d93e25cdd0fece18e1fd9ee634e3ea78c12ae562a447110538884b98f11ab96797a361576733897c3cd3389aa5b1214b91a6eaf46a9821fb2633a5eaf) (k 7 13 0x13e29b5e55ece86ab4c50d32ac53569a26ecac21c9f5689f6e8abab4df375071f1565e92d2b6959a692c44bd1a65ac7d5a6c89aa83112f4d92228dc7c162891945388a7a56cddba3652b47da28f1ba918b19690f25c8895add3166e14d5737ee62f4d945e9e2acdd9590f25e3e9b))))
(br 162
(br 110
(k 7 12 0x14ea8b1d0f252ac96f52e5e5dab425cbb97a3c4ed1f568694cd0c4a4a54784aa943ba05331b25647a862574916e9e132b111e41ab4bb132a58fb7c23c9b2689b2da8c5189746cdf08f4b8cea3528a3628aca644526a5d0a34c8baa55ab2c23c9b51a3646d96d9)
(br 89
(k 6 13 0xa5a3627a56d2cc72bd2b9b888a6ac746e3eb520c2648f35516338fe57888d2c56aba96a7b371bd8f19056cbd8e132479ab378daac21c6729ce6639568d84191a692bd326a9970f)
(br 101
(k 7 11 0x1e444911a7a7a21c79a0ae6b491b47ebeb516750e5e4ad678fcb455e2e4f69eaf9218f92137d3d56637191436bd6747c37ab89eaa55d1cd4e4f4a19128fd9c3b18a8fcac8fa7d2e15d9aad3435bc53a8757125a1d9ce1cae2f0f)
(br 108
(k 0 0 0x0)
(br 98
(k 7 12 0x8d1d44a4921ca72b1122469a46113544451948d271236569e42c49f26dbe2349b21c5d2c55a25d1e2b4f2811460954b9dc6b26dbe1755aa931e9aaaea49358f897cd4819694d174ad4362223651cdca753c1e5031f2d959444d299)
(br 77 (k 5 7 0x29f1118e8bae6a796c77132af91a418a98790f37d56ad) (br 74 (k 6 12 0x20e8634c77358d386cdc2bd2d3582955e9d9af16a1a1b2b0a32447940883258de2c71e4650f52841c3e231f292968a58f8ab88a3c2ac23888d325cee34c8d25d5ea7) (br 71 (k 5 12 0x11a699372d4d3a492f9686991a3b89a8112cc79bd352963e2d4ab20c51b4e22ad) (br 83 (br 59 (k 4 7 0x9723552992946995e4191a55ab4d5) (br 87 (k 3 4 0x43c8d15a54b4c97) (br 136 (k 6 15 0x418fb678ca37375cc41d0c569a64192e8cc7c2a543879064bcbc2ad5a8c81d4f0ca36a5a868544188c4b956419a63f) (k 4 8 0x1675cc25f351bd8f294b71f1253051b28cb72d)))) (k 6 11 0x10f2bc5d9a621d5e8b91b31c4695243aecaf3bcdc9695e34cab3bcac6fa5e37d1b2ed674acc7438c734d3e52cdf21d2f5786996a892448d21d471f))))))))))
(br 167
(br 141 (k 7 13 0x1294bd394849ca42754953b2868f91e32d2e1de6e1253b538974dca71de8c4799628677bb8659deae21a779be3c25d3b3b88f344765392128d977b26e5392e9f196a59b24a5ba32d6a36eb7cecd99b9a71710d316b62f876a1a3e146dd4d8dd234ab19da28b) (k 6 11 0x32e9a868dfaaabedd2aad32af231be37daa55c642aacb254ad5aa6e13d6aa6f5737e3223d1f23ea4a9da7392aa2f56d6f55b9aa7a2caaaca56127a5eb56434b))
(br 172
(br 135 (k 6 13 0xb3a86ad37c2b4a3aeb02279be4bcacdd26e50e566ca6c1bad92bd3231c39abd5ab32ba4acb3579672da9c5bd1b4a62e37eae122979cc612bcc153839a36a5354b53052ecb) (br 144 (k 4 9 0x13b1439194e8c8cb6ea972f2875711946d9717) (br 165 (k 4 8 0x11748c45cd9a19364dd4e59ab71b) (br 168 (k 2 3 0x13748cd3) (k 6 15 0xcba0c5d572af3712b9bc8c9ba2e53b4c4954d4f4506baaaa9a86a7a2dd253b21a56a9b111565a9a6d99b8b54dcd38b9bf1b)))))
(br 182
(k 6 14 0xdd8fa5668936c70c734e3ea765d6718e6aa375725ea5a36df30eb390e47ca7638d546eaf0f2729ac5c90a7aa592f29d170cb53c3d564f54b59daa4f453aef1f2cc9ea23438d92f4856745e1b3b)
(br 187
(k 6 15 0x5ed6731e5e63d678fa572d1a38fa575f2ad1723e8ba36dd2ceafd2c257398fa2ea5b4c95a368fa970f236518d525648a0486a5aa52f695a4b1197859c3ca1c6e7a2cc59d6d2b90a9652ecf3b)
(br 192
(br 157 (k 7 15 0x3548d14b468eac4d345eac4b2b126ab2a86a9a364869aa5e9a5890e486ca4b1bea944dd0d2c4bd21b2952e842977d655aa58ae38f24259d574dd4a2969a1bf7d58b1e6f15753642a8a969c9214e54b59d5696a6f352ae4965e4dd1fa5acf11) (k 6 11 0x135c3b6ecbc7d6f59c6ea3691d5c31e5a91a972f14e4d99755d6752e3e31cab95894d9d7b18d2b65c3c699bb17))
(br 197 (k 6 11 0x48c97a3f3b13653ace59d7b18d968f8ab9beaecf49ea52a4aaa88cbe770f2868fa775116a8f9a691897c64d39da6f390bb5bd176e9a691a1e435194d50f34e7721) (br 202 (k 6 10 0x96a372f5d42ed398fc844b65f6712f96a36df32eb3b0e26d8e4391babc3d1726eabaa29ca5a4b486aca96a944b55752e8492c465e1bd35909194b6cf3b) (br 82 (br 207 (k 5 7 0x2428da97171aa8d9675759c26c8f638cb4b94b4e54e47e2f63) (br 212 (k 5 11 0x14b24297d0c6b5e453acd1f434a5d9c3746f2acb5638958e23bb2c8f26c954b94b4e54e4362f63) (k 7 15 0x47cabaa29caaa8695796cbcb12ae5d9be8dcf487a2e8fc8446e6e8fd2caba976723e55ca7979629ea42b3f1c21b1f4adba43d1f4d91f6886652f671dd962428da5db72cf4b1568bce54f6310f638cb23c9526d2e53a2fb3))) (br 72 (k 7 14 0x12f2aa689aa94c3c59a868fc6c94c8497a7a4ad1f26ca732e1ea594990a376308ba6c2da9ccb879178d897e4c8fa5f4b908d52968da42811214f652589bd8f27aa5ace90cd5119def496ade8daae6f89b31c8b87a2fb325e0b6a732e1e55d2f45e362479352d6f9089eace90a042cfa1949bc6ae3c90a5b3544677a902da9ccb87aae52d6f90a368b92910e8bc3d2d46e779f) (k 7 14 0x21e8dd5c699bac725c6ec5c5897a23ead28ccb3550223462ca49bac4de354992f5411bf1e59d294352588cec87a464f53597a3ea592f8d92f9ca2e111496969ecdc55e232f27b0f0b3a5a5e9ec6d399d91b1170f45f662466ecbca1c7cb3d2d1714e25ca765a3f0f23f1b17624a8dcdd1fa5a7ab38814465f3bd4891c3d1f4bd5725f4b1bf3946d172ae53a7a55d1197a96b3cef3e7d))))))))))))
(br 147
(br 77
(br 145 (k 7 14 0x4d4abadf5d65587222d127296a7b6b0bd3663688aaf4f1622eb1b444d9a7a438b26a9e9354f69f7329286a7a4449ec6d4badb16b314ac6957237bb21a6e8cc6a96e6093c5d2ae6bac90d4d7060da3fb1a6cd650e5753524562152a4c6d399ecdc9b93d4ded652c9a97b3dae8b15752d5b5552c73da0949445210a1a4a433da7c1c9aa829ca7e3450f9e95e53e42cb) (br 89 (k 6 13 0x3c83f90c6aa7a8b43a5a3569658a8521037c6c7b2dc8f41f6e3f93e64e56ab0b152e222969edcc9ecde36dd3265baaf0f) (br 65 (k 7 15 0x315ba9b95687d64ab96e3dac53d2ae3d9bf4b21c588dd2ac55cdd0fac90f90a975321e5892a438df9ea961076e9569ba1f5921f2152ea7c324a888f66f99683e8c2829ec3ca14b56f408dd9494b55a1b6321a509076e95783) (br 57 (k 6 12 0x31cab43d1715632d3752dba96a1f531ba55a1e4bb165399643e3e52e6f9325a8f8979be0c6e8dd43eb2374972ad0f18c9f45d623767a3548bc6e9773) (br 49 (br 185 (k 5 7 0x18edd43d2d29f4b0dd2850f588ddac91f5269753) (k 7 15 0x509566ea1f594844ba1e9ba0f4b0bd2eccb3652131dba32e1e52e5b6315632dba32e1e4f65bd311b41dba968cb87887d652120f4ba9f0c32cc76e92e4f65a41e6e87e8c2c4c132eb29093741e9621f2b52c96c1d5b47ec79313d96a6e37dbb83)) (k 4 7 0x558bb9ba1f594b496a6eab8a14b4feb121f21))))))
(br 87
(br 89 (k 6 15 0x9b94ecbae75732e539ec6732d07137889aa354c783d2c5a8d52b696918de879077519683887a852334cb5345ab3d24a8890a285aa354ce31cd583a5441eaaa5a1e91c842fb2eada0f2f) (k 7 12 0x41c732acbb0e643a42cb21a558ab2ec870d643b2ee627a90b2d3729f864b50f4df66437464bcdf2ec62aaf068306b95a0e41886ac53d21d215388320e319bea74a91141d8a484434d73d21a8fa555ad30ab22cbb20e0e63ca7cfd9723))
(br 82
(br 89 (br 90 (k 5 8 0x354449a3590cbb98cb689392f4d983cbc2f4d9839a34b1964ca56839ab211356597b3d) (k 7 15 0xab4b4a137445842a2d4222dba46dac468dd2350f0bec226e264d75947d4b1972f12295568a10c722e5e4aaae0e196ab23e56116912867a58d04112ab1323cb748d428319aac722d426597aa70c74348f44486cbccb1631b6e90d4dd0f4191f1a50f32d1a2766ccbccb1973d48556d1)) (br 93 (k 5 8 0x4195b071072b1536ec7c223372c50683a46a103ca050620d6348d0e4f8e6cb) (br 101 (k 6 12 0x10e478971d844aacb721c9e3194157e7e5050f1b62e7309727d023992f558279cd0f37ec61bf63d1a0c4fa3613c9f4ba1f230e629a4650523ac887ba8dd48e4353) (k 7 13 0x6ecdc9761c6ac3c4a9ba8385b5398c4854ba9aac509124a9a2214bd5395355dcc299a2838852f54e558abb98cc8f90c4794e0b7428b6a7559cc8382f4b150a3c9520ed14584792a68a2e6f2311e4b92a539422dc8f264a15a8a76097a2148b15a68b04d92d55683))))
(br 62
(br 67 (k 7 12 0x4b92a6ea0c83c8ca99632ed064351b5d52f4f646cb20e53a468b0ce458ea6a97a354bd26542344bd4adba2d47f4690631e1eb318e5e9762cd3d5493e4b92a27a9589944acd4f20d07508b56285b0f2a12154ed3) (k 7 14 0x22cab15a449a28398eb319691906459a65997a50cf44f0994d6b22ea52469296a835596999e9e4116735391e13cab18d1758c8becc9f68d960f2ab60d061cc8322e4643c431fc8b31c4f1e5672f222409aa95))
(br 57
(br 72 (br 101 (br 169 (k 3 4 0x1ba96a1d21) (k 6 15 0x2ad0f04f18cb5acca0c5e5e1563f9064b9ac635ec472cd5b9e8dd25c6343dcc2cc8f9e90e90e4c1824396a5e9523d96e4fb38c623f2d57e7f63)) (k 7 12 0x23c8322495344a71624b9524f96e0f24aa3cb75689553b4c254ad838854b42c4d52b65e8da0e5b96d4eab1324594e0bd88a652f11b252d55a2d4a74491b29cb54967a688a0852ab14468a0c79234b53660eb3)) (br 101 (k 4 7 0x2e64f65ab716a6eacc8f16a60a9c5aa7e97) (br 93 (k 5 10 0xd92f56a3c8de4f46759d07699bab311b4946f59d0747d668f1124c92a83) (br 69 (k 4 6 0x1525a97a4aacc87a425ea8aa7) (k 6 15 0xb642a9c34c511a64743c79234834c86390a993784c93e54b4c8d20e4a374836894e4a4d536425e86b668aacc44bd5aacc97)))))
(br 52
(k 7 14 0x5592e8311e9b9072308f11eb75694262b4c264d191b2c41d2b225160f635ab52b4f5322848d928994a5a2b30c683a4611e56a3697b7415cd545a345ba226a98f0f598f64182cd0723106dd25d7641cc51aa23cd5958d583912b369825d3268c8d9687)
(br 47
(k 7 14 0x1111a65d9965990641e476721f2f48428566919965d8a76990643c8334c3248ccb2ec831b2d316e0443d66919964197629da643cd320db40df0f374d915aa15990618ea1365a65d99759056acd428790644495284d969d1437d0f65854d965b962ab22d0620ccb9182dd4ead92a4295a41ac4c52f5a61052b132ad3456691)
(br 42 (br 72 (k 6 10 0xcb0d12851e12eb5184d165c8c7b14245a0c286364798eb3094c7d2d444a1166d9a288f12e6b20cb3ad92ad3) (k 7 15 0x1525e98a8f11f070c62d8da3c90aa70d33750a8f8d331c671fcb52a5426c8a75eacc26566539ec29cb3314bd6992e60a0c284632f54e2146aa84bd59a2c17aad34506364bd59aec37506198c65988318cb34f65a53d3d34646cb)) (br 37 (k 7 12 0x5a9bab320cd30d55990669db431c8b43ca1598a71426cacd07698b34184ba148391ed932c8359056a846ab6566658b330507450a122d0614268a3ccb918b5374832856611f538ad629ba6c9422c52959d144a4d5a2e746aa55a691) (br 32 (br 72 (k 6 12 0xab1ec3054e269ba5e8ad254dd344d955a0c41aa6cb0b5345414b45acf596419172308f2acb7568956291f4b5112149553b4c2693211a99314dd184ad3450a658b55e9b2b3) (k 7 14 0xa72a465ab51b25c65b6434d0a8886aaccd36c92365d6423cd54c8992c65229d123c952435b2235251970d4f6b3a90a72a4ad25cd9b3965c1925596ea48d0f97a426757d3746cc36b39518a3548f59962132b332d5a34d4e4bdb42cc9a20cd322cb6375b22cd9745)) (br 72 (br 105 (k 6 14 0x6e966b152e3e16c4d4965a314ad889422cdb3450892b52b4853da2e744492e549624196e2dc795089097a8f1e4c72c4b7568889632522d675b0a13ca4229cad2cd62ab1aa6c94295) (k 7 14 0x50a3c47a0eab1ec18b453054e508ad0992b62242b74d1364a15592e8308f28443ec6ab41959486a6cb14211e4bad4d1659062228f20ca1314d145c8c234b1265562ac8d9486e956670a4d910d1e1ba5099e364de1e2224cad4a1638dd234bd28516b3)) (k 7 14 0x2c51121a8dde4d508334d3259162a09ab89166419a7491a73936431c97235429d90a6c88513421a844c8ba3a9aad959831a9c42942b34586ca0c8f2cd760bb418c659b754116a68c8d9629c4289a509b2b31428b2ec91b2c0b5917357d1b18d965d92d0f31116a45952a116a6a9bad932d6626a6aa853b14e59a0f11365a62d4b12dc671b49715abb16e60976cb2cd0745))))))))))))
(br 87
(br 167
(br 144 (k 6 10 0x94a1a55996b4abeb513d4354e5e98a23f4b56b4c4f4bda18ad4f4bd69c6432c87c3b4e436ae3556f27e0f23) (br 162 (k 6 13 0x20ca5b46a314e29d464aabea09296295ab513695aac45d2bc1ae73714b5190e9e8874f6e719162a5aea8692528d8a0d74b1bea3569654a67ad3282af90e9ea32cb) (br 165 (k 4 6 0x1612229dca53726a5697a2ad61b68d54a67b39) (k 7 15 0x5bc6328c519425694e9eb4d4308ccdd0d4a4acaeb2b47da626f2bc1919a18b128c871626a87e51cde473f086ce56a2dd1755abe4f5a691d8c9ba324644a9625190f23247379fd744ae1a147234666e5653b94a7a5042c5415ceb2c1a7ad312b69cdcb0a6e69c6673571494e54628d0e4d539ac9399ea5f51))))
(br 145
(k 0 0 0x0)
(br 172
(br 162 (br 89 (k 6 10 0x124ae95a528755aa6446942611a68894a2bad531d0d29542691115a94a8918e9114a88a6a90a5ed9) (k 7 15 0x41c486328796a558a15d9974325e95a1e4f632948a5a7f3743e864bc4bd5fa5a7f43d18b52ad0fb193743c9bcad3545d21c1a0c8395a5384f21d9673031aab254fd351069fc5e6e2de9fb069ccde56908cb314a1297938c89bcacc529ccb5a8a141ccb5587352e1ea313765c4717e561be56cacee4dd5f43ee637eb66284bcad7337d4e1bea129d553160ed3)) (k 5 11 0x355294293764ce64babb0f52c287418baae69a973914e599a62cd5795cfd07))
(br 177
(k 7 13 0x12d43cab17b41e5a9fa1f2f20f3d21f2152c53b4c958495e4d9418632eccb296a31cc50a0e5a0c61990639cb52e1dc4ad46a7254c52b44f65aafa82cb5a94b2a61e4accb5592b17c9fa966b62d7323e4ad6cc51356f92195ae6a714195c1da745)
(br 182
(br 162 (br 88 (k 4 6 0x654f52b27244932a71569b272148d2c5) (k 6 15 0x10f083ded859ca1e8b883ab7199aa5a5051192d2ca1a7e95a4b7510743d1fa5a1c2848325e829692b41cc55594987cbc5992d34c699671943e6abeae2a6c842cd43b2ae33d)) (k 5 8 0x11934c4ad1751a0e69aac879a6a59629eb5497a430d))
(br 187
(k 7 13 0x1371a349566b9a872f10fc1b2639ae6a19a6b11175761f3d166a1c844951734e6e83d2c87a960c7a5a6ccb14265aee8618f43398bb32f2627aaec649cabb37183b79bf2d1174d906ad8a5445b75ee0f4b43d4663d2b31c73b98aea4aa110d8894a949aab525e52a34a58e654c3d6625b374ad1f4444e546839526fa22a729a5354e94a548ba5256d2b90a7a4a93952cdf51ab48395a47e22c526a88acda745)
(br 192
(br 162 (br 88 (k 4 6 0x1b48d4346aa849b152c5) (k 7 15 0x12d5550f252889499a94a47d5b41d3914e8b9ccdf518c5208a726cb33149f4b29a86dd429ccbc196b295114d69687129418c532cada18ab43d462656b4944356b1159cbc94a6aceafa4d5614965aa6a1b21122264a9b2ae22ce533d)) (k 5 8 0x21ea5a8ca5a1c87a96b12e634566a1892acd4388cbc4a61f3d13557d4b34daa55a1b21))
(br 197
(k 6 14 0x8ccbc22f5750e7a5a55797c3d3f21f211beb7a56504d5294a30da51df4871a655d350dba8b525cab5550f978a11a74d11b5d2570d588a4b54995c459937292c67a32a1bed5bea6b1943e4345)
(br 202 (k 6 13 0x2ad2d43cb7cfc546de6faae4b44b4461e9fcbc86c8447da69ba1e14a51ab4870f44d5350dba93720c9c9beb52869718aab43e5e088ce54986a84c55888d1354d4364345) (br 162 (br 89 (k 6 10 0x355414a4469254852f6aa536b12b6aa538f2969795b90cd450542468a3354d95aa1ea515d4d5254a52da5aea2969cad50f20e5f11) (br 105 (k 6 12 0x4cc7d214353d2566fa0ea31075890e51a5628f06908d59ea845a9322584a4994096f1f4355a950a38f91f45d2183a56c5135bda7e9dabe28e6ed18830ef2eb99172ea9ecdd1f8393d48656a7) (br 81 (br 209 (k 5 9 0x3146b29c6ca6c839174d94e658ab63a7e4f29695b069ed748c956df) (br 193 (k 5 9 0x2df2d0a1a59064f4ad9c8e73718a53996b52ad0f) (k 6 15 0xb5d2dc91ccb58e655b7caba6eb5ce4adad665dbc14e635556ba5a7a314a75a9968c92f32d1a87957932ba29c9b31e4fa3f4314e4fa58c529ce652c8cd0cab6ff0c2dd068387337d3653997b3))) (k 7 13 0x4ad0711c50a1e6b1ecab09cac5429b2b4cb1365689b5389ed0c87659cc65863a1e6fa9c8c9174853d2c54287a6cab0b150aeccba198ca59714a50d536424a67a29d625265e52c872d69acbd3d069524895094eb1b986b13662a5453ac487d994922519367462d4ab1424d996569a4aed24893670683)))) (k 7 11 0x2e6a19a66aa0468df4c98e651ae669adc86c444fd0f20f4b51869d2d0e4fd0f52d294a94325a86a4b11146a18e6b7979359e9f4a59be4ff06c9ae6484dfa18a76996691090b2ca74190f5bd572c5394868647d3741c952b5464dcd543566a5)))))))))))
(br 82
(br 167
(k 7 13 0x13f296a8a423550d4df06a329690a6e732366ea7e5a55f90a6f531398dade6fa96a89077313d8daa290d0c11f4191bb9aa6a1a08a0a7acb27a86a856a4fd1b52ca9ae76d0cb51a377d2533d8c8a596297a2f3511fa0a868ca1b2b29b214f453aaea49573bca5ba111a5a7e83222a39bd1523)
(br 172
(br 145 (k 0 0 0x0) (br 157 (k 7 14 0x8dc5d6721f3726e838c12c53641d765cd965311b37d0f6586fc5c9f59e864597657d3f4da6e4660e732aeb7ac69ca4222e85504973176f879539fa9683137689124a841c5c7d344df56887b445b95a58b753628287a331721d5728367658dd83a8c59cb729e7e8daaea592b8394b9b88b156a5b44b55061eb3) (k 7 12 0x21edf2f26f887aceae7706fa6e863190650c40a1a8354d7618c8358c9b558a7273412d566a12424ac6faae5dc5dba1cd6f146df1be97878dd5f53d8c92f46d39a0b2c15a6ed06568da42d91418692f9ca3294a9b11)))
(br 177
(k 7 15 0x45d1f2826ea3641e5aa1cbc9523e97ac4aa93f29d2b37d0796d9d3d05a94f2d57e7e8fa2f211361cd9632d4658b062df4390a3f0f20e55d2c4ad07a0a1e4ad6723d4341c2d5771f6e84dd0c6320c5a9baa0aec47936ab5093f43c9fa0eaade49fa1f6b0ee8390e9eb7c59d2b41e5e55d0751d05960df5598d531cc830ee9b12ecb53d1523)
(br 182
(br 145
(k 0 0 0x0)
(br 157
(k 7 12 0x59c41e5ea5a7a59d07a99cc2ef0660d1f87aaea5a0e43d4bb9a0c5a52d57e429eace97d0c27ab520f4123287c5cdf6591722c65916b52c5124d860b2d07688df3449f2f55aa31214f636b09412d579a2897aae83c6d3f1d8a143daa29d3f21f834f54b59d0755a1ab3)
(br 160
(k 4 6 0x10745c95a5b674bc9aa5a97d2cb1)
(br 136
(k 2 3 0x8ca9cdf)
(br 166 (k 0 0 0x0) (br 106 (k 3 3 0x4e4a5a1f35) (br 88 (k 0 0 0x0) (br 190 (k 3 6 0x2b5c5674d930539) (br 208 (k 4 7 0x13552c56a8ca99cc55d074d6a68360cb3) (br 214 (k 2 3 0x8ca1f65) (br 220 (k 3 5 0x28d395d49ad2d3d) (k 6 15 0x1395a47936443d4b5cd0648686a9979598cb2ccd951a644d68650d73398ad51884665494caf28ca724e66bd125e87ae6a5ba2390ad286d653a2e512f28ca7269232a4a72bc8d3c5))))))))))))
(br 187
(k 7 13 0x20e9b4fccb2ec8daaf432868313f52da28b8b3b2c95b756a6fa8c50e5e90ace9ea96d1967bc91b52d0f2366aa8da2214b553acc2868fb7cb5318a726ce62c4b5418df1bedd08312d5318d42b55d841a872f2d66acf596264df30e9eaf2b5a2e25dbecb26c95296879bead519654a5112e7b118e5da37a314b4c963791654d5114a56a308de3edac63a9d6745)
(br 192
(br 157 (k 7 13 0x14b46d3f2beb9c3c8897a6c90f4f59641dba25d4e435424bd0750f46b513fb38dd284b5a5a42588a5a431b53de443ca352d075590f6a86cc3e6e86855d35118db442ec9736506b9858c3cbb46e8646ccb26d47171aa4b50f39a9635546df) (k 6 11 0xa32ecb308b18d4e28dbe8b97c2444f6591e2d5665685b32d4e12ecb23cb32b4a7c59cc6e92e8794232c8f374a15a86cacca1458cb285be53a1c27b374fd0fb58a143cab6f8a132ca38b87732d4e9b))
(br 197
(br 162 (k 6 9 0x9b32c29d365d8a6c852f65d0c37c734d97665d4c4e6ae5cd43b7a7e505be87a0c4191e265b246507659364a9391f4df56a8c284ab43e82b58cb365115a94eb3) (k 6 15 0x252a0da4a1dbd57545394fd0d25ea8a7255a6f4d4d49ca1eb11172ecdfb48b346eaea8cf45261eb4abe4f6332127f67))
(br 202
(br 157 (br 144 (k 3 4 0x2f54d4b50d) (br 179 (k 3 3 0x37d571673f) (br 88 (k 4 6 0xb3979cd29292afc34d5) (k 6 15 0x879a25a94e83aae9f976b321e9fb46b9a0d433462cd3719c9755d1741f06e4965dd93745d07d695745d07cfa8c55d3f43ca7345664190d20e7335546870a7598dd2cd4695)))) (k 6 13 0xa320ca72cc0cb11e0c5999683d04a7298a732c72306a0e7d76535aa7308fb1d3f2431b43d662ecdf43d06364972b5460d54456ab328ccb5e48b21edf29f668722e2850f58919376ea45e429b))
(br 207 (br 145 (k 0 0 0x0) (br 157 (k 6 10 0x16723eada0eb39cc4322eb3aae83d0cb3a0eb9a8683286959178face514ab46e0ea327e41e36869aa4fd562dc8761e1eb3) (k 7 15 0xc1d057687a0c6ea8ca714eb3094d0e4258a7a4f6e6a5887c853d52cb14194643d669b146598dc298d66596a5d906374b5518a72d5664b10632cad5191f41d3f43ca759a1c4fd2f41e8250d6b59d6f4fef223e65d0d1b4bdbe41d1f8b86fb2d4e73))) (br 157 (br 89 (br 188 (k 4 9 0xc3a6eb7abeaba7f4b2968fa7f672af21) (br 104 (k 4 6 0x27b1b1474b0d552d468dcfc90a966a9570f) (k 6 15 0x56d6755c8dcdc8fa370708dcdd8755d075cd439796226eabc3e7a41d57a593fb3d04282a3a5a7e878b3a96ab42977a310a399165aa72a7))) (k 7 15 0x25aaaa1b3d48567296b38659be8bcbc86cf567b9b8613665a9c912f7662ac9b2eccbc99674dca5a1ea4dcd07c19cc83a1e57d079e91790ace978ab32c6655d3759c87431a5ab957a2a72b7a7ea595552d1f8794bd193920f4b43ee62435743e868325621f172568390eb537c9ea0e7d659194b4ab43cbcb750637d174486fb74b14854b4d92a5bc83aa46e996854e4df52da223287c5c6f272d137d5aa3)) (k 7 12 0x23d0747ccb2cc3ea526592a598e42d996a72a65cd964588b2e68d9b2b514d4ca5258de48d9529cd04a7598d9232a0982cb1b2b32b546871be9fa2e3750f6b5625f59d63487d34dd2c6ea1badf29c8fc5e4250ca3282b354e961aadf146a9c5cb122f299e8b5d5d994acabb0695b7c8fc5c65a9f669b)))))))))))
(br 144 (k 6 13 0x63d594a57d2b68f996b18e64195765c4d3468659c3d5f09faaf452ccab9a97d4f5aa4fd7b190a194f79344df87abe9fcb54b) (br 165 (k 6 11 0x43c54d1751c1c45c8b1cc8951cdd7318351d3c4951151aae839638fa9eb9a0cc3937bfaeeb78d1aeebeaba1e43ee69fa3eb3) (br 158 (k 6 11 0x50d4d143879432ced31b232bb146df2a6a196650d532ce375721e83d8d5125692a32beaca6aa53450b75f4d15061e839bf2d) (br 88 (k 5 9 0x1465dc34dd2ad2d237371569fa5646d579b92b8790f6ed648d9ba55a5a4a61f9f) (br 74 (k 4 8 0x991ba4bc44d50ad8c9baa89199f8c187a7359) (k 7 15 0x46d6553d0d145aba7e8dc64dd20f2d086cb6ae45e3737050c6e6e1671b559578c9baa88aa967199f8ad2845baccc1878ab9c8d935455976d13049e43cbe95b1918add2e837c612149750adcad2acc12ae9fa0eb335d644fd458c9ba96a3646e6e4648dcdcdd43eb287))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.main
