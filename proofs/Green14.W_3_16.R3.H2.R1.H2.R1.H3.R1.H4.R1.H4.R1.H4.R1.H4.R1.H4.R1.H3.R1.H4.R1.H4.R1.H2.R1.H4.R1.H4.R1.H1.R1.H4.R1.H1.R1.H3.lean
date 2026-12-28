import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x80020040010000000000000000000000000, 0x249ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x80020040000000000000000000000000000, 0x249ffb2412000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 108
(br 95 (k 5 10 0x2ac51956af4ec7d18c872ec60837a35471315727) (br 110 (k 6 15 0xa72bcbb2ac39938af05d9e8f2993f8aa3890b2514b1b12161a7630e4e5e9215591a5095e89b042bcc32967aa58f289bf507) (k 7 14 0x262651824c8b30d08d22d5e28d2744d22438c152a845e91a21d42710a54c41fa86a6586c141d4e439f42449f60886b053251a0e182af2451350a0c3590e5190d0791b5864fb0452c6cfd41ca353a244549aa2a46a24aca530d4c519618de112c32c53e1acb1528af1fca52ed428f04346d618fa52a6447c6d1907f23c7361b04a353a0e95)))
(br 143
(br 126 (br 148 (k 4 6 0x375194953d2a34514a60a9b1d) (k 7 15 0x227354f45891d1a4b1509a25b555a688d1a4b12fe7e2353b2c4c3918b12fe0e2c56d274a11f4896154a6e8c3625459ece42b689374a530626b693d4d69e294dd30cb730677210c14fd71a597e90a7b19)) (br 131 (k 6 11 0x1234d8fa48cc4a52bc29ab8c853f4666295d8c4dae691898a34b12dd46cd22b3b0853066220c52da33193e5ba76a334e731d) (br 96 (k 5 9 0x89c851253a6c224a72b962a31213f8611fd366eb0cb70ff19) (br 91 (k 5 9 0x9e9bb2552c4ee82b586ec753b9ca4a4e52598c542e4d18a9bb2127aada42b0a9719) (br 81 (br 166 (k 5 9 0x13d454a2cc52947430cb127e42a0830ec689d166291a2b25) (k 7 15 0x13148d150cd9f93f48e3298a4253d3b4c62a949314563b391a638a3393123504a297b3192a2a8e9238ce2498a7e94ad290a2a4853b4fd5b4564b7f24a9484da6b398edac475219893192d848c919989698e9718a97d2c5414764b57)) (k 6 12 0xd346444d337f2825051d24292a2aa09258ece5335712310ca54d8d65ddac4192320cd39299c4e4dd4564a68915989454c6528c9c4454af618a89c45fa34619fc4f8c62ed8644e469b10691c564a8f))))))
(br 148
(br 74 (k 0 0 0x0) (k 7 15 0x1364690e55a8c7111a55962c12648f2dc4c4634117e44ca3538fd28cb7358ea8a8dd5d93a28d1b14e8d66d411465bc771e28c90bf4b7146c1dc86995689274bbd5af45b9822e5fa272a31129194a6ebf45fa2a3f962c12dd5e3743054e5fabcb781262a7a4e8995b16e6b17e7f24f152c428d8625a9d5f730814e912345621564fa249d2ed7a2fcb91fd152ecb1c083751335ab63fabee685))
(br 93
(br 94 (k 4 7 0x55b34a516e2ba7e4fa6c55a9cdd) (br 52 (k 5 9 0x1fb3d60d795bc5b9fb5151c37c54388ab4fc3f1bd464796ea1) (k 7 14 0x4548e9724da8c8f21a90c6c28e3b07232adaa29ebf4b710e2648d2aca53f85e21c4712cb7478ab378bf9fd5f4fc51afc519bc8f2dd422c64d98d23136a344c8730c7e1fc8f1bcbf22623d9a2c57252a849b5711e3797e2fca312c8f1466f27cb75096c8c93d60e42b78fda8a8e8a8a722d4f07f3f1fa7f23c8d9466f146ab2dd42454fd4647e89b5191e5ba849a2fc7ea0e5ba84b78f)))
(br 138
(br 94
(k 5 8 0x374b9495550b9377122166b31263592aa98d445c91e5294e2e53b41)
(br 87
(br 156 (k 6 10 0x186459a6ab9fcc79ac5ba6a4d9a630cd33f8ae1868ea775721e0c3f9363056e3751a2e5a76f0ae34d86a7) (br 152 (k 4 5 0xab0e2b710b0723a2fe1a6eb046e93a8693f25) (k 6 15 0x5ba0f3d5b4b95355530aaa97286d04aaa832523b7924b712aaa0a4b6924a375552e50d49683590b7504719e97292d442c47f4856e4ee0ed1)))
(br 157 (k 7 14 0xa3494a1c1c4dadc52b04ad907494b735939a387334cfe850d33fa8e218c23590f2fcc15894e2309b5b8a160a0e3104fd0ca751a4a5b982838fc83a4a609a254cb9474cd9ca424d16e2dcc1ca81e30e87d0cd349d512e93f43c86183315468e5b14f1fe86a687f9c93f8398269) (br 185 (k 5 13 0x35b0d27107305714d66208d589125390ea346cab26507668993064ea1) (br 52 (k 4 6 0xdab9374d111e0d5395b8b138982a1) (br 80 (br 199 (k 4 9 0x17243a0c732ac66a3abb8e65c90ea348cd3) (k 7 15 0x474dd4356d53cb949cba90a9ccc451b042c4a751a463f0a3c18a3c997753e864e489a9a4648e4f57132a69598d93129e7260851e0ca750d5348eafc70c149662474a533673b91164757721c9b2e54639a4669eac26cb98e9315293166a4f9d)) (k 4 6 0xb929444a7a6ec7491c9c485726e9a2c3)))))))
(br 88 (br 163 (k 5 10 0x474bf3f4d10a392a3a8d96e7ea849ca82282a18ea6a98a7f81089254d153ca7304bf9caa33b) (br 173 (k 6 14 0x1272de7ab692a68972aac848dcd460a373117227d234f54150a772514a23aa5c86a2ac8a12951da0bf50d) (k 7 15 0xb911655a847ea0e60cec68ab29891d4dea3ab0d5abd573fa76430851c4c13f8c15795c2848f2fcb95787ed46e66047edcd0a24260d4676182af2be5c12261cf4575789ea8d42a70bf29d5eab8d142e349eaaa41d1b3063a27aa12fd5534483a46b97e97355d414ee1b8316e93a3655c854ee4a23b51565417ea1b7915e42851a0e47842a0c6b28d6eaf334a55092a23afd2af255c8618aeaf4ed4f6f))) (br 158 (br 68 (k 5 9 0x136af20f3b156a12f423ccd28d4254c3998247946c31bd5e1cc6f2ad7aa7) (k 7 15 0x1a2b9a144d97eaf0ab5191e5f89b28cd35ba8450af41828da2c8328c7134cfd5088b12241b0ca51bd5e09f60a36839469b1c57aa70bf579079d8431b4dd5097a1faa12bcbd539ac29cbf28495908fd68943574a79c8b7989414e64a869d42fd5e3494241e762769399aa130c1accd61abd4e7f)) (k 5 8 0xc154531052a26c1559a623466a6260d0546a1146bd))))))))
(br 105
(br 91
(br 131 (k 6 11 0x11f2442469e22a48a85034f4fe97a1c4ea1a435a2af24a9087f8a94e25e9ad3d634c63e1fd4f5bd1fa3ae453a7acd) (br 138 (k 6 12 0x24d472767f47e9e9590d68ae52721a9ca4a29b4f4344ea43394957265abc81a368692946da247d035cb0c4ad723b90346d2acd) (k 7 15 0xaaa7b210af2453768973294340cd86a428ea9c53942b19e8a15d8a72e4af2f4cb949218f9254768e1b4509a265cf46695ebb15e5e9972923b4713b1f21cc486a8e4c5214a4fd434db6909da9ca1989a22a293a4a90cc56220690cc63e2e49523ea732e524f51f4a6d25f)))
(br 131
(br 87 (k 7 13 0x5850d2e43453a5ca1a26f5126f154f50f8322a8f8cb989722431f5be9e6686ca2a6b1fc52a7e97a9d0f532c2beaa69eade8a9b36b1025ca1a17653893371cd53434b9438cc4dc7343915868bb5c8fc5ca422e48566846c548ab14d94f50e4b1a262a1a4e8c5a78b14850d4557293) (k 7 12 0xbbac71d1cc17c6f17351976539fd2f8ea1c4989d8f9030ff1d43a6c53a8e6ca3ea5051a4c819fe2a5458a1324e94acb55d7653c7f4fe8e5cd574550347d4eb90a140c85589762323fa5ea12330347d4ecd))
(br 83
(br 126 (k 6 13 0x15750d2f46c9da8ccb226619195c9b42e4db694741025092290cbc8d579624f88d28b3946521898b151d72890e244a528c9295ca1aa5) (br 101 (k 6 11 0x10d8986d57cfc23f1d4a5252091d484ee2be33310fa48846c955e8ca2425642949128ca1aa51035795315) (k 7 13 0x5cc552922b1d46423286cc6724769a0d99cc8529465123683fce56b21b4d25371136958aa8c9d9b2c1a8262a52336424c46d27a5ca3e94a263223e94a43318e89ac651d4ccbca8a4238942b48b98aa3a515134ec2a6c2b99454a4824dcc466d344e4cd6191a435628913a949731551c94519424f6ae186a36ca071b)))
(br 67 (k 7 13 0xc526cd132c51997471193147d194408caa5a2596688cb3f4ee4daec369fc65867264629c4a329a35b2d774484f52914576cb9f82529d23576cb9886cb2ca15282b8fe49a8c369762b946cb8aabc2e4d14bd5f0f) (br 63 (k 6 13 0x2840db152d58648b149b0891b4a523a85137449064d9425ca4b150ae619264db35461a25cc546d295321726d0ae89295faaf) (br 59 (k 6 10 0x2b8d6af18a4a8a327d372505730c9f51ce436a6448846dac2648d2b8cd3b12c44cae5da7d5ecb0c33689dabd12fd) (br 135 (k 5 11 0x454d9b5921334969de5dbf1fa51e0cc3115519324da4c629a24d99626ca132d264fe8e9f) (br 55 (k 6 10 0xa55db2c953149b048bf5155c844a2ab94c829ae483519211ac98a1ad915252aed1565824cbf3f13f7e9968910b15628a33f536af) (br 79 (k 7 12 0x41a8d1b0af2c512fd0b17e8892f47345532a114a8d96a58942951123e9b20894650d4aa95135d8894842dc4ca3242898b6225465f1128357b2c8f9294343ec64da10638a4a5190aaf13f5190ac31f51210aaf8ab14224a57e9329b) (k 6 10 0x89364c5062cdd67b59ac5f22a509a24c4a5455960cd532f9cc3f5252149944a6223ea38aa6c4fc7122467295fa2e49b4c88949444a2ab951a4c4986d4558a28c99448fa39906c3))))))))))
(br 101
(br 87
(br 138
(k 7 14 0x2bb147121eb70c35490da1a6a9390f2449d5b9414e58b3d234ab9065dae652d8639a469fa4e81a1c9385730c6f2ad8a23d374a51a1869d2ed6f2110d469729395238afc43535469414e5214a4a0a53775b5592531d629294c53b434e2a3)
(br 108
(br 126 (k 6 12 0x14f253454ed270892e88aa6a6a332b2a6a829a904418e65daae9f89f9393c9fa4e8724e61afc2aea66190d46c4c449425291a2967220e4493d391cedea3) (k 7 13 0x14d4f493ce446a4e54cc44d5314e67a30d4baea1a5b49d4353da292f2fd2344e4e30e1f1927a49d3943e1b29286a885bd1add9394db696d9a84ed356d2db3562935988a0afab6d16321123ea8ac51a67b21091d156d4ed1341d8a27cc5938558c889a625f3752341d5325))
(br 98 (br 148 (k 5 8 0x2044109ec1c8471244559122192729ca33f2429ca8a89a4e81c8c274a7908e2dd) (k 7 15 0x10709e42a4e44d7656d0748f0618651d6ede1025a90b6d1f4915167a4ec5344ca3106c38fc849eaf2a8ce449e7a5191f506722ed2790bf4176a9d6d5141e42a09bb1d27e9cc346195623faf0e557664914489ea3f3f369134f51f9192340e0f19)) (br 93 (br 143 (k 4 6 0x1fa5ba0c97c0d232a63f46643a4713) (br 158 (k 4 7 0x44d270833790e4f9c44faa410e8683a46b7) (br 148 (k 3 5 0x49c92a33453f521) (k 7 15 0x91a069d22441d318e903929137e8a9a468d2dcfd63e435111328b235f537a8eacaba4681a27a12d6306a241aa64be0689e5c41a46a9a0647535494fd24721a8e34305239c9fa868a8a359f2dd4b90e0ca587ea1c8ca3b1352ea37912320c7360e4297a063f6276f)))) (br 83 (k 7 13 0x1ba6b145554844850f4fe329aa4e505fa54cf4939861f8de25dbcb583630c9ea9820586fd2a67a30c8b28d031f890b0c7354c9640d0f5b2aa989314d4a9495213f67b512261fb835ad3b51986438971f) (k 7 13 0x1498698d6c4f8af6f0e65064e50e7227c8715cc31cbf420c7343d564faa461a8691adc294dd10e9097e60c368908d44986b660c6f2dc860c35bcca52d276bc9e1c4fdc1a24ae2a4b70e2475fa893588d246988a2529ba9d3aca42971d4bd214f632242650e490d5d1a4c49ea5f193884ed4690a276f55c5fa27037e82253e8d08142a7244e06fd2a4b74e9191529d4a494bf4eb1f))))))
(br 91
(k 7 14 0x1265f29c91a7c5389f6282f8d6a3d3c61dbca72469f1bccf1b22a6e8b98d9153744d52243c8c8393a2c1268ecf5299889150d830b6c38a84eb0ca96ec3c47d074553a30d275398b030839ba8740d2750e3abb)
(br 131
(br 92 (k 6 14 0x5753f4ed318f93fa3a2aa329649ab6a3a2a316069f18a7ec6c730fd46d034551f08951a469f4fd2f438e6bb146399bc1cd764d62abf) (k 6 15 0x4fa5e8fa8c23681ad69f20d2f47d0e25aec731034fd21989318da448d93d4551f8ea9405192761438d2528e69baed1b8ed3ca5a7f3b))
(br 95
(br 93 (k 7 12 0x13f11236873ad9829fa467d227274548a8e623686c8c7393840a76264991349d4e871294a8fa436fa43726436ce3a9271cd0d50a943f50e278ae205150de43a253e4792613f2706d4ec64554a890c55421bc6b2a6899ccb39429f5283708c8da7e7344d46b9) (br 143 (k 5 11 0x30e1ba7c8714f44d47abb0ebd8472265298c9f1be069fa76a311381a76bda968b) (br 108 (k 6 11 0x10f40c22515518e62aca987a06c321c3994b519173b053a8e735591e4f9261cc3743c9c498aea58e645a0713) (br 138 (k 6 11 0x13b1294354639b0e86631534a63ab6aa29d9c44754645a34a90429b58b2351d3989f23c872d9514751727) (br 148 (k 6 11 0x5188b178875b27e87d1ca39848795c6197213cae46d0f4c63a6b0a5ba88bc5abe2b9d493a1e28e7e6090f40cc152a9c9395f4595f5184f183278e91d878ae93) (k 7 15 0x27ea99cd1b10e8b18648a8c98a462333113ec110e4ea954e43f0643c8b3090f46cae1cd2352d3f46c8b3595f15cea1464598d271c4fd44849d4b43ce645c6423bf45290e631c5273d0fd2a7195c5691fb615648ecc5419ed6c5187ed842763b7d54e7b51))))))
(br 83
(br 97 (br 143 (k 2 3 0x1194fd3d) (br 81 (k 5 11 0x23644887234892629d2f83f3f1190ce779f93c1c447a1a6a469fa52e328f0ca44a330f21f2f) (br 129 (k 4 7 0x2273f63d7f22b6f43d2f) (br 141 (k 5 9 0x1611c425597614e6244a9339049ea42438bc8aa3a6526a3891a89) (k 7 15 0x13a3cb753590a2615a969f0bc8993ea59264f0a52249d1b626908f28f0f23591990893a58178d620d2d192785d1ac793044c6e69da324f21c3c5150d8796c36a968aa764a55105f3d9783e0da6510489464fd1c51e24465225190ca254c68c9fa9d2a61e73))))) (k 7 15 0x24c5b19d0f40ca38e97c49e2ca99031ba8ab170f8e9cc13d0314649a07578ea1c21e7328c87d5e3a43cec18d220ab2f15ce6c9897a869149a061169343c9c40d8249d0398a7e2969aa7d0322ca34882ad4d93946818ab9fcbc81c74e64c5270a9aed1a9793f3f43c4c2f8632ae4e9d92f15d93398bb0c71b4eea61ac87498734fc4fa3ebb89887a3f1945606a5))
(br 67 (k 7 15 0x1032145b0891b43652d032ba8c8b08d4ec54245151857228c792f49d1849e9f98645c7c6b27e186a32f4b98da4e49d16c53642b231a253f2951548d035ca6217b2642bc1b260da068da8c8198c8fa07538e95159c8b40d4b938a999c92a1b3f49d4b2530328e26bb) (br 79 (br 93 (k 6 12 0x10349c6e912369fb1322a59c359248b949278d93a49e1aa510d464da91a2a528ccb07131fa4b246372979f1fb8b5dd1549d12b9) (k 7 15 0x2a44988aa8e5f2374f51a3e81c748ecec49c9c274c11b4236528947d150c14a912d910a4691238b154628c81c8d3118b1530552c327e22c5b938c581c4c31552559f44ea1a54889454d9878b61128a9b2c38d88924e4e819162757a46c8b36582a51121fa2a8fa8948ca54583f6969aa25463f53a1474d1473f48d8a20663116c5146458f27149e2a3144494a68bf51918a8cc0c89cfe3eb9)) (k 5 10 0x24c16f5194ac33191a54a74398a32ad865cc54498a53044f2ad86d9))))))))
(br 97
(br 87
(br 95 (k 6 14 0x1794c498d85191f4890a1a252529cfe52922434aa214916291aa308d4647311a81519c44349a9c8328fa44835a25027f4664a89891c94e28f10a3147d4348d3694547d8b4a50d9194afd) (br 98 (k 7 14 0x15d14f151239ba2653ce4489021228910a489dca751c9456d469f8da6ecbc92a1a7124292a1a434da4dd294349d8a89d6eadc2e90a4f9464acd947d0d4852936890c4ca7c28539b6ee28ca78ba869b6b63265355ca293ab7252a2a1a4ea8e462c4916ea3afd) (br 104 (k 6 12 0x4a50d4648caa253543949198fa2a992145ed355b55b50c4d3f8a5434e28ca8c4369a6ea2a10a8f28d6254922b7122a28fa375760d2accf562246b12eea23763efd) (br 83 (k 7 14 0x44a7252c65152c2a09230d0ca235128ac94dd10d4a632204b129483244fe4349320d52c1232928932949160aae7114a588da1947512d024c444c950d3887f4c4a5305390ec4f8c847cd94a51220a5686a332f1bb2546a3c2428a8cd92a6aa1a24fe1028946881cc42ea3a6691b25388b69fc8d869434e53130632a30912c5ba388dd0fa32b064a4a61a252c129632fd) (k 7 15 0xc1214b7182529220b27521c7358921184c12c460962651821d5624cd851a22a8d09e66a74992c56e11d58964cd1b4fe8f0488cafd2dd1e6b12247cd94a4369951e7104894ad91c48d11a3fca51f0d94a51a42aecb6a6b154785890a4ca3c9f5b9dc4e92550531485b2274d9183819489ac94fd8f9f4aba2a4888d608e21c50a1c53289)))))
(br 95
(br 91
(k 6 15 0x98824ca79898a5c9a31b8aa475718a691dc4554b51a1f3b262233299198a2772517268cc62b0322a48d1581a971f)
(br 126
(k 5 10 0x146d90713f8b68dd5d030852c58a68972869b421aa346d276c92954606aba3f2321aa5)
(br 71
(k 6 11 0xa311b236a38a8ee1fd63570a31cc912749f449272362a36b640864672691ce51561d4b0ae8c8db3f51a5f1f)
(br 141
(k 5 8 0x10a68c552113d1f64a90a1ad91314d62a6c898a7f2594c0c71)
(br 56 (k 4 7 0x2e5290be2525ca8cb14485ca8e4725) (br 151 (k 4 6 0x17c891b29e94aada3ea3) (br 161 (k 5 10 0xb08d29d2acb9516ae21a894c523455b251c372c2a29735761c62c3e76a3) (br 81 (br 166 (k 4 7 0xb94a54547531434488d0a3a8940921314a325) (br 171 (k 4 7 0x2c2cca4a9d0893164b4524aab22ab9) (br 176 (k 3 4 0x11298c94a5) (k 6 15 0x1239cc7c86b648690d9ccfca8a8a58e739f61c6cdec8a95b4fe4b4b1995f64b03125a29565ca1b931254c5214768a5597286e250f206b1a1f7f28a94a1b75)))) (k 4 6 0x4c50f52d271565cd5c3f)))))))))
(br 91
(br 143 (k 6 12 0x1364f8d63b8b1c85776f091a8ec63707e454475723f51d5c26ea3495578a892dbd9f55dba28d834b06e27553ab96c368b94de2a919823f521455575d9fc98a468a98303) (br 129 (k 5 9 0x2628a877919fc4aa9651a7c55cc5534d18aa3260c3c929726898b2f) (br 157 (k 5 8 0x205454bc9ea8e629575362b0f14e4f82787d8c609bb4b123304fe97a1f27) (br 155 (k 0 0 0x0) (br 171 (br 59 (k 3 4 0x27a5dd1458a2a8f) (k 7 15 0x53d3148636539fc4d87f49c3c5385f26d0aa309b29d1e9781e3149b27aecc5aa643d218d9722321ea5a363394623d2f03c4f5d8c4454a73155b48636454a74783f8da6ec55723f09ac54fd24f25a085cc552598a324d2a617c9b29d3a455218d96c2748f2e62aa89a21a25caa715989397e915344b990a3269)) (k 4 6 0x9d335ba29d830f18327))))))
(br 83 (br 71 (k 7 15 0x3051b03599a8cd5c87389faa31cc98a720e633977272b25192a589fc7192a6a4965214a7f4c56d24a58a97274d48d8a93d0e68d976518dd3fa2535236424943053932b75fa2253112ac129632d91579ca2a7e88c9fb576dd7628e960f851a34fdb7836a8e7e36495ac6bb19a9ecfcff1f) (br 126 (k 6 13 0x236a916246a8cb92429d038a44b162a1a5c9b4364ca90929585553e9455f4ab4a63286b04304fa3897286a9450e4a97a9aa2a6a86925274bb19cc14348dcf6829ca4294a3edd) (br 96 (k 6 13 0x10f54c204572acef572aea58774bd46878b73b1315153b624fe434aa38894c5455a532193aa24f47d29632d924a54aaa6ea2a8cc0c4a537518815d951466071f) (k 7 13 0x365571fd3b43caba864ed030b16ca067f18a94a3a8cc7d46364465464fa4d033390d38ce44c91f8c92947e421294cb661b2f28643cbe274bb205126e90d2de0f9212c4fe87a242087f43d121fca928cc44ed0f9ba525ca1b155184ea243b846cc4b12f91f43d128aa8cba17c893743151581a766ca8cce28cd933451a25772835b53427a1f3138c9443498a8c716c925456071b)))) (k 7 12 0x9b162a38c18ad5c58a2a6906558932d92528a8da43d272158a3f51522a8cb143f6fe8da6cdd8181b546c53049c8a392983159d90358d4b4fc17d195c8ee4652f305122e4c14a8a5a7f393f5a2a316d505155da3e3e27e5f454891b436bf481892b04fd5da1e52b75b29f)))))
(br 91
(br 95 (br 81 (k 5 9 0x16353c8a98a8fcec4ec68c749f8aa3e4be52b914e4348d8aa3ecd15761d0fd3a369b) (br 77 (k 5 10 0xa12f410c5b0b6a78a98a304a794a3f0310347e2a60a2c49a0624d830f) (br 85 (k 5 6 0x3051548c4997a91c6c8a9830f05c9a31d8a98b03) (k 7 15 0x244b92790a6099a13c6f030b14891d41d72669fc122669b526b1a864c6062072756c863269358d4317266c0e2a49c4fae4cd919828b10350d22a794f0fe5f49a7623b1b58d0343849a07311f5159389314d0347d9a5b08a9828b8e99a206a5a2d726311548d166b)))) (br 102 (k 6 10 0x40c8ea328688ea3686b06624769a2361a9c4954362a83a6c9e8a9a4d6328eadd0d23ab89529e3edd) (br 87 (k 7 13 0xdd234c521aa11629b11f6e9828a91f22a8fd5e62485395bd1fa7d4c20e424a421d4d6243d8c20d8f49d579085da5a5e4852f2d74b12f50916833596b55d5358d0c49cb121c94c8702aba3f230c54393610ad126d62931424d98b03) (k 6 11 0x9348d030dd498c68190347ec647d6350d53a7a4e23e83a0cab97ad1a4ca340d0f1d15358c5feaf4348d1e207af374de58d0748e3e307af3750748e9e21a4f662c137503a29231bd0327e4e9b))))
(br 87
(br 90
(k 0 0 0x0)
(br 93
(br 131
(k 6 10 0x4851509fc1a8691a074f13747d23a7d8c498e60bfabaac93a1ac64be071d10e91b1686ade50d264653d55cc440d56cd)
(br 126
(br 82 (k 3 4 0x12123ea129cbf) (br 110 (k 4 9 0x4bcb158d594a4b925327273130d721) (br 96 (k 4 7 0xb115694a7a86afc90a84a7) (br 145 (k 6 12 0x173270d92b87e43c4c439564fa2455e2693a9e19068972815751e1f8ce51686271594854fa9aee5893e35099a187e3391e6d129486a64a6ee5893e51) (br 173 (k 4 8 0x5536464d6b55d6340d0e21d5689) (br 187 (k 3 4 0xa6d0c44a4d03) (br 68 (k 6 15 0x12f2c51db48661f89649956430d989a8a8ea9a5389ca1b3e44f0eaba4e81ebc6ca7ba12c286ad2b7ab29e9b28ca524bd4f9323e6ca7b85) (k 3 7 0x5667a9491a81154d9))))))))
(br 96 (k 7 15 0x24c41aa43358163d03a18cd6058f47ed62328154d1f4550daba6c22acd2c51f9291d4658111d98cf52947e269b826d265493dba33454b7441259568f0d92324f9089f2ae261bcab66a848a9514f4d9246b1c7d03928498e6571deb626c7310dab8723989e932ae26bf2864188b23cae8187e50c96a7) (k 7 11 0x49d0d21a50a34a90899fa73190aba1b072125286a329fa2a9194a2434d56c90cfca597a648ca422849b4ca142488d47e42224fe454dd0ab44a7a6e8c5cc5278ad5cd909b2a47f49c7d1e0fe909b2894553325))))
(br 81
(br 85 (k 4 5 0x3f5292b6c50e6d923abb98b15) (br 55 (k 5 10 0x434295154ea8a49513949724561a57053a4d835af6e4552940f364a6c7a714e73) (br 31 (k 3 5 0x49ca4d9454c5) (br 25 (k 5 7 0x4951f2528a98b5b22ab929c3f9b79fa0629e1e93) (br 19 (k 5 12 0x8f06c9fc8c979435cd1348c8ca1b4b61d7bdba062250d87a5693) (br 13 (k 5 10 0xb63f8dc1729d0f11260a2a5290f21a7e098c129515cda4657) (br 7 (k 5 11 0xb0a8a5ca52890d44318a6d304a5125a289a899155ca1b23) (k 7 15 0x22a60a6cfd3142748f514b94a512314da4a58252dac272a0a331f484d94f68a40d3f94a1b231fa49557435bf4688dc48cd1cd0397a3a5dd2f5052322a86d2d9f1314550d9fe4c3f5299fe1d7b13a989728ea1a8ad5c62a2b03db94b454fd9592929e1e93))))))))
(br 96 (k 6 14 0x2c5294547f29c4d91a3f8d92c51547b16be830c7ca7a291329c8994a1a931bc2b87e4f453ca4d9455267308c896468fe8111a734352647a2c8a9b294a26ab) (br 131 (k 5 11 0x23aaca624e9155c8a6869fa1733147a4c0e73f4291e21606ab) (br 126 (k 6 11 0x47d7247cd98994e26ce22ea2424d0344d6ccb91e4bc890da8f4985f4dcfc23d264f489c7d3655c8ca5) (br 56 (k 4 8 0x226939486b408e64d87322d1f25) (k 6 15 0x9322c54cb94a523a191348eae22e5e1292c51255a2a9b464a90e643a351e23c7e207232523797c9211e28c545f2988926c8b136458e643a3cbb25))))))))
(br 95
(br 81
(br 77 (br 55 (k 4 7 0x4745393f8f98b07176a514ec114e2b86e5f) (br 31 (k 4 8 0x4542c69595d131f2068faec2ba9cc5) (br 25 (k 5 12 0x9ea2a62a85730bb98283d8d6b6cd234fcaf1f2f53b) (k 7 15 0x4f51b315150ae609129e98a8aa85730454a53195c34a3a03b1ae61fa62a2a5729c7fc18929fb454a6471f12914a27c7cc64a647032d6bd4ec40d1f2f4ae47cc5434d22ae9dc1c348fe8797a438e86c81ae65ea7627)))) (br 102 (k 5 9 0x2833d20f191258fa8e8aae48a9155caaca3a3e9e9418e89dc7d3d90d1446a7254a431b22b0d) (k 7 13 0x24b2946d2123715434988aa2fa521769f9cd1a1ccbb4fa5e17673434d31317628a4a61eab87353e3686a4c5ea7681a3e9f14e629bcab48c7444c4eaf6524c53b4362a40d762753b8fa9429eada26a3d5d035d84e63a90a636325f4f27292a6290c4d3b8f889c7ccf8fdbba270312653af6521574ee869298c3456d8e9c46652946e3a2b9fe2ab9)))
(br 96 (br 85 (k 5 10 0x29d15176284935382a4fa52aee275724e45ac62c6ae8ddcc87cec949628ac0c93a26d9) (k 7 15 0x28a9d99a9306ca84b1498de319fc3fc9c1367e96c7f499426cc6c2c4a526e524a55b36637030b9c6d4b21a50c9d269d83f52729456062c5136c9cc031a36389fb1d3e8ea1d52266a9cb14989126d3e8b0932850347ca74d84990a94a068fa6e2611ea2a369b34881c6d0d5290d3f515364e623686a4c0de8faba3686a858f21aa529c498cb1f40d9abb)) (br 126 (k 7 12 0xa8a8e949391268fca68a2150324253af6b2b90715b4b991b2648eee4a521ad8bd40cd99f9572f50352c9c2e4d1314389a290d6ca894290da5122c71f23eadc0d1b838a152c7447cd95da9a9194a398d993a7e56d4d2960713) (br 131 (k 7 12 0x854dac210b1556c4299b1f175730304ec555b819b27316242a8e215213646ccc5271b2362e492c551931606ab23227c930fa8726d211ce3a28eb95851b9891b66855e3a66ae498a4a669b31b38aec364e6558aba4d1f365768f) (br 141 (k 6 15 0x4c50d48417292a162a45521ad94e49e5262dcc8a852973154750a90d5c2e50abd22a62c0c93a8ad91032f50a6c9743362aa2915989b236525948c54942162a9ecc4d10b4a15265da07294e63a71) (br 146 (k 7 15 0x8948c919135713f43ea65c91d94d0c2e529448bf2f1131cc93093ab9b23f8e6bb448cd2e5278a8bb91a3c94972176892531548d1e3f2464eccd8a85cd0ca9b32b0973574bcbe4924e1b3273353b8a9312fa46531b25ea3e2251517c399450a5d1139497224d1e224d94557671) (k 4 8 0x49c3f9175752d0f2273f0fe8923ea5)))))))
(br 131 (br 102 (k 4 8 0x2468f2ac6321c464ab51a46bd0c691c7d03) (br 92 (br 83 (k 0 0 0x0) (k 6 15 0x8a8dc4b26c5dc9baba4cab47c4792326cfe9f939505374c42b339495318e9624e525b384dc5531cf9fd3f1fb2f819411418eac52f485318fa1c90936478793f4b128d2f8190348e3e9f)) (k 6 14 0x27ca70a74be068fa1c47942690a348c93126bd24687478873f94e4f89f81a3e9b1366c9cc509ba1cd4ea5))) (br 71 (k 6 12 0x12c73226454dd4389628d9a39af427e872e626669471f08723626518e6d904c90a44c4d826e94e234449ba8aa6d425c889ae4918a69b8f9b29f) (br 67 (k 6 13 0x81cbc40e5ea30d9449bb2546c89946fd0470bca7254853749b8192f0294769bae42345512628eea38f9b29f) (k 7 14 0x60d5c81afe6757c3f2067f47c3fd0c6697247c96364e72f0ab449b240cd947d83252ae819b31b226529365c8fe8fbf40c6c110c894d8d939a26a31394d5194f5517e844c4cb926d154c98214aa129cc511b908d614e269b1f57a226fd136991693f536c103708d135ca8e0644d311137ea5e9291351ae4a5304409729b8f8c128db29f)))))))))))
  · exact (br 88
(br 91
(br 107
(br 148
(br 129 (k 6 12 0x5dc8c50f1a56abaa6cc4c14f4ae98a5cd64494c5a6ad251e622e54a315831d15d5664a68a3a2d3435753751e631529aae95d9e93a2bd0f51e6226260cf48d5750f4d64f01) (br 150 (k 5 12 0x49d2c6114abb0d8d3539aa9bac294bb0ab69bc54a9946345a69bc749ca470d) (br 178 (k 6 12 0x34cbb28c2a62a80a4243e1aaf10f49972868fc879345189d3da465490d274554c5265b21e90a2a4ae7258d272d6866911e28d262bc991d93a869dd1b) (br 185 (k 4 8 0x1a73958c498b6869474b12669c9c97c3d1b) (k 7 15 0x24f8324bc3296adecc87a8cc5b0695b4c5346d2350651d8c8ea9e93a62b1d0c5aa4e87ab64d2de456c6aeaa2a5a4e34d5326ca9a4ca38791d5352f90e04c194664d8b60d2b698dd28c9d262b5d36c6a9a47d52c64e55ba59639094356e4e54d4d87f1c908a9d355db19439392b50e3a98a47b93065ad254bd2b6996bb194f58cc7b7e97c9e8691eac52d6f90a1e98a479d)))))
(br 128 (k 7 12 0x14f139b7abc9310d5bd5eaeacabb0b2cc672ae9bad313b699635bd5e5dc549b94d9aa6260851dbe5e92c3c23ec24e8cd5ca1b270a78f6416a44790250cf5612fc9bb28a134c9bb9c6c614d14f66e494a9b7ac21068f27cbf8d93a4c97303) (br 144 (k 7 10 0x1694e45d863b7a3c3ca724ca74578fe5952d5d84ccf5a75325e544c5ac93259673370831ad5ea5926878509271522a50abd0f5182754257a771569ae4b28a120d8a69936302b99659c932a12a669cb67b1b) (br 104 (k 6 14 0x141272349525ca942f739a3c1d5b4c447973510bb51e72545a628e52a7b39a5a4e8da1f0d081a76495bc48e5a81c6c8f434868e67246cd221a669fc8e99aa323a4a9b57246d0d54a1f15) (br 152 (k 7 11 0x4eac228d0343d73512a6272a140e366ecf45eda68193796d1c49d5d4b420d0796c6d399e90f49d654b6a2a3c3426aa6c0c41eb32da8a764ee8f2514353e36b093b436b25849d4351b4dd524ad3b23ab2a6f4314281c6d255c903159caa4b691a65da077b2b2b2a3a92a8e7315) (k 6 10 0x1263590620f3e7f23ab29654d51d8aa9a52a46a32063036d555615062a92da454d374ee4a8d8a0c965a147398a89dce61ac1))))))
(br 95
(k 7 14 0x2e54b46c5f1729311f4ba6c41d4d438b94a501c5883a3eb9b1851d1f5ca5c47d7315a791b2750d4a52510d1b50e2848524e9e455014a4beb998887a4247cdab99d947252a3a4a90cc4974564e1b44317c5c9ec80a43690f69741d2212d4ed038acc4d113a5ca5a34c845caa64ea367ed1c4ec7b5c93b1f2068fca54ad33048792310c531ac7b9390f22c974d881a3f29485014891d24676c5)
(br 93
(br 102 (k 5 11 0x9312e3b91a49946d110149521429268fa5a81ab48f9032c92d47c6d3ca6c47a3a86a4a4d98299) (k 7 15 0x2523ba1a4e89d4349950abc4355e1a479265431d15f27106238ee8721a93ab42428f2050d0d32913986a5280a43595792915f0d989294dd0d2524c952af21a8da52ac852548dc4111e2055e5526e4554394a36698e91d4c52713f1b13f0d23a252dd05d0398a3d36d11371250d57a3a21aaf93b0426293a849528d4ac7))
(br 77
(k 0 0 0x0)
(br 105
(br 92
(br 128 (k 5 11 0x5652133420c992be7290a3681a5d27103568756693a9ac541ec6514ebe24ead435064355f31) (br 148 (k 6 15 0x53d27098dc69e4749920d0ec5a4e931ba8aac63763a93a62af2c6568a6b0b793f52134426a9457926dd2c2a6c569eaaa1b2d40c3769ea6ac692a631f) (br 163 (k 6 12 0x9d90e2df1d47d3ba78bc9bb4f4dd1f96a4f3929e37a1e8f94f47d2b55e5b411918e96f40d1583a56afa4f3115731d279cc9453e72fd) (br 143 (k 6 14 0xa8a9b634df229da5f390dd9cd2d03282505559cac2a6c549ca772514d4ec68c7672fd0cdb19612c3c369cc754e9e6ad5e52d634e67721) (br 178 (k 5 10 0xb0aab213f50d0cea15892b56146e624ecaf9ca4315) (k 7 15 0x7f28d0f48496a07bf1a2909faaa8fd48483c341db12a6d8426d4d27511268a9ac839218aeac2767f40e2aa720e2069dce53148496a1e579ac81a9e2b9711529d2f98a438d20e988b1ce52127681d058927681cd62ab8e0c7ea4ab488b49d0d989071ed3149e43790fd83a4ab48b1a77398a868c758953525554acc56636f))))))
(br 72 (k 3 4 0xad4350114e95) (br 102 (k 5 8 0x2433743480c6c4b916529264cab48d93246c9956b744c61aa7) (br 87 (k 7 15 0xc95224ca4498818ea4e2985492e43152931fd061243b19480a04c7358993bb4424d8929f6b50c87cbd274c4fd9496d4c53a24e98ca51586847492b4a9a4ba628a90280ca494932c723f3768a54435212433126f1f263511a315405279c939124694952140515ac932a1) (k 7 12 0x28f31345150d6dd25ea7139988f2aca4e548791a581344a927b39869fa45527566424b50347e52a512d16d0324d1f688ee4a4a543494ab2349524a53731d0ed14a83fce463a3686cc498a2a1fc3fcc50fa3a1c13f392667aa8c85424ed272368692d94a1c94c854f1d)))))
(br 81 (k 6 12 0x2bc3591d26507968369ac5f4287908c489024591c7b1ae3e0d66f57ae41d437a15728311f4ed724888fab68306c459ad5e2659ac505f07c3f106359bd0f10635c7d7210d1f1ad5ea1) (k 7 15 0x22caf47c2148f8fe37a2d724798a23da26305b9d95f4307f4ecaf47cf6218a62b4d12d88b23cd1314c723284284d2404d19ca524a58a16396e3c2310a07847572ae11a8435ac698abc62ab73b07692c7d724b53b29e20a56a109523c863f8d656529496b6af938a116f65ea28aa52ada3eb92b7438e91d4ecae91a4785eaf0da4b9ac1b55e37e5d1f43921404ad15e96a768fae52283)))))))
(br 105 (br 108 (k 6 13 0x147acaa224d47a0c95654f5350a0ae4dd226639ae4fab471929473115935d2f5064b2d0b9374af35d1392ca424aa35ca7a6e93235d5b151722e49141c9f56a82fd) (br 128 (k 6 13 0xee43a6cc725c9f24c09732a83255c98a2e686850cd8d9c46b972498d792a6446d7243d1b21d3650a8c4886f5c9368794f49d136393ead092a6a290f451285729da26fd) (br 152 (k 6 10 0x11524a51ce22ec1c4951b5f9064484893a49c952f46d728512790976a3a7a44cd79484bae49b8aab44957225d0f31d4226c775693ea3) (k 7 14 0x2e58915aaa9ba92c54bb20f7917214d2f9da2666c7c4c9ae44cf41aeb92452744d5a8da5e46d794f4dd8e8dd23656b5c40e9a6ec75139281ea5ab92b525475fb290b2a2ab9226c2a99599b985454893f4ad27f2524b5594d448aa3e9e9271768fb074f1749351e5341)))) (br 95 (k 6 11 0x17243e53251363dc6cad41c51d5b47e46898d649493a3a89bf4e63f556c722a24f1b4bd075c86d2b4949c5072a64a24a94ae5fad92364d8fd2b6523f5132b602c5) (br 107 (br 128 (k 6 11 0x52d2143c0d29b49c8d479525cc945d94d51d2392a644d94e6397642956234c53dc6c31289265294d89b2ec939389946952c1) (k 7 14 0xe254a77254b4a8a8e2255920ea98acc4388aab9172388b08ca83932a91519ab127192b64638c58da9a375824acad21e4e9595a9229b1228d2623898248aa4c592ca421e5aaa579989724c88dcc5252e4c594c7463c418a689cd46b0f6d9aa67348cbb1326c97294a4ce21139a8ba409ed2324caa2473d20e89265594546e93256ca5362bd8b21)) (k 7 13 0x99504a10c14955e26e4091ec125d3643a3656a0edd15e4fb64262af44a025599a48c404aa3f4d31304793a2646a455a15b2155d1546d072429493b4d62a7115996a4a546428e8790f51d4b5259482944c3d14602fd2b62475b3dc9d722e5514951d5050149c90a7693a3aa0bf48d5091d4ec7e8d3132bc92a361ee0e0f2fd46d2594ae494d044ad4f5ca4e89c058ac7)))))
(br 85
(br 91
(br 99 (k 6 13 0x1fda251a64c1142284af68851abc9b60b142149932d8a5eca426ca12f4cb218cd178a133466946bd32e8e3358a20c79344d62bcff0109b3157a51901509329d13268942bb) (br 101 (br 129 (k 3 5 0x101274c551ca7) (k 7 15 0xd62fd3c49a464552318c8350e9f271bc46c432f85ea1823a9a4629aae14f8db469310d43978de47a5c27450b1422b93b7aae6b16fd5b0eabd6e4655dc35ed97a1aa6af0436884365d478093a6294e09f151b497499070f)) (br 107 (k 7 15 0x22d0f2bca321c042bc7780ca42bd1b49d0f21b142a6b69d15e9193ab78bc87851a152743caf2f60248e2a404a94e9ac51a4f4704aa426690d875ed5e45946287151b55387a4c20c9333a3618c9324516a705792a27c84a350a524b51954891af4932bca11e4998086f2a72d24c4aabda2bb) (k 7 13 0x93ac69bb441326b175210994a4866ea55a2af15ebd1ba404d13055ec50af6897a15a46b45ba54a1c15e49a069931a6ea548d6897a11a5e9f48f16546a3add29d822f602cd12aa51398a9524e98b5d55f80851a0715405a2305012848726d8abf))))
(br 99 (k 7 13 0xcb18b1b09b4494a5797e46626fd28c6e996568bf28cad8c8b9c6cad4da4452a263164a18ad7235272963635caf295137e946d941c2eca78ca623f602a1080a25153642053652a9e421fb01364a7898d93c946c1) (br 107 (k 7 12 0x5da1f194c421e8b24caf94a2a62ae48c889b2cfd94aa45c95226c8d314a98d8a946c9b47973236879775320c9311b90d0c5da33137e84f53d2f23c9f0de39c6d0f65c04459764c5354b529495218d82d49f92aa54d46c8d478c52351956887079a1ae6a9cbc9fafc9fc4dfad9) (br 93 (k 5 11 0x2949f2bc5690215e3ea3582508aa54a0edd20250b14cd) (br 87 (k 3 5 0x405fa51b64cd) (k 7 15 0x26c69234a98d9470129c464a912230a02fd5c8a39d8734ed0e23c7e95a732064f9388b40e26d93142a5128793e27d822e4a1305218a93a1a11b42b8c851cfc8f43dfa1042b2755246a5c46a1c274a944e4e8786b81afc98a7693a269f80824e87a37214bca34bae44045f4bc4c77049a269728d7250a1d8a44ccd2327eb0460a854ecb))))))
(br 82
(br 91
(br 128 (br 99 (k 6 14 0x1454c4cd13257d0d63116a988a4f8f64da3e3349a4e8fe5dc8c5d9428f8791accd348a147e823d8a147d3e631364e976a3) (br 95 (k 5 7 0x18ccb12f2315b65a3e538ff0319aba90d235a2a3) (br 93 (k 6 12 0x1fc9f15e2a7211e431a1d9625f2121ca35ea042bc9f65c344c8fa5393651a7447d025097add3044e5028693a204d23ca32cd) (k 7 12 0x8dd0c4a99a2987b2dc0d230531ee063ba765098c6b086484951e4fe03a8ca46af2f4429a31b358414654e8311e4ea6c266764a49d57a06a313a43d214bd32af8cd5785793f2711e46abe4fc6e4646ea623c9d21c43cbc4e9727913a53b360608b47833aa50243c675ca3e6b054ab28f204d64393506cb)))) (br 104 (k 7 14 0x13d2fe3aaba8a66a42d30b9335a7031a681a8c4353d1f6822e469485291e8a250863a524c8d25cb4c6997ea31464aa0cfe0a320d1b2498e7f0fe98ae4a91a42fcff2926939264b94a4a9094cb4a12bd1f6998e7f358512849ca4234a52549fcc315) (br 96 (k 5 9 0x27a2bc8b28cfe3090326c8aa0d4e464a146d0d5db5cc7) (br 92 (k 7 11 0x8ea324ed3990b4cc70d75e8bf10d9681890b4c90b1cdd8f92128cbf35cddad9294c68e9d13a48531698d35f890a75ae285314849d638b0a8d3113b69c842431d1eda651afcc73fc545652947d4b4852f6997a47c635f9baa7) (k 7 15 0x2d4850d72f67a6e9a6bb136c723c578ad6997e658bb63c546e98e47c7c5f99a2842bd2721d02cb35ccd0659e49550946c75d8d347cbb2f4bf35ccd23d4e32c8f1f4a74ec6429e324ea2a9125f2908ca1a3eb2c8ca1a3eb4cd73753a4650d21a3eb4c7eb7494a36955da2aa9)))))
(br 108
(k 6 13 0x831ad1340c931fa8b24e3f6069f06f4bdae6ea3e4bd1f5392e4faec3f5ae6eabca32364ca4e41e3244dfa3f47d23d46c704f95e8344d5a4c5193e91228697a5cc735cfd5c84f926ad4bc7d46dbad3)
(br 128 (br 99 (k 5 8 0x50c9aa321ce4ecb17250e4e6ba26fd1fa9395b2ec9f91c6c89b04389224c982a3) (br 95 (k 5 11 0x282348f7272a4e649d193f4a94b9132d946cb2064da36d7) (br 107 (k 6 14 0x49f06b9aa689cbd7515f6105d97a2666d0d4d26c4a536548cd93c6c8ca829a919ceadac2bf48d91ec1) (k 6 15 0x97a825191f2b8f627490942b946d3e23254a5cde27cee49cfd27c714389722ca14785c91e5d28e1e24c9aa53134ed3153b2c53b34af)))) (br 96 (k 5 11 0x45936465273f596a72363ca4ca32bc4f91b205aebb0cb2ee32cd11353946c7) (br 84 (k 5 12 0x13a40a25966693619729265076b8cb5dc645f9ba6bae515282fd) (br 92 (k 6 15 0xc7214dd18ebf35c5f90ed3121464fd4a52e4f91e484fd4a57e6e9ae931a663a3a7e8aac86529d1311031994929204a17ed1c1cd13639aea71ae65865d56422fc6b1e52128e6315) (k 6 15 0x99224bb0d34cc7c47ec219b1f2d6a1a6b3d908c754d4341c4fa5ebb25e56cf46997e5d8a72ed8e66c7d43191474f6335923e47c8f9273d1d438a7633411429113256c5447cbb2b6328acc4a092329)))))))
(br 79
(br 94
(br 108
(br 93 (k 2 2 0x29ca3) (br 105 (k 5 10 0x1fac1b564bc79b792550d1b3f68e27526d71476ba4e495ba870ad3f4a32b926af15f1f) (k 7 15 0x1419da62315195f52390ab2b912141a7ab9a8648a47270ac8de9ab1d060f283a1a4631d23939231fa7b39835d2c870f73d0dc738187350c9aa0c358f243c0d161cc8b49b5c1cd2390935464c59e8ad3f50e2e54620c90a4daeaf02f29d1f39a4620eb90e6d74981e55a83951405fa47ae449b5d160972babe83ae546bf)))
(br 96 (k 6 15 0x90a6c20ca3a2d1246d031ec5b26cac896a3a2d4e8a87324e8b49b5c24d156babc24daeb705d48d12284ea106891d51f898f20992e9cd1d1e447c4d4ec728c8aa3e4985751d1529c936b976cb) (br 128 (br 107 (k 6 12 0x2ecf51321d2117254933251724cd3490a27431325487b3590e5f8d390a471b0d65fadc29d35227475ac57a4e7e123295069afd24e9fa372f) (br 92 (k 6 14 0x21f2746444942fd2449d2a49890639a463f49b4391956e26c715249a8ca71faaf0a363adc5190344c5724ca365afc233214bc8744d96195195194e5796ec5) (br 87 (k 2 2 0x374c5) (k 6 15 0x8334c8d8ae32d3a4796e6e9a663a44730d3439f45194e5f97609d81a447d65903465fa3765f1318e6e869bf6269b046b2cd326e522449b44953311134e8e73b)))) (br 144 (br 92 (k 7 15 0x584891123ab1d1f24e4dc548ca9c6394eb72bc17526a189722d0689a4620d3550d1348d8e0fa97455465391b43c4ba2a83a46c75b95ec516edd22a63a3e53afc45512498c746d4e24c5531d1b2bd8ad7) (k 5 11 0x1ae4eb151f22a49976539ba21d9622d2326d19628c56ba8450a4529)) (k 7 13 0x8798e6e8932dd47150af288c734cd738865aed1f3154218a9d1cc93488d73155247c489425395e5b9aec55cc64224e2488898ca4eb2c3f51291a2ad7122c53755225c7ea251522ac729c6394eb72bc7e88923a2ba4d96bf1133da463f5128a8c7538af49b5c328a9a0922c53757329)))))
(br 142 (k 7 13 0x8cb14dd2452904ba626eca5264e4a12662a4a461465394550725d8a41c57b749b5db44659766995e6e9aea9081ca51926d8a8f94e0a340d2794a4c7f11f150b63fa9dae1375358d4318d0328d7647ca31fd8ec118a3159628d2d40ccb8a8c54e94e8f9362547f2751f28c65d658e197152751f29d7eb9) (br 148 (k 7 13 0x206659a2639a72708aa54b52b5a2488d12d4dd4c8bb34d5214c7712ac760abc49d769897e9b05fc543f95edd549329086d8c849abca5a8d1b18a8a8c24985b53c0d822bd2d68b5c28d5e49a0625d234553165851abccb47d8e1049357c6d29d7eb9) (br 76 (k 5 10 0x1ad1f65ae4a32bc8fa6c3585e3f93a53b5c28d5e6bb4c34d5ebb) (k 7 15 0x304a91a2809bad71a2549f46293a54a446295a6e8bb68a029b1266598a53a02b90d10a5018c8d1548f24bc7928cc72fd721e46293a53a02b91ae57aa45a26caf15d3762a808dd28d8a4e94eb9228a91e462a024eae4a22448095e68aa462a02b92e84eabc9b35c8aa3e62ae4d335091484c1b48d135d279c91f405724047924268a6280ae66b4d0c16b8d14d891304a95789cb0521244d11e69a8d)))))
(br 76
(br 91
(br 107 (k 7 14 0x1214a49d29cb90a326c8640c6320ca35d85e28c8b2ed293f92f17286d95292f60220c6328c9b538479e4a149b04279192b4fe58d27579651468d54ebe50d4d24286c6c90a3363a7c8c07f4993aa99494215e93608a2aa6a0cf434a5487a1d2f80b7453e36818af1fc91a3c23e42549a31b4357621abb4985d8cb50e7b192e53b07) (br 105 (k 7 14 0x2e45db4453e5e3fa4e578518c235ae4cd2be3e252b94e8832b4a15da0297063b455e9d8d166d2154c5692d68ac341141a79a2455c863a365cb44485725792b292f4a98e8ad4ac1d5729bb451b2a59b151fa2e6524548aa4f293f5a20d6af1e53d80b7454887689224659a0fe30c549327443a9d7307) (br 93 (k 7 14 0x81b44a7314cb4bc12e8723f1508f4350f07689520e23ea5c431b5698c850d3d2760c740dec522ad18ea6c1ac819269712681c5481c1cab93da2a4f23689520ca95405825eabc8ea1a46c8aab61a92e60a0eacaa31d0c1a0a5e8ec35a226cc512632d8e24a6e8db464223c5ea6a4ea1b2321b0730632cd) (br 101 (k 6 12 0x49ca78ca5240e0268a1c80a3a549a29109713cc740d0e25d2718a80c6d1f23e4eb1d0f9092a1268fa06971b65eb911f24ca78c823f2146526975c849c55a2cd0949ad3a4a50107721a7686a9a06af) (k 7 15 0x3442845b2f4865bc21abe5f41916c511d2158b291273348b62d6c26d8a9494621d1c68890ae44d94b51c748cb358b1f0b9464c162860b15069498447e424a8ea518831d541938a357c045c91f24434ae5067f1469d)))))
(br 105
(k 7 15 0x2e4d913f12637c84a7a7651c7c94a428fcbd7223eb92a501365221773f53c1fb3580a531f4be26143194863a2e59a9743c2529ba26d946501568486528941c25e529d4547ea4b015c9baaf1426c90136480a269a11243a4c49abc57aee7e464b93660e365016eb5c43d3f2bcae60c5e3647b0bede10e51a270136519a39134763ec7)
(br 101
(br 128 (k 6 10 0x9723cc70f64990343b5c47a453b28c8c93a9aa52485ae63c4c49c7b4b926518de0f6c5439ae126552251eb9) (br 96 (k 4 8 0x90a32a747d151848caec3363289) (k 7 15 0x2ec8d47cc50e2242cd21c9fb5d4e35d1d44c4793acd1cd7635d1347469629224763f1945435d1d336334107123d1213a596428ea829724251a3a89b1c49b5d8a8aae462912388a38aa4a1ae28d72815854113a918c8891614ba1e6bb164329122669aea9)))
(br 99 (br 67 (k 5 10 0x2424e9762ee32809b32528c5087b62a3e20c731ed124e9766cbf4809b31b) (br 61 (k 5 9 0x9d364c50e6a714e3347c4057262936a318279232cd) (br 37 (k 4 8 0x106b189e3995c13cdf131e4cd) (br 31 (k 4 5 0x971ccbb28c6c946335766f) (br 25 (k 5 9 0x4d99a51c3d3f1132783f1f1465f146af116298b63995e518a3539766f) (k 7 15 0x1ae8ea0c9b10c4f1e4cd28d132961cc9e50e263c99a2bcbbaca8e1cd132ec8337d4c3151f8c9215c89da0837a9d15609b33b039936b9908a3609b215e572eca380dac459465dc8c26cbb90886278f2669468985cc84c13648994701b59192e541304d99d9472ee4627)))))) (k 7 15 0x24e9194eaf14f131134752ec508f27632cd1826e90e2246099a730f23599a673d9032da73498378970141c389fa3351a7b1233286541cd64f451114ba6e99a935787ec04c10938094e62c8445a1ccd4d8d956c1268980d3450a324992f50d1b4486d46ca33f0818f26fa99022ea8e336d614d0344c9649b045048d37927231826cc1d76d7)))))
(br 94
(br 108
(br 93 (k 7 12 0xde4987ea9d0e2a98f13226629a47320e19443916a19cc570e620e52930a921d262ea3d5a1cc89a1c4b1bd4e2b50762abc21d2156823d5a5d21c79499253f483a1c4b10e935486f2344b25e875396ad7) (br 107 (k 7 15 0x22c3993a43d1693097a42b94a52624d3ad315a5f91ea92d417481225232748b0830bd6f1ace22aa3cada34f609d218467b116530c3535bc6b1ccd32b88ca032f22b430ad3895262c9490a2b0717e89bf42eb0526af11e2b88723c44d0a8b4e88b21c8f56b1ca9a068991a43879224908f27344c89c0d3d62c873d91b23244bf445b05064bc819171311f210e6819166b1167921d26a7) (br 105 (k 7 15 0x11b31c872a49d3744852f29e97a3ea32a49d4ba1e07347c6b3da5c83a4c9d2a4b1a76a7a8d7e25c8120c8b2248723251a4490a758eb90c5a5262a5d0f1dc8331d5b271fa4c4775190e639bb132628a892a5f831225191b9722697dbcb78bd1f16b4fd723989194a4d5a28b21455594c60e226971cdfaaf) (br 87 (k 7 15 0xc53d93a46c844e91f3d0ba46902918e611aa73787ea344c3592c5195c519fa872528a97360d5344e5e26aa0a42ad4a515a18398a68985492e479cd1315a467b24cc59292349d1309e4ba4c879267309e5492e8b7e87b1bc90c8c92a2a7ea4e0e09ea8a5b19404fd52c7345546bf) (br 83 (k 5 10 0xc71211e506458e615d411ed468983793aa32be83a4c39a26519268b5fae41ece645a2687) (k 7 15 0x10645a8691ae5130874857248e4e89ab447a7645a261234598e7b1bc4391f549cc6b15d7222d130a93da0eb915d2e24447c4c8392e2bae5265a8b94ed2744d3abf20263a0e4b9064791548c8a89e399ec4987b454aebf0de3f57f070fd2a57e971268f5c88dae50e21c314f657cc5499312bafe26a3))))))
(br 128
(br 99
(br 61 (k 6 12 0x1273342fd7244a4e66d6c3d15a4e9365799a530891a64e668938a4515ce749095b48e4e578a71c48966c643f53a4f4cd1ad4e57b5c98946c1) (k 7 15 0xad15e6f12c710e256a84c11ae98a26668cb2b419a26fd4383310d4c2bc875689728c9d658c51be3650c22497c4af2accd51924e8cca5fa608c1259a45a49112cd29486947cd756d7248e334112989913a197719a6bd4e4a8d841a84b5274a7658bf137592bd272b293a5c9aa3e93a33137e99b60d6b5185d44ca36095c26321b28ba2e4d69e946cd9272e6824a4b9a999ab7))
(br 107
(br 96 (k 5 10 0xb70de348f69196f211272351234a3254b343e90a106a74495248975130ba4799a93) (k 7 13 0x1c5190ac50a34a906d1467e146622a5592e62a2ee461728f3dc942ec872fca722c83478299068f2b8a12e4bf3dc6c8aa462e69ab088334d2353cbf43e364868646e5eb708151c8f4e90e275265d89d5b96a464895389d3352f52d1324d52cb1591a4b9284a914251172509b67e17335123295069a16b5908d20972274d248ca42e67e10491285595569b3525e9fc6512fd))
(br 105 (br 91 (k 4 7 0x316afae527172cd07b5cabcdd) (br 87 (k 5 9 0x45448952b79729baaead26a46541a7a7689bf42e529c4a8325) (k 7 15 0x172bf26e8f88d9a48d94d195f9ec279133363e1ed6328c9b4ec8db35135f95c4b9fa518f65f29e67146499362e481334a32a49d4b9bc5f9dc51c6b2ee7e2f8cb3788513a2b92e4996acb172fd5fa1c4d9164990f0f))) (br 95 (k 6 10 0x2b2fd2dca917243cc45ccec51d0e539292e52646c8791a0727152485315ca531313a42972a68b95b9462ae87d4d595364a2244ad2f5ba4eb92a636cd09340e4e9da26c5) (br 91 (k 5 9 0x57b74cd12345531489529d9212072f5c8a924ca19269729d9acb) (br 87 (k 3 4 0x12511360b74cd) (k 6 15 0x47a44498de5365e4a6265f53549d19274a190ae454b352e1fa62ae4912048da4ea1262b543b2c62a6c03691a269d9269721d96a323224c3d8ae4fe5e3e90f1308d2a6a64ea36cd6598a6e972a7)))))))
(br 96
(br 99 (k 5 11 0x8cc84ba47546898f21f89637a9c106a72e8f2899211e4de89) (k 7 14 0x12790abc12e47ca49390a6c57c4c12f194da0e1466f1754ecd0fd2a67b538408962e8dea74182b6532151ccd4d84a6327e974793354749894c862a29c9b2854717454d23176423c9196698354e5e6f24a485baad94e8992c978ba668f2935db5c48536242284f22eaec81a9c3ca4dae1763a94f1966adc3352e8a9768388cc4c54d458cb354e09637a9c5091a56952bb21e5d8734554256a4daecb))
(br 84 (k 7 12 0x11d19a51c54a71126288dad361505ba9884bb269fb4c5ba1edd23a2dd7289b2c43cc56eb5e4a2f65b1969143ca38a82457293b2c58512d77eca42b4a317307176b76993f13a62ae462a459610f3f2dc9ea5e56cc492c8c5d98b076b8a76745d47d9b19) (br 92 (br 148 (br 101 (k 6 12 0x5f8d71d1218e8f697b144750e498ae24541a5ace97a265548ed851b90a746390e08746522c54ba8c4b88349946ad) (k 7 13 0x4e926a309d4ba42fd12e45926ad46d0f09743dfa8da1c066918f6a3a19218d9511844e98b217e8a9d664a89b1c29a8aa62d34e88ea5c7b455260ead36e9215658a53adc2754656a367e8970f693127150a34962a7525e8d8f68969afc274835b91e274b723d2646cfd2dd4e29cd31a648a4d5ad7)) (br 140 (k 7 12 0xc741cb735c28d2352c49cfd031d4896589fbf42752e98cbc448eb071217eabcb7698909fa9d20ea763c7c24aa110e90a8d2e50d23242fd2472541d8e41d135395e49d0f40d070f683b1d235b88fcfc872bc8fadea3c1da648daec5) (br 144 (k 7 15 0x929a6a308ab1d460f6a34b93653c6f43ccb5b95e455a66bb148a95a89083a5d464d95e41d235b9ae28c83adc9b2bcc5374d335e2a93342494d2a083962a746b8d78a96e5fa9c1eab6a2b422fa5bd155ba994556d6522aee56c5ba6b453d831502d39787126c9d2dc75348a695b452aab4af34f4ee831f) (k 5 9 0x28232cc79a8d331e3b1f10f32c9b34c4eb1d7e1d49d26aa1ab2cb34d465559d4959b15)))) (br 152 (k 6 11 0xbb454e27908a9a5764994f591a61c91b4da2489a5e5d8b741c63cf46598e6996e97c7c91a0e36aece22ecc75846a2ed5b19) (k 7 15 0x314a72ed1f33712891224488e99a89c4de444d6521c9b62aa223b614962b5904d99abbb49123363e375258aab26924234cb7928c738832c724691d1b50738aa2cd19a46b1cb735d4e44c83b5c6bb2cd3335764749b10f1320e91b5c63a458a196979fa38c743890790a5ea8b363f190cd5da3e35d1d3cab249c83c74d728697b363341)))))))
(br 142
(br 92
(br 46
(br 98 (k 4 5 0x41cdd10a57a3ec720ecb) (br 83 (k 4 7 0x1b55b1a7071ecc1374d7) (k 6 15 0x4892ad331c465316999612ed356d311a6dd344c12fc505211c490a147d2a52e98b2e5234cc1334cba88dd47e8e9326ca6a622069734cbf35cc71b465cc6529d)))
(br 52 (k 6 11 0x4599ad331c4e5194c5a6658dd344c12fccb949369318e1c6529899a90a7423ab665a3e35ccb49921334c253cd14ac9b358c1344cd31cfe485294c53b1508f99ac79c99694a32c5) (br 34 (k 5 13 0x98b4ccb0ce19666cc539344cfc84ea1524d9d4c231cd332cd735c549d23ea714147d1963996c5) (br 28 (k 6 13 0x6583289a3e9a297304dd94a4c459293457b49c544b9224a93650b1462a9c2c315304dd948329bacd14f594be6241d31306324555159447274a74a64226da275) (br 22 (k 6 14 0x31c0fa68a5cc1376529312169982689ba6b98f15115699155f9826ea9c969ba50a32c5042a06a326caf32e2aa38794653a5094e1ba8ab4ccb31e3e4e51932d8a75) (br 16 (k 6 14 0x284a31822fccb8a8d721e54942cb334ddada4c1d62b470bf304d1334c78a9fc60a6234c4bb2d2631cff1f1a66e99a609071ecc15fa9c518a36389745596c523eb8a6290a529d) (br 10 (k 6 11 0x68a6290c548aa4293274a7314244d15a4f618491345218a982989bb2913a5398b711a6638609bb29499674849090a933744c672609bacd8a8972849b628dd304c52fd4e81) (k 7 15 0xbf31c535a6658659ec439a6688fa97304dd94a4c34d266e9a21a7395359a6088b0ca2fa4c6b5f98f1512f485a641d7e609baa7083638a0a5ca14650765b1424268a534f644949314a64268d94485a628d8f3911c50b2e2a4a53a4a494afd4e1413460e3da2a6eb4ccb31e3e4852924294b1d1932d8a75))))))))
(br 104 (br 98 (k 6 11 0x11b31cbf0af40886c64a11e52124895234a118c9b28d8ec109b2ed02868913294328d8e4346531d1a9709328e721e6b234a330704954502948d315) (br 138 (k 6 12 0x4098230926504493a8f2951a4194dd32d654b52b29252910248f339408d2a1131585398da522ec6124d1ea9) (k 7 15 0x66b4ca928ca99526591e25c9b28c48b4c54a62d712e54b2e52931ae57838982391babc9244090e4dc6479129565ba839a44a43957936bcab237507349752a1e5196694340c9328c8735c4098e479ba9b468494647912e469266928c9b35d6a2346923e9b0d2af5084990e46b7447b0552bb))) (k 7 15 0x13d1a5515644f5768ab74204f24567246b146994e5d9ae6384e9028698f0725d8b1911f23d36248811d6522050d8c86ea6ca128cd24a4694655e1a5196684b50394a728cb1457a5a8194650aec47a1a40a9c94c55ae122538c6458d2811028da6ccd2530d23c4da2ad75f857a3294ab290b147f63b0429d9620e9d29da65d9ae32cbf454bb196dd071205316ea2ad794840d7653a2ad72bcbf33582a9)))
(br 148
(br 70
(k 6 10 0x13134cd73745d89b24c3794697abdae262af49c57b5dba15ec54c4611fd8ec10831830332d2d6b8d748820c936b9a665a548757aa425ca921e4e4d881c050d4b5aed1)
(br 58
(br 61 (k 5 11 0x18a5f9a665ae4dd1454c5729d2d42bdae63b04989aed1196609a6a9) (br 151 (k 4 7 0x12d6b9a2c128a97172dd182689bb31) (k 7 15 0x1315cc98b2d0347d2d0c734cdd26d726296a0b96ea1b89688d3548af6092d47c65a5a8fc8c699064b25a65a3e63df8639a66e936b9314a92d4a6aea8db4457b075a691825ca8a98890ae501374c52d46ea9ad1304d36529eb1a8a6ba6353)))
(br 46
(br 52 (k 6 12 0x163564485772735cb51fcc50d11fd5e375aea9244689ba6ba8a98c046b922c10fe20d8b1a260abd26262d31a6bf0f698b2cc74e98ab9) (k 7 13 0x196d74c457936b1a4e40cdd32dae2fd3d988ad274912a4d1438d74c48fc8c98d4c1f412622e5275153118a68a1c6283e83890cb6b95e0c74b484870da2bc660fa0d942e5012a68a14eb9245012a541938bf4f6622bc57d96b27b172344c14895e3747b604af32daf2f))
(br 40
(k 7 15 0x4c4d71ba4b90d988c13469b2f4d42bcd797d949892735d31152608c732d72196b907d946741081ae64e484a35784eabc771470332dae7b126243274c5154a96a629ae23e5f9966e98e9d0dd31d3a7f315723c92735cc52b6a6a4698ae60225ad71a2af0feb954982314a93052269)
(br 28
(br 52 (k 7 14 0x48d3c9b115a7ae44e9224dd1490a5f2717f3121a9692ddf890ae479122a9304d1d686598ab924501344c1978b48a890a74c55c922344b980849b5c8531cbb60d343068a5c94f6054549c92ae6822e54549d5935f7e2e75a49c60b5e5f7d056b4cbf32cd7374c55c8f25a95250d2f5d54d6898365) (k 6 11 0x1312634d0b935e9e2e64e4868a989012fd314f521a6d046b95e9899560490ae5454c45ca620fa0d94242b9a28c12e4a95064e4f6622bc57d9457df54dac9ec93952608cb5c95e2fc5f262af32daf2f))
(br 22 (k 7 14 0x15f27515311824d9225cd2d53dae404d13064e3449d2a68a40d1f989a4565315c8c7609a254901374952ec98a74c52d46597ea918e62b04374b5a68a32fe86d134d946898240ccb12db1a9e696b85f996314d35914390937ac97f4f5c93d98d4c49d45689524898234cc532cc15c8919886eabccb4b5af2f) (br 16 (k 7 14 0x5cd05311ae98d4c5c9af2f060cbc95484a357898b05012e53615e62ae4d12a50e1bac51b6b3651a2609224d88ad3d725752da28c14be4e4bcbf988456be6e98ab92d46baa486a5e62996d1176c1b28a918ab915260c9d451833118b374c55c982304cb5d5a365d69a434a8a93972172609a269b294b28d2128ab929e96b02a2b5c8a98327a095b374c197df44855eba98a13a6e98ab92d4a9346cb35) (br 52 (br 96 (k 3 4 0x126d731cbb) (br 84 (k 5 9 0x34ccb2fc9135c32c8734d5e455af651a25cac6ac9222fe4e375156bdf44b9ba8a8f735) (br 72 (k 3 3 0x314628fed1) (k 6 15 0x3e93134cc735cdd4e9318a86e92eaf454833585693a45b4cd731cfe20cbf35cdd1baaf49ae428cacb1ccb5ca32c52d44999524c7d4aac6ac849abe8a989462ed1b24d366b851a4d015c8d75a98ad1)))) (k 7 14 0x37481cc4579af651ba6086d4d1a26e8da1af4f49e2a60a62172dd978af12665ae4d14069a375154c4909a280d3498f148a9ba97df7129a94b2fd211a24e952871724d9ae5783c60cbeca331311ae98d34660cb5c8cb6b95e33b2d4c35c9b18254abe8a304a92e64e4bcbf4f54d4d66235c6296a609a254d9457d4eb27b)))))))))
(br 70
(br 166 (k 6 12 0x4c4d13f4b3c0435c9b2b4a11e602375272bcc716ad7608cd68ce42bd276292653a2a314cd2b6023c901489314e582484fd405a359) (k 7 13 0x456824b9bb014c42b6827919a9120234b442062a9691e638c590a1a23cc73c892c1181628c556d1f68922808c547d83191ae0dd97b5cd328cbf33602146d71d4932fd1f33582435a2a9152a8a2a808a8b0443aa496a363051992a1ac529c609531518a669ba68c068359))
(br 154 (br 52 (k 6 9 0x2d2acc8490a4b314e463c644f48f8caa4345414c62a455264e98ab923225d151fa97e2d7249d3163897d35313768a4be6f01) (br 151 (k 4 7 0xb93463f21494989bb0126319) (br 160 (k 7 14 0x96ae4dd334d12a480a7a518f29099a81123454dd8088aa3e80ae662688c52b4d74c46d4f4cd8ca42210ad37602689fa4c632908cc232c5207155c85fc8d154c4dd8091449572689522e4a92631948502511015c952689212ecfd454989bb01345025d) (k 7 14 0x139464a92728cdc417eb9809538908aae6627ea32809a254d948c901275514551f909a251a7a5499a0dd33662b94e454973193f429cc55cc8415ab94de464ba2a989bb01b288a943394945ccc51927a5197f014871281)))) (br 92 (k 6 12 0x22caf23c833449b04aa427b1ac8b0cd5f9aea38a9fc10683b5e2a5f996a3a4caf931535a62bca9285ae43d9628d8f0122a6b97e609baa714e4a94220c692bca163826aaa972bd96c5) (br 144 (k 4 6 0x2b2c51ae63b04dd33491) (k 7 15 0x43456c042bd9a568b260da4304f3311ba144dd568590b23cbf5835911562891a9a8ab352f4e91556866afa3ac950d60ce4629baa11ae66837a3e5f95acd13b8aa46d737602a90793760298a5a4c49899accb12798a9fa4046ba77159c90d4b5394c4569bb01acb44176d132cc7578bb4d9ae4e94e35d8a48891b5d5247cc7608a9c8e0319)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, true), (97, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3.main
