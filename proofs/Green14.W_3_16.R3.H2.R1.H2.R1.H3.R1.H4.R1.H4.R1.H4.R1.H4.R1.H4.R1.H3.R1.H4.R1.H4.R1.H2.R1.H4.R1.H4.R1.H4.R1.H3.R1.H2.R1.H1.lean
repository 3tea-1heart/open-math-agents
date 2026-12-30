import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 115 238 (0x200040000000000000000000000000000, 0xfffba882000000000000000000000000) := by
  exact (br 101
(br 106
(br 131
(br 108
(br 137 (k 4 9 0x1094051597a3a8718c7b1763d95317) (br 139 (k 5 9 0x2e45cc651145440537584b95ba33091419e85fadca992850cf46b27abf4963284a5f1d) (br 145 (k 6 13 0x424b926c17e1252a3a4dd3d2553627c57a7a4f5f14f49ebe5124e8485f27a9b49ebe6306357e1213e638ea9f831412d57e3594184a4e52d345292a99) (br 136 (k 5 8 0x874251d25ea9a7c7b0bf56499cbe4e15a2cc96128eadd47) (br 151 (k 6 11 0x10145492a8286a568ac24456134f12b84d144cd6e319514cc5f96b014f50e5ca1a324d384c9c8aa12a514b0b792adac943ea22ed47aca131d) (k 6 14 0xb560c14b3a8c76b5dd6ebf16b46cafc7c2f1925a9164893a7f2ed6ec1aee870b74387f27d7f531ac282879ea5747))))))
(br 128
(br 139 (k 6 12 0x143192249959d3d4bc2fd3d8c92f4cabcb3a7a97ae48ca8e9e850aef1999a4697b342be6a5551b5fa829f8b534e3e4ce46b399a97c244f632176af1bc7727c2b976bf9aa5f13) (br 145 (k 6 11 0x9ea5e6b0f29797eb9166264f23595eb389f2dcaf2e65e27cab5fc9ca592717a55d052b5f93597c24958a11e4b92267a4955d53d336269aa4a1288a32cd) (br 136 (k 5 9 0xaf4ac2aea65b8b71acab5f8b7b38791a5492265f2727ea3a6695a5f13159a28d35e4f2a4a32cd) (br 151 (k 6 15 0x11f15e59cb32d4a15ca9284a568aa3f412276904cc9caf47e825aa92b4d5446a6b4b14a5789ea7e2666ad22ad730f) (k 5 8 0x49d1f13e5797e15c7fafaac1fc972fd57530a5ccd0f27e262bf194ad1fa2d1c5f90e5da7ab7)))))
(br 93 (br 136 (k 4 7 0x27c8497e89b248122ad1166a9) (br 104 (k 4 7 0x49c8d97a1c2a63ab72325fa271717f23) (k 6 13 0x5442fd7341283254550d44c5453347c435929997e9f18e5e3d96e505615562e28a99d44ac97f4191c244b466cd68e19a5f9ac4716427caf2a67a849095f99b1f8b96e4346697f5127a5fd064719))) (br 143 (br 132 (k 5 8 0x282a5add5f224504bf3f9a644cbc334fec8b02689132325ea0a2b17) (k 6 10 0xa12553a8a9131d58d27266474cda396e2e4af33646264a517e893362f1907f2a45d52f3fadd198e91d48d19b18afcbd1945d23a7a4ed1)) (br 158 (k 4 8 0x5045985a9167343d42504b34ca750d) (br 138 (k 6 10 0x15197a828e8b9275419ac245ba8f4919a5694a448d3504c984a3b1122e5496ed114229ea152e8e5ba8319) (k 6 11 0x15a449a3234ad1345c2dcad5e54268c453511388a1248da32505aaad832f6221a2ab2f499918af44ccd2862f19)))))))
(br 95
(br 139
(br 137 (k 5 7 0x1332ec97c048fa673f13f998ae5f2025d8bf4d10199a3e5cd5d4e976a5) (br 128 (br 147 (k 5 7 0x4cd972eca2a6a9ed6cada5c4ccbb4e8e3231773f) (br 132 (k 5 11 0x12f15b504d64795d536ab3527e66a8a5566ab2c64449769b34d672ce8f9b2b7) (k 6 11 0x4e4d124444925bc9258ca52cd2465b89b34c875e69eb91195a53915a8913a5192ed128491528a525d5e224a512e52de57345))) (br 140 (k 6 12 0x123294475a25099a544c928455d4238972cd448eb1f123284894ecf48e99a3c91329097102894d4a548d72888a8a95236489711b2368aec5a63a0bb43c767ea2a4e274ad84a46d9) (k 6 11 0x8ea9e93b6466ca51511d516722a29c96f1d6891d336522245513a9b34cb784892a531d173096cc7c68a829484563f1d515276ccf42e4d18499a1766ca2ab9445293364b37))))
(br 91
(br 82 (k 4 8 0x479091223c9732948c66c44c301) (br 138 (k 5 12 0x4fc60d234b9164795628291325b28093b093349e9a31d) (br 54 (k 3 7 0x2ad724696a56b649d) (br 47 (k 5 8 0x25c4364727091c9e028ca7442493c953d0fe99c352b6c83fc243fb340dcff2756e033f) (br 40 (k 5 8 0x9109d8f9b280c241b8911f64f23094c25014bae4cd) (br 75 (k 6 12 0x68ae443b646ca3268cf45e89f0ec8b6cca484936571195cab248882a7e91c7cd14ad1984984475b2750d94393684a7497a3e4be1247e4f01) (k 5 11 0x13b09202b933480a6c2aaada46026ca7a9b942869a327)))))))
(br 85
(k 6 13 0x2444ae4636912a694ab28d11a319a8a744ecf42350fb386b2c72313548cff3f93c0497a1e1846f0ee8923a6d9fa9a26e97c252791b6433519235359ba1e50d352365e4fd674dea715)
(br 145 (br 55 (k 5 9 0x4311a69852a6c231364b19b4fab99c9face771a2509b337) (br 179 (k 0 0 0x0) (br 43 (k 5 13 0x129448da9b34c7f13e431763e87d5c206124f69e334a14fcdc97) (k 6 12 0x4dc7c4163f4f43cbb88d97a1e7713623d4a0dd5e26c4e294ef370a526ca1809766ca7a9b8d986c9c26a99dbd5326e3e878a54b90f3b8b92442ee129b29450b366e0e3012028f4f4a14dc7d4364e9f)))) (br 67 (br 151 (k 6 14 0x95109474fe469a6c2a4e971b268992205594d4c9448c91a8ad284af13880a057d4d4c9288be49d2f4d17649d124e9a6a510d44cfe2a269e1c86dac6f5d90d54e673f11a4066a365a715) (k 5 9 0x15b4cca9cdc4b87d14c61a9c7c4ba9a1f5099f896d9905cd9254cd0922eef2721aa7a264a63f6b)) (br 169 (k 5 8 0x8fa261f53f534a59392744e6e0aa38ae4912952e9f) (k 6 11 0x35ace770cd8a91252cdc2b72747f3649d3f3193729e7723e97c18468e27711c53d138aa9a52cdc5ca5c52a9a35a672797847eb6a6c9d3f11f4bcbed69f)))))))
(br 91
(br 128
(br 102 (k 5 11 0x4bcf25790aab22c3c8fa9f26c2468a94b2f45d56419152961e1eda69121e469a681) (br 132 (k 5 8 0x48cd3acc9d1f09d568ee958979189729486a729aa4b235acbd19) (br 87 (k 3 5 0x12747ca2a472f5650f) (br 147 (k 6 14 0x86c8d414d50b4a49f9665ad39919355289f4d8b34fd2327cf425cf25288b5cdd4215619ed9c1775f62d5b5bcbe278fed78b347941b3a3e87097bb8b3d067e599772ce1e2ac631d4b92f6472f) (k 5 8 0x1a35552a1f2f22e97cf40f3235c84b94291ae65e43d649b)))))
(br 108
(br 130 (k 5 9 0x10d1424693a8ca1a8712393a6e9b0fa999168ba3286ae43ea9b09) (br 60 (k 5 8 0x4a50d23288d148ca22ac929444a597c9c45e962b52b16a5c903251030d97ab309) (k 6 13 0x928fa99a2eb929492a1a1dd3d47d2b8eac64f51f2e511a2856c95491c4b94dc5696a40c351f8494a29b254f64f2f212648a11924899493a6cad42450ae64a26697a7b274748ec261a23aa2cf63287)))
(br 93
(k 5 10 0x10912eaf0834ac744752e4e93e10a972749f8489717d154d95ec91052555e52aa4cd)
(br 78
(k 5 9 0x47d3d084916718c95a334af4aaa421c9b4751f4aa32c922a47515888af24e9b47632a1)
(br 133
(br 48 (k 5 9 0x50c84cdd3d47c84c64cd15e8e99a93a1e2e4a1324d18fa7a47509336327f) (br 43 (k 4 7 0x4244f174951e4cd1728499a7f) (br 38 (k 4 4 0x2e5093345c9198499a7f) (br 33 (k 5 7 0x3344a67a9799b25212aca0a66c6493a3a6696b0d) (br 28 (k 5 11 0x204a1444d13aa5497ab25d2333d14246937051e4cd) (br 23 (k 5 9 0x21e93c9468c7d190b94260ac190fac8d19e9279799a75) (k 6 12 0x34468891444d192a332923e8799b7959468cf48ec543e911a2939345291a292a5f11938912a5118e8d12e425e5eaca3e93c951984909669d4298de6896a84888c9d454744ac2484b34ea25)))))))
(br 138 (k 5 15 0x14309657cde5e43a5682a329f854937058fa2f0929443d1f8c8288e27f84a2248b343263f1d) (k 6 12 0x8292aaf064a5e3a871929107d4f63a415638c92f0651f52f1d1b53f2cda2b9096c76ce9e81f572972cd4d82a6b272eea6a7e254872455a4bc4b91f052cd3f68a330906f8ca1240922cd)))))))
(br 135
(br 87
(br 128 (k 6 11 0x49d175148b9560b98b92eb3d3e474b29ea2ace265194a4b98ba8ca29232ce4f2f2325c8e240b3497a4f13) (k 6 13 0x435134646885192a66c5cab4563295a269d22a97a467f2471f25624f254ada247d9214725336220a51ee6ea392f592eb3d14288b36330b))
(br 75 (k 6 11 0x9521b2f0d9929a29ea1a8cc7424b293452b44893c95194adb248d2f45c2ff2f28cfeab80880a7e3e1464ac645e89945d563dc04d985ae41178583ab98091d2a48d6c8712a53aa5) (br 63 (k 6 10 0x1133b8ceaba6e93aac3360288c8c51d3749d728ec2c4a51f465015c8b92848140511668ab2f52224f01466269f) (br 59 (k 5 10 0x2c6a7ae49121b1d334a6a47271cd13129445122453a2e491809b29f) (br 55 (k 4 5 0x22f1d11944a16cd13f13) (br 51 (k 5 8 0xb32ac455015c89d4050d52894c05116690189a7d0b) (br 47 (k 5 8 0x216570ae9f14d2ad3e97a1625e66c06472724e4459a8e9a23363317) (k 6 10 0x97a464bd234fc9c27c47aad0b93d1c49d3e91a164723a9388e294cd4751e9b8cd11cc5a9e8f49e33171725284dec648e9e93ae42ae7a9792a51a94cd44d1e57))))))))
(br 87
(br 139
(br 93 (k 5 11 0x4aa6a5d5b4fc66c8ca514591af6529251504ba6632889a25c9926d0c94163289a0333) (br 128 (k 6 12 0xb4a7225ca5a2d2cb90559a68c9ae970949c48ada24ad299a8b3d0a55a53f5acbca3a66858ae42cd65ca8aa30a54fd2328c9d8c97240b344654b1d67eb4a9b13) (k 6 12 0x9e9468299b1913d3252ea6c9484a6a828a296b3d23a84a8c56d2d0533632325194441ee8a66ca64a465114f529296269d2122229cd3e4b15)))
(br 143 (br 145 (k 5 10 0x145464ae378574f8f623d1c2b4d146612b199b3728a5a92297) (br 151 (k 5 10 0xa521c5f0fea5a8eb389aa1d0b9bacc42c9d4068a4044a406f65a9229721268a0315) (k 6 11 0x274751fd010fa9b89d2ec7f4050e1a254acc68c5468aed013783fa1cf74726a94b12ba9294fd4c5194d9e909668509a2b35360b0b))) (br 155 (k 6 14 0x12321a3353d92c2c1a30b534979290b4eacaa3a7a424cd296520d32a64b0958ccd8a90986852aa6bb456272f) (br 147 (k 6 9 0xab99c642d6333d4952b1a24bd4d3364a4a67a416570b2461a70b43ace5042d49735c8e5e34d9a4fd2f89c044051a42d23648a0a4a6d698ada16809b52ebb) (k 6 12 0x5349185c952921b154ac5591b0110b48e02414d389d1c80846aacef671134362a42d66528ab80a1c253258586d4e9768690b2360297)))))
(br 139
(br 71 (k 6 12 0x82906b92a4a52026ca2aab1231be3246aec809010ae9b294bd20a992ac7b5c93746612089548e24dae4d11ecab4963a20b194964e97) (br 67 (k 6 11 0x3891f4044728536b926e4dd358cc2492a7a6885ec7cbba86331d2028cc9c8ca26808bb4dd3d27525406aa404fa1a701455424044dae44eab484af63e9f) (br 59 (k 5 9 0x4053708e35c6466936489272449b44c8e4052744cd63ea7c59) (br 55 (k 5 11 0x1011125db35094748f8d3284ab80c4c41501254d184a7a9b8bd176a526e32928d11365dc663a97) (br 79 (k 6 10 0x64a0ab95545c99a4dc64276333d21266909336324da9f370c95c93666a4f250ab669224d8cd4be4e14666ab54a5cc04809764f529406d2a69012854b13) (k 6 13 0x84c7c5191f9ea0b1923269c0448c8297e329b89b17d27928b94065e26d092f4264bd4494a91a2a809b2b98f95c40537464d6a3aac47eee4da4e7b))))))
(br 145 (k 6 9 0x60d0520a9b20b4f1665711c2647d5c8b98492252a5c66ac6a7d1c2948cd049126e1228309244a14659b37) (br 151 (k 5 11 0xb32f4b919a89cdc4711a870895ac81326125492252a02142599fc712a57297) (k 6 10 0x13d49d13334438a361d774ba4f1d14a44d929aca44dc97378b32a59225d4d40c1447632a59929691994dac8999a406bac3899b589b20b773345994a9fc9e82465014169f47)))))))))
(br 100
(br 91
(br 132
(br 130
(k 5 9 0xbf26e622fd721731d4c54d68c7c98850a474516da2cc63e3466e93cac98a6eaf93193a2f19)
(br 95 (k 6 10 0x1071cc9b0fe25c7f91a5e21c9b8bc7c4ba4617c3fa5d3b2909b91a228ea2f1525247e2ea71313e91d868e245d42d9) (br 151 (br 104 (k 4 5 0x3fc5457942bb24b0b0bea7) (br 131 (k 5 10 0x14152e1b1f1569ba1ac52ecd91424a97262c5c8fa2b1d24a9898b11) (br 143 (k 5 7 0x5cda443acc57d34574bd5954d94cc48698ab0a632b) (br 149 (k 6 11 0x599fd0b2ec94a365590d3482f42d72370fecb929b7a164b0bb4561a509725f151454fe13f2eb784f5385d8584b94f2942cf2732a25da168aabc5397687) (k 6 10 0x17303bc44a1b9c949fa9a598598bb4bca61b6121a42ee6b0cdc12b2986d0c26ec5b4ab4ca6c2918a0a6f29868a6ca5230bb94c36e731))))) (br 74 (k 6 11 0x13f295051142c3fa164fc9c8ea470720e93a868cc5ca68cbd943354e52a092958d158ea168b894a3a6294e9b21e971f) (k 6 12 0x435413448aa528b9152ed330f6a0ca42e4d18f91f364bb83c744e9b253c4517b383dacaa0ca5074d5112cf17c18afbaa1c83891a6d418fa2e1294753b1f4cc8fa2e7529d0f4b)))))
(br 142
(br 95 (k 6 10 0x11722d3a1f49d26caf1f4cd15125435313e8de1fd168ba66d927e97a2e47c7d3681cd0e8bb660e47e2aa7) (br 130 (k 5 9 0xa1344615692ce526cc7c86cc4b0ad2aca626ca4f2b12e36b0a9196698a2f19) (br 74 (k 6 13 0x41d1722b0f0a72745ca654d4a4439375f8f95f47e4e8bd9c5589d2ec964a55f264abb1a4e348a72750e275732f1769488753a168a8d24d9737523e5c8974da2a4e88b2750f4b) (br 67 (k 6 12 0x4b6cea9abf0745caf1766ca2a99cbc264973f85e244af26c9a1fcc28a89b2bc40a5d7619d1725f5f48d194e94f1f1b208b329329d4b63e99a2a2b68ac1d1747d4f4b) (k 6 13 0x99a3e4b0ab5366227d8c8a891344ba8b97c83c9c8b97a690ee98a0e959cc4c4d12eabc62a8e99a3e8aae42f8d225a4e3995e5c8cc13ec647c96938be349333997241)))))
(br 147 (br 130 (k 5 8 0x7b27d0b17694a3e85abcb31318f95e97a1c8fa16b9) (k 6 13 0x31533254bf15d5aeb2439a229d7f2951c1a25cacd4d4c6532f1239792b0b0976c9764be172509f4a892cfd2350d3141cd12be5e21a92b6429e1b295fc442ec48ca52a8ba2248d2922ed947d7f19)) (br 92 (k 6 12 0x4f8f65ea33051b492a330b2170d25286a0a9d2524bd07415178a8b6a5b25415191a30d85d6445d2a2e9153cb144162a4151720a7d02c9450e399368b4e92f45d8b31) (br 87 (k 5 8 0x4ad294c45da2a871314b515979748a91543d649898b4b1763f93ab4a9a2ed29454b52766305) (br 67 (k 5 9 0x94a2f150421991aa71071ec6d4a9429d364468d23da6d05) (br 130 (k 2 3 0x7b27d17) (br 62 (k 5 8 0x505354bc9797f11055d749d2f64a4dca494a5e919770d) (k 6 12 0x14b5641c652bf04ea547124ac5346532f4d44e8bf2325e5f92b1720e8ba4645d3548eb24fece43d0747d3548e9626645a745713a45a9cd95fa6c94a6a5f853afe2e1c4a145e5e73)))))))))
(br 95
(br 85
(br 108 (k 6 9 0x8ca9d372671707f53a2f2722e122892554f130dd4894249d194ac24398ce14e309cc67938fe872228ea0a91a1e9b) (br 138 (k 5 12 0x26337505355654f4451d41c5ca3a1fd529acbc84a3b230a74cd512a535988a783a4b17) (br 83 (k 6 9 0x93a6b535dd050c193a6e87ca42a8ff2f24e9aa3226e663c983171198b9175ae529789b4a5824bcff51) (br 168 (k 5 9 0x631fc1fca926d1999a2e415194a4c24748eca5a29d) (br 78 (k 6 11 0x87a5f8326a6b49cd1a62a6a46449fc82891995352383babd1d44c42a9552474d124e39c24873f891d055347537332829aa5e43d274665282dbc49da230a8284854c451d4650511424867091866765) (k 3 4 0x4d47f49d19))))))
(br 145
(br 79 (k 6 10 0x12721c4d907ad95bb2aec43925465075dd45292128ea0a978a94ec7c2e53a8ec545c91998a3a93a244d6124351b8e8814364ed9) (br 49 (br 108 (k 4 7 0x12745d091955092a22d3a2e8ee87) (k 6 14 0x45e3292a7e95d1482a2222a8246cdcada6e9fd4c5de6e83a7f6f26f65434bba9e2b89d1fc894390d4260e4c52d415098b90d415099bc7c45e8a5451998a124650d93ca44dd1784a3b15)) (br 67 (k 6 13 0xa126c22c7d3f93614a1aa6c7f22e663ba74475198fa24117570dc7f4cd362747f578368623b9854abb086c9d1a1991f45caf2914f5c92f4d6128ec54ca84091a86e54915088b2453ad9) (k 5 8 0x252999766ccc499a3e8aabc4a5054ea2ab92668fa528a9b309))))
(br 139
(br 108 (k 5 10 0x2744f93a465253750e494fb1d0c6379462f8d2488a725cbb43c4c8ca272711d8c9bb09) (br 138 (k 6 10 0x968731229d10f1b6ecc48d8a0cc66e5cc1c505095ca62a99319bc7c1cc9d46d2927d36439374a55e2f57325) (br 153 (k 6 13 0x56e326e9198fa6e83d4c1b0e63b90647c4ec4d074c50f6b0a72e4a12750e3330651529b58fc1dd76948d64dd29539274ea7c55caf5388119576466526f) (br 143 (br 78 (k 5 11 0x294dd08d27d2e529ba24d14438a541c83ded365b2329a91a6d14e1f88e4fa8c91) (k 6 10 0x13461146464dab951537212654a428caf409199491d415195c8ca8926289a524660a750335ac6362d7d40905466a64150944e6e50d3546652a7)) (br 148 (k 6 11 0xc185756e622b731359273a8aaa3a4acc5435391d4b577194dc50e3a22497a28a8a6da52a54315e5ccd663250ae4c53a153aaad29bcc49753b56cb82d946970fca1a329bcc57713) (k 6 9 0x26e96c652541c213b14e8ea3ccc484a22929553063255cb94de0e6c5452e53754c8ecbe63511274464a8394554d378c8a29539b97236ec483e5c88a3283df6a379))))))
(br 151
(br 55 (k 6 10 0x365150a21f886c7cbb3650e5ea2b1d1523887329c5194eaf21cff050a5a888ea18aba6ebb15ea73655245487224ff29) (br 43 (k 5 9 0xfb13424b90d929c5f41d5f388af468a12e4bb2bcfe87) (br 37 (k 4 6 0x952948aa849489d8fa2a4491d425b29f) (br 31 (k 5 7 0x5db663311a54e0d6b055a8af6afa6a365294ce4e87) (br 25 (k 5 8 0x49d1317ca52e4459124b97646909494374571d11c8d9a9332ee4e87) (k 6 11 0x11f23e93ade94a1ca7a664553347c93a670524a99ca50f5320a38a52468d90e23f899da54b4b6a22eebf1d12ba88febdca50f83127948d90fe3891b1f2a2224fe93ca50f6b))))))
(br 135 (k 0 0 0x0) (br 130 (k 5 7 0x26ea761d332675f53c1b58753a9e84886d4e6727) (br 136 (k 5 9 0x29f314751357d071b294a1a998cb27089d4d3a868ca4dcaf772bea7a0f6b) (br 154 (k 4 7 0x8fa1cbd1138fd7d0749c8fa4f29) (k 6 11 0x14f3f27e9755d4f49d0713a49db299d7ca8a6e89937af84b98298c955d4263e29d094ce4e47d5f49ed72920e93951c194349e9a5e9514ccd9af91f57d3749e5341)))))))))
(br 131
(br 145
(br 87 (k 5 8 0x8721b2f14b4bea65ca1b1f0ab535559786355546c512f869024e9722e6cebb) (br 67 (k 5 8 0x53c5c92f9bd443fb1e4fa5f3323b4713149d6a6090d59b644d5195c92fa9a1b1f) (k 6 13 0x4363e879ecab0559f4532652a2e5279789ba58629530945c53265469f097b14d92ed3e5f0a34fa3ea599c146c53649794686aed3e7713655884a3a939732f1669528d3e7f)))
(br 139
(br 87 (k 6 10 0x316134b2e51d4c44553343d642768e35a668f8814dc9d53a8c35ade539768fa672f0de519565351da388d4be664cd7713) (br 83 (k 5 8 0x4bc2f8d3438e7090a398a6c97a9427d2a53e961bd462763e97c7429f1da3976999b313) (br 75 (k 6 11 0x23a46aeca8aa68a9b22f95c8d93a5c8b9276269f0b98a98a544d95dcbc629bc4da12464c52ed7227d3b1f28eab) (k 6 16 0x4ec7cd90694749e4553397a3ebb09ea3a668f8be9b03eaeca917e124890e4d94a2049d46e622ed724ce269f051b153eab18a6f12f5d9564dcb92ad3e77))))
(br 151 (br 142 (k 6 15 0x9944d27534bd0fe468a89358fa62b9435764e9b28aa1c43a9c47d154390da6abc4e909525315ca1a9f2be54461224c53650247d47869bc3fa1a172972bca751d8a2e4c54c62aab) (k 6 11 0x13727c9d2ac9badea3a665d9b3130a73454fa39762be2a21db33105eb155624a98a728ab15352a53a544bb3666f0913e8695727)) (br 85 (k 6 8 0x4fb14a70a384c5429cc598869a9cc589d1d5f1463595e3f8af4368e14f4394f43e27475391b62c9fd4e2b1d) (br 154 (k 4 6 0x89a9f4714789ab251d4644ebf1d) (br 163 (br 142 (k 6 14 0xb94351b5ac47d7229d2b47c335aec21fc9b57e1a0375f34c338da1c47d0e5ed4c8fa9e4c52d4f95c578be8f8a5ce5314b53e6308713461224c53650286a366f0b9585534350e7b) (k 3 4 0xd343cc44faa713)) (k 5 8 0x1950d08754eb24fd3946d5fa592d4fc8fd4d4657e271d)))))))
(br 87
(br 151
(br 133
(k 6 14 0x5254305455594a462c24b9095a5cb348e8ab6ac650549a78919f49d84c94a391792a5ad125ab1a72948654acd184c7c1dc654ae8b0d1a292a9f27)
(br 143
(br 67 (k 5 7 0x252bb45411ebe9b947919fc94a2a86a3492a72a0a2b35) (br 79 (k 5 8 0x628d65d931448b92ec6f17282a7d1c1b5121b92297) (br 139 (k 5 6 0x252b59943291268a0428f6eb5b36570814a4de4b) (k 6 15 0x86902518d645d2d8727437a5cc39a64bd1c47262b1a2650d352a43382cdc869311a295c260aa78a3b6ebbb0e6f59d5f25e3a5720a4b88e4b12f23))))
(br 153 (k 6 14 0xc52e6a7acecbb0e235874d50e43d4e93c941ec8749e4ad1226dd24621289aa54327c472352721d3a2127749d8a8a86f21d4f0d) (br 138 (k 6 11 0x2a5a3310ab21cfe2e4ab489474dca751a1f2b1315654f48cfe4c50951a1e5cc94426531308994743316530d) (br 148 (br 134 (k 5 7 0x2949728669a4e34d0ea714e1dc534ae4a84b144f90e3fa4ebb) (k 6 14 0x11d22e212d32a2c557ece3072e2a4a6b148dc591729e87250a1cc64a4961282cdc6294d68898a871d8b8d350ca93164a53613130249721b34483274ba8289e51896694394255634d0f2b)) (br 98 (k 5 11 0x12b43410f06cb9769716588a1b3749c8ea9d1712788a1a53a2f6f23a96a1b47) (k 6 10 0x20b134acdd49ca4a230f4b4989bb1d152a1a4e43c341d58d2249d888652e4329a2959246ea569ba226d1fea24752d49d134244ec44a0c36cabb)))))))
(br 147
(k 6 10 0x51d2321b2932e48d175d931949171ed4e27e3e3450d3052385c1455a2f670c6b5aa6948c513f294ce2e3155713)
(br 135 (br 137 (k 4 6 0x12913353d05a3a7c4fa0b5f) (br 130 (k 4 6 0x21b232ad1729ca4a530b) (k 6 12 0x14757ca294e8ea8f0b28f2310b6464a316331728eafa46474dd8bd2c8ba463dd9c94a2a5391751d374ae175928e8ba4651d2948ca3a3f0b11c6759d3710b92a331729d465d))) (br 139 (br 137 (k 6 10 0x11d2628e892a3b3f4c6a2c51534fd37988b4c752d4de7284c7ca6a62358ea4e98b290920986e445971151f36aec447065cc6f27d89b595733) (br 130 (k 5 6 0xdd42c4cd4e5d8a530617191238488e93b61536631f) (br 81 (k 6 12 0x1135b15d8a539822229ca834f11b318aa17252128e92945462c269626c6f21ecf1f0c54889ea093753ada92ad64a4a2a66a742c84a62c5ba8c5c893f294c148e9719) (k 5 10 0x2d650c6531495151a7670878f929544c54564a1434b68a46a3b2929e8eb142d523358ae334b)))) (k 6 10 0xa308ed1e968707f8ed9c4fc4c89cd49495f4d6c2a68a6cdd8725d474fc14a38a791aafa1ece51e96252b3a1c9729286d360b2314553d096257f5ae0b0b)))))
(br 83
(br 139
(br 137 (k 6 13 0x234a3d4c475b262ade22a8e9989d4cd1b3f09b9887d21c9144982528c54ce7e9f1256c98a4668f4f125949b262a672f0d134e62126523293a9b89d194d9828c5346131f) (br 146 (k 5 9 0x632ac5465e4a9471d3168e9cc46a3a8710facace439468ea6c9790f27) (br 143 (k 5 7 0x51a62912948ea629b14b8ea12871224d93a438ae26c5b34ccb4f) (k 6 13 0x13643c244552a456b24ce0a9785dd3d3f43d2f68cc4b589f43d910e64d8b2aa98b8324f7d21f974a88ea6c8742546426962174f27e0b19))))
(br 135 (br 133 (k 2 3 0x8fa0b1d) (br 151 (k 5 11 0x10d16b1ece6304ae2f9564fc4d270d14348b27da646a9411351cbe399be5288a4e49d5691) (k 6 13 0xfb6b2d71d28213389a32a5d1ca59ae3aab0ab8e9473528eb3947110a54fad7052269aa2215747829ec51c9f8992383))) (br 151 (k 6 13 0x8953c32912a7c4ca514a9f1028693a1826f94a441024e88f514dcfe25b1d4de6a871230b15526268c152d4a50989a3a445ba19499b461a47533928914361727) (br 143 (k 6 11 0xb3c751349c4753751d4fa5ad6a0a7c89cd4449314353652837a969bd1d895351b4385b1bd4bb5c144894a49d09829470b) (k 6 11 0x167565134d51d08ca1ab7a269f53ea70504360a89adf534fafe9fddc43479ac94f0a58ca1a9f8282aeaa4fc45194154f89d1c95a1a27e4ab3a0b0b)))))
(br 135
(br 63 (k 6 14 0x4c53f2f25492a3e8c88cc750b454c55591f12d273d84dd279792b2528d0d4151f4fae442d727312a51a6c42c4fa56b21bd0b0ee9ba7e5e91) (br 59 (k 5 11 0x314449b262d1c6ea330b1b2494dd466167b2166f1222552f1e50528d0d5c94a4d89d456269f) (br 55 (k 5 8 0x4f98a4dcc4929a26e8d9586628fa1b1d18a8f9574dd2f4153f13) (br 51 (k 5 10 0xd90d6c1aad4748d1f1ec4163a93c2c3c87d4a8b94360a22ca551a7c57d474153f13) (br 47 (k 5 9 0x9b62aad1f20a97c2c3589748a4e49531435195c94a4d897a4f2553e269f) (br 43 (k 6 9 0x47d0d3441c5124653a62ae46ca9455a2e29505859469b12534557130891f4792748b5c94a255369f) (k 6 10 0x12f12541451c65724163a52c2d170a9154c53582f16c431ec6ba391985aac45e3a93a2612e93a2e890d64588b51b14858691f58a9d5c90d528d942d2345c47315369f)))))))
(br 139
(br 67 (k 6 11 0x2b64f0bb27d45471bc5f0be9fca5151766ca2b2f09b11d0226d194e89b5cc7c0c26b1f5315da662ee3e8a845aec47d318ca4eb92ad3a2adb29f) (br 59 (k 6 12 0x51c8cc2c559bc17e625f50552c2fa8c6b8c897a9693ae49b9281b45b05c6b28ea299a8e0daee269f) (br 55 (k 6 10 0x364c545462a2b47136a3a2a94a36bb1058ca4b0b22626d0294c7c8f9224c519849361029494655b151f0893e936bb8988946d4a9f) (br 79 (br 137 (k 6 11 0xb9305132920a84c7c4e8dd25d525094626d565cb1410244a5cfa5c94a34d360cd53458b63073716cd6bb) (k 6 11 0x13709122529373129e5d57d2849952d2a274d9828a7ae4a52677751c64ada3a938792ee9aa8d2f52d721e54b4dc94455728ea125285cd844b63a891734f9792f4a8a5262b9828a513ab9a59371f)) (k 6 12 0x97a0b1f0be47e0b19042e0a4aa97191372528f13a785c94aa31e45cc1484a9f4b1b3138f88fa174f23e5317293a24d19795c9fabe85a5eab)))))
(br 147 (k 4 8 0x23284a5298933426ee53d31a3a1705) (br 137 (k 4 7 0x112a7a5caf92997d5cb5a2aa7d1d3726705) (br 151 (k 6 10 0x42425d4d8490e476625cd8424ab9244878ea6252a6689172216968faa1ae51b4ba8e0b67f2350f4f) (k 6 9 0x11d23ab929454c248ea132942c48d338e91d1f5334a5724dd334a61253d6151e6305136a788955d4f4b89d69d0ec3931a3a6f4b)))))))))))
(br 94
(br 133
(br 91
(br 128 (k 5 9 0x1234fd0913f9e95ab0a132f1425596a69a3259e4e9ea1c43d1f9294a538a548e4eb6a12cd) (br 140 (k 5 8 0x1359fa6f094744ca125cb3466a1c4da3a66972a3a2f05) (k 6 15 0x5698a9b91d92ca422b2f49d3f1375096a335a682c7e7a123b190ebbcbd3f49c9ba0a918824dc7c9d5c843a0a7f29d5a6289799b3749d1f2d52392c2424f2f92aaa5698b11)))
(br 135 (k 5 10 0x2032751453c9f5c9294463a53a8c2e63288a4e7913d3764f2f414809114054e404a7204fecd) (br 139 (br 83 (k 5 7 0x2331d11f8cb352949c28ccd8ca3f0927a2965e5199b01) (br 71 (k 6 11 0x1058ca5280ae4294816e8dd8096b4e5051e48728c818cc24415154b9ba92c748494159c8780a4b27) (br 67 (k 5 10 0x8296b094b5293044749f8291d515094e67a66c65252128cb748493f4bd679399b01) (br 51 (k 4 8 0x146baacf094752741466a3a51a0a4da4e9f) (br 79 (k 5 10 0x17e125aca55ca0a17d9a4163b8b16b849055ca3a66d3c82a6d27) (k 6 15 0x11f17c2b660c64dda794f0bc7e28c8e9b9395ac7b0fcdd4067e26c586138b5b45c9834f4951d8fcf480dd414ab5c7e1280a9f6708ed3d378ca3f0528a488dd528f64964f2f)))))) (k 6 10 0x2128ea5a80a533d0dd80a1292cbc55b344761295a53052522449b33632808b94049112280a948c9bb6b19a82c8e1208129612949833721252a5d4f1f))))
(br 130
(br 96
(k 6 12 0xa13748911e4fa5e4be3ea711117f4791da793f193751f53a2a10e4da3d6114a66cdd1b5dc5c8f9bb0f)
(br 92
(br 68 (k 4 5 0x2ac98a7c4c63e8ac5d0f) (br 53 (k 3 4 0x7f8fa7c4653abf) (k 6 12 0x1428b9175fc650f1671327a12354cff094cd17988972cca509d5ba8e97a2f31a08388524ca76331f21e12e59a465f9fca32470f8fca42de5e89a1e8b9411473f93669a6b318f91f2fe3315)))
(br 132 (br 91 (k 5 7 0xb350d84408b350cf42863f3114f1911f509329d) (br 95 (k 5 10 0x9bc8c12797a468998a7b2925e8bc544c5114494232a7440952a7) (k 6 11 0x26e6eab9bc4493aa52624ea532308911eb49468da7d762ecab99a2a465312853b172522a49c976b0c65138b9274ae5e45c52cbe3ea7))) (br 148 (k 4 7 0x71266899895a8caa44ca1f11) (br 76 (k 4 8 0x8fa1d6b53a461baa725e2e3356f19) (k 6 10 0x652b44e94ea117e6913a2a54e8a9c42859a28515899e426cab5393a5d90e8111f4f9562ad7e13ea5334a18ba244ad1933459a5e5fc4d512a54e284b75da2b11))))))
(br 136
(br 95
(br 128 (k 6 12 0x2ad4d54912948b74bc8d93a9f2ae4ea7a444a62e5596e9188d27e4e9b1175496eb6a6a4d64ea50a74f93197c4c2951553552bc92341d2d4963229652cd) (k 6 13 0x299165ac6448cab508ab448e3310ab509132508ea1244aac9d83aaa568912470913a84b364a6ec5421307224a5455422dc4dc5552a710f4de629399a53a4a959371fca789897c961329))
(br 91
(k 6 11 0x41d012324cd15509221555b525acaea4a65f2780a1c50a2a5481c6629d49d2229cbb2b529849e4388fa8a883aa471466028483f8c3012752249532cd)
(br 135 (k 5 10 0x25e3f92f4f94f312523cc9c98a6c47a2a23d0780823543194a5013049953b351d) (br 131 (br 138 (k 4 7 0x9b294cd19a53b1643936ab1a69d) (br 128 (k 6 9 0x4650eab10e9d26c27d2f558ab45d2fa98914ec4c4e93ea50572c9524bc81448a94eadf3123254902cd) (k 6 13 0x1fd3f4bc9f112409562853a2af422af1a45ca3cbf061c47f26d6d49ef24dd2f274abb7ab6a725e408a14eaec4da12ad922c5))) (br 139 (br 83 (k 5 10 0x5d5670f62b9562a2c149d0e2d4fb1322651a6c38936a504ea86328087955b3509) (br 71 (k 5 9 0x3149d454bb06b22698a260226ccd5da2a244a36293a9f) (k 6 10 0x12f15cab1372ba3631556424cd328cd4ea7c4da126699c80a2aa389b5d898a3701454c52ed3e6f15f4be024e86f4bd768a855a3701454bb2753e87))) (k 5 6 0x1132326ea7c608f244e8e1e5093059aab202aa9ba9892d4ce272f))))))
(br 145
(br 142 (k 6 12 0x28e3e62c1c374c58f96e938a09bb1f3160e95c2453d4149461274898fa6662cc447cbb3160e938bb3156e2731f5fc64c1) (br 138 (k 4 7 0x43a9e66c04c14a48098a9b9bb09) (br 146 (k 5 10 0x10e5fc04c10431ad318093194a3e448b762ae494a3e1a7013590147d122dd76cd) (br 128 (k 6 11 0x674994e54f136548bf6982757f6d5b98aa8a6b3111e34cb759d0e27d461a66b2249d5fc244cd3955d67438d627b5b65d335fc9c5349d2e53e2fd0e2ad19478bf87931838712a4b92ed6ecd) (k 5 11 0x4f51f4e8cd5dc64c509d2ecc584cc423e9d8c85bc658ab9176c14b4264ad675932637f3063329)))))
(br 148
(br 139
(br 128 (br 132 (k 4 5 0x1956914355d04a5a6ab512ed3) (br 137 (k 4 6 0x9892eb512e52a62bf34d19) (k 6 12 0x43da434d419eace8793f5f93f97c9c8c9a6938c15d70229eeecd1752de9a93a7a9a9a6267555aad214697d55912d569878a1e3c43a5e66952b710e669ecb92caba95aa6a86a551e8331))) (br 132 (k 3 4 0x224b94c4c5) (br 138 (k 2 2 0x4c4c1) (br 96 (k 5 8 0x4399a50d4e19a89194eb192263ac951f113294cd8ca5abb) (br 92 (k 5 11 0x224388914ec641a671334872c2458e29d8ccc492cdc9894b1311952cd35149144c7c4f96ec5) (k 6 13 0xa76693189c9444d02b08a929527336820e22157e51ac256a6c2fc7944cbb274b7388712ea94cd9882ad3e4ba24b72652319))))))
(k 5 7 0x23269a7cb7156848b94b50997afc98a3e2dcab4963260c3c4667a62a5f27))
(br 151
(br 142 (k 4 9 0x113125314b5a58c569881295bb0929687cc4c1) (br 146 (k 4 8 0xb721d729399b0144cc1) (br 150 (k 0 0 0x0) (br 138 (k 5 10 0x8f98b09564cd17287cc41c48da08a9235594d4b75fa1f013045ad5934d43316129a982dd) (k 6 16 0x6ec4d69334acaca2ee9ac0aa23756980a6b090b4cf5434dd07176dd4d4d38499a4064f410c526a62c045498add849018990193ce4a898a1bb555a4b4ab34143e033109d16ea5a1e02b921ec1)))))
(br 154
(br 139 (br 128 (k 6 10 0x65c87a9c93ccc2ad3e44d1e87a0e5bdbc5593a2829d2ae1293df41789f4e96e1a7574cca343ae42fc8f27c9d8997361) (k 6 12 0x47cc54cd2d2625863a285614c62613a44a4aa16689d488b0a249d3153227a98a3e9d16ec55cc65150bb8ca5a99a3e1776146e3a8ab0462ada6063241e6e2e72248919a0aa24dd19989514ce2709)) (k 5 9 0x47c2fd0f4f96e55c642dcab49573311152ee0e8fa1ec124f09))
(br 139
(br 128
(br 137 (k 5 10 0x5ad1d434fc2fd652d632acce54d1899ea9b3347c5cade699bb31) (br 147 (k 6 11 0xb729c9f1c498a829d0a7b9a66c5ab68710e87dd447a1f6713e4794ebaace6b15650a1e69b345a8ab53b2e4c6b650666bf) (br 152 (k 6 11 0x159544566aad32d434cb543af3690b7334a5548b22dd4334e12ac9252b5734111b34d7e43b7428ede505730f) (br 132 (k 4 8 0x54ca1d067a2845550cb7a6ccd1b266536731f) (br 167 (k 4 6 0x282505434fd732510f39) (k 5 16 0x1535dd15504a1c951b1a73919d306b210fc4982a9d667aa8a9aa0a2a5064ac0aee8da3ecd))))))
(br 96
(k 5 12 0xa7098a6f3d50565266b0c751f53c644dc9ba0ecd29632bb27a8fc942a54398a3aa88a51e67315)
(br 132
(br 98 (k 4 7 0x23e4b2625d26e989226f1ba2ea628f29cb7) (br 138 (k 4 7 0x2dc13ab9a0c7cd34c4dd) (br 93 (k 4 8 0x24e899364399b1934c8990edd) (k 6 11 0x9727c875356b47449cb750a82988a9266ca465274c6b627b194c6a226f1929a9baa4b78fa9c244a18c8b2aa319988a157ca92de0e464b5194892845f96a50adc12aa63e9d))))
(br 140 (br 92 (k 5 11 0x87334a08712153998ac222d42266a228533a38b0914292663e9d05d4f96ec5) (br 98 (k 3 3 0xa128c4f96e91) (br 72 (k 3 4 0x16e4ca74a9) (k 6 11 0x4e536a5a8466887334a550a9c5084ea84e23486694aa13c88740ccc8e99b1f19a43aecb0952286b2584ab56712b2a242eea25454154d379e8814dd611c8cd35a3e19abb47d12334891c4815853a99)))) (k 5 7 0x13e5bb149d13798a3e12d98d664b151318fa5a4c551174814f64b41)))))
(k 6 11 0x8f2751b0bf43c9652ae4c112d27cb0c1e3227e62464d35ca4e87d1c315158390929d155f85cc64c187aac5c91529d7e2e59a16b1f07f8fa668a94ebf33612b7)))))))))
(br 91
(br 130
(br 140
(br 139 (k 5 11 0x9d2e451559529728ea4f5b11d49eb69714a4ba73691525c94e8f977310af5da7a8f9b323) (br 147 (k 6 11 0x25cb31163995e4c93d849411fc99424a0ccd72424b550a74a391f27d4a4ceb64256642646d90af5287f27caf918d12a662bb14a2a662599312cf1e2cc73296d6a7) (br 163 (k 5 13 0x57d14b0b3468973312eeb6ac64d97266a624c6d62e56bbf84cae5852d4d9b09458da871f) (br 171 (k 6 13 0x1155155b10f2357c47646b5a1623ab1a949b2e48a972cd5145ccc4ba247094745ccc4524753142484a8a98ac64b23a989238497c84a629b218cd57ec31f) (k 6 12 0x2175b52c99ab619cafa5ac652f2f6b0cd426ee1ecb325e1743212a5c6c21d664ba2aad86695e7f27288ccc53a17452d4d9bb85c99a4dddf06446473727a4cc579fe3e2d291c251d6c9775f)))))
(br 134
(br 108 (k 5 9 0x1816544e54268c756d56449c7b2cd0f452b24c937a2a6c509a2b9) (k 6 12 0x504a094ecd2bc9894a294cd4c652b4ab23cb442eca71fda29ca64ac8f254a84344a95da5249d835397e2752997c444c48b2653ab9))
(br 143 (br 108 (k 6 13 0x29a5987d8aa46a11099ea94081978f6a526d0b2861246b448494d425a25367b2714d6884b966d194adb1d2da2951548e7a4e9292eb418e8a556e4eb9) (br 92 (k 6 11 0x8b9a3310b699c244ca921f4ad84ab6344a15984f65f09213418aa464cc8b0aa7d117612fcd12b6627f0a548e12a09a28bc2c2937756d09a0ac2455235085b43d275148b0767d15ea4c25174ce629d) (br 104 (k 6 10 0x3351d09521e1221e3a2cc5f2b4996695e7f13784a628ea371508d214ad2659a2d493c256952499529292048f4391b20536a70872bc9b3351e2bc9b5a4cd1e491a65022531d49ccd32a36bb) (k 6 11 0x103099eaa44ad242742d5511853a991248184ab429a59cf4bf4e8fa2c25f9374d48d6a16691a7499246815691529cbb52a841f6525167a4a9095684ead4a509d2ed0252ab54331)))) (br 149 (br 135 (k 4 10 0x1311335c9024c94288a7493c2ca713d49d72d9) (br 147 (k 4 8 0x14a5cac2d94e45dcd15288f59c246cc4531) (k 6 13 0x8ac24cd5152313194898ca576263295390947531284b92138d8a8b0c24b0942a0ae4d1336161cc9eae51d6ccbc48e1266a3b5f0b918d50aaa98ddd6397d5ca2a524a5113665f47))) (k 6 12 0x4dc9bd1c284ad2e4ff2f45c15694a34852b59a8e88eca54952a124da9c4d866a9b2f84a3a2a509939094bcaf2a62ebb)))))
(br 133
(br 102
(br 140 (k 6 13 0x992e428b1b5767e3f93e57d656d4242ad71a198a316d99cd7759c3ca2ada5165221d298e8b99ac7c50d6b9f94347d4b17) (br 132 (k 4 4 0x4dc93a3f2323e92a02d3) (br 128 (k 6 8 0x4b427d670f48c879295654d91a045165248d41ac923535528d24650c68acd238792397c44558b350d1f87a46a5) (k 6 10 0x53c951d4348f88eacd2392a2a2acd386b444951f43652b912f4dca1ca5a2b691548cb359d2f49e4a6289baac91c9c68b4e1b11))))
(br 142
(k 6 12 0x23e8bc6487d0d254ad0d15b8c859c64a8d063e93a46344a8aae92c661f3d08ccf61e15b314a18ccf62e4f04ac662e1294ac64d1444d987d648fa5b6717386a4a8b891cf5674b63e87)
(br 132
(br 140 (k 5 6 0x9bd64a0a2f3d26e26eb1cd67b3f0a52cd3f9eae31f) (br 143 (k 5 7 0x48ca10b59493252a542b52ba0a472f0a6a5e6e4dd42294abac74d2cda73d) (k 6 12 0x8734d2327ab0a8691cbc9e894cdcb50afb49674128aa4c8e5e4a537ab94115e9ecde7e5dd3f93cac27caf21eb244535535292d4d3978a9cde7a16a91cbece10e4dcdeae27b375564f25)))
(br 147 (br 151 (k 6 11 0x2824b85585f5591dccaadfcaad9c9fd843454a59a7ea69a6524b9364d1536470d0a525e029fa46a6cf425ad12be9b25) (br 158 (k 4 10 0x1a3290972cd3f9494a9a923a090f0126b25) (br 74 (k 4 9 0xa697726e564fecf1147cb92230d0a92e61b29) (k 6 11 0x13f27f011fd372025ccad2547c5c8af43868a1ca9364b9958bfacf2322f4143e02534b921e4b590d36c8b5aae3fa3e878094d9297452911344af47d0f75)))) (br 87 (k 5 6 0x12a9ec644de5f1110f0109943886d652f2e92ab9) (br 92 (br 177 (k 4 5 0x404d14644be529ac951f) (k 6 16 0x3ccf561949a696a2a9283ca5b8b67c4ea5a9b879254344ba6e6f591379fa3e872529a8a54d5294552d282c6c36b32f1024c94a9503cc3eb252a6b7725e9e92a21b595288cd666b6d)) (k 5 11 0x12f5653d11f9ec653925a87ab29ea324a93d4655925553293650d25e80a3311)))))))
(br 142
(br 139 (br 140 (br 95 (k 4 7 0x28493b641d52e529371f14b3310e4da4ea7) (k 6 15 0x286ada6250a5210e4e9763e2e4a13a95b28529278875397662cf44e84eac31f56d334389e5398b4b09d316fac8b2e1a24c94a54aec9dbaa969507b5a55b41d3153a3e62976cd)) (br 146 (k 4 8 0x21c39b66bf8fb6494887265b2a7314bb) (k 6 11 0xd929c43d4ed34b4bb0d929c53da44b94b5f5f9315a55f5a857d7e9799a731a26697caf69833576d12e4c596c7c314bb84a622eda21749e9a2d34c52f23eadafdb307))) (k 6 10 0x455330912658a4e9074bd768aa5434d0f5398a8a976cd12f538d15d9254c5196ca2a8721e97848c94a9345b241e2abf))
(br 136
(br 102
(br 104 (k 6 15 0x9529662752321956d4354d3a89a1528d294ad2644dc6af20ab46cc507436ca12787d1eb61168d254ad29499948998aa9c50cb323c7f166a6a0ea726d1a40846984a75295b012324a91abb) (br 84 (k 6 14 0x49509434295235fa1e5591b3311b5151c1fe4a3ac5421ac25056d5dd3149c459990f41c7f3790f4b5413e9161143ea364a10c591bc758bc041457e69a1e4a51746932a7) (br 128 (br 60 (k 5 7 0x9d28a87a948d1171f53a156a513a55a354e4344d9665593483994ea91) (k 6 14 0x2344694a969643147d1949994e8b9251a168721ecea52ca43a91a52c64879a64c47b2965224b291c92924a828106290c4e98a591bd77489a4a4a3271)) (br 132 (k 2 3 0xab504d3) (br 64 (k 3 4 0x992344cb14bb) (br 60 (k 5 14 0x11706c451f49999a744e8fe4cd944d184538ca4c9d43e92f27c8d53933292622664b1521abb) (k 6 14 0x27d4e46c6454d4e978a23d91a3f964529311f51b291174951a41b15151076292341c6d45575928592b4c58c8ab86a6422e66a39564c91a11a916296d8a976690c5a4932132a72ee3271)))))))
(br 132
(br 131 (k 5 8 0x2b43ca7e52a745595a25d3b1524a688992955ad913abb13a39956c5) (k 6 11 0x52cbf12aa590e27d7e1f4772745a92abf574d10bb0688a40ab65e364c54ce4f25068b64c54a65e10e4a97f772a29cab2a4cbd419ba4f2b))
(br 147
(br 95 (k 6 11 0x2dea526c5e21c0415980a94ad284a94eccc50aa23ea52549a27f1568b89bd4cab9992f94a9c4cd3a5591e2048d4cd075392e4c54d41d2325c34956ad488a734536d9) (br 151 (k 6 13 0x94ad497284949b27908bc04a1aaa86436624055a54d0d2ae0e68a949509eaf0b9c04d168d35aa897b0a924054148e624ce4a48ca74cece29cbb4ce0e87) (k 6 14 0x7d2343ead459284d12a450a9429c7f488a5508bb6887f23db209736537bba46949fc6cccca7b3a1c80887508bb405a25498b7508f5daa2948bb3a887244fe4e8a12658a4a4a7b3a5535)))
(br 87 (k 5 9 0xa2c04c5454a2aed330a120c975d89d8a851234712058a950958a98b4b14528b2f1fe028a97687) (br 77 (k 6 12 0x284a3a7e83a2e364a1c888fc18d1bacc56713f9babe47a1c3449f989329509d808a15a9a2345b2bf) (br 67 (br 82 (k 6 16 0x1f417e5691e369cd22279315452969916a70a1539343da02949d5152020b301434f23e9329d1a256a028cb64bb) (k 4 6 0x1010794a51953ab44fd2f5691ed9)) (br 74 (k 2 3 0x2594b31) (br 95 (k 6 13 0x4ec0446602a74a40fe730fe692ac538fe81569423a8ad12ca14e9015a82b4c30111aa7039c05192c8e2259529d52929364fb31) (k 6 13 0xd94a44e94227481569e448a023e9423454950d3713a5dc344e8d12b9014552953976a3cc4959a35926268d8c48e0268a56869065ea521a4a44fca3cbce62532f2f9e6634b)))))))))
(br 132
(br 148 (k 5 8 0x5542b56a9199a698a75fc7c5a9a69193329d7f01) (br 154 (k 5 11 0x29cbb3160f3d18b3750c5552380cc42665de2dc79ea965f99a4395f19) (br 76 (k 5 12 0xd32acb50bb29e7aac8faa114ead13b552e4c5053aae8269a470114ab8acb19) (br 166 (k 5 8 0xbb5699b01364539016c9764ea9480a3e8a9b25d9a44054a75) (br 172 (k 4 5 0x2d4a93345092a68a32a5) (br 82 (k 6 15 0x1773d6349d33454555428bb2a4d9ba8bb4555556b1a46575ae89eec53a66a7341232405194e683a118da099a4ee548c86695b01466837d232b299b71) (k 5 10 0x8da74a72ec4f51b4e94e5dab43ca7aa92e441d279eb64cd)))))))
(br 138 (k 4 8 0x265294957359087c04d91b253b454a46a5331) (br 128 (br 102 (k 6 13 0x16907b144752ed03410a0aca9fa7b2791a9a464d349cf6c093f5368a34cbf1d45fa36632909d29d7e469692a64616498ca4a987a32a5) (br 147 (k 6 12 0x17d57427c699493227d4a48e833d0a59e95f7559c5393dadb1656ca7b3a1c4a4aacd6b62953f53afc29c5597e432ee624ba7f2f) (br 87 (k 3 4 0xd3a2a6287) (br 152 (k 6 10 0xbe39cf42956a55a1f2f23e29d3356cbe47c52a9ce6bf1415a6daa8a6a296aa69a1c948ad528c59aae4a68b59e88227b061e6ea438a52e57e9b) (k 6 9 0x15b50c5fd550f4653d2b2568879e9352957e978a54d702b9043d64c5274ad5c89d13ab95fa6c408534ad5fa5e9ed154b6d))))) (br 148 (k 6 14 0x5f21c9b18ab950d4b262cd27aa197f2713359262629a26cdd493a622146f52ea62bd3e4c7136b2636102f10cc55c99a366632513657898b64c55c898c659b1f) (k 6 15 0x4f5768fb4493972d9141364bb275715295e1656ca94c55c8bf9399a294b9234bb316b213aa52e4316b2cd14e52a83274c85fd1462976438a121cbf4dcc4af172cd9ac642951f315358c9732d)))))))))
(br 131
(k 0 0 0x0)
(br 130
(br 79
(br 85 (k 6 10 0xa1266859116690ec13644ea2a85abc6c93a53a5ebf08184a226c8d929c9d8c8a7454b9988a789c5c89a230f) (br 108 (k 4 5 0x5c93b17172599831f176dd) (br 96 (k 4 8 0x11f308de45a2ebb21b0b142204f2a7) (br 92 (k 4 9 0x10d09d84a663e91656c7c8ca7256c5d0f) (k 6 12 0x23c9d4a424a3647a52712a2612723895a57a044ea52a9a468ccc511098902891f6128885fa2294a251542cbb8ca1a2750942c40a25baa92ae40a8a8c88caed1542c922ed1588919446368691ea1)))))
(br 76
(br 85 (k 6 11 0x42c4f0f64487ebb92e7f129668fa8f21b2f086cdd19859194453a4dc978aabc26e7a47847a9c9d89847a9c9d8c885c651357c5c94a226ca1a344c129c9d366270f) (br 135 (k 3 5 0xdd434689bb0b48d17) (k 6 11 0x4ea1c868c1a3aeeb38ee4bcbc28cb597cdc91a17270972b6125c9a26c85795a5cc2c9d2ee32899bb170849a27134e5e4be4e29e4a52da2c7d278585a63209a66af232bb37468a228dab62ea7)))
(br 70
(k 6 12 0x1154645da16a910e8b92f45d4e85b442fd175db0453b646c848e4e97b65a23e9134347f87a2e42d0f4b9192245a8ce3350b3c8948f2cd2d4fe4bb4443d4a4db654e42d2921686b055eab)
(br 67
(br 85 (k 6 11 0x42c8ba2a4eabc16d0b34d1e34cbe378fe09e398ff274dede14789a9e98a1b274ae5ea709b1fd514d6a666c535b37748e4e4649b2be2e49c6c9a25c9fe5ebf) (br 95 (k 5 7 0x11d1768a9a62768223cb92751b8ec5c5c8e2939a72f) (k 6 10 0x1a66ea1b2f232939371be1697c7c5da364e85b34c572df3746c9d53c5c5a9668f0a71a6891134d68a3234622424891254247d152ec8fa4e979768892582af)))
(br 85 (br 95 (k 6 15 0x375138a93a539b35313a26295c54549429d36535abb0e36551b38334ad2e4ff15274d99b87f53cbc29e5e91c3c24694c2519444a14e9096c92f53c9c508a13454e2e5b23762b17) (br 87 (k 6 15 0x4c52b4642623392e9bb452b878da518cd2e4fe3762e8cc549b92ea3a4e0db395863286c2c222491fd0f54909465429d) (br 139 (k 6 14 0x1423b90b1b2aa8d650a9e329b8a396aa7988a78986898250aa28aa9cd91a30b37d3c1b3134dd4e29e632f04de3285a947d53a3c3354f0f) (k 6 10 0xea4b8ff154cc3657298a4e66cac4b9b24ec4d0d08ed1cbe858d93f8c7a16a51f51e294cd304a1444d942e1e23b27424cd1f65ea7)))) (br 95 (k 6 13 0x11f454bb4bc774dd2726e224bb09c44976771a6a7979bc98a128e95a9787e0af372e51b5d82ba5f3723e9b9cd1b539094448fae53a1731f8a8b9212889729d1ba8faed15258a72ec9bc548f46cdf17) (br 83 (br 133 (k 4 7 0x143094a426c895a8895995ad1232c1) (k 6 12 0x509826cd0d351a2888f26cb4c609b286c9c6896a509b223d1b609762a657a08d1364c123c9d46e3a24f535ae5e16a3c9ba2d9a68795c359a64ea371d318af43d6f26a8c9373715e8f274f717)) (k 6 12 0x6eb64bb45423e330b1b2364634ea2e12e378ef2b85c3c6c9764e89718294c2e1f1f22e284c14348bc661616a69a4e91ca515069c25314663f171428cc2d1226e4bcbd2742c40983175d899aa53aaf))))))))
(br 135
(br 142 (k 5 10 0x495292febbb16aba4aa315751aff8359c4653e94b34948b4d3ca7cfd3316653b0b4351e333d) (br 140 (k 6 13 0xa71469eabc169c5af75726743acac6a2ada9695ab9111a7936b197b55c8ad3cd3a8e94d8c9b5384d966a75dcfe50d4745d5ecd) (br 128 (k 6 12 0x29429e4e4fcbca31460d6a7946393152e25cfe45d4753d274a53eb90479433d5ca6cbfa4ea7946af1275e5594a4b9578a54a54ecd) (k 5 12 0x33488aee579366892f6ca52a28d92c61eb1a56ca572304d1182a766c94345294ad9b15))))
(br 139 (br 140 (k 6 10 0x4944b9ba5295a951e42955e64d2ea31ba4767e1834f4788f53ca1a733f4b84893643c75454253e14f9fad3434e55f3d053c9e33d0e7e929433047b375254f860d0d5ecd) (k 6 12 0x12942460a9a8a8c2b26a519b4d4fe0268d0457ace6691592b4d2d26a5657266a8b3709723c8727e126084394a9ac9ca686b5290f093360214b094d52d9ba4add)) (br 147 (br 79 (k 5 7 0x91983014dd2524a9ca1a948cd2ce0221aab93d82a7) (br 87 (k 5 11 0xb54cdaf65d7314165d7353e5e438c166c053729e4252a9e99b2b18325) (k 6 13 0xdd0c5a57bfb3aa6bfb1e43509406eea3cfc4fe023064a9592b4966f4f0ae1fa8e4fcc143a3c292bea12dd099525096e9669fd04c3cb602404d14264a4b4d33761b2f))) (k 5 13 0x10911548d2b84ab22bb25a7a8b3724b77109549825ca5d4712dbb98765c874ba8f011722e68b0d))))))))))
(br 106
(br 95
(br 128
(br 139 (k 6 13 0x1150af25cfe21b56227065dd55670ae27d76472364f96e14d0746caea11374a59a26c9784a4e6b135ab9358396f1f) (br 145 (k 6 9 0xad8d61bc5956a934dc9ca09074dcb7929371fd0745b3437abc928a64596a2b88b5bae4a0a7227c8dade6e4e52b4dcb78f89baf49bd360f09) (k 6 11 0x4dd351079399b531728499ab721e9b889a2b3749d0f9acec4faeeb5a26579251365995eb522cad8c72743c87a4e7641c972cccd4556f11)))
(br 140 (br 80 (k 5 7 0x5b89b91b644752744db3170bd9196e8bc7c45a4b15) (k 6 11 0x45d1f22e254ad848bb0e24ea7cb3424839662c91e49ad63a49d091273b4da26d913b498a520e9315e4621d290c71f3662e45412c8b4b91ed91d56eb9)) (br 131 (br 136 (k 4 7 0x109505171368995a86b64bb23b15) (k 6 16 0x49c9b0d397ab7174fa5a8de4f50e1224dc94b9919252d55997c748ec5c8bc4c89c54284b12d63b0d22a29695b6583594bb2f7152565dc7e5e9a95f5348929ab10b131aecbd9191547d615562f09)) (br 137 (k 5 11 0x11f0dc4749c4bd05475156ca52848a556ca188a1c246129ca2250a7c889b317) (br 143 (k 6 10 0x1150b98e99a93ca455c49d9d774de4625d379792b46c7f5ba2f0917a2dd17848d2425222dd1753d724dd5325cb94da4ed9) (k 6 13 0x15108b2d5724d95e668b12ed0f8e96b93ca4a11252d54f5c8b54964e116a12e4b58eb6427e46438d95b82c54a59ad2a6ca4a0ac315978bb4a64f0912733652475b311))))))
(br 92
(br 131 (br 128 (k 6 12 0x205472dc5bc951f24e156871044f2dc2dcfa369e6b22be962b56251caf45e273515953e7aa595e464266b2939133d4a96229e8bcf5094659b23) (br 108 (k 6 12 0x58a4c588bd9eadc4b897a591e498762daf616647a26875da572f07b4b88b46d6f1716284a1a8c92b23) (k 6 11 0x1851758c751f4548ac34a192f48cb759a1a48d1724697d1d76ad9233352f45e3e282226a292cbd3545e2b0916e8b91748d765062b19))) (br 137 (k 5 10 0x1358094aab4bc27e8296255d1e4e97abd1f27264a5f17) (br 134 (k 6 11 0x123454b307f9495e47a1623d432ce5e9fadc57c9c97895a968dc25274956f1f2469795e504535ac93c956f0f) (br 151 (k 0 0 0x0) (br 143 (k 5 7 0x91a6b0142c3da165d9371716691c3c8b9272468a94b0945e32b7) (k 6 11 0x246bb2d42ce168ca470115e3643f90642c874795f019b9374acafa39259fadc4648cd3d1ea188f9b88f48e5654d23929251668aa47015bc3c57ca5cfc92abd0f9b880a6c83496864dd6f17))))))
(br 89 (br 131 (k 6 14 0x80cd44ac7484a4e4451e57c8cc190949d2e3f95e4255d51d154f414b6b5d896bdb3622286dad9b458a5a5b650e1fcaf91cbc8491d8aa7a21d238093a202892a51eab08aa1e3a5299a2c4c92a612b7) (k 6 9 0x12f2128fa4e22d096cadc64a326cc3c50952af2469a9093356e3361e2d43599b0f47d5f0113e20297a7e3e888649429f5ad3b4bd5f13)) (br 128 (br 77 (k 5 10 0x5090e4bc5c4bc7c44ca12555e5892e43c1c1128cc5cad4f91e57b34bb) (br 74 (k 4 7 0x7f1852250adcb115ebb) (k 6 11 0xb725caf19aa10a166c7c5790e6b10e16ea157a1224645a859b0721e8f89d9573f8ba0e45d771314241d9a2c4cd848bb89a0c2f53e4b96a5da245795a2b52966a122ac9f4a6268f))) (k 6 10 0x2c6122ed4a6692f4ad3f49e76b72bd0f19a93899244894561222eb7589158885b91f092949b6cc1d13)))))
(br 100
(br 131
(br 136
(k 6 11 0x92a9c29d499b9c42ed1353c650d22453a6c8a9761cc895393a86a84425132ee8e4b51d4262ad125e8ea4e26d0945ca75889756e26c5)
(br 139
(br 108 (k 4 8 0x11d454a5426365da26a7) (br 143 (k 3 4 0x26c539ac5b16ebb) (br 138 (k 6 14 0x12f2dc6f34450a4a262cda1c93132ab5acbb46d722acbb46da22bd8a7f131425a24a912508995c98a6d24a6898a5b) (k 6 10 0x1567f16c8eda5570bcce5318ea5a15ea724e13471692d5314be3a9a9479684d9fd572464ab1091a88e2578911b52ec5))))
(br 151 (k 6 13 0x84dbc629b33754d2d23f0d1662ac995954e29d264e843abeb92ac9d5d8a712297628a9ce5318a9615f4b954e3e869b31d) (br 154 (k 5 7 0x21c58aac5590ea719a58942b716e45556b33142e6a262a3f23) (br 145 (k 5 11 0x43cd115e29eafa1caf5caec8ea5a8cd1c10e7f2bd1b43576b315e5999b1f21a9bb648f95ec5) (br 91 (k 5 7 0xbb3651522a5da3e9522a6cd2c424d15c94eb111f4354e4a966cd) (k 6 14 0x2ecd914298a9c19abb43cb129d726cacc3c90e29d2a2a74d1ec8558a4c0bb59d1cd943d7c3ba1a2c8be358fa4a9362c542264978a84bac5666290f21e3fa654eab)))))))
(br 91 (br 104 (k 6 10 0x8acbd271628a9773717c4a51542e5e93cac82893978578f29342c53a59631f0b958acc4745f2cd1526f0943a3e4fd0909541652a3cc4828f243acd220b159a2b1d1326d1d572a7) (k 6 12 0x4dd272bc8da2ea1a72a594345e0b1f22e4ac3c4265285a3e2e53f475270de84ac51f454328fa54b656621d095091947d1509f42e6e4dd1542c8aa172b97a1e8facd4f0d)) (br 83 (k 6 11 0x226d1226c518b0d15e87a3e46c55a2f135c92542d3744c92a2b172262795e97c9d0f0de3192685c7da212239a5c954558a99) (br 79 (k 5 11 0x2c5110448ee4da272542a324bd324bd0f88b150d) (k 6 12 0x588ee914dd271fc11250c4cb397a6492a2644d7247c5cc4e5f1708994259cbd324be2e8709b2cd1f434c544e4b0f089cbda242e1a26e89a572f628a3b451918b138b91987c451b)))))
(br 130
(br 91
(br 134
(br 143 (k 4 7 0x2e56125f2923a91c656d14e5ab648da9b27) (br 135 (k 4 7 0xb5162d10abcc55995ab729172d9) (br 151 (k 5 12 0xd1098cad4e50d664c54368d2765d7e2aea4cc527b3ae7292ec8e90e5cb64689b30b) (k 6 13 0x1295fc29e52b7a7b2b46c42c776892a5c82448768cfca54c4b91a25c94a85a3c9f53858b449f92b46cab2350b4793ea722d6608653b65514a57f27))))
(br 140 (k 6 12 0xb92b45ca62a71b268accaf135bb868ddeae46d7fa3a462bb57b090949d6611b688963ddde871f27c262b98fc5c53859a47276ca2a12bcdd0d5b48d1b8fa2ebf) (br 156 (k 0 0 0x0) (br 143 (br 104 (br 141 (k 4 6 0x149316bbc24bbae4cd0e66cac25aa1327) (k 6 14 0x2565d9778597cb085f5cd8c4bc9c4ad27424b95055fcd8f64992b2ee8e8bd0c2da165d90bbb85f14cbf25884e457f09395916a5a16b9b18bb42d5f2f15e939094c6c2be9314268b4d)) (k 5 10 0x10950656a1ae495a872924ed92c648eaea1dec5c9b35b2bf1b)) (br 149 (k 6 15 0x1154451b48c1671d538b35897688a369191d4edb229b7b3662a4ed6323d0985cbc216af4788753d1c53ab627ea72be8e4c5265897685c9c598b2cbd2753a2a859b30f) (k 4 7 0x24e8ba8ea72b65997eb122e5fcbf97c54bb))))))
(br 94 (k 6 9 0x91444dd4644bdba8dc7c89a3f1743c97a7247e2e87a36b92566e84fc4d1947e36454b924c6ea26b15688bc6622bf) (br 85 (k 6 14 0x10d4765eba90aa6a728f16a68963111625cab45d9726e8b92ee329910d132a18f689b465e88abc5d8ad2e6628c8a72b4b989c5c5ca62688d156a22a6a1b0f) (br 79 (k 5 9 0x58a1b1b11789a1b11052ac57e86a3254ab42c4a956b7447d6699) (br 76 (k 5 9 0x58abc1632f57a77134645890b1a284a329353c7c89a328fc5c94a230f) (br 141 (k 5 9 0x58a5e9d9bc5691e63097b463e8c8b16ea4c47a1c49a46434939792f8fafd17) (br 136 (k 6 10 0x4bda24dac497a9c53a326ea4c2c48f49a4615a86927293651597afc5f8d92fd5189a331724e989bb0f) (br 156 (k 3 4 0xb10b156afc44d6317) (k 6 12 0x5251e869495c91310b47b46522fd522bd1f25d171729491ebf849b32f1a24e9722e54e24f292e51312f8fc257eb110d425134657e126a78fa1e2050d4655e226b18b8f629645cbc4b9ed1f43)))))))))
(br 133
(br 91
(br 128 (br 83 (k 4 6 0xcd2e44793e2e525878cd8facc2cd9b4d) (k 6 9 0x13748c4fe6e4ba0c254879ba8a578566464bcde128f21e254b111e9fa1e4e27d270de68a4b0f6689f2fec793e47cde12b3132a0a4e13268a2eb94256257894a4aa697ab348d9b1f)) (br 134 (k 6 13 0xb9514cd23c21c9547c9c9f0d19b972af09c8faa0ae4af536b2a296a2454536468ad64f3f1a2598ad5cc4965258a832b5ca8a2b4b916729668b9578b393cbc172b12564e2553d5363a4a59b1f) (br 143 (k 5 11 0x9533517094d34b30a74a92f46d9aa5166b184a324f54b14b4f652a4adf4d14ba6d85254e63ad1) (k 6 12 0x24e87acd5b12f66aae48e129fa8e8e93f5364f2b0cd88a122b257b34bfa5e57c249795f3b49e4b3724a2bd09282c3a121b2b325d1548e4a28b3f8da72b99ba2f19))))
(br 94 (k 5 15 0x16397c251d43d112c5ba8ca029f11e97a1c97092cbcb162abc13ead2be3f17) (br 88 (br 87 (k 4 6 0x1326724b6b1ec92cbc29e6e19d6b95a5f11) (k 6 12 0x6ea7c2032d5053788a369ccfc86cbc6694a2ce1214a6eab45ca654e10ab94bc7c27f013754e4f92527e3f172028f85692933c943990e8e94b114bd4f0f)) (k 5 10 0x2548753c9ca373f27c86cbc23a93a3e4a564c5336229793f0f10d97abc27f1b4bd4e4f95f17))))
(br 136
(br 91
(br 128 (br 87 (k 3 3 0x33450906b1) (br 102 (k 6 10 0x10724ab30ea49aa5170b341d2227c7146a9c1bd1734952ad0de45a0e8b94eb10fa8ba043b91e2348f5492653902428935888f29cb124d5ad1) (k 6 12 0x29e3645a5622e87cc54d48c972ce76bf1065994eb117e4191e5396623ca3acca709645a56bf938bf24eb3a28a72cc5994f279da1c2850e7d))) (br 134 (k 6 9 0xa71a256aed2f14e59853a948b14e9290268b357e29cb32fe4f2917e4dd0e4794e5995a20e43962a72a458ab522d9) (br 131 (k 6 15 0x14b2acbbcac29c9594ea1256ada3ac42659aac89bcac8b52cab8495e2a655b463b1508f2443b6ed9b5ec5b1ed2b9883da56ad849314663a4ad2f1ee4ed91a2132d166962508cd2c55abb) (br 104 (br 140 (k 3 4 0x252a7364bb) (k 6 11 0x53d9cbf25ea38d993a1f2b21f5b0bf52a1257d544c4af949768ad248b8fa2fd4a253316695f4312f23e62579315552d948b15d83ea5a66cc62a10f58a5ea56ccdc3350994847adacd4c5098a9b325)) (k 4 6 0x33462c834890f8eb64a1)))))
(br 85
(br 88 (br 87 (k 6 10 0x28693a1e77050c05138ba1e9b112405422395324a6ee05134fd37071a249477344f6225ba5d09b285a222ad1244b56ea644258a85) (k 6 11 0x26c4d95a24a9b49d134258a9f21c9f93e50d3744e2e9787f4bcce3150aa709b3f88985e599bc84a264d9fd4e29d279795f4fc59cbc6f29c8543c1c41cb366a3a2d52243859c053f0f)) (k 5 9 0x113336028a98b070ad4da7d0f04dc2f44c25012058aaf))
(br 82
(k 6 13 0x15b0722abf374226a1a6f1743caf6897e2ccad9588926ea12b498a934514256a049d8386c95b371cc9d46dba17e57ca61ab1)
(br 79
(br 88 (k 6 12 0x1154a42ccbf4d92213653c5d9a57c043162e598892ccad5f83db155f1314e5f8a713253994329665397e389244c95e6e2b5024eb745f95f0d) (k 6 14 0x4bc62c3c13b136295a6ec5c4ed1b93aae9b8898b67113b54e6e87a2e9b23d1b2b89b46c8649c9713baba373743c9399c45a3eb64048f4995abf))
(br 76
(k 6 9 0x24e899364399b0743c44e026eabc4e8932271725e9ba57075390926e4ec1ca74b8509373b936d11a280a9c3366e4eb755eb1)
(br 88
(br 61 (k 6 11 0x86accbb129284892a49322e9b68892a27172464de2f0726e41cbd8a10e46923374349ca75baaf0de34513374c51ac9fc1cfe1cc91978c506db4b44dd09462a455e97) (br 86 (k 4 6 0x41cdf1724c3362e49a9c91a2e84a26bf) (br 66 (k 6 14 0xb343c2be522cd07c1aa6af97a3450d28483d4d0e2588731cbc21d7e87cec25c915f9125098a21ccd12d0f59c8c2451233507538873354216c8b46d8b1711743d07418d13354e2451d4257e93) (br 46 (k 6 14 0x20e20e4ba8a9b28a83abd093362e15e933365e9189626c230dd131051d15469424cd378af334c671) (br 41 (k 5 11 0x2fc22d2b51d0f070a2a1a4ea1cbd18e0f2308394e9b07f2b84e1fabd09334631368da1ce317) (br 56 (k 6 11 0x2bd0f15e668dd284a743cbc1ba875fa1f3b25e5fa1e2bc9b4260e931095f89b4b8873349d87835846ada565dc1c7726d5f230cd5392e26caf41c50c4d095f84bc4d076885fc4caf335ba3358b17) (k 5 7 0x3343290e59d144988a43a043450e53a2f370d991a5f0d)))))))
(br 95 (br 139 (k 5 13 0x15d529b22c7f25caf044c05525093a629b28a9c4549366f2026ea4c80a2b07126ad) (k 6 11 0x4a49d4544ba1e405152be0e9326e838b5a990743d37df8498fd8f1bf36bb866c65694e4838dea936515a09514563b230569bb6f6ca2a44e532f)) (k 6 10 0xcd093c958a6ecbc2cd0e1e526274c515e66c565f07057b1456a6c3da5ea1376264bc979baaf3360e43c5c3750e3c99b0f))))))))
(br 139
(br 91
(br 95 (br 143 (k 5 9 0x1a25cc74a533439c240dd571723ea5f1667c5c8d91849384a5ce68b16d7b) (k 6 10 0x11d1b253c65251070123a929b28aa6e34641d9c98a9a4bdce02101259cc8324ca9a869ba9e0f1b12e4c493454978084386e259fca191d4247643a4e0e8b0a2a129329e0e29e334b)) (br 131 (br 83 (k 6 11 0x7f4bd568da3e459cc41976a595646cab63cde08619aac5b22cbb14cfe97a1c4550155880cfe365f) (br 86 (k 4 7 0x12f25484ac45e93258ae48f9625da9452b34af) (br 104 (k 5 13 0xbe258e6455013355e438b90be57a07367b62c6ca8e8aa036b16c66a6ebb176ab0bf1b) (k 6 12 0x58a3f092bc398be1fd0e42501579152751925e5890ed9a5915367160af4bd432988e419eed608339c7d161fcc5cfe3640556b9)))) (k 6 11 0x2ee4a84cdc5f46498887cc686173254266e50cb92873159e32a7017d2a3c9627b0be5b29c53aeda31f0af56891508992c572424af50cbb21d0617266c5498d9cba97d4e2ee3f01)))
(br 95 (k 6 13 0x406d66b22d3b2869b15348c8ca02714d85c9b280a627149871358b621c388ba84a4d1640583b5c1c2749726ca927e026e89b2027183c6c579063745c95f0141d1949897aae45a4d7b8f93ead) (br 79 (k 5 7 0x6ea64c54bc80962949133989b55ab42c487336031b) (br 67 (k 6 14 0x2ac8324d73071565dc4c08b98aceb983a6c0fe278f701202b10fe26d730bc6b3dd1c126d24c6f71522a8094e0e404e2454934bd32a143c83906af) (br 135 (k 0 0 0x0) (br 131 (k 6 10 0x2ec4dc7d2f53c5f0d62fa4cab13a29647ef6b59ec4b5c8b1314b955abc578c51c4994d9062bd5a6f0b926cf64c8b946d5a2b455ae55e7f) (k 6 10 0x11f44c44d7254a6cdd1721be26418b91729b57a64265bb2f27a40565236269789bc052913641ae52e1acb126d2616235aae33a6d56ad09b52d674de031b)))))))
(br 91 (k 6 12 0xc8aeab9173594bdb22824cae5098ac1c5c99a97c7c9893a8ca848784bb65158384990925d2d5b2132b8fafcbb) (br 141 (k 4 10 0x1130bb2c4c584a82989236c923315155fc1c9f) (br 131 (br 85 (k 4 6 0x4896309504314b1495733117719) (k 6 11 0x12eb921e4793a8ca843657247acc11695a1cb15c8b16296523cb55fa4c5f8599b287a3d7c4093a3153147825936bf3346ca1d73230b8ae421d428f206124e5b2364aea9e92ae6632f)) (k 4 6 0x92c7c2655f2f12792c3c21c6725c97c9e4abf)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, false), (111, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1.main
