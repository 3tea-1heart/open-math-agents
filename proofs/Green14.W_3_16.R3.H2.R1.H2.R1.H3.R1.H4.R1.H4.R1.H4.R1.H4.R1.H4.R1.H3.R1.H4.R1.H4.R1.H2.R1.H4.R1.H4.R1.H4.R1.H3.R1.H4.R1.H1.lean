import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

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
    ClosedState 115 238 (0x400048000000000000000000000000000, 0x20afffb0000000000000000000000000000) := by
  exact (br 143
(br 101
(br 100
(br 97
(k 6 14 0x4dc49195454a49943498a7a8ca5224a1a8dad494a3686b049891151a749ba2e2392ebf10b49c9b49a6e8a93a49d12a51123ea1a4ea16af2328893a3e84a8fa9d98a1aa9)
(br 132
(k 6 12 0x91b3c87a5c87a4ca32629b19e50d2328d3aaf2524793746d524ea9469926a709d23e2e1ee6e43a4e53aec28e768b9b64dd1791a36bf14f2fd3d6ea32bd)
(br 87
(br 138 (k 3 3 0x24e8f23a9d) (br 147 (k 4 7 0x54d334eca98c6db2a6a3a774334d0b) (br 144 (k 3 5 0x85d15334ed31) (br 150 (k 4 8 0xa2a16d1285494351d1a731) (br 165 (k 4 7 0x4c45192954ada699178ca8745) (br 168 (k 4 8 0x9eb1a4e9193063ab6a9a305bb45) (k 6 16 0x11d4c4525294c511b29314a6a644498db6aaa6aceb0d14465615368a98a9f6f13b88a3a9894342e53690a99169759d37a290f6313b88a535d232525614646dcc68b57)))))))
(br 82 (br 157 (k 3 4 0xd31b222989ba9d) (br 152 (k 4 9 0x449369aa4e6989354a3c97a3b291ba9d) (k 6 11 0xa91a78b2c30b2a63da169b1368719e6d8d23da172709da498248e223065293ddca4a1b6d22285a5248ccf42e9363111a290b4be524ed3c13b49a89374a50d689831d))) (k 6 9 0x24c8358d332a2409a29889d46499c9d0f1d1156d99e8584f4d29d1f676534cf454c18e8851d469a3d454dc208424087b455429d4a6629b)))))
(br 97
(br 84 (br 139 (k 5 10 0x2029e8638c90d466234527a8ca6f3b4753126e4ec252d) (br 75 (k 6 11 0x19759d372750d089276eeab86792665276cec789c9d90946ea63b464194fe4453144a0228ab4a1f8d0ec894eacc59e52529014dd7759e1e43ed2ab8cf224b68b) (br 147 (k 5 10 0x5711c22506c3a1e445359b9371b88e7f106af29a52a62bf) (k 6 14 0x91a964c5b72918c52d0994d4c418f25fa7498a224cc6f31ad391220ca522cde5733c99abd662cd4352d1b319094b6a66dcdc4e87f33cdb9b91d67)))) (br 96 (k 6 12 0x1352d48ea352eb3119598988eab344a5486a0246527235669909359932bd11949d1225e0267a16af21a39945104694692aad1263f93536c9356a6c4dcf24047594932a5) (br 132 (k 6 12 0xca20b749508330ab5214445e94a948a52bcc2b89362b64226e6288a242255a529c448c6f5694a79) (k 6 11 0xa2883511848b9b659d048c936448ff11233291152ce33211115a873568d7528b3a4e8bab4b328c4b966b512ea54c8b32b49712ea5334f301))))
(br 109
(br 132 (k 5 7 0xc71128caf4af2164d9754457aa12628c98e59b34aba325390f93a2ea9) (br 142 (k 3 4 0x25286b045995319) (br 102 (k 6 9 0xb3113194c52913240c4498a22a9119434ad4991942c8ca34694489b2ccfe3ab0426d19569525395e6396701) (br 82 (k 5 7 0x995244c8eac14c52913142c8994aa42a4894a68a43e7626d352a66301) (br 87 (k 6 11 0x994a48ca629494f4c602ad08ca2280a268a9488940676a792998b0452c4a5124ec8d0b50d53a283dace4e23e66a9) (k 5 12 0x129464499164692a4cb05330932247f60a2a18263a84bf274a72b4a99382e902c198a6d23))))))
(br 103
(br 132 (k 5 10 0x2c657aa49b4652724f1b0b195ea949e97532c6a9c2c94a6e2a6da8ca1723) (br 142 (k 5 10 0xc4a92b085ad0d5342e52d15053115244ac3192628ca46c1) (br 152 (k 5 8 0xa9ac7272a51926c9b927344a9a9cccb690e9aa3323) (br 147 (k 6 10 0xa0c051134460a2280a24539665796a52d3743da2888834dd0f60ca44993642d3357aa450d335790f19) (br 77 (k 3 3 0x15242d5f45) (br 177 (k 3 6 0x12e23a8e9b90f45) (k 6 12 0x1d4815489ad0d5325288c8ca9c2c8cccd5e344ad4f54f286a992991a6685abcd3451828ca222bd0b689cc112d1a2ac20a568d169250852d160228aa94d6225144d68b01b69f44cd5e87)))))))
(br 76
(br 82 (br 132 (k 5 6 0x1433d1ba50a245d94e1c4a149ab4a9176639529b) (br 104 (k 4 10 0x4b942939a651a4d0b4046992ea710b49d5e89) (br 96 (k 4 9 0x41966025092a53a6d4f2533d) (br 136 (k 4 6 0x225274d54f2a4348f69b) (k 5 16 0x891138913b29d3629c5725cc72bd2756912a78ad2254f1e7524ef13015a485a8e9da5f2948ca9))))) (k 6 15 0x141a28aa34a43194a44a68a2a8d2c11ba8cc444ed1b8caa6a18934ec7b698d38b95224c3917494a061688945274614a481446470907d49a8e43a172706ea04718ca82549831d232208e23e912cd))
(br 82
(br 96 (k 6 14 0x56a62932ec538ae435414c5114993130a2a4c67a3a90d40531d49791d53144712790712fcad26d1d20d263a83ca4d43538ad5dca440495345263a976a9) (br 80 (k 5 11 0x4dc4446a2298a0289044c04d1468d19aa864da46404d185d249393709) (br 104 (br 83 (k 3 4 0x44a4c6395f0b26687) (br 68 (k 6 12 0x24e7326c7b09b34e2ea319c87276b1a9e98a3a93ad449aa48b0d33795234d7b174a93da169390eaf12633a4eb3) (k 5 14 0x9395e528d91b144928688528c975f93549d8e5a96654a4c17e59a4e12a4c54b495242e9301))) (br 84 (k 6 13 0x1bac2aaabad450d20493936a797e1365fd15358bc0486a7b412542474549e53311124988947a3643d3a40c244dc84c5d27448934da9f11) (k 6 15 0x5696a794a49d85191e31c5c9348e862a92319c3753140c5ca7698af2b47120457a92aac8616939360819d89d156675122f4316a9b25b0b11e4ea6389216a1ca4a3a1727809272a24da5293c062289)))))
(br 84 (k 4 7 0x22e378ad91a230924c2246549a468ba16cd) (k 6 13 0x11122531217272428a9116691543a6293c644453a498975694e08449ab5890ff7524f1150c2411946ab4599069712643a9cb5091b1c734dd1b8c8d2514694c512a16ba3a1311a512a129d9ac1))))))))
(br 104
(br 105
(br 100
(k 5 11 0x518d64793f4c4975396a44a447d08fbfa9253abc8d8af25d1e53a2ea50ce538ee9da2e9b)
(br 88
(br 141 (k 6 11 0x13b62d815dd4f276a1a4294a5e34c25270995ba16d712e49893a3aa69789385b34548a749c774ed269b) (br 148 (br 77 (k 3 5 0x206a6a1a7693) (k 6 14 0x14b296cd42c48d0b66d3c5395b50dbf14cb348d9b3b10f669ba9ecc4858e7272ea4cc7480ab656cf63586725cb5a597685b5c28c7725c992169224c996e90b8094eaf10b53a462ba931eeb709)) (br 64 (k 5 9 0xd726ca28aad16a28a8cd98a22891e42b73ba2a5e938a2d359d3366309) (br 43 (k 4 7 0xaf35c7b1ad5b0963d8d64586ba4cb7adac273) (br 176 (k 4 5 0x276ada9224d0b45ea673) (br 57 (k 6 15 0x51d4f3124c95abaa9a88ced5b2462de2f4302749d470ecbf25c4fd76ad936d729d2691880a6cbb2233b8b8a785d4ca38b7a186b92e53ace934250b4eea77d276a9a468ba176f) (k 4 5 0x3dabc4753284b5c35ab6cd)))))))
(br 76 (k 5 11 0xb3059cec4b1ac8b52cbba28dd25ca514ab3948d729636b7) (br 73 (k 6 11 0x2521eeb64d89749e368691ebf2a4398e25393647ab449c67ada9253ad421281a28cd474a92d453a44d72be522531d49e1a4ec54c252725636b7) (br 70 (k 5 7 0x224a92cd0b29cad236a29291e50215b292a4ca39a1ab7) (k 6 13 0x15f4735e462bca322e5e8ba244b96a9795a4ecb58b9fd0b29c29c459fd495295e518a55496a08128e7e9890d46d6642c8b5254aa71664254a434f67f1663dc052214a7f4052e20452c6d2ab7))))))
(br 133
(br 81
(k 6 14 0x12354c4ff0ee18a0cfcb6282a4cfe9652519919614a54187c743473f5354351d3d1aa4a9bf0e4bd3da592f4a64687c24325213546fc392954cc7356963561f3b0a99f9129194acd)
(br 93 (k 5 10 0x1123ea6c52e926e94eb9c743992655ec7271ba53c2447509a696e60b5d23) (br 73 (br 55 (k 4 8 0x49d096a9921cd4aaf23cdd) (br 145 (k 3 4 0x2dcc735d2d) (br 45 (k 6 13 0x18f092bccd35d8b27e4494b272966ec748499a93a3a6b95f87276579ae84a3a96a4f730c7a5ae7a31875396e8b9af431735395f53) (br 195 (k 3 5 0x46e96a731caf) (br 205 (k 4 9 0x3745355b93a129dac6d1a874b) (k 6 13 0x2528dac65f1ac5b96a64a3a8494a66a9c07d175ba6cd71625ab1c529825aabc539ae2c73f3756e304a53255e294a0cfc52b045bb778615ea5236c116e63a2f3f3775e33)))))) (k 6 11 0x9b1ae5333c35cafb198c33d4314f67a6cc629c8f31cd5324cf29d4c1bab733ee6878de21eb718c37b3d367318e67867a6cc62bd09136d7399ed23))))
(br 141
(br 93 (k 4 7 0x28644c246796e8a94e84c9cd7) (br 73 (k 6 9 0x54a86b1a9e2664ea516349ef652e9e44c242254f588b14bd6ecd0b751c66c38b733d872d92714e63d1cb75f84a932bf8ef2719cde9b) (br 103 (k 5 8 0x166a9a6c4dac6a78e6a5063c9d4f4da2c7b2c60e6b726d1949d6649ea709) (br 151 (k 3 6 0x538feb72649aac4d5) (br 169 (k 2 2 0x4d48b) (br 163 (k 5 11 0x42527cc85a53a96b360c5ed0d53d674308d2c54152d668b0b31cd199d88cace12c19167b) (k 6 13 0x8d18431a9c5aac49d891168d751527424a494e808bb3bcca96b30e60a94d9aa2449b5b8b19aa333b09b226768cc249dac684dad664ee667b1625ac588baa7ced4b1ed668b)))))))
(br 145
(br 93 (k 6 14 0x252a8a329a88fa1969b99674528ab9967630735b91a438c1292d58cc74544b74d54b2cd5e96cc55b0b7a4a3a16f455a55f09084a52ada4e869aa324dd294356ed7) (br 73 (br 89 (k 5 7 0x35c63a9457b54cf19a848cd2f8f6435224a5aeb7) (k 6 12 0x18f45c2f8d73b8d62f663adc8d464a9c59ec31e924aad68b06b50e9231dba50eff4b29a88a52408a1d257f6a98f3b056bda6aa196a54a3245c8b31d6f5b)) (br 69 (k 4 9 0x25263902b11628f2fc6b19e474cd58acc89) (br 103 (k 4 5 0x11984d6d1d16628cd74b) (k 6 11 0x294a19ba5983b50c46ace76374af52c8725859adc4bad8d72bc8735859cec9d92c6b3985b9529a9dc6b2844c91eb33dac45a9664c9926a85fa94af21cd5548a5264d546835cbf9da96631be8689)))))
(br 93 (br 157 (br 100 (k 4 7 0x499468750c8ec2449912af1129b) (br 91 (k 5 12 0x3d9aa328994097350ec26396daf4a44254623b15304dda1cdccc8ca5268253d2c8a8f6328e66f) (k 6 13 0x1bb1721c7b0dda0ca53724e54a6a6524ea1a6a8126ac70e62195252d462bd6751c8731c77202bf52d2622a8731a2e2a4f6d5))) (k 5 9 0xb7c5d5322e33ea731262d7a6e5fddc4c66f6312f8ca826eb2253a6f1d17e4dd9e5dd6f27)) (k 5 12 0x358c6c18f64da9631cd59dadc31e7693127a5a1e9bd4d2f0afa58a14d91d4d4f6cf))))))
(br 107
(br 105
(br 128 (k 6 12 0xb508ccfd315a93259adc1ec448bebba9929274939d8bea229ad4c7718d8646d291e4995b85b976dd534a72249785844d154b485158bac4488b716f0b45d62cd) (br 88 (br 136 (k 4 4 0x9dc6d310bba98b729e36dd) (br 132 (k 5 13 0x13d1455690b506929ea627362d7d5bc5720430cb79ea4f1b27b29) (br 152 (k 5 6 0x112a4d4c4ed8491a9648d4b44d1448eea97ac329) (k 6 11 0xad0898dd2422636dd089569ba1ce93450f24aa042694e19a4946c4899a7309b39a361694b46cae3353aada48ad9e94b1331b0b3a2a432f2a69fd5dbb29)))) (k 6 10 0x25d3f374b311b6e966b748cc314e4c8993746e8918da6246e1a40a95131125439a528d8972bcbb264b35e8ad166995b99b09)))
(br 133
(br 140 (k 5 10 0xc125cb5071b49225091b609ba91af429ca160a46b718284a46d5) (br 132 (k 5 8 0x16e619ab4d17a66da45e9875b0bba488330e8694c8c5699a638a1275762649125d86dd) (br 128 (k 6 11 0x4093abb182af14324c939cd76b12d454c9352b1c1129358b3426489528a56091731d622256ac324e94b54304cd10286a947b45973d18a53071ebda2eb7) (k 6 7 0x12ead374aa9ba3569244a843753221b415a4f244b049e8c3264b76e84d976ad4f41dd2661b756329))))
(br 141
(br 97 (k 6 12 0x1125dc444a93a6a9ba2d4d54cc041e529464993fa2a3a899254a52b5765ad1144b04568ea5d92144513091013753d2b56e4f4ad225364243b936bba76b72537d296864450993a6ab1) (br 77 (k 5 10 0x162b310c630334556b1ece6454c62c49d598bb41adc2c4c65b90687) (br 67 (k 2 3 0x7320d53) (br 91 (k 6 11 0x3b9cd4b1428350c848dd255622c2b28f294ac60201bcd8f6276d7094045e95b19509195a52960842922a74048b27532b3) (k 5 9 0x59aa7274d42656719166218c68b0e63192e53906459499a812e4e9bc6359af6332f)))))
(br 145
(br 93 (k 6 12 0x2dc5155a608b144933291732fe8a5bc44143a2d45113053250c6498d2d151491f4ad3751a194ad4c88d50856ae24ed24dd2868615a6e97b515c531286325bc252d) (br 97 (k 6 10 0x1ac4b0fedd4f48926b310b794b043fab65bc444ea76545714c6968ac642dcd61d8b62dcf62635150eb709) (br 73 (k 5 9 0x4a5092dd6c4d519bd9ec869192dcf64d6b7630c7b1af73b2628cd2c6a99a4c98e5795a5894aa3) (k 6 11 0xfe2d8964c51951cec1d96e51d2ca58c65b9466b16e359cc5e8fe98a524a5822fcbd8485fa7b494a5093056e9a8992f6327b04ea6a7b18d665296e83))))
(br 89 (k 6 11 0x30499112b1294bd4bc639326313a329bc84901426b64dc3b54dbb6ad5b4d88ca2ac1182892746a93b0126e4ba6463912a7ac6764a4d54dc9d0ac8b26c1be4e5bcee96c3) (br 97 (br 165 (k 4 6 0x4853140480c645ad16c798f9fa2f43) (br 169 (k 5 9 0x2128b0debb0c1596a2a18b553e6a50d359098f93a7f3b) (k 6 10 0x116c7a2ed5a6c3050145dac1dc8bbba7e5df1e97a2ebb2222d4a580893a7f292748bcdcc75889fca445cdcc7355833b1154fea2b6a6a4064e3044ba6f01a1a135b))) (k 5 10 0x9496ab124e29602988bd90a24224794a50263c4519232991194093a63a8435526c1)))))))
(br 110
(br 97
(br 100
(br 88 (k 4 6 0x4f4711ac949dc888e2bf22289) (k 6 11 0xee7f11e93274948e288a24bb276bf3044ed4b18f338c8bb3fa6a18e4bb135124521859534dc97a1a8c5da961c6469dabc26e86a8d2a3e95e4a569545114c93122298afd3ab7))
(br 96
(br 91 (k 4 8 0x28a32966992c426566972bc4fcbb8c8f295) (k 6 12 0x8ba4c459221bd234d51e15d5745d26ad2323ca54478ee4aa5c44493478d63b92a990469bc5d48d3524d5a4aaeca1929445319186b1de76af086a4c758c8d24ed43b489394932b3))
(br 88
(br 152 (k 4 7 0x1a7491e40bfabd16469da4f29) (br 144 (k 5 8 0x1ce762a673a2d247912756ca49b91e948a511ea6a4e8a4a64e89087a98872de36a2935446534f) (br 136 (k 5 8 0x277510779db4c2fe76c8cd447a968ddb4cd26b4f17f27) (br 160 (k 4 7 0x1492644996e5986a5693329) (k 6 13 0x50cb7b4933455353520215c41112209b4af474e21c4412bd1dce86a4d4b72cd3226ac2e049ac057156ca49ba6a6c501264350c24d702ccab652a6d245291d389854c82de8aa5a1f496155b51)))))
(br 76 (br 128 (k 5 10 0xa8893349450c93524d2220ab44eabc56acca32e6a7aaec5912a5) (br 136 (k 4 7 0xb728e3220e9e9d2245ba367f) (k 6 12 0x15b1968442e7a8ea8a42d1d1239fa873b4bd6b8ca6b510894f4a1ab44ee7e47ad7194d6a2467034913a1c5493b88224c9d568ca2dc8da1b6b4d6334115a2f4ad8c8a5a0a6b29))) (br 132 (br 60 (k 2 2 0x11113a91) (br 56 (k 4 7 0x2464493746cc752a4444a74cd) (k 6 16 0xbab8a949325c95334a3242b8882ad275110379fd234548933c935692e5995e4a8ea54d3724f1b31d4a084ad4453a91))) (br 128 (k 6 16 0x858df495697e4a92e4e9665789d2ccafc49a459146529e45ac934d55a4b946578ad4ec64174935692a8896b4453a45d37625274a54a89) (k 4 10 0x31d3549d66449469d25451b3444a4ea5)))))))
(br 105
(br 88 (k 6 11 0xa9116499462dccf48d6626529539210932944b3527112a79029389dd268a988898885715a1aa234994a951d099948e6a993a4a94eaf) (br 128 (k 4 8 0x6f42d9aad2ecaf08150445234af54adc99) (br 76 (k 4 7 0x1412123e95eb719a3495f294442dcb384a22a5) (k 6 12 0x2fc953344b95ebd21210a5699b29a8929408cd426822dd299887d1a47b204932f632a908f2a4a329caf2cc57b3e122f4a9204934349d8ca442f55e5d9666793a6696f11))))
(br 133 (br 93 (k 5 11 0x15263c2501284b1324509626498f3b3046496260c7420c53a98e6406c727) (br 81 (k 5 8 0x12166a3ab10992c59ab708f4a61252af450a02c719a152918494ac9) (k 6 13 0x4293254942bd19ab11422a4992c47729d9ab716ec108ea4cfa53b2429d26918c6358a539b1ca98e6a1a46cf1625b98e6099e7b17a5b880a42b73259a16e5095acd245276099e83))) (br 141 (k 6 9 0x2a57e5ea942859e9d9262a54a2a56ecd14a5b8bf549330915264841a1e4e50c9396e67a84c92a612bb) (br 93 (br 153 (k 5 10 0x5296f011f4c94646493a40aa663cec5ba3331277272331d) (k 6 12 0x26260a528cd151d45452992146cf146bd295528c96f092a65985babd1d1f509328a540927425352f5192dcc1398c94e98f3b21245cb724e7743)) (k 6 15 0x7b24c66adc8cb3c2ae5998e5b8eea3a5858912a39d8af1fc678aeab96e3ba8c873586099e8b90e6b4ece62f55331cb33d86b2cd0646444c250f4546396eb3458bf2dc871dcc70cd5bacd2723))))))
(br 128
(br 97
(br 95
(br 88 (k 5 8 0x16da293790a2a93cec479524ea6f331a64a56e9ba4f1b) (br 84 (k 5 8 0x28a87b6c4a52fa2a4f3b0caa78b34eccc26e670d166c3912438552252e9ba4f1b) (k 6 15 0x236766da3636d1b4d9a693a245296a5909b34d122cda579276699b69aca42756a224d346c616688aa24b356c6429a93a25312cd5a4cd1b669274d54a6909294a321ec9b4ecd314b1b36d1271)))
(br 77
(k 6 14 0xdb2dca5132549745ad5336ca5bbaae2964e6396f4f08d34d1e4dcb78d8996a98f651524893252c34b508d2447e2d8998da6f0de8f33e4e17437c348f354ee5b93b4b85b25d8eb3)
(br 74
(k 6 15 0x224aeafb1905d9662691e930c6479bc60966db2de8a307022083c91e6f5acdb2dd222dc4eaa6622d2792254aad)
(br 71
(k 6 12 0x1432331b36c8c893d2d0f20c0f85829522832d46f2c48931844a1e731847928d1a69d1763d35294933f849a2527265a6ad)
(br 68
(br 89 (k 6 9 0x4a4733548c919a2a633759c3da2a354733b86f2b86f294fe6793b57c9c8da969882e98d4324e7697) (k 6 9 0x2d26788bc79bc9d90694a6e98b6c1cece2b857aba4e8ba4c36eeeb3aae9b91b434d51ccef6b09395e528da1aa5))
(br 65 (k 5 11 0x264a913a669b7190db46c8db4e85ca5221bd0ba48c18c89d3c94f2cd0b2953230552ad) (br 62 (k 4 8 0x1e46d4a4cf2a45688d25c9d54acca516699) (br 89 (k 6 11 0x1dc4893249d944e9cc4ecb6a58cf2be6e0da999dcaf33e4e4dd730a70f5ba342a4fe6795e938ae24cee63ad45495e5293a49d266f0ee2763297) (br 47 (k 4 6 0x24d291a443926c126267aa499) (br 41 (k 3 5 0x4a47946449b04a9) (br 35 (k 4 9 0x1a44690ebc9e452ca51914ac12a48a94a99) (k 6 11 0x3048dc54cf21651a9633da628e6f5b2324c9537322a3688624c796789360952455326b14a6099e30499454cf3585c4a47910e625488d24d828a99e5288c94a3222e93274d2124391a5624c9522f))))))))))))
(br 109
(br 102 (br 89 (k 6 11 0x8c9139f26caf0a553a6ea38c13556f3b28e4ecaf5396f952a654d659de045288d294b7a2ddc3b8aea390d3554e5bdb45b9ab31) (br 83 (k 4 7 0xa1112548f252ab48c952b70eac7) (k 6 11 0x284a3679171dc534993a31cb735ab42dc935698e830a321c8b2bd5a2b48d5498289024d9e4495ea907749b4d5a6098e8f182409525298e21cb725254a04d52955a9b))) (br 152 (k 6 13 0x2523c95244ab49d4b456ada969a42255a50982731aa639767d15233cb731d36871693c91294952a50d33053799a766aa52af) (br 157 (k 6 13 0xd55d8a95f983451453044ca92d557db42529b6095255176609a45d8ad26d7e50836a84ad609cc224b32a4a122d767d1825da1c26d7e5b9aa60a444e9292a57e5b982a5) (k 6 13 0xb7304c7152a4a52bf0bb4c912a1182594a72ccb72ec2b59e5b966d33568a2aaa1c5d3514b411134d13560d7f4f99ad62948cb04d33554fa58679aa5d9dc8927e3ba548f26c67942529aa49a9e16af))))
(br 133
(br 80 (k 3 6 0x57a4ecf354c7152cd) (br 77 (k 5 9 0xb1304b52bcb72ec4ecaf53a4ed515e25254a32ad668a9ca4892a64ecf19ac7) (k 6 14 0x5f53569946cf24c99354c119e60976a70ad679ab271833b19e519769d8ad63a944a5192a54e152ad518ad3546d14ecf698a93e8c1204a9418872048d24ca514658b5512cd)))
(br 105 (br 91 (k 5 12 0x7b33c2ce3645829a926aa66b39d90646454a328acec8b5397ecd4c4af) (br 103 (k 5 12 0x2cc5892759a6c5051751c58a6d5b16d531269394f1b5694744566cd26a1674745e96af) (k 6 11 0x12e9b2645790258898b556a5d86aa4e5cd5e4dced335f9322c4bb14e3c90229d62cd266a6930a2da4a954cad58a626693317))) (br 141 (br 93 (k 4 7 0x5ba6e5297f3b0c72d487678a59d96f27) (br 77 (k 6 9 0x2dd430c74996e2242ce96c3ca4a967c9c2c526464a9304c724e3b98eb367841ca589525195bb346090e528a6b056e232b76689321cb74cd7f3b) (k 5 10 0x2e69ba464ecf2fcc14ecd5127464a94992f5288c9532758c7367919233bf183a53556ecd))) (k 6 16 0xa53342ddab3b1ab5319b2f0978894a4a927676a55f89da954b5793b52e6263821c934dcec45d294dcc5aa2fcc70a72cc7b9db564e304c75b93b49ca5a1aeccf))))))
(br 95
(br 97
(br 88 (br 86 (k 5 8 0x29452a248d9a49b8ca4793a8dc2455c87a49239bca45b537294e222d2b31) (k 6 12 0x5052128a46e124765264857af54d8889da470950446e9a4791a96c8423d1a4ec452b4913b51511a4a8264a536111250e12a8ac2a0a533d09b99887a2e464de762233322d234ed2b31)) (br 84 (br 78 (k 5 10 0x690c3710ad388c329605411234ee53310fe87a37093243e92a1c47d256621f4958ca1b11) (k 6 14 0x8487687cecdb15a25531889926522353052a24431842d389062c6832b8cd1dca44a95a329292929bada9396d8cc45131b1114a5130d06544856a624907c650ee52869ac5151b8ca1aa0a6275)) (br 100 (k 6 11 0x136add0c45b172312e8bcec36d1e9492924a3686a942b90d52a741f4954b9368a848836cec768d936951f50d4eadc8a93b4493aaf) (k 6 10 0x13693a2494c3452a545e92a4e99b1913a668d3528899e8db1133b98857af4cd244ca14a89454932752a22c448d235cec49d131b27723568891133d4c519166252c1ced1b44a46ad334e309))))
(br 105
(br 88 (k 6 10 0x472bc9b53c8dc24a4a9a9689d474bd4b4e253cc491a1248e633d131a494949c36cc5125485ba5f1b84a544ecbb56d2946e12424d2939094a48116f1b2ed4aad) (k 6 14 0x3ecc50d1b7190895291a5b89348d172dd5a6685794a891a57a15a538aa3e93648b54b7294cd2f503090893d894a2289434955291a5b838906ada257aa9))
(br 109
(br 132 (k 6 10 0x8ca4c24f9349d6da32b6b31312a6b77314968d73498a8d255b59cec9ea928c88950d0ca49429494d5b4b798a3323) (br 142 (k 5 9 0x50d614a50d091d44a6aa5925bcc54115319041a6f4348e32464a9a0a52c1) (br 147 (k 6 15 0x5092a60a1b114842cd315089522499ab6a1a6cad2bc8760c644c5114494b794a44e94a26f3122452ac2a8a550da9a768db0629b3144519999333190646529a1b248c856967534ce62a9) (br 152 (k 6 10 0x26ca4a8e8b94f3b0ee5293bc9acc64953732dea289b1ce6e5156f5794b3309b6492960a22304ad2866a4fc434b5332cd53530e24894a87a5b23) (k 6 11 0x48ccdccc4a686b984dd6660c4543536665249d3252991d1426d92549371129ba6c87608369129b48cec609525153b64a52a5)))))
(br 141 (br 93 (k 4 7 0x529aa29d0f3b49d092132f) (br 77 (k 6 10 0x50a1264962930934cc7e24cb350e8ec789619c473249337852a4d3343cec648a184a8a66919284952ce76b7) (k 6 10 0x22349224a94a41186e378f653e5e1ece60e2549621f49d4aadc939dc242956e254939daa7271265296ecd))) (br 145 (br 93 (k 5 9 0x26e5089aaf4242a53188a522a612a50af2862294a62235432a6128eac4324b18495ed5) (k 6 9 0x284b711184942bd0a14c4ad1526984a3ab1126277114a46396f093d9112a496a5152474cd0f6af64888a24a1245aa1cd6e324849ed4aa3)) (k 6 13 0x11963ced2f23227552b715e8ea4e09b98ac4d5262a52331d8b91d9791912643d2443d6c1269b49ca95889b64909284c131c812a54a950f68b9926acdc298e651a9e7622f3b24e86bb))))))
(br 100 (k 0 0 0x0) (br 83 (k 4 6 0x19a93aa4c118e509323552954982b3) (br 80 (k 5 7 0x305632cc6d98236d66cd29459952286a3acd332ee3327) (br 86 (k 6 9 0x112c331cd512ecd58d27176504a1ca5236189399b190cd8c8f3412fe9bca5b64a54ac112266a8a93902a09414a582a9) (br 96 (k 6 13 0x30d1d334db1b6a3a6c94846c64911e4a94a4db389271871d2bd2a93094c9c371dc97618db24d3624d228e99a335116aa24bb) (k 6 13 0x24ec334c4a56e61b34a51aa52a6491ad6a384bb0d272dcbb15ed5236cd34e2244499294d34894f5151da0a52a9))))))))))))
(br 133
(br 128
(br 107
(br 82
(br 97 (k 5 9 0x578d93a55cec948778dd244992763a764ed5c1dc934c96255d132d1824993a27512cb) (br 73 (k 6 11 0x2250f4d44798f210ab9dace87a5ea7a87290894e65e9ac5cb996753c639564e9137368cb6d8f0ac98c1274c72aeb727) (br 65 (k 5 13 0x35265022ad42bb04eb2d322d8cb40942b5244d133496adc29e1a2b91ec12528ba4eaf) (br 161 (k 5 10 0x12e57982cb2dc8b13a8daec18d966696e5daac4d94e5796e559163316e5a91b5d95653) (k 6 13 0x69214a7a92a110260912cb0609129ed4d961d8cb298ab25f765855552583d192d2bd4915593d4f162ac8ba785db1c5a95e8112a53aaee663)))))
(br 91 (k 5 9 0x1574b4345a645d075b0e6299064352661b041cc8524d3a4c962a4942dd) (br 97 (k 5 11 0x129498934b6fab5a6ab1049b7562bb3541272d4ed6265b049f13212c6f448cb4b582b5) (br 106 (k 6 8 0x9cc650d25e9dc6d0f17663840ce59a3ea1b210b1564b5ad98224c8b1dd5f290509cc9354d9356d8327) (br 85 (k 5 8 0x34c8319a68d346596a50a245aa5c46d3a2858e6999a5d962dd) (k 6 11 0x9cc85274b5290e657b04b534493a5aa293a15e8925cdd9488f608973058e49da29306990a361269acecaf8ba4ebb0e640a9a6e868a4d352d6b646d2ed3))))))
(br 101
(br 97
(br 84 (k 5 7 0x2c8fa86a5c4a4ae8c93b571568da1b171826791327) (k 6 13 0x613991e774b95e1053a4da9452ab426d4a56ad446cab1c8abb691e4e8b559c9d23eae32a2445c97a18d62ca1a49d0db6b062b4ca2bc47a949e1945923eaec1))
(br 109
(k 5 10 0x12d0994a68aa7a944b52966ab4a719a9aaa466b1c90a5a949214cc9d4a69eaf)
(br 103
(k 6 10 0x242a9a368ba9e4bd4f286b7aaf175790e22ea54dd1421e6359ec62730d2acbdacf63418a10a7a96729ab04b52a6a727)
(br 79
(k 5 11 0x2e90237b346e91260c9caf0f247902539125493a49d766388328d5ea5)
(br 76
(br 87 (k 4 8 0x22e31a8651b26a53054d) (br 147 (k 6 14 0x14f56c15a73539760cc4b4d8ee0cd1e2190d23c5dd8cc62ec8f1dd062d4a11e4c149a94529ba7d2664990687) (k 6 14 0x13dcf90e4d8dd3055b9d8c1ca94d304a1a6625c8629cc651cef1618d8354c8328f0226651e8dbd5bd5522e87ceeee515496e5a95e589b690d366a3c6ec628b334a521306b243d215fe9ea5)))
(br 73
(br 147 (k 5 7 0x56912689522b726a50d24e4794a4a95290d1ad9ac1) (k 6 15 0x45c548d294a822831b14ec48d2a0aad29276762a4d1c094154d61516da4eec643c9d1134510f51e771b4a6b2242616cd7fa7a94449524e95359c871831729c975598ecd))
(br 70
(k 6 12 0x59c4ee2e9b22e318ba25d02cd22eaf14f2b6a7c9ccda989398f6e18c97d187d434a1bd9335cd6310d431cc83b38bb29cee2ec9d224a92bd273362ea5)
(br 67 (k 5 11 0xcd183272bc304b2308e21654268a9218471306522b4c1284a33c88f28512a5) (br 82 (br 147 (k 6 11 0x4bd6703355abe4796d53cc7532ce224bb23ea68318564eaaa7ccc639765794e3b8794e48939866a98ab4189d224c773) (br 167 (k 4 8 0x99a4297985b30a7559477f334af) (br 102 (k 3 5 0x57984a727489) (br 87 (k 3 6 0x4cd355cd214a52d) (br 172 (k 5 10 0x27b1b55d51236a0a7b454348ba7686aaf394d49da6a99c8529) (k 6 12 0x484419478b2c25688c608dc44a5a94a927324294a6c4d899c5d47558afd4d4318d4e4b89751cec9de044e52f29e369693d9490f4cca39dddc44a92a2db49496751e7763)))))) (k 5 7 0x147236a9a671712e60b346e91226d832722e97a9e9392eaf))))))))))
(br 83
(br 179 (k 6 11 0x55c774b427eab17c736098e3ea4c3b9261cd331829fa4e4ea7a9413294b04812d4b72ec9d52cec25ce62a519232d52dd2624d061273b253654b4a1558b72acb1699b6cd) (br 167 (k 6 11 0x5a943285826a9a73b0fa4cd0f4652fab87d555439d844983294bd21b28b150b34508ee305269fc9c4a59e669824993249d62529b6af) (k 6 10 0x12d2859a33cafddc9aa7290a33574bd5f45165668994654757d64285825d9aa0da20c855f574b76695f3b)))
(br 77
(br 161 (k 6 12 0x4cd2922e5b98245d76304b76d9aa6ed142dd5799a1e4e6428d8939492945eca5b65acd0a16096a5b9ba5d88d95f171dda26acec24dbac3) (br 93 (k 0 0 0x0) (br 185 (k 5 11 0xa139aae31cb7498cf41c9c9ca82cd4ecc315b33cdd93a7699a6a878dd8c8cf19e42c9e374f) (br 191 (k 5 10 0x13ec1aa651cec57d26c1c9c8bb0c57a92ab93b49d4955e662bf33c194661aa74f) (br 197 (k 5 8 0xcf27294b3449a5aabc9d3b30c87a664cd5760e428d957939874f) (br 203 (k 4 7 0xcd56454d2641c9c9aa668793393a374f292c3) (br 209 (k 5 8 0x24e9d947af30c619dc93a3c46d4247a1aa3a4f4f) (k 6 15 0xc12c6c9aa6cd2a658d2654e5aabc9c5a9a260cec47a1a6ea3624e4e8bb0c33e4e8c92743d1946ec62994939883d993f1dcdb499469d957526665253ba99494ed874f))))))))
(k 6 12 0x2ecb53045d9aaaf344dd0ee5b9a26eb3433cee238aeaba2e5b9bac3127a78268d2add5c53e528ca3646eb649d2487cb58630cd113f93d3ca157a3d3b)))))
(br 134
(br 107 (k 6 13 0x3745794e5a8791262d8d257ce42d8d257ca54a1e52929d3e1264adcd8348d6e24d2d6189ca429494ea565b042bd51949591a4af4bd2928f419094b45d234852f51d4196a36d1) (br 101 (br 97 (k 4 6 0xb3a4e8bb0460a42c9282a9) (br 102 (k 5 10 0x4753912760ca5212b250d2f9492d45d1b4851d56682d12529ca5e8bc641fd82db) (k 6 12 0x1212a49ca42c924291c6499a8a9c8db266321833952592312bc99eb88cf8c9933368a42233334e6531d0d14c8f2548992a582648cf56c65cc2aa3739e951adb05219c857ec6919a73d54d514ce5327))) (br 104 (br 142 (k 6 11 0x50c9ea4e50eae9b16e27e93a1d95811a653c4ccd35b98e64d952613f49d5e86c0a9c41883a19362954eaf) (k 6 11 0x50c46d294d8ef4f1194a543ac9334bc2ae7ea591999a5f572869ea715723c9ba788cd3d594b54eaf27e9097928e97c854da792d2be5225ea3c853d12657ca52d2ae55e52a8d6d4f27)) (k 6 12 0x13394a4e9b090a8536949522bc95090c9eb69b60ab44a6ca282c148545aba92508cd30d29282a928ac156d0c252c949899a4294b04a942a925294293866a8a57aa4a525a57b055aa7))))
(br 150
(k 0 0 0x0)
(br 107
(br 140 (br 104 (k 4 8 0xc746d291028d95642942204856ac54c1) (br 80 (k 6 11 0x14f1354be2a4bf269312f8aa0c29d4932e2ac9d0c5e93e55a24a1907771264fa5c2aebd6395618ebd2dd7612f5eb1d9723) (br 132 (k 6 11 0x184c79ca7a38d449cd844ca8a9ac85411ba4e4d544a0445426907235e84bd235e93263aaca7275ba91) (br 72 (k 4 9 0xa2a372337456936419325a95e5396ec1) (k 6 13 0xc313946ccdb0aa290da4a2a365b64323145408bd38945a0aa2dd15a4c96a24649a2427e86418c74a526a72ec5391e94abcb508d25e8a514af0cb02ad5e849a9caf2d5aa1269b29d6ec1))))) (k 5 9 0xc72ecc32dca09231b4744494324d62acca415abd1d4992c4b794aa2c1))
(br 104
(br 140 (br 102 (k 5 12 0x9b2bc29e94a4ca12bd3621d174a59632c49997292854eab08745d963bdbc5b9971b15624d4ec7) (br 142 (k 5 7 0xaf27f431ba6793fa1a6c50d263b95ea74249498ecb) (k 6 12 0x2dcbb31ca1b2c1599992669d9ca15385a8a1608c6304e6c19469ba786e91760a6e8622e84aad973b26aa1ade149a7a6e5228f4f45d1e538ab4a596af))) (k 6 8 0x46d2929e6593b246871d1962dcc78e8c92a5652265250e5f090d34cd4e31d1b247296592946e9f27))
(br 140 (br 101 (br 80 (k 6 11 0xc925c2f4a72b52e3da2a6788791c248b93e51509585b6af2f648c9763a2e24653aad3e48d1b31db6cd) (br 96 (k 6 9 0xc3334a7a7655d9a8e9866b23a538af4b8cd4768e51db60becb95745205618bd0c45d86273176163a8f) (br 84 (k 5 8 0x12928a5591e94884a752928d44679bb4115e8e93681) (k 6 12 0xad23ccd2f42b4dd2d4c219a8eaf4e2104712b51d334b5376822acc323cbd2d642991091a57a5aa045397a5aa3a2432333d1557828d456148586c9)))) (br 83 (k 6 13 0x304ad334c7212c90558b2b98fa9334ece2dcc92ee873b5242dd9a6997663a1433cfaadaf2359dc8490ebd) (k 6 12 0xc34242428db0c7320ecebc9092a4fa4785b99e84946549f4c123e9e9b0c96191d25ccf28d222f4bb84957669655cc649773b5245595a5d986102c1424995ba4c694d861a14932f49ec251f43))) (br 96 (k 4 7 0x265592a45389b478cb5153ba1ca44db2551) (k 6 11 0x286a7922a0850b2d4f938991e471244a98e828d42cb53d439782895238d0653090c32ed3653a86b10912853242ac224f611c497a4ea12c28ee0551848a1ab3612c652c9))))))))
(br 135
(br 128
(br 109
(br 102 (k 6 10 0x2a45b92ea3acca159c5696f4f0894d9414b51a276a3ca52d46d3345d52cb13b4d8e2468a95b91f37) (br 97 (k 5 7 0x26d3b24cb3a6eb31aa2751b54afc46d63b3a9e52d3b4baaecb) (k 6 11 0x14f55a6e94b04d325a8ba42948508d2bf2b4b32dcc19da94409224489b54824d36ad1066525475609aa16e9b136bf4392d55c7b625411669f2534b4ed4b31)))
(br 141
(br 107 (k 5 10 0x15b29c4ecc326c63559ab6d15b4dc53ced6661adc6193b5ba2f4316b5590e8b87b5b8b12d586d3) (br 97 (k 5 8 0x96a228f4dc9b18e9bacc59eda69a6e5b89b54afcb389bbb8aec3959093a1ced214be2ecb) (br 102 (k 6 15 0x9f2dc9bb3c4dd9e9d93e2a5295bacc638b31ac775b91e5397eb3a6e7b20c2253b484a7ca536931432de9226c632dd43564f23495b59e521bd52ab16e2dd666e92967b4c4862e2ae5e34d3ecb) (k 6 11 0x4dcb32d4d3156bf32c4a5825fadc25aa926549b68cbaf953a1855b2cb12cd372dcc59669bafcc19d8bf31c9db2e9ea5))))
(br 105
(br 153 (k 5 9 0x12d4f17c65cec9d997271aa7d17e8725253d4356cb355a6c5f91eb3a86c3) (br 169 (k 5 7 0x93acc4dafc5893b29d665fb345fa86c30dd589665a986d7) (k 6 12 0x59afc4d966c5881b9b5ccb129bd8ee4fd3c2ad3b32d9a2f6c7ad68b966ab33d3622eab24cb76b88f35d874326248947939ae2acb327c45b1e5997eb7356775b)))
(br 101
(br 103 (k 5 9 0x28b4310d51686a51595e4a9a1c9c4bd6b58d2755a5239a1ac3) (br 97 (br 153 (k 5 9 0x27e8a47a5286c9c9391c5719d6e5114ee8ab7a1b17) (k 6 14 0x12724298adf1753d774bc35e2c90a5e4be87830ae35926c196f436877b13a39a1b732ce49dafa1daca1a4eabd8c14a60b5d5745ede27529c19273b)) (br 79 (k 4 7 0x2a4298c641a6c869024793a5998ea5) (br 76 (k 5 8 0x45e76aca9ea522e4bc4e9033b152ab45d4b27156d7) (br 73 (k 4 6 0x8b94e63a6c97a2e4bd41a18ab4a49d9da94d7) (k 6 12 0x31ca799a767b152506b31724e45c9749c529f55249d433f88ba8e6391729cc751cf656e83332ca45e83434d8a199a636baac4ecf68b8b350cbbd2d6353c8b9673b1672713320e2e9b35d568d))))))
(br 97 (br 161 (k 5 7 0xb2a6c8b09335e5f4955c498d624d373b08f599af2d) (br 165 (k 4 6 0x4dd6759a9f11166a79835bdaf3b) (k 6 11 0x11126c2c69b5ae233753d8f222b5dcc9bcb4b5a4c5592e29299d553162cd1aa74f5f87f15c9360d6f5cc94951b78aec1e2dae24e2adaf7f1ae6adcd662a5511ae1b567831ae59dbe6f3b))) (k 5 12 0xab5154b2529b56413654a977359d5150e8e26d4bafcc456ca0a62a2cde23270d5b98b749eb73b))))))
(br 134 (br 78 (k 5 8 0x13d4cc490cb988c248974990a8ab669b2d5717e59c8d5329) (br 103 (k 6 13 0x5652346d2926250c8452b241934336d2398b0429c89374b3949924cd2954d23688cb48cd390c9c252c16596623691b2da31d18264b348712960912599bac3) (k 6 13 0x1991ec9111d334c36595a5fd044c596c90b349896c8c5fa6edb55c9399a61a46ad9aecb60a4232d9268ca494a5aa48ab1369f0c155992afa5e26d3f43658c96988ea93474ce36a7))) (br 110 (br 155 (k 6 10 0x4768e4452967b06a99112a3291538aa53492f5873316f5f8b1275664dcec30d9e538cf426865acc345e66274a79db2c152b350d9e58986424c19ea671b) (br 161 (k 4 7 0x4ec24c10a74ce8a4eca1325094eac331) (k 6 10 0x4eda691ac4ac942c919691b05511968db4446d179da3a938c9346530919e49abe5368e4f4cf19f336585eb2e7629e65ccc9498f3b6185257b94ceda619268ca45f9296bac465b3e4731))) (br 107 (k 6 14 0x12144676a1b0c60c6c18e619572313da2ac2d35894e4445897f5255b569128898268c8c9daced318288b2e520895899694a4288b0cd125247b4e2b31) (k 6 10 0x222cf2874757d3b04d99aab8a899c554a13e4ee6697966ab5392d4f49ed0cb0a531d4248e9034b67b2c55ade47a8a2ad4599a522acadca676d30b32fd1d588a1afeb323acb21d9f23)))))
(br 145
(br 139
(br 134 (k 6 16 0x52898d0d5e4c4c1465ae61aec988ab324a51ecc346cbb32c9d13a8cc46fe2624eb2ee64c461c64bbad8d13366f331a228a96a4eaf222a9b0d96cf) (br 140 (br 103 (k 4 7 0x26ed10ab27d372355e30586cb) (k 6 13 0x2fd37186cb142d70dda193d9b8b2a7b372869ea0cdd6b8d72bd962fd3732eb62a260b5d86bb1564186923526698a9618f66d8624896693e4c9929d156c32bd965d8cb2ee6f33)) (br 158 (k 5 8 0x4ace5624ecc435d4398b446b9395bd274ce62ac9a2dd) (br 107 (k 6 12 0xd328a6aaa66594d515354ecb7adaec234b75da6b3728e49d0c5d95969d895d6b6b98accc5554e5113466e4e45dcc687510b1989ba9d0cb2f61260a22908b1d567315) (k 5 8 0x88b0cab1763b90619e5dcdcd368cc4589372ed1550dbabf05db46624c49da1a2acb)))))
(br 134 (k 5 11 0x12730d1d1865da3b33032e8aa6c44a5999ae8ea74569214756668b3c609a33d) (br 150 (k 0 0 0x0) (br 140 (br 107 (k 5 9 0x65a842dd42688d52de8ebb0ab32cbb5092230ccb2ed8268c54609a329) (k 6 10 0x4a515344cf3741ab29498a132d3a3462a67b342ed7e0b5aeae32765a1c30566a18c144521659294f5155fb0c2cca10c950ad2cb8a9a22fd4f4dcb33468e24e61b2d9f09)) (k 6 13 0xd10d1604b1529866bca416f6d50cbba38a1d2450d541136da4c45794e4c18aa7a272afa4f11292679865dc2467a67216e8c14849eb5d9633c892c4bb28eada7a5db5da337)))))
(br 147
(br 141
(br 134
(br 128 (br 150 (k 4 7 0x51ef2992258928a5aaa46396b39) (br 158 (k 4 7 0xbf8ba5ea151c54d94548ca539a6cb) (br 66 (k 0 0 0x0) (br 136 (k 5 10 0x2b29933c69224ccaa45387b6bd9960ef613e61d6ccf2e777a28b330d8e29d4f5a9a739) (k 6 10 0x5654314f2eaae997a2dcd8f9ca8415b509a7391dee6d5d54266b2bc953652b2678a5548aca8f9929c6534e72cb))))) (k 6 9 0x4fe7b19142bb0cb64b3c465425a922a927232d9e142a3a5b396c576c128ed1048d2d66d1b06a98a2945c68b35ad6d76514b5594a2a7f8d60d792b6a7d1d9f11))
(br 128
(br 101
(br 103 (k 4 8 0x54d158d16c7f06e368b65056aa516a87286c3) (br 97 (k 4 6 0x5ec566b7451525fa4c2b582549fcb5) (br 79 (k 3 4 0x10ec12cc3698ea5) (br 85 (k 6 14 0xb1dec7f514b331c51dba60b5e4a52d52d47c2896a9e69ada872b26bd1da7ad9478ad4c538aead83fd0e8f770ae35a8e515734f6b71710e2b85721d4e3f83fd0e8f3b07fa992659ac72f) (k 4 6 0x99369415a8bf63a4c24e8a5a98e87)))))
(br 150
(k 6 9 0x50cb364c67ce4c49855dccf94e344e54152979b6ad452d47506f2c49475054f9494154d5d9cb1c94abeb08afd6ece50d2953ea745)
(br 136
(br 167 (k 5 7 0x1568314756d564fd4c4d915a9b66c9ac6932b64999ec3) (br 155 (k 6 13 0x18ebed3acc59dac31b36b71673b2ecb98a631b665b99ecdaad831569dd8c5babe4fa0c4eef6b3ae2c3) (br 173 (k 6 12 0x2d46696b57c449a3535991923d4245cc35f8aca64894a5af451562391e6b8935fabe6996b474bc2755dbd95da296b3928b4b) (k 6 10 0x30c4e545aa8cd356cba4633732aa30d63bfaf234d8320d63c58acd56e6b68c14fcdd8cb5cb1aa629c7f65d662cd2629c6b24da62767f24d8767))))
(br 157
(br 155 (k 5 8 0x2839922561283792831930a60b3252a82a2abb59) (br 161 (k 5 8 0x4cb04dd1223fc545dd67599828a94730dba6d2bb8b) (br 107 (k 5 10 0x2fef69facd8334cc316669aa64cd9cc1dcc51ca72ed678b) (k 6 12 0x19a52a9c2f10c6b1fcbb0aca53555b53d4648ca84da5ed6d22b73466bebf2f629d83b9e2c498a5334d52ed661662dd1542926a7699862ccd330c61a335f62d7f67))))
(br 80
(br 192 (k 5 10 0xdd609769927a691e4a9454609765f9ae2cdaa67c6458e7a4695abe9bb39) (br 199 (k 5 14 0x12f57d5308e6099a5d94a24f2e418ef435fc8f59ca1a32d72c6a9ae74f) (br 206 (k 5 9 0x2cb592a420c575596e57d1752ce45596e9f99f19454418af3d) (br 213 (k 5 8 0x2b2c49524cd04b2aba3368319166a19073d049906cd296f62956b39) (br 220 (k 6 12 0x2e6a99167350c609ae4dd8e5a96e8313d4657e3b90647ace53a8693136ac8aa348e624d47668b7488419335352acc6796e6b94abb) (br 227 (k 5 13 0x4fa2f5b53d363b91e53a4c8ba8f430cd55a0cbb2be97a8e5b94ab3) (br 93 (k 4 6 0x26ea1b3cb735c9e9baa5) (k 6 11 0x67a8e5596e45d0c2fd56459cc30556539ae6396a5ba0c60cb5a2f7354d36b3852ce4894657e2dccfa194e930de136a19bd9e9793ea38c698ecd0c7669f44fa45262456e2a7392654ab3))))))))
(br 73 (br 192 (k 5 10 0xa7139618fa4db2ec5afeb3162bf14e4e53d5997f73) (br 199 (k 5 8 0x9ccfd1512f17c775fd67731855994a8ad9c8aae74f) (br 206 (k 5 9 0x11532e35716bfa86b31069b29c61afc456ea4bd1727ca541abf73) (br 213 (k 5 8 0xafaa6b359d4f29c54d66bf1432fe8250e329e89edec52ad67373) (br 220 (k 5 9 0x5544e53d4a6b6b329c619676718659d0cb38b733d2f59a8773) (k 6 11 0x8f147a1a6c3b99354ececbb16bfa86b3147a1a9c3591e2459762d7f59afc2ac9b5393f2334145452ce53d599532dd17a1939167595e57f73)))))) (k 5 9 0x695815d54b0dd94a338d16e679aa2fd363e9ae2872966dec244d73356641aa6c7)))))))
(br 140 (br 103 (k 4 8 0x1365a90e50d86cb2b69b8e6a199688922d1) (br 138 (k 6 11 0x344c930c68b344c942649a26d0c3659666e9ae6886bb0499324d1d889b35c8730f3e7f0a14ed7e689ba910cb498a3aacb759986c7) (k 6 11 0x3746d9969d8b31b743a38d72fcddb2947ada9cad9829f9a29314560a7e21d0930eb6bb0d3616229d95b2a566445824ecbd445ba305ae4ecdd68866b04b33759729))) (k 6 13 0x454c34ec679a284a822ab1147484af3418a8a90a11c541344da2f4cb3f9172fd8e4ecbd48c242c57a50cd7514c79d94531d97291823899254962274bb514c72c4c1508c165ce67add))))
(br 109
(k 5 10 0x9995b2b6bb8c93abf119a189b1ec50ccf8ca6293226664eb2d15)
(br 101
(br 157
(k 5 8 0x50c8aa4c456ab33266239535b55955515530a95597f5b24d87010c15598e4e8c18097719)
(br 169
(k 6 10 0x404c595151511adaae3450157da32d75b98ccd4b0cf1563989d49a94cd126c380901425af43262a8a724c4c1294c3808c95d8654cd9f0d)
(br 165
(k 6 14 0x13d565562e2d4a434355489177594d355e86add653da28c133c89624a0d66c22958f01202514af424c36797621261b3d3a186cf2eec263c64546665d9454f6030d)
(br 105
(k 4 6 0x4c49d35c98c05191930d)
(br 173 (k 6 13 0x63cc4c598e18711a2c649e98ec5a8b012a2a2a9b0d21a4051942490a139d119bea1bab28f575589f5dd674bc8a97a678cf8640547454bbcd861c04bb2d893c397f43) (br 181 (k 5 11 0x67b067288c35212ef3119f1915197959c4c045dc934c6024e9766489b2bd9e5ea2b43) (br 185 (k 6 12 0x12667a62ab1014c4b567a8f610b567c34294818091924c2ac9faaa8eabc07162a298b0499324d14449d4061a304a524d152f58f33) (br 97 (k 4 9 0x9345454b3c5fcbf80a628c8bf86ccd5721b5f) (br 161 (br 95 (k 3 4 0x127332ed15) (br 195 (k 4 6 0x6cd9b6aca39ab08d9eab19ed58cc93) (k 6 14 0x8ca1a936cc5958b9998bbf90db3867a8e4331733456ae203474cc80a4c6252f1c8caa0acacf2fb1555ef635d7f4c55759c80c3756ab0cf276caa3a2a5de6c28e35aac83809765b))) (k 6 9 0x31c64afc98a1aab2029894555551192bf86d9c4c55512667c350155b46cbd1c24d8d2761a6497b5f))))))))))
(br 105 (k 5 8 0x4dc05191a264c3426d5e9d97add1aa4d976a1901a99199dafc4c5622c4b728a90b753180a2ad7) (br 157 (k 5 9 0x186559431aac36b8be30cee58d5330d7f010dd30d4335d77190ad9aabf0a95fb0c7780a3333) (k 6 12 0x11555c86d945150d6e8d52ada280d0c2bc6b14abd26dba1065babc9326e02c308895eabc053d50ca29ab194344350142926508c1d955ece91943622bb99afcd7))))))
(br 141
(br 128
(br 107
(br 105 (k 6 14 0x204b390f4722242868ac4dd274cd2d4cba3aac4fd6b4f17e5aa424cc5c53d175896a65a7c62c57266764293b45e2296adc5896ac3) (br 140 (k 6 13 0x132b31672f2c64dd6765c53a232f0d19b82bb3d1d662c72f53d7741a86ab21ca1b060deb39da5e65a7c6e8c12649d2856629d365dadc9ba9ec3) (br 91 (k 6 12 0x2e629d36459cc88a5a50936832774317b5b5635165e4fe76a199761561345c366c5b6929ca52bfa38516924ca737b9bacc4bd3f418b9cbd3f39a6ea1aec4bd3788a5ac3) (br 161 (k 5 11 0xb31cc8322ccb28e23865d1d36ab2db5315658d3d3f12127d9717276a7a5a9ba92c3) (k 6 13 0x5a65f491495852f598e6a9d1d0d2934525f4109f59cfca4a9ea3cb4a993727ce651d3756c7f5990661861ceca3cb6da4e56d4b529cb96d4ecc345f129b)))))
(br 97
(br 101 (k 6 11 0x1874853b5bc3ba762ba9f7712e672be8ca1c56d331fca90ee4715267af90f6729eb386e2385494b6711ebe8c90f2f2bea194357d824ed5317) (br 89 (k 6 14 0xa2b16b1d24a2aeeacce54163c565639ce04acc853328ab1cb450d33b3cec2336b2dcdbb1ab22dd19564db88a5a5bc439dcdc58d262189da8b4954d5f556660ee88d1577cbade9bab72f) (br 95 (k 5 10 0x49d24b6c4411ece9baf33b4b4529a4449c422e931dc6928ab69a7112c91eb11112c911aaa1aa9) (k 6 10 0x12d1434b53b56cdca7a6e53c8731d17498d321cc74de5a88a3c88a7618e5bcb4934ed5aa189dab66e0939dd0d5b4462e9b))))
(br 102
(br 105
(k 6 15 0x28a90ce533197294b5815b4a1ae665cec2c4a788a7665ddd6f0b35b8b36d95628635d1d636710a266b32c5398887726e765fcfc5599651c81588a75b97f4f17f17)
(br 101
(k 6 11 0x26ca94bc54c5c8711a8ba5e5257b50ca1d1d174da324cd52ab0c1454975598e59a7c46a32514494cd52db)
(br 109
(k 5 10 0x63a0c892865698e8f29c57ece292b1a77191c66e5dd634ee862456e4ed7717d52b3)
(br 89
(br 157 (k 6 11 0xa394eb19191c4daafaa7671192dca953b7eb7dcc5b952ac89f2de3337121a3abf432ee1dca7b3aff33) (br 177 (k 5 8 0x28696a674759c8ca8633d6f4cebea39435dd57372332f) (k 6 9 0x14750d37286b6b027316e678b733ce78b16e4b92d5b543a39479ba6c46622968a9466db77093afada24e8650cc62ac9333e32222a48ee49b16913056f59)))
(br 73 (k 5 9 0x5f94eb72a45b94ea18a721ab731e9e2c6b6d6ca72c6a997e55d3d43a394356e2e9b) (br 69 (k 4 5 0x20c8f28627ce63194f54d069b) (br 65 (k 4 5 0x2dd6b54c4d952a196eab) (br 61 (k 5 8 0x21d3b1cd5329c8f1565b9331deb653a6c4d911565494b66737) (br 49 (k 4 6 0x12d2155a68a6ca18eea7) (br 57 (k 5 9 0xa719e204a55694e4f89f33cde2673b4452d5b8ab2dd7e9b) (k 6 12 0x4b0cd3b51d172dcbaaac4789f28eb5aac88c5d3b4d8a7aeeab27cb745d3b35847330ab4eca733d362871733cd65315b18e53a2e534d89b29e8753)))))))))))
(br 82
(br 167 (k 5 7 0x2f36d2a4b750c5596e9b8935f854afdb64cd432a5973b) (br 172 (k 5 9 0x65aee4da835f22294932a4adc65a934316750dbf506be1979ba39679fa6f3b) (br 177 (k 5 7 0x524b75b465d7cafa2f431376898251d7f57d375f9973b) (br 182 (k 5 10 0x14955547505174f53f4842a5972f1361128d1c48ba8e9b16aa9659820b72cd244da2459aa57f3b) (br 187 (k 5 7 0xa132c50dec8ba7f4314326da26095f2a53365a6f3b) (br 192 (k 5 6 0x871624fa6caa93ea909b59adc9b9534d8915489bc496f3b) (br 157 (k 5 9 0xb309729ef6a3a6ca3ac24cece29367b9d7c36d66b70bb59b07370932ada26085dc5d6f51d9743) (k 6 8 0x18cb30db32ce652453dcd374d95b32d0f5f136a48c1a829b8888ba6d977b0dbaf96eb3a6e63e2f43))))))))
(k 6 11 0xa7142a18c69bc5c9b9ec50a1ca199618e9e2ab4f9f850a66a3b2c65d0e2e232c12fe6eab1665d9a665a7c54cd3a7ae65984fd1c93a1a2e2cd439bb54a19662ce6e4ddba2bf432cd37689764dd7eb7)))))
(br 134
(br 107 (k 4 7 0x2dcd134c53ac6c1aa7474f49d) (br 102 (k 6 12 0x293330c999e3432d2d445499989b7924264d944c952649a27514eb2a241331156522449420a588ccd5264a74699865691916588aa566cf) (br 142 (k 5 11 0x1973d22672c113d5e49d2053348596b2a92c9196d1) (k 6 15 0x2ed3f4e53729c9d0a929cc92658d1349d22622353115e4c19c91154e93332be54a5a5badb471a33d0a9224913245badab1a2e63a4e66196a7b04892ccdd67976c3))))
(br 140
(br 107 (br 138 (k 4 6 0x2444f9aa1fd6ea112220cfe63b044f956d1) (k 6 16 0x244895c45ba84b5a7634ccb978b729f3b18c5092268932ab27c4f956cb8bd4cecc566934332c9b60c65b4e8ea707ba390e5b95661aec274cb4447f2ec894c8b730cbb609a329)) (br 97 (k 6 9 0x9b11f372765ed0c4a5151d53260acc456ee4389aa7acf4570e97a6ecb0a99980fb1144aa444b26523262abf) (br 132 (k 6 10 0x6e966285a265a9c649ba9e9a265aec64856a44c9166a15f8aaa6b3b5cd49355a24bcdb65c5465b06499a6cf) (br 102 (k 6 12 0x60cccd32cc89274649832914260c54309663a8a74493a226524ecab224c136e2acb09914e94a2ac12a55664b74998ab268935e49f308a73a86eced8f25e4fd24cb948a124cb71d62ad1222cf) (k 5 11 0x16ebea7ac1354a90c74f54749a5227c8d53976d13246096e64b749babecb)))))
(br 110
(br 161 (k 6 8 0x266a2b44a4c84a4a434128b3928eadc246b94252961284d18489dc25473468228f3b595454fe533d) (br 158 (br 154 (k 0 0 0x0) (br 105 (k 4 6 0xe2a09230923a52ac49da3a84922d1) (br 182 (k 4 5 0x91514c10a13456e29c992dd5309) (k 6 12 0x504a14e4b1142c9304a7a7f29141609426484d97649a84c9848a568adc144718498268e949da2e1364e99e589777316260acc9330d6f89282439414ce76488509a37b514918496ea9)))) (k 6 12 0x30c679875b59430c679ccb34d8e24687f30d8d31d6e15f889a349476da22268d253f5066b1519624349304994e4a90995b952b6c256632f074715244549b1a9ea2a3b33)))
(br 158 (k 5 8 0x16f495642dd425e997094e4346f6acb0450a92658fa6898335) (br 138 (k 6 13 0x2dcab29cbb135c0935142b730e925e9970916ba4a24a4ac379213410c3a49495ba6b113046098f39) (k 6 12 0x5256d4d48927645a2f4328644aac50509a189da86b15be4d83272a4d8ccb274a393656d6e5266abb)))))))
(br 109
(br 134 (k 6 10 0x2ec5dc649c89b99898ab2a19bc051d0a530cc998a3a465113251d6793a4c602cb0a130491324a530d1d99a5abf) (br 101 (k 6 9 0x13b21d1d30c4c55e8ea12cf1824ed594854a28d335789d1cc8f6182ae8a63ccd21668a95bd4531e6301) (k 6 10 0x64d14c72ec33d5e5299a618579774330d1e41842d6c57854d6e62305379da842b59a4dc8f355825b987434d8509529b1779da949b899ceee6af30d7f01)))
(br 105
(br 107 (k 6 15 0x1514d9565dd4d622cea1b32b154e764e8376a6b13453b9ea2b3152c9d93952e6a16255d4d4598c045d8dd80c650d) (br 101 (k 6 8 0x4c466977190bb9993364c3464a326e9329d055ac25db46624ec5450d3b5784daa4ad989314859b01) (br 95 (k 5 8 0x2c2b12dc9e82a563314eb744ee8a2253d6aac24c567334c3a9c046197a6ac64999762de030d) (k 6 11 0x1995854520c57986688af4ed1517c9726a99b453701066d14c34ee031920268c3430cbb4d858a6d5e4250a2ed479d97add))))
(br 101
(br 153
(br 128 (br 97 (k 5 9 0x16519136a18aa38a32892a6792a64468ab6a76990a5a2aaa3ca7655662a9) (br 152 (k 5 11 0x2a64fa829b13aa950cb69415b47d334af54b4a15ea9c4aa251686ab) (k 6 10 0x1775052f143b4af24f553ace75112aa3e96d2a4aaa7b514d54b3b1564f5192bea8a6b6725e4fd0e8aaf13654a1aa19591e539545432ee9daa5195584d8a651aad3ecd))) (br 134 (br 102 (k 3 4 0x2949f274c3) (br 142 (k 4 8 0x52b44990a95295667b04c92ec9d) (k 6 16 0xadc44d1324349022299e3a93a5d93e286a8976c13454a1cd933119e2754a5dddc294c92ee636d21c3251923264cc59e4eabc6099ec3))) (br 140 (k 6 11 0x55b34475826ea6c9f324c306d2bd42649326ea7455ade26c8f264c92853a892ec50d31578af8e986cf) (k 6 14 0x11109b64a22609520d28ea4c8933c44a94c90cd5591ea298f890ab67a6e5daa45dd455f26ea2d0da331))))
(br 157 (k 6 10 0xa2a971935c6b8dd14719648dd28d4abb26a50d35235ba6bc54a28b6aa273a98bf4c5154e935464a91329b13f47326a8aba8ad6c8c952a9dbd565148aa74b7aad8701) (br 169 (k 6 10 0x10d16197acea0a7b010bb33c8a94567952d1988aeb766e6b82c3319eaa3398689eae667987314be0343) (br 173 (k 5 10 0x20233d019896b9ed0d37131808c367c846b9435d99f092fa9bc552d) (br 181 (k 5 8 0xbb404cf10d2ae7aa38d78a8cd22b31808a34845968a4deb2af2959f43) (br 185 (k 5 9 0x13126e2a331a1b3d47485014b458662bea6e4e9ae4c60315) (br 161 (k 6 11 0x2b33126e9ca9751262232cf9ccf467d1c1459caa25eb26629d186a386b986abd166a5a65e1774598c048ca8a6793180c849eaca9bc2435c8d405564eafa5966f15) (k 4 6 0x4df0651aec8cb3c90a7a9aacf01))))))))
(br 153 (br 97 (k 6 9 0xc1232aaa7a868ab5150d26e8644488a6e6edd0ab57aae4453b4d8ad9bc0490a22136afa2447aaa44a4455aa64ea6ea9808a9404938c9013261abf) (br 142 (k 4 6 0x50cdd17e649a2b2c345fa5b37) (br 157 (k 4 6 0x465311aa9b17f5b0c5acf014c57ea5) (k 6 13 0xafd6d674650d404bf13e6a9625fcdc2de6e31dba8ca1a808d55fc446897f2d0ee14598b7420e630d4068612d8326498c459d2f52d9babc3450d2b5014da1c88888cc5ba44602a5)))) (br 157 (br 93 (br 107 (k 5 9 0x2429aa6301262dd18780d0c96cf490abaa5a5a4c9434495150d35accdc306029b9bb19) (k 6 13 0x988df4312d4d884a6dbb370dd9bc64355532d8eee1866d78dea5830d37455bd635755152d151ae6f0126ead9374f5ba28651aacd58c854a338b2be02bf)) (k 6 9 0x1314453d0b74d4776b95b24d3624539224a95fc04adace4057ea1a6e5054b4267add17e6ba962fe0319)) (k 5 12 0x9898258cf4cf26c47cdc4988f57c0424e03192e6b2c3458a1abf1659ba3280ae6d7))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, true), (137, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1.main
