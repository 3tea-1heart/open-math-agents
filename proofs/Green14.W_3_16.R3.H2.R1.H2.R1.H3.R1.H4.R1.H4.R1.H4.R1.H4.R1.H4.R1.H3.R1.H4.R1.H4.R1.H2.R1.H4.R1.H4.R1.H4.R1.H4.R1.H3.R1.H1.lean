import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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
    ClosedState 115 238 (0x400040800000000000000000000000000, 0x2afffba000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000048000000000000000000000000000, 0x6fffb2080000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 105
(br 91
(br 149 (k 7 15 0x30e52374b3b7af2adae4266531117730d3b48e3ed126288a121cc9d43459d74cd948733371a07794a22dd294b3b7923bc83351194cc54d48cb3222ddb294166d5f4ed2314e5ad326896b29adac445caf5c95794826a9da284cf41629d2656614e598fad110a58ae54a58471132b1445216eb644bd729492988929689b315) (br 141 (k 6 9 0xd6ad8774fd173d8d96e853ced2359c041ecb3376021cdb30d27eb786366e9ead866acd3f5ee764fd6f1bc51cef1e4ed5bc19871f) (br 161 (k 6 12 0x1624553f2ce5a6ea2e9095b2ce4e11aab91c0453a02a8a4229220732b0ae62a889a25bd495156284cc420290ae5459d98691a7f1f) (br 173 (k 5 8 0x1454bd314f4b327b7b2024053d4c6ae404992d69a2430d4c65e48cdd4c6233b) (k 7 15 0x88b2d9b5dd2f55d3f2ae88a5eafded8b07123e8ba4696c052123e66cc69a53d6d5553d4c6ae4a4ab253494c6222530d29294cc65f3b12d475494c521a6a5e88dcc6ca2a535614fd5780dac9eb168f99622a6e96701253315cc51622a6c7e7763)))))
(br 97 (k 7 11 0x57485172589a315212688d19e8b7ae5612c3213462a94ab43449d9e91358c4997b2b4ee522e521505293462a2de8acad0d6ccbcc0a2a6c92931c738f89da4693ca515988a1a76b136455af4b580c449494e8f94a80a4629d1f398a523e73109445016e986de22284c7d6543491c044ccf6ba36471274b150491b451122284c7d0b1b) (br 88 (k 7 15 0x9942455a468b855b450929cb5518cd2b533432124254e6896627ad12a222d754145d092d5464a494a466ccac4f6528bb75332f1416c8d95ad2b45d2384a4244d2b9496b2051710a278e666c8e021be3f1b13b4d5274c51746ca4a632380a2a2629193b8dc068615a6eca6566caa22d484a4c4c53f94a8a63c8e3f11) (br 94 (k 6 11 0x112ab24d57246599564062eb909380a428ba65092568993a2ac3fb072345e028fc6c212a0927295c8b9375b25062b2f1172bcb316a45a2ea0aae024565698c44425238fa7a4be2aad) (k 7 14 0x3452107b9790e91997291a291c7c91252a8a3f1108fa267b48d17658b32d63688b6429ccb94a2228d4d32d118a88695e8f214486929e8ca5ca1acb445b24e842c6d4d0815a99a5cb2c48d494c56a66c4602ab0cb5c95a8899a638454a798a3e2b4a394ae488b654a93066ca468cf6562e62648c938f89312a504919e8ca68b649d196444915a83db2d1b5c91168c055699)))))
(br 137
(br 147
(k 7 15 0x8b30c6ca1294a644c50d4553d27b8980932589596889126459b44b1949314ad2f5354384b5447d232ad724f5358493d4be52ad0a747c931ed7b0f74b2632b61894b0d2f4592f59b044094248cc3ac9232ad2f4c9354f467b0497a665220291b0c61cc52f2ad724dd3d55d434bdb2262c33544493750b3cab48e12cb)
(br 154
(br 141 (k 6 12 0x284b911f4f5a22b53db4972a6d24166b3a56a5a24b532d8618c5729d562f4c132cd967ca40c31dedecfa4ae65e9960e265b3d3f6ca5309) (k 7 13 0x9ecc41a31533e62479322accf80a126cd0c12e42af6c896ac333ec2404cfa6b045599e404ad6186194b01524ab5c8cf608c316a55ae66214e5ab04b9366523653d50e12cb08ab0d6b1a4892d6b9808b5c04b94f6922e6624acab68aba32d5136454d6355af69599632eba23cf6132f))
(br 70
(br 168 (k 5 12 0x1626890aba893296c24beaea30deaca6484a52ad534295864596630d26c1252225b2cb) (br 182 (k 5 11 0xb50c1448f2b4af2ac9330129251602d115946cc196aaa3062a8eb643551b679b309) (br 189 (k 3 5 0x101304d136509) (k 7 15 0x67d856b126b5a472f5348fa2a80a12d5252679614be026cb2c2f2a4932acd84d1809b284d0c6aaae95a5aaaaa697a7ea4a9a4c50142687b323a9da5ea9a7ea4a9a4c509a1e944fd4597a9a4a5096a94553549284d965901305594c4d9426879727ea296b48e5e405096aa9a296a699b013659626268c04d94268789))))
(br 63 (k 7 13 0x27645ab64eed6a6b0445b5425c85619aa67b2c2b237ceccb08b59cf64bdad864c50949931426461b31b67d0c345096a898a02c324d8233d098d8c3354cf65dec96a3630cb529ca198a9245501688cf849b36d0a333e862f6c32cc9333d8230c8124c992f59751) (br 161 (br 42 (k 5 10 0x264c136451a366cd2446e5aa6aaaa492d4be8a9ec04609a222ed2a49733127b09) (br 35 (k 5 8 0xd93048d87396a468ac045ccc5090f65253136676459376593b4263663) (br 28 (k 6 11 0x33cd925a91a2b014c46c9aa98c245691ba4ab222561345154f602247016088b2b2d19891b6c91f3661263) (br 21 (k 6 12 0xd930430e5a8da468ac048097331263092b2195155848d9aad124697cf60254562236aca4701608cf24c6aac49ec06623051b6c91f3661263) (k 7 13 0x4cd455911544915b0899355a248d2f9ec0430c9980899a8ac424d2380b048a99e49879344b530d62186894f6033119660a36d923e6cc24a8a2a679b26093f4dd1b1872d48c68c5602455012e66236531849c4456026ca6284896a2a9ec04b112380b0460a36d9186459a331424c61d))))) (k 5 11 0x2945936429298a8ed652531ad8932f437b0e7645cbc2b58757132509b284b2c809324c6134d))))))
(br 141
(br 154
(br 143 (k 6 15 0xb32c45aa8ccb2ee2ae9bac29eddd8b2a6bbdb4a9ceede5dd3bd2873644cbc08d1506bac31b294a922d55d9dad6b72ba668dd94a92a09b2cf) (k 7 14 0x222d158432e13551a22aca358a2349375432aaa1961555435c92d689a15a54d29b37a4859a876f65ca1a97836eb64186a9b3d77177679819fa9b37848196aba92b4ab58984b3e8217250e04612d2a6dbc4dd2db2504b1609bb3d2ba2f4d9444cb1bad0d265729))
(br 161
(k 7 15 0xcfc9a964eeded91b3651413659f5b2a65994158e6e5bcaea42a2d34a2b04a4a8add28aa4da6762acb71565ba936956ca4b3e5a3076d17390a9b590ff4f91c0429a6ead33b33caca76a7c8e033d2ae9f9b22a6cfb79099ecac2baa544566519414242149745966be95dc7ced866558b514b4aba668c33b5b853d454fe225bd755b4892d4975754553d4a53efac3a99655055358d9f1f)
(br 91
(br 189 (k 7 14 0x33c9b08b4d8fe39aba66d8d9360c4da0c1cc436793a6c906ab0d13195629aaecdcc3abad1d6d4f23f3f336ee2c74126f093355d97937405ab574a7aba5fc7c68b2aa0aba217276f23ecd9dacc5e692aa956ad8ab9ec8c849964e8a760cc0d95b726f9321a959176f1cdb248d5d1ce02c3) (br 182 (k 7 11 0x3049d95dbbad71f3724f7325357528299c48a7ced41bcad2506b20f65cd673b4fd571a32f48e9301091d2559809595a549688d148e1260b3c41860a64b92d4a56194b1cd365595b58d4f6dc476764365f6f099b79823f8f44767697e04b7a7667a5f4b25e679cd66d9) (br 210 (k 6 11 0x27aad923a7c045ca12b1a931f27a609a2525732b0736cc3453c6c93d5ca1491986611735d292cd808a330ccb27667ace3e26549296d98684ea8ccb25eb32529eb0e5797) (br 217 (k 6 11 0xb9a7aada9f011498099e5bdb30d14951ac62c73b5dd66619971f0cf5259b4bca75991f61cac14659a4685184cd808d9345015061a14f9fa8c53e7667acccb30e3e11fbba5eb330e5797) (br 224 (k 6 13 0x599872b2e632d659d99eb5b071f1726cc34a4ab6aca9f0120286a3e47d0161a7a10d51e8cc632d09c1b265dd09b989ea56b7ab6a5ddc9ea032f27a80ced66276a7c049db1ec1ad71f41a4797) (br 196 (br 128 (k 6 13 0x304a0a5abcad25cab2a48a32cf6e8529e7314fb1ae6c1dbcaaa7aa4ab6b1a9eacd741865268982ac972cd) (k 6 15 0xa49a230cb36ca7a28cab32cb367cac94a5a9ea22a094f32d659db7e2e73bd393bc7b3667873594cbc1868937295052db5c7c908c1dbdb30d)) (k 7 13 0x919862cc88a5aa4e05b742949181a4ced5753c61b7829e76adacccf4b6ba29f2912348963492e59b010a7cfdb75bd4b335464fd8665826d0b3b334cf59c7c223294f546559963653d618d52ac7b66cc34bd672b2f2b4861c05215c861c04b9a48b9dbc91d2db30d)))))))
(br 77 (br 148 (k 0 0 0x0) (br 196 (k 5 9 0x10d27a88853db67648cb6cee422d6a765d2333e5b012f66ccac2fd4a379325899e445871f) (k 7 14 0x155525093749b8e6a5b6452db38d1b30d07328d6b67aa68ba475b14967840a46851cd4b6c9625058245d5384cf490a6eb5a2e61a460d67f29e764b5230bdd4d7328d4f3bb68c348f822475b25a9bb3c519869ba9f6630d1727aa7a969fc8cd5cec5199e8ba9f4b01149528a54c9625ac306db53679014251161c7c9685e95653af7019d8c3aba8bc05414267a33d6b45e5630e3f97))) (k 5 11 0x1495950d304444cfa4979a2959266822ce7e9692d91c042958665b642c311295862059f1f)))))
(br 101
(br 149
(br 108 (k 7 12 0x18cb324d1748c94a6e9093a0cb615067a11a8f275375089d2bca55ca1ab7141485095084ea46a1a482aa12a19e846a8481485114497286aaca18a649849d853a13a57a84b5255564d6529ba1acf109388b94344eb7642608a69829516eb9a0a22c3) (k 7 12 0x26b291865b8b74d6522267a26d9f0916e91937524a0c859e485315262a9e8b72acb08a39ba8a55b3ca298f1f84a842c2814dca0c359e30c4cd067a31e2a52ccd262b0a7a6ecd652c113513152509485867f2dd238f83fb0d1724e97c84c18a81e53ab72c260cd652b9))
(br 145
(br 134 (k 5 12 0x26d3d5aa2e4ab64ad12d49d2f80a3e9e93d94a4256a6452b046caae3f9175badab9) (br 143 (k 4 6 0x3546aa5288acc94a8a631aac7) (k 6 15 0x5b99a56c3b1dccf24c3daee9798cb71668d5585e954b71fd725352f29a97cf5116a93516f494f6524d52d56d115352f3558f010c780a8a424c3949293059f31)))
(br 157
(br 108 (k 6 11 0x639ed371372e686299062849959adc2e6871721a9309d9e8b732a5212b1f5c897a4e9d808b52dcb986b0c2cd425c84f25caf80a1aab) (br 96 (k 5 9 0x4ca1a8ba4d0129c9b8715ca1a14a5ca4286a2cb394b0c48652a298ebd) (br 92 (k 5 8 0x4c54149c6aa631f4348fcf45ba4e4866b2917a30e4e558992849d334af5b859b0cff01) (br 80 (k 4 5 0x524dd1aa5bc7d3d28a265ab01) (k 6 15 0x3290263c7c2ad7a6e93a6689d52855a524b93aa53744eaf4d54c89d14a6ea64c22f4d2097528ca5e9aa99388ab1325ab54b7374cd3c9630af41dcc20c995b8a755d0c9328d0301)))))
(br 173 (k 6 11 0x33c9345cab1568bc9c9b13747db250a62b705962f274b4586da9eac72f8091540662136d99ba3e4c53d4049bb649bb059f43) (br 177 (k 6 13 0x12f16e47d3d4590d97e3c3b19e9796e9ea1a77135c1abebb9014365eb325eafa7a8fb1c67d9ca49b26089aa9f153756949d3125abdc7d37b592d4c6be4c4a096ab5c053733e5f43) (br 181 (k 6 11 0x94a6e9a96f8316e67dcc67a2e55a8c988992e5093650d4dd1f4591f27b0c5bc7f5caa28492d45d2f0ae9ec2733e2b27136a7cc60212ed9282a49b2cf9b93724e9a9278f5eda333e3f43) (br 185 (k 6 8 0x26a5be0d770b761aba84cbc9ba9e9ea1b17067c9d2d4be024bd17545151aa4eb3e6222ed933e6f43) (br 189 (k 6 12 0x26e8fe0c3650167aee97acc4d5214be02868992e4c19b8b998b0c45d7222e67cd53119e98c9d2d2dacaa632f808c126267a75ba45c475b2cf9ba3f43) (k 7 13 0xd98f6559014de5ebbacd171825855753567afaee435019789aa5f01435378b9294c5674d44f20298cbc4be0317d1b0c2cebebb98e4f5378be4c45c679176ec9d214b496d7c93cbe024051757c60b3e6208ee3db21b38f60b3d179b859b46c78c667d7e3f4326e9a9314a4d94690d2531f4c56e26a97c044f54f8099f311616ccdc2b66e9e92667c7e8783)))))))))
(br 97
(br 145
(br 143 (k 5 9 0xabb044aeae1cd66b715a68aa26c98280d0c98a56d51aa9498f11) (br 103 (k 3 6 0x4a5313753d4050d) (k 6 15 0xd93551110d4056e456f6b693d9a93d5ce4e3653d25715cb9ac224bf53d4b4ec9b809018690d6ca524a6564ad4950e2a304a32b4d54bd299ea4c5ad3b26e029e8c12b4d5869294f6567f)))
(br 149
(br 148 (k 6 12 0x7f4bcd525eab8b1cbd576ca923667652c738f9978892f55c9da3f61afadcb08935ba229b16a54d495d5692df5557622585112d58335) (br 108 (k 6 12 0x37acd3f454a55c9a21724ea9b211c4b16ea1ab70b9acad216ac5aeab9a0b044b55d6893731dbb11) (k 7 14 0x3452f42468b5426d566ac44c121a17260d0c5cd5cd59094355da21734d3445cb04d59885bc84d1a489fd0e124d54349cc7356231f29218ead1f4dd2f4d52926eac455a6e6aa26225e4a196f4968959608c123e96adcd116ea6d24555cc545c932375cd68453486adebeb998943355574bda2a489a96f4326a5bcbe133d)))
(br 165
(br 161 (k 5 8 0xd94556f33c609aa51c053d0e24d92f33ee640692abcc4405212fa4f4ff06b5abf1f) (br 106 (k 3 5 0x11a935f5591a2b7) (k 6 15 0x2957556480daea2b689baf88fabe9b9ec672f77f5d56b9392931c65469319ab046ca3e282d948531a6adc2dc9345aa7571314dea24c6be4356e4064f2f)))
(br 169
(k 7 13 0x2029edec49e3e80dac5ee6e4e91e9b12733c9b80a7aab14325e94a5c6a9855d49e024049d25ed95953d24e9aca4a8a869a935bd946a79b89ab057d1294dcc75fe6aa8a4f111695c93b433563e14ac14bcd55661b3b)
(br 177
(br 157 (br 134 (k 3 5 0x172366c2c13552f) (br 143 (k 4 7 0xd527a5c95ab511c1ed16c79669fa2565) (k 6 15 0x16155e528aa422655fbfaf2b69975bee65767a354572ad6fa1a93010715c9432e556275514f5aab098e4d65331286355432dd2f598d55be2e50cd5d198ebd9352ae97ded1731f0737))) (k 6 12 0x12d33cd947d37b5a5e8ba2c499aa3f99e9bdeca2a6e9b098c4557524853659e6adbb31f6b156deab))
(br 181 (k 7 13 0x4556526b290d52e62a4d5494fe53310d59492f6cc344fd824fc5ab1d37888b96ac7c64f46182632d96f518765bd5d49c8aaba9389c7b4595d49c7f0f68bbdc0467a7e8a8c7a7edd93a9bc54b7a4ecf9885be6ad18d5bdc545262a611cd5d17b8aa62b8c9c93d9e021164d862edeaea2f97370c13756925d16b9355a34fe3f43) (br 185 (k 6 10 0xcf0b9979aa9bb36c799f7b11e9b159429935ec8b938d94055d4569a2bab749e5e1168fae545101988b76ca768624d592dcacca5aa5642d51659a7f2951480a628fb5498b1e233b) (br 189 (k 7 12 0x98a02b912d44662d50fe6794f371726a9013666e5b22a679b29e899808aaab0cf9ba6c354c71215ccdd498aaca868306b74d54398ae498a6ed15267a2a2a6a92a1a5e88cdc60a5f0d6c8b0ade9ba1ab717286b04ac96ed512726d566ac46033b) (br 193 (k 7 13 0x5726f1f1b24555d5bc8fa7a86a6fa516b6d5b84ba2b374053d29b0da8890d349ba8a63c449ba7b579a8534dd2f5fc9ed5e4e172a293a6aa2c59b46c7a2fab2de3d92ea32ba4de2e3191718c76db94669f1f93a1cec9a88d4bd1d4f531a1a4e86943434aaab) (br 157 (br 161 (k 6 13 0x2ac6dede5bf565be9eabb362bf1fc5b0ed1a2c55844b176f61d574596a55d6f2d49f8f2929a8d5514b96aebea7ade0472d776c5dbd4f45acc49eff17) (k 7 15 0x1290abd594657d2f45c04569466aa5f0d4dcbbb0ebfabf1f0459174fc8b4dcf651b06c216aa369cb726e98d3e22554405174f2ded194f374f53fab97729298a7b6f2df3797f0c6c880d3d1f16f59aae2ff1f9fa2f972ffcf11f4f5014de9e86f042151559a2ec7a7fa529eb2a1a5adb56e16f4d4457f55d3631e63a7f6155c2cd3f5bcbebe5955957c31d5e4f93)) (k 5 7 0x11f33d170ad4e91e33e6e9b4bc2c4d94059e62c5559e5eab)))))))))))
(br 89 (br 157 (k 6 11 0x31e3e6ea631129e5ad346aa8a55d0c3564268a62a4a22444d55352f8a8d55352f5267a0aba1adc5bcbd116c88892f8a99ab71fc9b4d6532b) (br 161 (k 6 13 0x1aaa9a8a7b62c8f92667d2c33e8a4ea6c33c9380aac09358e5e91add11305b248e2a2dd238f853956a4b446ac44d967cad37) (k 7 11 0x44484cbc9ee2c97a22ab2125a931889829b0aca82d94c56e4a494aa6732acc78884a6be88add232f5822be9193788a9ab72a7276a894a2233c5cb6682214cd455a24f4d94a612b7149446825ad7c4255d9ea2b3597cac5b95f5dd536a8d910d1cd5f5bca5154d65e19e6cd055da690153468aba84cbe474b))) (br 145 (br 77 (k 6 9 0x14284a629eadd0120298d0c9494329b5b1ac938099e98c44344c158932434adca56e345174259ea3) (br 73 (k 5 7 0x4445ba6488c5c256b78fa5267c243e9328ba12ab) (k 7 14 0x34450d57445a25aac488c5c8711f18e869923e958a1c049d4551a1ec6b3fb54264d12d676ad835ac515a5821d3f5889ed1424b6345093d93f3184ec7cd116ab14f515959158badc54d3f45c7f2dd35358a4b449ac24b545e5654d174ae96cf1b25cada364cfa1a6a1096aacacf2752998a7a0573199f4327aa1a5f274d446aee4c53d6a86ab44b597a9ab780846b552f25e6c93a67ade1aab))) (k 6 14 0x29244926519431115a5baa651b450928697aa66a946b116ea99475b142a491258a422874968868add495cc5498a9250e133d053a93431cc52ae4934356e0e6a9b4622d926a4daa729))))))))
(br 141
(br 139
(br 128
(br 105
(br 144 (k 3 4 0x50d552f4cb) (br 145 (k 5 11 0x3162b8dad8b1227d3f4ccf46c9974d435110cb9eaf2b3a8739) (k 7 15 0x17f554354f37421a3fd3cbf9dd349cd4ca7d2c9cd1d4529ea2a9b4314f5862a6ed04435595554fa095588a2a2cb3b5555950d4f9ca8b3f13b32e9a1633b16ebd32e2a4e5ba2f67f3d17e4e5554f5459fa2b27)))
(br 147 (k 7 14 0x14756457646c9a7f432876735e9f93b30cbb3f98f551866cd3c9d93f4ee8632f26c18adb65651dd3b61d149d98e6ca8b0d061d3ca2d0c63a8b559cc4466861a645da86d96e95355543678bb9fd046c8d9a796d2747d3346698359664795e4b9aac546188b32cbb30c8a32c1b646a1aacc32d832d565cd0d232ecc32dc9ca6c619fd3b3d) (br 91 (k 7 14 0xc32ec458259167f1b26b29d4629d864bd766585655b2ee7e3f27cbf4da0c65b2e364cb618a72accb13f53a6c6caec30d23a7ac6ace950633d3f6de86412b2284b19c868a9491604a0d65455b5b37514351885284bd6089ed3e461fdba30d4a99) (br 161 (k 7 13 0x445631b250d1422b8f479775153e28b752e78b679736ad47a7ce453e733f08a51c7f2d93b3d2f25cad25669a565699e8c1b56a3a7c8f2d2accfd8b63ccf9cc8c26d61ac959c78716cae665c841fe9e2fe519867f61d3f3b) (br 77 (br 196 (k 3 5 0x4449dcf54148539) (k 7 15 0x4ed2116233dab51d8320d43390a760e73a924261c7f19b3f19e728917e378a9ce59e4f87f20cf21969dce4cd19d13992729098b9dda4a7a82a2a4291a76acde453cfe4fa7e99169265995e67690db44fcb1d3d0d5cd614f67397)) (k 5 12 0x2f2c4ab2b4a5f4d52c97d1547504a2cfcc593323))))))
(br 134 (k 6 11 0x3045d96267c449d28e69a7b3914db6b125364e6992734e8a1325d99667c9c7f186b2a3ab6b12b734eb24f58369451ae79751c4f547559972727e44b069eb4e72d9) (br 155 (br 161 (k 6 9 0x23c5c9a29f2fd3f17e4f8a5b667f5b2c29f97f58d3f88961555639cc54aeac65fcfecf8ab32d3e364bb07c5d9fd7f47159888bad85b2156d9445a2cf) (br 154 (k 6 10 0x29ad12e53d0dd4f5b3410dd345b23659ea3c842e66c996a330e7a365a2aac245357955612cc932375b311) (br 91 (k 7 12 0x33d2358c50972335a29ea8c28ad1375b29eb0c33a6ccb1416c96348d73246cb246bd848cf2aab2ac296c54d9888d95952323acf90db441b26c18d92133d61a461768ab0ca31b267dcd23b6f044da464746c93a99519236586e972d94b4cb61ecc6e9a25cd8348e7a14a67a2a6eb646ca2b091b311486dba5) (k 6 9 0x2f5770933d150a3689bad90cb8498233c8988a422aab0c55470a7609633d9c93212d88de55928e8aa7b09486da9b)))) (br 149 (k 7 14 0x162679159cb043092250cd34a91254c5d9962647d51d85421a65b9973d9c98b475722c4c131ea693ab1d05bad919e16eab1fcbb28cd3183416c8cf1575914ebb26d42d113549eb60b95596ea1364c3354bd32e2a26cd31c4ad32c992dcc36e829d426c996a354cc367c2453ca7a39434bd350d3aace62a0da2ba8cc350d9e534a0a9a9cb74535396ea55b311) (k 5 10 0x5897665b0430ccb938b169852b4c529325093ab751d35a0b646997a439320f74334d6e6798709)))))
(br 105
(br 97 (k 7 12 0xadc9d6f5ed6713aa68bb1dcab23f1e4fcfc9ea529fd5ca1a6a9e8acb65114667e4ad3fabacf7717e1478f27cc78face47d65455199fcec84a32454a72ecabc7cde4654a4551f9a94528ad947cbb88cbcab915554a756e5f6b) (br 85 (k 7 13 0x29e02b2a2b3f135cf8b318d1d17a5aa7d2b1b25193edebf87759c88cad7f4749f478809624fad46cb467f47111ae8452cd4d689495354555d4784cbca3aae162b321c9d9789da8b2f55f1e4befe29d154051f6b) (k 7 12 0x8943562d12d49fa64bd28e5e91e5f851d6ab129e7e8705fa1e8f6b49c5c9b2365a2214ad1665a93a7b588d13650946888d747d4250e344339114394d374deb14c8589766ca6458c2458ad57b2f0896891127b0911d68a7a5f9114a539264a756d1d624257a112d110123b494a5a25396ab11014f6ba8caf6769f)))
(br 147
(br 97
(br 151 (k 5 8 0x55c9ca126d19e5dedc9fa6b751765586623a641d54e5da0d4d) (br 103 (k 5 7 0xc1176490cc751764793fb70491d6d65ad4bc7e84809a375) (br 181 (k 5 10 0x5e2792ead94e4dc419bd8f3fdbc3fadeada977f22280c7c3787ebf) (k 6 15 0xb2a23bf057c1c7d7f5bc2233f67f0654cae7f23cbf135c1a7c536aeb3985536a66f23e5f93554d3e54da137ecca6ab2a9e9c5bd7f47cbfdf9534fb4f9b14d61e869595d9faceabaa78f))))
(br 103 (k 6 14 0x25e5b08d2749169d2f2d89e7b27c126d631b1e97885366a6731a2ba8aed09fc58a12398fa5a9a223f424b8cd2b885baaac2c4d95a8b3688d984aec54d2f2eb6d2f52b5a8faae92f36612cb) (br 79 (k 5 8 0x153212a9aac5f85a96cc725d574729a4ba2a8b28e84aa6cb) (br 61 (k 5 9 0xb306fb796316c9d2cd4d9784789f474be7e2ed7eab) (br 85 (k 6 15 0x54c59aba45a12689853751537a9b2f2a664d155365f8f1096ea2aa68fc2ecad32e5e5f1475554597dfc8a8b69ba9a8f2ba689092d4d13668e2cd4da9cfcb586895a47dd68ebf) (k 2 2 0x2a6b3))))))
(br 140
(br 151 (k 7 13 0x5249e97651d4994a2a67d7425d7a4c8b3264b5334bf559aa264a73554667dac5253d809b254d9e5db445d966658a134556525394693e4c8a15e9ab0922a6c929364aec554e2d74954d376789d4dd76c3) (br 159 (k 6 12 0x2ee9eb07351aa4f909574d14f5355592b27d3952d465dd1c80a8f530a32670e68cec9aaa69da22c3) (br 171 (k 5 12 0x2dea3a52b2ac2aaced49514a489f9dcf42ad4bb78fe0d15ae8ea2aad7e61cacacad737) (k 7 12 0x26aaca96cf0bf5fd86539652acc367dacaca973b0bf4391e21268ababf25d5627468abb1529d3e424d11aab293fa112f8b2bb4967d1c29d4b6195d67a76132c592e9f5fc5992e51996c5b3e8f772b25f9596793e5667631f3b26437b549f0a32d7422d5093455da4932ab3424f56554cd5a48a3c5b3e8f6f14735553b791e23d562ad3e2ed8767))))
(br 161 (br 103 (k 6 12 0x4d57b1563791e5d9015745db44fe344734f8acb449f8f1865de0c445015a897539932851168d1cc5aea8e9114e6933f2229498f60d53a4aeb1f) (k 7 15 0x27315404a72ec9aa7a949114d6ef1f59c47d5b88cfcbbb1f5717e459966192e379c3bb88fafedec38c3abacf5322a25cbf22cbb2f4d515d88a0294b0c8097a4a501619bc5897260a0294a7e3eb38bfabcec8fadebface31a2d96a51cdc6f146972fc8b32d3f4714913e424d15fa368e1bc39b39294b537ab828ccb63e8e8f0b125d8fa3a7d7f05e53d5cc654e7eab)) (br 154 (br 143 (k 6 9 0x17654d5b6199ed10d15e5125e5994c96933e926cc44b5ac6a9ab632d7a4f99e2c2b4d4d55515492de5dd6d8729) (br 159 (k 5 9 0x2aa6eb65730b984982bd4ed612aa84ce44e59ea39b311) (k 7 14 0x424a49a2143492ded184b3c426b6d92d658c65da55d84ac33d29a9cc54439322fe761465fac53e424b55e909344d94446ca8d9e45858a1cbd4bc36a92cf5d8cf658dd2e53d344889a25c9f44f91f9b1a2bf55d1c6ca2a4bccb27caba3d9d590c38a8c3156bb90a5ed1e121425e99709679555dcdd6c86cc554db098233cb9304d9ac884d1d493662337))) (br 132 (k 5 14 0xabd1d6b5965f494455d5655551451e92aea8aaac7c5a692a2a232b2b33f) (k 6 15 0x22a96aaaa2b64c11498facaa2a5697ab66ca5b1108aaaaa6c7c9f5fd775bd6755d3f9d9155365e294a2c465b01))))))))
(br 143
(br 137
(br 106
(k 7 13 0x4552d1094492331284c14444254532ec632eaea58b7b265ef0f4529a9ea5f6355d4b45460a532d5dd7c1eccbb18cbab8b332c68a8e9656d4b9f9294049fc4577430cba9b06b5894a4cbb32e8e32c65c259e1eccb52c67aed8727)
(br 136 (br 147 (k 6 8 0x21353176b125263a9445b1e4259622ccba3a7c2d67b56d662d50965976cf2d626aa1dad1665976c3) (br 159 (k 6 9 0xb334c9aaa254502869a75b22e499866789330ccfa1a6a69aecb4932099869bb51555b231e9231e6b3b) (k 6 15 0x15714d9ba5e98a52bb31c9498ed3129aeb2ac390d31cd98b8b356c25da73b109b6836966730fe81434f6ab89969aed6222497276b14f856c8d5b30484a2e5acc57a21abb31d576199f45))) (br 101 (k 6 11 0x22f094a4c140428b514a5b228a89616028aa4ea513253a2e34e129f10d80a5298893a9c9f60a2e49e12cf17225c459326ca36969a8c2c05093664ec3) (br 96 (k 6 11 0x8930ca526425a99bcb1244ad24d573010c39a897aaea1d154b27aaba873fa8a4ed90e65155731c69bc93f516d249d73312a297a7a5468a51686514fe9a89ab0c9f33e4f29) (br 151 (br 76 (k 5 9 0x4dc81524a2b02b4ac2d92e4a2ca4abc045898709) (k 6 15 0x98cd55f50ca2d4458a4d570589eeb6d3162546ba8ba7d151a65dc242eeae69b0cad88d5db3c16d525765798eaba34619167134e124262a2e65aad056a347134e1218f494065a85)) (k 7 13 0x2e468a7f490a54ca635111ac4abe698c351e4e4f92767c2451473625125152d6c8529b258ae45c9cc9da4852d629345c9f30ccf80866b4cbb58d572d74b9496b2965dac612524810b3618cf52d2768ca49b94b49e52b90a5976b191a8e8b94b22d3e5ad8709569234ed4745caba9684a7ec31629f1a2a51625097230ca568ab53343))))))
(br 105
(br 136 (k 6 12 0x9fae6b1afa5fdb551515b7a045353f4252140d4ca2a2b2328a4c53fa9931919cc485159d93bb1a46c74ac2c4a32de7e375795a68297a570d) (br 101 (k 5 7 0x404b91728aa6291adc90961486325145118515485b2a5) (k 7 15 0xb9172a9ac49f28ac315390aa2486628493f213455f553276864c50928284adb43b0ab40a548d7645d0ca1ced2b52e8ab794b48d314aca0a0290a7f435fd728682ee7f4329b3b4ad31b0adca0a6229a52a649dadc53696a39094d4c612242b931c9d8aa5b2f)))
(br 101 (br 99 (k 3 6 0xa352d2d2b48cd5) (k 7 15 0x16e378cee1b0f430b730d1621816f9f6196ba9a2c6e2ecb612629a2f0e16b8c87b5ae8629aa661a2c9e2dd755ac8c9365be0db326f4354d233389b21c8d2026097293264b7354c339d2c678a557ca3a46b5c646186e33a6c8da5a8ca1a569686ca0284b3c9913a86a9491ade96af0dd8c96e52cd528d352dd7654d2b2dd5f6f)) (br 97 (k 7 13 0x213635bcbb0c9a0daf2df375d86ad8e2ac391563911354c70b67b2dc354b6d7a8cbf9fcec5b88cced7d2de5e6ad2c4ed46d394d69d76c9a969f93f5bafe28b634553f88c8c9598757c2dca53f99f375d8932941badc5ba2e962fb4b14e9baec16c9bad8cf8b627e6d8748dab5d9fe7f43) (br 149 (k 4 10 0x48daf61e8abb31d6f2474b22298c552d) (br 145 (k 7 13 0xbac64a2c250128a96cc48ca1280a629b21280a329fdfc809016ca1228b635452d98d340d99baecaf24cc726e8a58c2dd193557663d166217abb9f8a69b3373562b112dabd9375153615361d5f8c96d88d151522a2dd994649bc56aaa6c25765169743) (k 6 11 0x1ab514649bdfd6b4bca5a6e6a93ab725e5ba4c436229784cd44b94649b6a96f4dc7f5ba8c48622a6a5e137114bd62445ab5326e28ef658f365f8d95a4b98ab0f43)))))))
(br 145
(br 139
(br 101
(k 7 13 0x41a8ecf63c8f53d5f0d654cd567a8eaf10967a9eaf860b3d5e6713980a2a2adb2c705ba3c4f2bca99aacfa5aec16a8f80a2a6c8be364c167abe365150c1ccada8ab3d5e272a6d1d5b24cd94558e354b72a64ea1a6ab3d5f2bd77270545033d435b22ac9f17286ade028a976d3)
(br 136
(br 138 (k 5 9 0x4059935495b1caf97e678afce551b1b0e578a1ce5513667e3658f37) (br 128 (k 6 11 0xacd344655550d76518c1a9ad0cdd8b9f98e31da73915e639a61573754e7f5129ea3a7616aab23c5ab54aab1e724e66327) (k 7 15 0x4dc58c349badb19127545435593669a5607fbf97e3755f7b23289a872734c44ebec7d8d3f5d9432aa6ea9ea1a1ab14ad27472fe5f8af97e90aee4e2eec651d6c9ba8ea18a367d6d51cb7546c658d5e515314364e51e7ecf13f53545869216e863ce53f51632d9)))
(br 106 (br 97 (k 4 9 0x275151773b2964c509484793057663af52d) (br 93 (k 7 12 0x18317e7b5b52b4548c962849a225513405325cabc98a424c52157e74b6a2a2d6bab0eb1cdd1357e044e89b2acad448f22756226d822729fc050918180c8532bd2428aa4e121a1e3d5e2bcc749d7e9fcec224b9988b99ca432d) (k 6 13 0x22aad99e7319eaf31ca896eafa3250cab4b53b9fa9663a8c518ab16d9e35ab6638fe830e6244995798e19e9fa2aa11dc2857e854b480a2aaf2b74b31d469b24e46a326389cc054713))) (br 161 (k 7 12 0xb954c6095a5babc4ad15608d95196ecf19e55946bf146c593626dab62d86232a32dcad65d562b337594d92e5452cb535dcfc55857cc4b2b1e57c4d5a28abb2e58b0ccaf3014c6ca46aad6e26280aecc7c4cb960c9c4e521beb16345714868b4b20290aa215eb92aca8d149f9b353519452e4ab5b8b14555ad3) (br 96 (k 7 15 0x7b2dd3f0af69cbf4fcf64793f5f50d5baec5d91e6188f15e479ecc3d3c4c80a62908c72ec9b4ad3b52e72a313b61946a5a562733d2352b464b75da4f931468698e25a8f4fd4f6193e2e56e4359f8912d48454cb9bda77395da7e26d0d93dfc4ae724e68a17651ce45ed8b9ccfe6e454b163a1b75262ac8a327b452bf372e4c79ca276b) (br 91 (br 181 (k 4 6 0x15940509316a2a6e469454dd6339) (k 7 15 0x9cc9d4b27ea5a8c68d8b1ad4b4ad72a2a1ad31399ba7ebea1abb1a6a5a5652d8643577931214244699e47a7e5fce6ca59442176af23cbf3daacc591e202d35c9391ed564c61b89137435761ed564fd464ed0d1acbb2ada77f20298861ce53f9ba1b75)) (k 7 14 0x24c9b2ed8f14a499779331e4d9565ddac5de7c4df26b5cfc8ca6e5da56b5d7c2c4a55d936619577f13661afe9f0a5a7f01aa97333e3257cd326e7a2e4c734e62162509373d454cf959191875f1b3519ba8ca8a4230cab808654548ccad468f1096255b0b99c9a33d5884f6736527351272a895f8956d7648498a3284ce59e2c44ee72bb56ccfbf9394249bc8519ba8b9172a8ce50956ed64862aad)))))))
(br 132
(br 108 (k 4 8 0x13a345864c99e58a8c67986cb1a311) (br 103 (k 5 9 0x4d457a929cad6ad23254e7e28cbbb1a4f2f0d146a4e8cb551105ee34b593a96cb) (br 148 (k 5 12 0x4455732caf5699a6a973550bd3362249daa2f597311125cb74569aad1) (br 138 (k 5 10 0x1a258cbd4327c68b0cbd0a327cab30e6e2f4c3c5ab468b54a88e2cb) (br 163 (k 5 10 0x49d1934d431a25c932d52866a932bd24ea19a657d2750cd35d92757d87ada9695ac4235629d) (k 6 15 0x4e56334c63c9c8893755919555326895f3458613f55eda9a96dbeabb492939107125693855e49bad6aba87552a62ae6ea2cc49795a42b456351))))))
(br 104
(k 7 13 0x4fd2d24d272ed0146452e7ea3895cfca8c5545979454ded6515152b65da8f43ab898cbe9aa327eafa6ea391568e5eb59514a5152eeae524b4ad7515669aad1294993f27d8626f2f50d9ec111a38945456324a55922b194064ed5252ad86a99e61aed6b2ac6b5364e57d274be5a25b0133c93d1e7f11)
(br 97
(k 7 15 0x8f544809a6a8a2a9f07f519a6bf16622b8f56d1ea894b1acab32d8f4f8bb6797f2715b36551454fe35977770adc9efe31cd34f8bb67d9ca6869efd972eeaf5f15b2accb9394656d8e49d195d9152eda72f1275d98e67cdc5c88a99f194f582157a8962a32452f27a86b05b22bab1232d933e233f)
(br 90
(br 159 (k 6 9 0xd920cb31b2ab29695b3c6a939444ad3570e364cfdfaec33d764655669e8c5c9821aabb62c469a6ab4ee0395) (k 7 15 0xa3acea8b12b6a6a97abf6312f5d95e63dec58e722c65eb3abed31b240480c65299c939a8d5c27caf33e734b0fe4e9b2679113655b33cad558529566796263c44991325ca22d52b57616263c44ad698d52acb697acf65c9c6c9761fcbb33e4e27eee2eccfb3957af85db47014465f2d))
(br 181 (k 5 8 0xcb4bd1135449d1e1fc65c9d5eaf95130511464ab94663c065e5166e99) (br 76 (br 195 (k 6 11 0x34d2d49c69a5abface9ba4e8f2a228739a3ace177195b5355466e3647f2457b93a5aaf57c9ca22a19ab3f) (br 202 (k 5 9 0xa5354b93055b27296888af4d5aec04576029d12f559825ea1ad91564f9ab29) (br 209 (k 5 9 0x119142a4a1ad916d4df0ab9a330124ea5ca4546aebda965468aafa6e66c9f2c64f79) (br 216 (k 6 12 0x51d190d39ccf52905198ebb4ee7eb1af7511b23659631d76bdc9ca8a7a94cb5451a6466ae9b855996af23c9f93927a8a8a2575796abf79) (k 7 13 0x15721d8f1ab5f2332f222afa5e4fc8f4bd562ad3e272a1a5f855cd3d589aa3727a80aa218ebb1ac7b62d7b93a964be5a6f1a64f5194ae8e3f895d1d264accbc194c5456d50e8eb3a6e304cb9388cd5d7b52d454dc378ff27c78b127496c04aba8a9bebd3e253194f6fe29b27356bf79119ab957a897fa2a6e15665abc9f938d5af95758d7b544abcb440529c29298ca7b27276615762aee68ca569ecfebbbf))))) (k 4 6 0xb9444aba223567a8cc042854a888a52157ad9))))))))
(br 137
(br 105
(br 101
(k 6 11 0x14713b2f45c29e124ea2a25cdd1844ca1b116c97251c8b96b2724e8f80aac2f6022f6129f1762ee222324ace527144456c261445b2274bb365155c93ea5)
(br 136 (br 128 (k 5 8 0x12d4fd2745c4a4bd9d84cac6b645a7c968b393ad64c49fc9e2eab22ec3) (br 108 (k 5 8 0xc30899ca7ea52c49695b4b47da2a52d10c74a545529a25ac64545554a539515622c4c34a5a30d) (br 93 (k 4 7 0x5692eb10c345d5a3e8b38ca644fcaf55986d1) (k 7 15 0x5a966ab13f5846ed455649d3929351a2855af69da56ad276d163a1ab115b9792b55d864b676af89f2ae4e425454e68e2733b4ac864e52730cae11655c9d394b4c217a4ad632f25e95b0cd6424ea30cfe4ac8727cab27293b0d4f29)))) (br 86 (k 6 11 0x1152048ba94bd09acc5865462eb12642c4a7b59865aca45e93248c641a65e4a4b11fcbb4e5175e9291fca7ab95f0915e13351425629494d1ae2a45cfe30c992ad76d1) (br 81 (k 6 13 0x1633927c16284ce68eabaac4395755dacb5b0ca3d7c9c861ce6623654b1714e8a92d809a284d3445cab6c93a8a93e15b51cf64f956d1424b545d62162454d6a5175356182fa1cc322d4f2f) (br 76 (k 7 15 0x7f28e47aac5291e872528ca129f30c4793e61c9c6e94b171b2389025c96245e033f27aa38a2a5a25ac6524a6923890248aa2172b12eca7848bb4a63215eb12eca7215a227e309029519471162dd0dda88e240a24a290294b45b32f) (k 5 8 0xa890238b646ca44539765acc455a56618bd30ed648c64245566193f09))))))
(br 147
(br 101
(br 103 (k 7 10 0x4bad4dd3542956a388febd2029ca6215a9eabab545e32a1145539861ccc321aa712e8f5a8fec104bab49d354a9af71a286f64c51126e4ea856b0914e599564650d2553d2856a142b524ca730d8224c8f5285d143612153ad9) (k 7 13 0x22ca7262a6ad50930a6ea9a9907b47a5e6e8af23d2f52c5c4b94daf9152951e3fa4c80a2a51d2f57d4e64cdd2cd328485b2be2e9f25e45cb92d50998a9a8ab5425c9e2f8974786c93a80942dd25d31535155793eab11e15ede8b88b24ca29ba988969a926a69febe57d174553e6bc22d2621a5e5ec3))
(br 85
(br 86
(k 5 9 0x1a38b2d46d2643589722d26444932f54e5ad2f67ca6d5cc78a8b525d9e631a28c8aeba9328d)
(br 106
(k 6 14 0x284d12643693f448f62253a9b898e9484a76b62d4c759a9a30c31cde0f86d57dae2a244b56791c8ca124b5a251d374a55b889544588917cb354d261671111e932b8d62bd9e631a250912405328d)
(br 136
(br 71 (k 5 8 0x9715e31a325b22cb599f3717667d34142bb334b69ba9a8d) (br 76 (k 4 6 0x2ee9aaf1ba599bc53a7d2f) (br 51 (k 3 5 0x5e54d4dcb31b285) (br 46 (k 3 5 0xd9254cd2d4d1) (br 41 (k 4 8 0xcd2c4cf364b1895aeca733cb69ba9a7b) (br 36 (k 4 7 0x12f4247d30c8b0fa8496a398b55d9167b) (br 31 (k 3 6 0xc313ebcac6a6a6e7b) (k 7 15 0x6cd0c5f9092d55e4b85f91c8d5d8a7459ec5a98e6891722d6727c36b16baa14b645ca72d55d30d093443258c7be88aba8e4f96c6ca174ac786ca15672f17e5799e51c572eca71625096acf3d8ac6c98eab8af33c9f744ab96b634dcb3534f635))))))))
(k 6 12 0xbb1728488b319572d6322d41e0e863158b54251a5b17280a322851a455346c96a5ad8e27ec99ba452326e94b8f1b29d0de2f93eb39795b17258b76ae364b555e86123093469a99))))
(br 97 (br 136 (k 6 10 0x5cc5b64c43529354b75b05bb59ec3dab77b13229d192b6fa198cf4bea2bb1b32b09f80926959768b) (k 7 15 0x16f45d8f4fc9f2f62189e27d163597622cbb47cbc469064bd5b10c7b52c49a2a8b4acbb9688b25c52aec97b1d7a17232d7c8f13d2f27eae26e8f69ca5e4d7f32657ef6a5daca5d0d574bdb2c1091344c13688b2ed2f536be5945caf6ea4cab42b4a72cc9d26526274994284e94e5d96a489330114ec14242651642ae57a304b9183294e65ad5)) (br 93 (k 7 14 0x9fb0e529aa9922d091aad11a284d7c11ea12b4434f61b27b3751e56ac6222726cac58252c471bd320fe8131cc12b499528889ec6f6ac5c4c8f652868ac4ad30499354a546860966589ec9912c4c9bc84a4c8b982a5126d52acbc8b85092e7b0955a9628f888b56a8849a27f568bf20d4b34582cf) (br 69 (k 6 10 0x8a94a6f0b92857a4bcaf1fcbf608adca6223055b5349d4c93e15bab8afb58a6a1d1ca6a12adabab5cbc60ab6a6d4daa93) (k 7 14 0xb59fc9f0d55ad5f33e1231d4e68a2e930d54ded6978de4f86793e970cf4b8de1bc8fc3ae76b499ac4f88bb0435b5543498b58664991ecf45d432dd2c0d516cc152eaed3ad747163b591ecf4988f5ae2f2b037a1253c44ad6782c4cfb5abaadd7cbf9785e9665f99f1121253ab451d5333e1253b5425d4ec112e5796699499ec49833a4cf622e4f91e2bc973dc44b624e9683))))))
(br 140
(br 159
(br 97 (k 5 9 0xb935537609a31517a88b3c446a2d92724b9565da973d) (br 85 (k 6 14 0x2ec2aab1e265e456ea2d6c24beaea3066c25468b94e85117424b551ce480a7aaba86990a4cbd5750e128b9a2ad212273478bb546c94e4c9011f4ad5a9a311) (k 7 13 0x6794b51127013651519e49abe97acc28cb39c8a324daaa1d2c8096624d7aa89b28acec67868b3d3b264a551909574d18a91128db32b099284ad2762e3e897c5d8753a125a8d12d5094bd1724daa051d4e728ea5f171835d2d54a11e6a95a529464ec5cb53446ac259ebb)))
(br 132 (k 6 11 0x5dcbc56ce455b2c6c8af45d265da96a314e5da6453a7c8a94ea59b263976c314628cbb57d9632c9764c8f28e5ecf262524d18a8d12bd9ed5) (br 138 (k 6 12 0x9357ccf2ae3f94621c3fa4c6acbc57aad176b2be4f99f790a51865e32d264f956678de1724e9432f3ed745994b679562629ea92ad214a1305aad11835ad8fab976638d550d4baf8a32ecabb1e5ec3) (br 165 (k 7 14 0x117263370c19ba5698d845ae8e4eebe8bb5427d825ad4798d5d4316b12655abd9f63e8ebf94728ecaaad1e5e53e1b260d1d9528f6b6798629454d4a559aaaf31e3882b1c6de8f14e9f0bb509b218252cf4ad474cd51b3e2e24d3b2acc7b0c9ea7eaf39) (br 168 (k 6 13 0x18298d5cb5d0c67ad31117e49a869b95d5ae5e2f2b5d5d479d85db04a358cc75dd318b93e276c755d562ecc76188b96a61aed9f39) (br 171 (k 6 10 0x4ed533549330c9f182dd1865da8f31146262a13067a2ad2f4ecc35d8bb986a3de457e1c5e9876b576022952f14e9322250aac5fb0db339) (br 177 (k 5 8 0xb5d1c60ad298a57172ca6aa5e50d474be025756b5dc9f4be7a45cb52f5b339) (k 7 13 0x1394d5314acaecdc5fa7b3b59c9ed7d2f15632c60cad3b5a531b0880d84c6dacb0ad6a36a8cf64d694c5294ed5388a8630e59ef233ed7470ab4ded72f0cfb28c3906bba99461774728ec24aeab179c91150c2ee8e51d6b59d374ae2e3665e33c9927ca551ce6bb6f0a9cf4bb3662e61a5645d3d4a676b3911304d5196cfb265d95661e77390ab9cd768e404aaa933d51e5ec7))))))))
(br 154
(br 165
(k 5 9 0x4c4a3abe8bb2c4c69aad0ad9ba2f4306eb64b3aaab9c05518b8ada3a9339)
(br 159
(br 157 (k 4 8 0x4555118301344ad4c54d0ab514c78ba6311) (br 85 (k 7 15 0x1112126c8b72f4e4678d180a2b43051c5d2d88a7256ecc3995a2b58e445013653945546630c64ca9a5684b8c68988911de96a4f91556e720f0a1345464253256a9a424d98887451ac25d5612651ea695a424d9889019c8ac44a9a8896a569019c8e442546a68dd9c8d1375318891c84a9a366222d67255) (br 93 (k 6 10 0x809516cb054d2d24c955849b296c448bce41cd372e5829ca22471314b6229c954213114b6be424d1576e6425172d5152f4a5cd9172957f2f) (br 53 (k 4 7 0x1b296a7228aa9a8cb330e235b) (br 61 (br 97 (k 3 3 0x4ea8c88a727f) (br 89 (k 2 2 0x2bc7f) (k 6 15 0x4249925abda5caf0b94de2ed995bafaa65149d2e5cb97a8e16c972fd264c9114b5bb4f9372754aa30d98889f30e93bd97b9b25a57a2f8b))) (k 3 6 0x2736131d7d44545))))))
(br 99
(br 151 (br 177 (k 4 5 0x5da03394b4a3aa26ca7b09) (k 7 15 0x2accb4ac9b841d6ccbb997e2b5568b196431562ad624f9cc84a8a9caec375b256d7680a7a8adec4c53d8490196a2a2af0c345096ca029ea2a5150945577b72023668a8a8d122aaecf613ab13d45a56444ad559779f)) (k 5 10 0x304cb5365b3759d09197154e4455968891128e124551767e7232d31426c747))
(br 93
(br 151 (br 177 (k 4 5 0x25b17574d11a25ca7b09) (k 7 15 0x274a524c99074c333c9727aaf212ae868c26a2426724054996dbca2aba45c98c26a24065a8aedc8baba9c86cdbe124065a8aeac36547a2aba426a2968dd2e5019ca2a2b28aa89a2aea725b6128a8e451e8aae909a897b9ca2b9f)) (k 6 11 0x15e5fa5b3b56d5f58c56d01a2a73431514a51132cbdd0e5a5459fa691132d4d84a2b3713188a9a2df112b498d3612375499ca2b47))
(br 189 (k 5 10 0x2a6cf06e56d2f2f0a4a129cb3cd91a3014f65eaf2569b93756d2bb19166598717) (br 195 (k 5 10 0x14712b4ecb1a3915558cb67abd6722b5f19e28c9caad2b22ec717) (br 75 (k 6 11 0xcb56c18e5e3b93eab4ad5f1964f9573728ebf92b4ecab2765593ecb2cede58c71b38b3afa6e22c47aad372cf3eaf) (br 87 (br 207 (k 4 7 0x20ca3b59ec9596c8b25e88a5a84a2a45e72ab) (k 7 15 0x4acab22a4e99ecb08357d3745e8a516a29ca2aa32764317a4f8b5cbd568b055996959cc9493c613368a45e723462b631472df2f604cda2aa28aa13c32bea192b22c8a99eab156afb2e5e33d0932cab9bedc5765e8b92f9c8b3848cdd0d2b4ecb7cde2bab)) (k 6 12 0x15b22d2b28e4f5fdb70cb5591e6797e32efe371394552d5597e41dbc7f57c32d536793e5bd573728a9ca5b17)))))))))
(br 70
(br 175
(br 159 (k 6 13 0x3650145484a228ba3a97d6c4990e67cac95d2c2c49f3551551cec518e63fa0ca3a7697858a57091f4d14993b4bd1724daa528b506ca4e5f0967aec88a8697acc6c8d9ac8d9c794ac3) (br 165 (k 4 7 0x13b21c9f116c32ec84d1d17) (br 132 (br 171 (k 0 0 0x0) (k 5 15 0x11158a866865e4c9aa67aec9722ca1a5e67a539330c8be1ca317b22d6b98a5297a5763)) (k 6 11 0x16b51d7945c4c52d8ba8ebb25280d7451d775161c4c5295ae5e536a295d8c2d69dd1652b292d6c8b130cbba8a8f5718315))))
(br 182
(k 7 13 0x28b4712da19aa97b3ca3aa256932b1454a8a8e58a2a4cb045165e95a3a14b5196a2aacb64a2a622d745625318ba968a92f4fe5b0110145e5a9b93b45d594dd2b555b222f2d4bea2a3c4419bb7a9747544cf98aae4c67e8a8b5ac48893fa3aeca3abaa6d6ca4b64a3ad6cf2a2aea9b15978a4aed1528aae965a4a2b2f4465709)
(br 189 (k 6 11 0x22e2be5e2ed4b9fe3c4be026cc44a5dac45e635910e6193e8aa3a1a32d2c6ada87318bace4e4a1cc5119f82d906931bc6393aa518eabdad119784067268a926ca943662e97c466f51) (br 196 (k 6 11 0x539325aa12af1268894abb2922eec6c99a2c72624254d97a7654e875752c98a2aa5a7296a3a5643654a4ef6688cbd1da8cfc5667e9da728ea964c52d4bc6f2976b446a317) (br 203 (k 6 10 0x213475153b183312d72d0d196a631729a88cfc51909514b6459935797614a88aac812767f2f12d61e76297314767e15b9fcc53b8b92945d1da3915222c7cfe5f43) (br 210 (k 6 11 0x1115352f45c5ac5dad717b193147529abce51525298c24a3a2f4b10998a026898252ab288cfc4bd314a6129ca5a4b515ab96b55d17a593926569425594467f43) (br 217 (k 7 14 0x5587b5789e338fe4252d4dd2e4551631d1551dbc4bd2db7aec29b534ed2f96a2a84d5c336d797ebb16d3b979395363a9bcfc8ea2e5bc67d866e4754d9fd2c84a5a979762ef2d45509ab88b95eab14998a728ea5abb9f96b45e9743) (br 224 (k 6 12 0x8aa2e8ed1d6756c9d97e4c52d5257663cdcc98e6459460ad772f23a6154d97a6e9dd5c205474465e8ea6f3f22eb5d2c9799e5dacea3947aba2e33d171ecc1d6e7e5ad5745e9743) (br 161 (k 7 15 0x84d1c4e515a3d8cc29154255e4252d455772f2629cc5c57676bb9094b6a6a3d5cb5a2f4b0d945501c79518891d456b2edb96545014573622b2f4e51d4b71631f2f2d911263593d897e3d11566b645e973f) (k 7 13 0x6c94229cc32d56294a124c90956ce43648b4ee8ed0ab24b69ab58b5b0eaec11b24de5245e02cb1395154994a7e4ed6b45e5b11316369064c9394b51542593578a7274d9454b1e7c68e4d8e525171853468e88b262b5d967616ae182931b2a5444c5d1e7f2f))))))))))
(br 63
(br 161 (k 7 12 0x13b33c678b7a2d86bb2ee2fd860fd0930d2613b51b0665cdd3e32cbbafd5c32cbb67aaf63115b19765ae3a27eae27e13472a24e6c64e4af3653d84c5c8b9314e52d5ed173d83562e679873145468c7461cb5773f) (br 182 (k 6 11 0x356ae8bcb4a6c544c5769eab665b0eaba57091314767642517476b695a9b3f12d6099626f2d4262351) (br 189 (k 7 13 0x2ca7b5fca320d3b22cc30b5ac537406724fd375158265cc5152c6ad94d32cbcc466eb390dabcb44c98265c743565a20288cb66e8ea56304d58a92b8492d4f5374252b8b90155d4d29280a12d522e9ba7695c467f5f) (br 196 (k 5 11 0x21ac2ced3f0d5455459d8a2ced3e182a6b3cc34ed1d2128ed6ca6cae7f5f176476b69da5717) (br 203 (k 6 10 0x8730c9f2768ed1cb7ab6a3ac71729a88cfc4ed2b45509aba2e28d115359355cac9b2a4ced1d4ae7f5f) (k 7 13 0x13947461996b5d5d5b153616af3b2a696b369dcdc4e44ee6f115d8bb638a9a22cdcdd5bb1c5cc1b3698a76277393454d8ecfc9da56659154b5534aec64b92d58d762ed1558f2642563c38a2a7a8ea5abb56d2b8b8444d596ceccb5ad2b1826ac55092769fab8426629ba77614acac90998a6e9d9371268f95c455725684d367f5f))))))
(br 56 (br 175 (k 6 12 0x94a2e9693b22ea22df438aa12af22a96e1c33d0957dec619965accb22c4bb0ea357117a1d2c97a62889155553145d1d4b6b6a59319da573f) (br 182 (k 6 12 0xa4a7e8ea2a9892d6c95b22e132f1b298a12cb2d26cb0496c449b996a999ea396b4b53733d17b1947aba9652e7f43) (br 189 (k 6 11 0x30cbd25e9fc05150f665b3c9ba628b97a9f8c70a763acc730be4fa8c88982af5892f45c5fb0cbd6c8bd5ae2a4c51510957a7f2f4759f51) (br 196 (k 5 11 0x4eccba8abca991657a768686acecc3a1d5cad99661e76c752cb1a96a1c5c4ee5e98a96a1a573f) (br 203 (k 6 11 0x163186a5d5caba97470cb57a872f296a194352d2d51a573f0a327ccb30eae9fa564fc40d5e5e971aa61a2c61a2ea3a7ec7) (k 7 12 0x11715597a2f6331c49a5e5e9875716397863cbd319f82fd8eb5cbeaf5b09f2ccbd30ede6150dab85e9872f187319fcec2f284ce68e8b85ace55ab59395a509a6d2c8a8b1cbd4b6797a52d86cb29652d868b2b6459966794727d5333c4599696a12c9cbd5e8b8a30bf9da4d4730eae33d6b24d17a585b19e9722f4b2be7f43)))))) (k 7 13 0x2accf22aaea13470cb67a8f6326ec7a9a2fd665c55d426c72f1b25fac77b45c1569f51aee425874768e24ccbaf89312657aad2e61d5c0b55ddbb51dbd831328ba4c44546b18e6cf29c97558c361c97a730945eb73f))))))))
(br 105
(br 149
(k 7 13 0x2dccb9c922a2a5b31504989bb0925ad10992f5122e51927297cf54a534276c238963392131113a4a94acb27265cf5bad90b72626ec255d4b62265927a1d1c588ab689b22b4cb638b74bd4d25eac9a284a9aad32d724c46eac53b15)
(br 161 (k 7 11 0x2c5391724eaa64e5274fe7ab28cba2909514cba8865ae4ab0cb5c9569d8acc4688455e45b2767aa39695dc5ba22dd4fdb3190589a315514a2cfe6a156b7264cb908c32c4b72bd4f16f3f4564e2bf535166301) (br 165 (k 5 9 0x4e42dccb6c9764e67a2a2a7b665f19272979970d16b9f9ba518b599a5eb75155359701) (br 177 (k 5 8 0x1465bb654716ea3a2b3153ca28aba993f5353230d4f5193f5fd6f011b24c6030d) (br 181 (k 6 13 0x51cbb9ca9a6592268a224bccb446a73128e9e849d4a6eb2d116c8bb3657a5bc644e562888b76cc34a99564fd32a69462bd962cb3932d6f01) (br 185 (k 6 11 0x4467665a7a485274e8b732ea25bccb345118acc413ecb2dd2f27f116ca7b1916e51ac24852729b61659318892732ea701151588b732db249e030d) (br 189 (k 6 12 0xa69973d1118ca1ad951d0128e80d3c4667290a5b8b2aa5848326ccb988d94061a1b280aa2a2b2ca32b5114be325367b3b) (br 193 (k 5 9 0x1064d88362d6e569333b26261e76cb13f8ca624c61b111194353d9d9972f) (k 7 15 0x447564f65e4daac5687b19e2220e5ebb1274bd3d8ca9a98a1a49e02cb24e5bcc75855398aaa1b2a3c44a32b4b715ecb1b2aacbe3216e65a32d94061a2332f5367a4b51514a9ea9a8ac9c5b90d88a5e4dead87b3939272b71319ca5b61232cb4bc5b95b3fa7cec24ecb2de024061a295474fcad272b78c97959493c050d456238b)))))))))
(br 101
(br 161
(br 147 (k 7 13 0xc9ab64f0fc5f51c41a3c80b3c56ccfa5b0e33d5b4188e8b22a849b25b14e2ac43156a756c55dfd1e1f8be465014446196ad93059e670c614ad93059ea394eaf11e13acf23caf4188e1b2cf4bcafa5b0ebb) (k 7 15 0x4ea948335441a6ecf19e6f5fccd95f2f13ea79014f52b4df3e3642b8de83136c328c51a9c7356c90a02608e6cf2786792637e3d9f27d5fc3890c043f17c6f67c60b3d5f3385be0c8aa422960260b3c52a9d5e1b280b3c992be97af4d52124cadd774b))
(br 157 (k 6 12 0x25e6a93e5b9014555e8324c5788d465566aa8c8a9b2c72a626f4b2de5e2dd5ebb15e4aea72727a2dedec79192de5e938cec3) (br 169 (k 5 10 0x28f1926c364cf55c9c59497d44b5d1e3251eaa33d2f9ba1a49d4180857e729bc667b4b) (br 97 (k 5 10 0x1568f33ca6a5e6791924f014f51533d162d8b933d2c8c936a3) (br 173 (k 5 7 0x4198e4bd265d88d10167a6d474b12f80a1a21288a4e5727) (br 147 (k 5 10 0x1cd3d43464d9e8aaea97a7a86a9a9322a33d272b) (br 165 (br 81 (k 5 9 0x284ad6789940521528cf60c648ca028d05721c938097211d8cb652b4059e711016790e9b) (k 7 15 0x2dc2a8e24d93c8a8dcaaa1a9ba7ad7b461157d45565a791953d371c49f6f23290a6ad7a9e9b99c5e99e5b9cc9ea1aaf31c2df06b79374059e1b280b3c67adca399eab398ab3548363dcc5157a6796e33cb727f2623286a57af12f5e89c95e4cab638cf4bcb748467e4d7693)) (k 4 6 0x2ad9ec3a8c930cf37a5eaf946bb))))))))
(br 97
(br 149 (k 7 11 0x1b28aa3cbf1b267a2a93a2c1568f0fccf9399c2dee65fabe7f2b68495f4dcab52e2a52ede2334b5bd9e9ea8c93ade19d9f5bd4b9781f4bc471f89e5bc5b937a6a875f3f8dd4dd9ebb0a6a227b3f89e4e4d54451ea7a5ec7) (br 165 (k 6 10 0x80a322de6f2f09eb798f4f232aaa9e8acfc2e5654998713c5b1a2732be67aec9bcfd276c84999e8b16c9a9cd374fc9baed7b43) (br 169 (k 5 6 0x31c97aeca8a333f0bf80c9c53cbf939464f67f43) (br 173 (k 5 8 0x434c7121b7a5ebb17e9ec9c6a8d986cfc19e5e33cbf4bd37b186ca22b2cdc88cc67e4c64f43) (k 7 14 0x1370d907c379bb3c5b99e4187f2f15619f375d89b6acd91659babed5aecff3f30e5f97b4d97b1cc8b33d5620cab5dc9c5ed6f3f89e5fc7e4dd6f3da5e115b998e55cbd6f2de7f22a6eafe4e518c9a737b49d7707f2f13c4dcb3a0cff6f5d88caaa5557751595314567f3b0b64d95657d2f07f67afe9791f375d8bb9388acdcd94667e1b217f39576024de2aa31b28b31c9b90697adebb4fe7763)))))
(br 93 (br 161 (k 7 13 0x2726eb3d2f23c939ba5cafc6797e578ff930ab8a9726c8952e6f36331f8757c84a32688acd96834b05cc55459ba72c3a4e0836a9fc1eef78749d7e4dd2724ebf3793961c60f1f27578d960cb756c5bc549e969a8d152797ced3f) (br 165 (k 5 8 0x5bcb7a6f6354c86a6f2f2ab3f13797a8c57ccfb1a5ec9aa6272cf57c8ccbd472b) (br 169 (k 5 12 0x98d445ecfe57a5f374f49fad25694660ab2889ab1927e57a6c8cc9c8cabe18da75ae4f2b) (br 149 (k 6 11 0xc1264b74452f16e88a5ea689bd554d8a85fb74954dd9e33cbf4beb76329a30e37a6f635baf68ce4c14abfc18cf2fc7f31d5fb1963cf9192df2614a55afc8fc39372ad5f4b6dea3) (br 81 (k 6 9 0x137137ad8a76f20c41919558feadcfc4c51931c98ab7879f8fc86a6e8c96f2f232809725292646556bf) (k 7 15 0x5fb0f7f0b735cdc9b16f5b1314667e63ade4bd8f5bd3f1fef65fa6e4fd2f4355b5fcbf25f37b186f13c5b9aaaf1fcbfe193f2fc5bd8f66832c69f86a95b635fe8cad8d1c648cc34a896e8ccdc5bd6ec7930ab5f9af418b7c5ab616f6726d5bb18bfd196f6bc5b61c88aff0693)))))) (k 6 12 0x1532721168f33cbfa1aa6286a9d3c5f2fce7270d99396267d8c2199e49ae651e9651dbf39aa654ede364cfb1abc58d6e4e66a33e864e53550e968ca8c46a4e8c936c7))))))))))
  · exact (br 106
(br 105
(br 83 (k 7 12 0x8dda5134645a9626683b90ab9234bba694db49b48995a48a125899a1dc8547d7224cb9434ab2b49d234bba6a244495611240c9d6a5888f214a147d722ad112359b071623a95e5591a142b1102992ad7297) (k 7 12 0x94b0ccd24cab2c49d95f8995e5899a5bd353f25c8996266c1c27f575ce562b69fd5d7389a0e4fc8f1eca6a7f130752ecfa47c1d5e1335b28aa5a8f4d29e8ca973f233078f89a96ea3c7c57c4e76b920e4b8f641c975c8af22c975895a41c8f22556498274ad83abc935a91f4ec7b49d6ea1))
(br 135
(k 7 14 0xb12b4d131cb70c12354e5a95a11f444a16394eb10a15391ac16b96e930c12dd265aa0c294c12258f50a6635c8f498d750d5b4ae7629cd120d5b23cd788aac4ad4326a95c7d3b5c9a250850ae4ad31cd1234b72d54ea3111529565b91f5c95ac3)
(br 140
(br 131 (k 6 12 0xad89aecab16a4b956d71325596aaf28489b442d5ae89b042e8da29cab5691fb6ae489b1c6393b44556cd) (br 96 (k 6 12 0x186284936ba267d0a1224b93edf46ba264d0b52acb99e97409e3cb5caf2e4c328b133edb444eda6d1424a9a28d25288888ab2a1a2afab6aea27789685594a67acd) (k 7 15 0xa7254cd10a66ae45a99aa108bae5464999a6396e2e58610a57ae4a1b48d72531f4af4223c61b5c94a6b1f4af2635c8f26d2b47f0a970e64991e8fa260c2b918e49a852e13655ae4c7344da1e49712e3cae45cad4c72ac66a6ca144d6c44942689722775944d295699a284b93370a336ea47d13516da44d0915ab99a8abae4af2af135267b3f)))
(br 90
(br 175
(k 6 11 0x30d3b2bc93a7629e265798650d0d23d3625d5a932cf11136a11512e4a16846ba26a1e4d4a50d13ad9439fa0f55)
(br 180 (k 5 10 0x12529ea3a5f1b544578f7334fd07226ac91acec8457a764a517899862bdae26ca3508af285734b) (br 185 (k 6 13 0xc30bb2adae224994d88953972508b72874245cabc9a944d926558c744d17a5d6c31d174d95661b0488a423c9124c97307) (br 190 (k 5 10 0x23e4995e50b26a517268d6d07057ced832ad175294f59d4335d8260cab45eb622455ae60f4b) (br 195 (k 6 11 0x28585112469575b14a68942539446d0d7bbab697172c4af33f2f307185528a32acaf1446d1ae97ad93b49d139f8a731cd720cab30d822e60f4b) (br 200 (k 5 11 0x2956d2255d18952a0c6f13228572972ad070a32acc357b02b28d1498a324d428fa234b) (br 205 (k 6 13 0x52c349d6756d14a6d64c895744bd6c86abb3f243070c364d854b9514eca15290d5767e2da9b20cab30d82445254860f4b) (br 210 (k 5 8 0x27e8356d07172ab242971654971a5692944559ae9118694968571436db4b) (k 7 15 0x284c32dc5c8b94d98649a5c21d7153883a4c772bd36136a73d831c9c94a2f131ed8e4cdae2bcb935d0622497295462e4d714e4c972a55d91f35cad61d2c83a56344b95793b2bcad498d788aac40986559575451b4852ec991f44e7e2acd1ad93d83888a2457a76619aec9a5c9d94226f26a51672854b8524e9da2697cfc08953a4ca19e91a86b048da3e90a4a88c1e97af)))))))))
(k 6 11 0x93aee4b8d74f20d6710743266418a118293a7a86a72762ecb952ab62e5123d92e4ed86d70c799aa65954990a2e485275ce3624caf928a9c9e2307)))))
(br 97
(br 110
(br 88
(br 143 (k 6 11 0x1292268a35e1e93994514ee298be6ba2e73252812964ba1e8f15ab49ae4aa7435c8f94a82968299dd5b1b) (k 7 15 0x94a6b4925299c449307725299c44934b51e11729628d68bae69b1299da5a4991f432361329523c46eb635ae677252558ee89b384091e77d184793c409df1e5cc3bae649e2296e8c5590247e3cc64ed1124ef68bb5c5a559a28bda2f572aec0a239960c2325a65948b6a6b2d24d11479274ec4c62a2696a224a4ef2b))
(br 96
(k 6 10 0x41a647125c9b25494a5a20c9b23e224f51123d2f4caac4d529564914c8ab4451b2e9293aad423535175114d9564aa3ebb047dac65a775924e524ac8f9268d9a8baad)
(br 68
(k 7 13 0x15956946992d4cd146c0a1a84a92b4840da49912309a69815a4b0d454943486d371211f3d4344af12a4a1aa2a134dbe9275548f24e95cf4a68ba5691eb6aab21436b2a508488281568ad2acd23a8ad28d322656a2b59a28c47ab59d62495d84518f295d349952ca4518ab4a54a4c97d595294b481114992956b11)
(br 72
(k 7 14 0x23c9d3341271b2046127596275064a91ea523e4791911f414c843a771918e9914347cc7408e44c8f2479744e98ebe9a66a24d4a1dc492051b46ab424e8dd050d4cafa14b5652f44d33455f66a23d4ab51414d4992959632ca535cb66055529676ab11b4c8f28c89523d4a1332752c97c6d564bc55ccd4711)
(br 60
(k 6 13 0x16550d4d4b55a4e98a5aca44a4c75b4415655a6296b3506aba95aa509b5299b110813f8a3196811cd4a6284da956a21329b7852902cb4446924d3a2567726cd76391e09b27ada1ca94ad2d63699)
(br 56 (k 6 10 0x2d4fa2aa8a1052152ca48893a4692a1a55b190ada0a4213b45554a5596530913a9494a208b529702d88b50f493276a227420ad4479264aa94c21464ea961299) (br 52 (k 5 11 0x89882438479fcd64eab44ea544a55acd12a668c24ea94c50439fcc72755a1849d255815298a99) (br 48 (br 76 (k 6 15 0xd4a32b510e97cd49aca54d31425e898b56b6d1455bd299aa7a8895b8115a9d2529e92ac0adcab1045698ab2957090209dc9b2b6260fe779787f1d4811cd2aa5) (k 5 7 0x1564e94556cd5110393355a52ca45693a32d4b09)) (br 44 (k 4 5 0x9d294c526a52a52b513a5596a2754a99) (br 76 (br 132 (k 4 9 0x13aad314a32ac3a8224988a108a24093aa5) (k 7 15 0x358a232ad45a9b4c527475654411264ea9410e89947355368a24c5d1d6b2208fa52e0436ec435841094fe638811d4cb24d4a514a55a91124d3b510899fc8b252b515cc52768a31457274328888255d4b5450f0ee65d16b2274fa49)) (k 6 11 0x5440c4195655a093455a93b352b2b6c4444429156cb24d3a2758a2b3115156a6441cb34410cbcca775919b21568392b52152ca450446ca55a4a93a2b54b09)))))))))))
(br 98
(br 75 (br 166 (k 5 10 0x1524f9467728e4d444932bc4ae3e88866946a92e59649c3c205525c9332d) (br 180 (k 5 13 0x1e495336fab888a1c6ca815645d23466a1e96ac4388b25b9465885d2c55311) (br 194 (k 4 6 0x1a7292824688d9492d589554b6235b) (k 7 13 0xd1936bd98c1dd9c8c9a6771a687c5c446329685d265112c46a444b134d2d288d34b4db5b2425cd2b6988d16a9d336324d5294452b9686345e1fbd1a623c77d193b09f1ebdace43e2e256d35044e99b1913e95a3692a22b3a5eafcb6b7af09b45e1eafa965cd13698cd8ca5a26c58a224cb4d194b6b7a12b6a18a6117adc7c8cd0cee465964b4cb2bd1e4662656d3793)))) (k 4 11 0x5c945552c469d046511b58a827920c8d4b539))
(br 86
(k 7 15 0x34c23ed34ad19408b5258d349ca4b1102228a22e91247c9b23d624c89924cca4192d52d0d46849a2e9aa8e5bc7d0d1478fa9e2fa3c8fa1ab38ce8bc4da632c8f55d345592da6a1a43d2d11b8c95647e1e969268d9488fc3cab58b0494a368691e16e63c7c31e9b431f4499068f8789b16d3b32d56a5)
(br 101
(br 140 (k 5 7 0x13d44cb925288b3445d2b4bad4595525a9736912d266522366a33622c1) (br 160 (k 6 11 0x9d2d4b910f4b65e4b48d27546265699e891668cd2ad2dd08a333726a521259e5b5b13d5295266a5b4d) (k 7 13 0x4793a498a344512a514643a5c0f2972254a668892943fb06aba569754854a5ccd5184ca52a55c84b9ae9f5b58313c634ad27559350ca7713c6326b2b5acb466946c7a2e5ed6726a94c5c94a238552894ab288a949e94aa90a594ae6d24a497a4248946a5112cd25e519174baa69a4d494cf46b0d6a19af2f11a52c8494a2252b35830f)))
(br 87 (k 0 0 0x0) (br 92 (br 143 (k 6 9 0x772249b4ac4969a4ed2d948a53066b0f095d361f4114a14b2d43cc19aa82b51022c4994b92944b4d19) (k 7 14 0x8cb5c9b44c2e89213cb7a69296089eb5d192328f26ca6a6b2b1354ba3293c4cd2534c12944629a9aa952914ab118cb413641a5c89304d23f286a693d1f54d6ba2608952a6a58b5c4b9a713145238d686a4e89a6e5a5b06352a52419329a89cb3aba8a0cf436cb50d4ca94895a88917c58a5da62263277)) (br 96 (k 5 9 0x4963622d6745e52638b547c3c0b4691f4ca31eae4d6db2d11aac8a22e83991e8d1462224d3319) (br 82 (k 6 13 0x992a50d23c8d2244093a26d8e47c3c1f48d434eea0862879734f47d2265a2dc5d2663e1749a88ad43e96d504d20d25d084355d49a96a22ab) (k 7 13 0x12d14d24c8194a2227a9691b0f126d32ad624c93a890d3264ab275135b21a408891c49b23c34b02b6cb4204ee4ab4d6211eb14c93a4b53e4b423d6230c4499275569722226a774b51f11a86a5b111024c9124ee84a0a5288933932db854b89ea5ab11d49d16288a26d2224815a4dab5)))))))))
(br 91
(br 107
(br 82 (k 6 9 0x2ec8b11610d565dd0c559162189a2b8b5142dd4b576176575cd0d2e4fe8313a26c33559061dda35ed5345d7733) (br 96 (k 5 11 0x334954bcb10e68b88314c734597649b74a12d49aa525cc6441936a1962999270f) (br 110 (k 7 13 0x2548ca529aa74b508747c932ad2f4e87747cab5aa642d532889e44394d46a7a505322c2cd4f6524f66aa90ee299369ea42a10baa74a727c1ccee991c44ca8434ab29569a8645c39ad4cd275361a7291299998a8127526b1) (br 140 (k 0 0 0x0) (k 7 15 0x10f20c9306514ee62c4b9b08a0a5b4d688a6ac5299eb4c969265cd613453d69ebc26a94ae4d1555a65593d26d6a4a5111634d87a5ba121e4a494cf5a649e4c4097294843a52d326d622ad2d43e9b8511f69a5a24e1f7725223ed326d6228ed32ad2d43e9b69)))))
(br 83
(k 6 11 0xf73f3350f127514bb4d8fa346121523ca3511236b166b7422da25a9565c9425da9466a4e14c93879425a92716254b35ba08a2eb3632c10b166a7620572085b3a1aa7a128747c7d07958b35bad3)
(br 143
(k 7 11 0x49c2bd094b8b949d093db142e4ad4ba3252b3487b44879725096a33632c118a6884ba1e3ba4c24c8754a0ca36694a1213b8a6379767320e4edd0b93d8e23e906172b1234994a93b2452742542162cd4851956835906b9254a14b82a4972b49d94a2258b35bad3)
(br 77 (br 167 (k 6 10 0x119334ab10f9da8a284bb93956445191e4712c59add0ab689425c976a510f2d58a285ba97276a2a4e20c93878cd2e632c1) (br 161 (k 5 9 0x2731905f2ee764a4b166b744e97666a9427ea3a2e5f21a2f6298e9721e6ea32c1) (br 185 (k 5 9 0x9787982a3a4e7310f66a8a93ccc5da0c58d0f5bd170f6608bf273992645d075b) (br 191 (k 5 9 0x45d8719a3dc3c294c187a8296d4c52a8c93ccc4eccda9887cecaf49aeec190fb1a4f5b) (br 197 (k 5 10 0x29b2b21faf519064aea69991c43cdd66a139725a55a321ae565f) (br 203 (k 4 6 0x2e4a2abc4ae5a8792b6eb3509) (k 7 15 0x51e5663a2ea320d3309396c6f20c9da5e5a558d1aa866cfd1731d2b8c9ba5f0836e88310693b76b652843eb6831bcf67709354cbfbb117238ee334752ed83418abcac296570f45d4649ebc41a662569fa2ea324f5e4cc931ecefa3))))))) (k 7 15 0xc13744b49194a8252b346ea663d8974242a59add2bd4614ad12844452d1e4a966b7457916c51566eb04bb418b919a84a76dd698bfa12dd3047b22283298231279f9bad31ec509baa311968972569425d93f375a660a0cbf2b0c52ec509096eb4e5677)))))
(br 82
(br 85
(br 96
(k 6 11 0x10a88942a1a9c49a9ea194e9b2428da2e88c1c8f1292b68a579295c92b26d079d894d14c793cb44454e5c9454ee5ab51723e92b5093b3354fa191f0f)
(br 93
(k 5 10 0x41d434ad090a72e4a190a2241e4e2144aa85118d8522224f4849521d02d7)
(br 92
(k 6 12 0x4ec535b38d933a392f2d2841cd0e5a8f254946878871e47325ca9308b544b2c7f0d7968d228d96d1)
(br 102 (k 5 9 0x10aa1061408f2489094e4794b54e4253920c9350b2c3ca722065284ab4af) (br 99 (k 7 13 0x24c2fb2eb988711d214be4ecb0fa5095a23d9c28537431364ce4f2b1269599688922409424f5214bc398a649d9d2b93a9c2e92d24d2a2b4f251c1c4b93621c94a5a794bd2708e97d8ca621c9b1be660b637937470a497498c186627cf496a6649c843c91653a86999263ecbcc6d70892b5416594e26ca75092709) (br 107 (k 5 11 0x21e224794b4448f24f9e86359d170be508f65393e5e2449325e4213c2345c8324d0ecb254af) (br 87 (k 3 5 0x96a82cb28495) (br 101 (br 132 (k 3 5 0x4389790946dd1470f) (br 147 (k 5 7 0xb1a673d0b2449ba96a1c5388e2b90e21e672f21f21) (k 7 15 0x67d2f2853d25a949439793512f2d43e4251cec2d5123ca1c9da6c87a528b90f4a6438b14528e5a21dba28e1f8123696a1f7710e3c8ad51a436d08517441538ae4b96751cf25150e51d8c51682909212853b879455453312e5a90b216ed64485baa0a1f4f))) (k 3 3 0x44453a0f3b)))))))))
(k 6 14 0xd1304d71828d15a6692d5c9ae24d82970816694d43c899bc4786a16a2238a4c49a1d176384fa2ec75d8eaa114e5788f5189d2edae63982b514e4989b5193a4796a24ca76b843a049327576dd))
(br 79
(br 88 (br 105 (k 6 10 0xa1254c52b456ca4735849d0773d92e13a776e91b12681448ad9ec40a5c948e6dd6287712a50b756a22444d35a2d727e2ac811cc9135dbaa7) (br 135 (k 4 7 0x99877a1a6c374b5304c7498e6a7) (k 7 13 0x2e4d731c66a4cbb1ae9692da18d731863c1cc15352d9989b35cc139946ab18e0ab398c649b5ca73da7e176ab31cc583d0417313968314ad6695f2d4994615e35ae495304ad55a5c13651cb55d1758a5d98e689ae4ead44896a50873274a7669a24a4a9111249291ce76c10f24b511948e6cd10247b453621c9118b273442264293a525393acd45847c9ccd35cb53455651976dd))) (br 136 (k 6 11 0x63b3483c9caf1bad720e479ae6315e4d9ae731964d9ae5a95e830c159e4e6b92a3750f66a97530a16695ea5976d30836691ea3) (br 148 (br 55 (k 3 4 0x1124b9bad7) (k 6 15 0x1ae939ba63a1233936cb5252d09b37596969d41aedd43cd365a9249c9b35e7657d6432d49216b25789c9f9824b9ba214af13cd410651b747b25d964287328cd357a5a81)) (k 7 15 0xdd25c569825dd345d96a60974569165d84ed276594eb3a9f3f25e92a5b4d18f0724e84a3296b7497a0a044bca3408ba49d09a38b92ecb516add15ec1ac9214bc69d1d2da6a6435ca73d8c79f91a25aaab2cd12d4bb31e0e4b850a42d72d4bb6e84d8e648c9c2e95ab92bd8335))))
(br 76
(br 85 (br 107 (k 6 10 0x2051120c63942658329a26d5c9534d0815c93a5092d4445d235625aa2418d724e9525aa5c2c4a95d9422849b639961f56d4b5725ac1c4bc9327596a59424a897b2c955a962dd) (br 132 (k 5 12 0xa94fcdd8bb0e26b3d28d2fbba4e53b2cb115a5092658b1cbb) (k 7 15 0x50d4e52e0e8b942c12b4b50f2c1a42cb13d305ba5495a1ba87a42cb689a611ecb24cad5a96263890b04ad254b12d4d11339ea42cb4dc9c25d4e8391e17d3b23c9f8f64715c699469749c51c1d965d845d22519123f8ae93a0ecb1a52d6893d5352929b5960ae420eb9305a25d9421428f6992f4b52113c8ba8d96af))) (br 110 (k 5 14 0xc68b9a477284934db5c9744cd118a8996ad322ca3) (br 96 (k 1 1 0x10f) (k 6 15 0x5192707224ad6385cb229ccb4ad62a849695e5c9ae9713a8d8428c6971ec7f21c8b20ea320e4488943a9d720e6972e47b628838f644b5d3f5db4c639ae4d92e2345d62ad43d8d14492f0f))))
(br 73
(br 88 (br 137 (k 5 7 0x1546295a9708763a84639825d9a2b508bb5cd15d8cd51936dd) (br 132 (k 6 9 0xd725cbb18e6b98a5dd042ad4e12e4a512d723ca76398b0f18a5d893a24976b88146cee23f4d2254ed3) (br 87 (k 5 11 0x839126894e39a524eb4c839126b93a972d4479365a9a666982ab) (br 102 (k 7 13 0xdd152a79ac4b65254a72c527244a8440a8a53d3d34489948974e86e913291cd4e0c596a5ca163956d712e55887a52891c54e29ca62f8d63bd0c305ae25a9493ad76e94227e6d374c155a6c4d9411826eca436d3517e493b1f) (k 7 12 0x14ed32ecc7304911ba559761a5a29b1ba96a8a244ac922979491e17369a5a891ec0334590a5a88b74275a61991718d57075d85b5454bcb44ba8231aac3d8ca4b5130f638275a7591a5414b496a35a243c9712d39b7582d7))))) (k 7 14 0x3349b2b4c1424bb2bc3458e2fecb59c54e4e9da334f9f8d72be0e4cd2d6e92f41182344bb31cc1938a16ba1257cd432cc71f4ad20ca76691e29f3f3064e31cbb8495e334d16bca456cc126e4e1824b9ba8cb2c9b31d9a2edae35d5f11))
(br 70
(br 85 (k 7 14 0x1646d43a424ce5ecb25aa5a52c1182b114ebb1212c5825a893b067921d969b0b15d9075a92e65b5c6babc4d94251d4d2835913a3f92e811a2348f2609521fd03290a743cdd3e93f18cd62a5ae29d4311658a1304571d55e107539ae6ec4441d4f2d214af0b288a8562cd19a569a309) (br 105 (br 78 (k 4 5 0x25cee35b5c1642966a92a1) (br 141 (k 4 5 0x18ad741c318d640a9cbb) (br 57 (k 3 7 0x3da2e4a91256a5caf) (k 5 15 0x628e26e9124a95a3155e3f94618c3334e3f21d4e68976651af5312e51897668a129d5e81)))) (k 6 13 0x1225aa6c8134444d2e489948f029c451f286a68b8ee52466c3cb54b4c61435345ce6d70c5969ae5a982af1453365a879ba5a90968a8c4d888b752d2d5ae60a12bb)))
(br 88
(br 105
(br 83 (k 7 13 0x1073744492e2bc7f488af25c9531ddc41f32a595e1dc5b2bcc75f2bea6a76168af31d1c2248b25cdd3a857ae51b288974fcdd9484a9dc5b2bc8b3189c8392e6e8cc458b907aaea5a8146d2e4ad139f8b92be0e335ba3f1134d42069ec88e74d2d4da222cd838d7284cd448a135dba8727e2250742a92272cd88942ab) (br 85 (k 5 9 0x111509a2cd24450abc2045350ae42152d4a92e10a9acb57221c8950b5c444d64b53bb39432b) (br 81 (k 6 9 0x5c9029745c8715e9d887424af95ab6a79dc378c62e4c517d0e4b94d25d698bc4c2be8aa98ad4e9412832d0eea7c7d7307) (br 93 (k 5 11 0x716b9ba9d10223e29a267b4243f22cba952b45787747caf4245cc4cf6a1) (br 69 (k 5 7 0x6d669cc872742852d1e4da4ed1f4b4ad90ae45c90309) (br 67 (k 5 9 0x22450a5ab94ed09173130c6d70974a50718d173592b4fd17898c54aceeaf) (k 7 15 0xee7b40a84a92241ed724498a9109d37a543168a35d2b1c4dd224ad9482e8da489943c8cd6b8ba969dc6bb7489254a1408a3acea7b5d078d93a14c35d3f41d132992c28a2e6b0892b4771ae3e47e9e47caf2152d8386b9583d8998c46d296b8ee359078fa267b5ca5c50877285727f)))))))
(br 85 (br 81 (k 3 7 0x1072b4d1374bb31c8f) (k 7 15 0x43c57a6b2d0d218c73578d788a1e35d2796b44b5374508b92b4dd28656b3ab61429ba1857a6c6ea85ae50c99cb4509a3553760e2143c8ea42c44a153b3441dae11ed76eaec4b4a16b850b5d0e29ca166a12c711e4ed3629c9b6695ec1)) (br 93 (k 5 9 0x35c26c8f2229528443a75ae26da2dd02eaea88b75076b98eb5) (br 69 (k 6 11 0x23cb930441d9a8990ec712d23d5e1cd1329c25a6ca35c94d57d4121d8ea108fae55b2448749d8e689830f1a266946dd) (k 7 14 0x5ca1e60a5c39a223bb74a9a261de36399a2b519a2a496a22cd6e831c3d2d0ec7711f1a6a6734b8998e6cd508634cca99cd6a2671b28699ca48f1cc2991b3191f8f45d8268b5c5c96a334d72d542af15a63821572971128990ec79687b0f644840e2d073152f2d668a129c1ed4e4cd4247cdecd1774bd2e176b6c5879a22b25492d446524eb348991ed16e88723cd12bd6aa3)))))
(br 136 (k 7 15 0x68942cb304bb31d0e182a734cbb31e96122cb53d3f56e5e4a8c125537270d294a329c886a447d3c91968897548dd27e515088326c879063e9366e8ea34a44a90d2a1608838c6a711948b2c4ab44839baa163b3428d9644906478894a88cb34c1554bb50936af1075a9226e9425483ca3294a44d12bca92859ad7) (br 148 (k 7 15 0x5c9366b919376b2cb18242cecacabd2d06f6595e96df44d9ae95aca1b491334ad276fa2e4cd274ad304ddac9a487a5a6e90f34d194b4dd34cd45f4c12d466c6541375594d5962b2cb4d49a4d50a968374c1be86bc64c1376b29ab2c659366bced494b4d25d1594254f49d3f4d4374976691225e5e909478f119209065f6bf651ba8ce759649cd750c6ba6d2b29e7645d2725c45b5d5e59d4329e5a81) (br 154 (br 52 (k 4 8 0x28491274dd3446eb04c71ba6b9a25d98e81) (br 46 (k 5 10 0xbb155839559fa9a6eb2cc124e6bcb45c9764e98263a1549) (br 40 (k 4 11 0x4935c9146450a7ea6a5a2690256ae47952509) (br 34 (k 5 10 0xa68fab9274d131cb53741cabaa6a5a6eb045ca5a3d8d131c7b9f85aa1d211e60e4b9ba81) (k 7 15 0x3698250852b9245090509b57284dc45c98e6096a6ed643692e9f9bb4112128cf6152cb2d4bb344c71ee7e2e49b2bcb52ecd135cc783853ae49d2d4c74b9ba810d331e7e1527ba68b9274ad2d4bb34435b5cc783827a751ac5765ae4d72ec9d31cda6e971608b450976639a25a8cb2ec9131c793693f41ca1569ba3758239))))) (k 7 14 0x334a906b20cd766a846b90725cddac895cfd4d3749766884b754d4fc979798f51b2c5955b53e7e4ba0e59525a6abc2872f59c8728d96698b935da25796a5d89b49c9735d9b3b1275c95e4d8dd25d9b2d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, true), (133, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.main
