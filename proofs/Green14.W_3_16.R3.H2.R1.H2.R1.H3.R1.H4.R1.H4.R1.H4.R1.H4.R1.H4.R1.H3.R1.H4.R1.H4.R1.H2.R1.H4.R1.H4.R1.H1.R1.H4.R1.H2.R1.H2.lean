import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x420040000080000000000000000000000, 0x209ffb2402000000000000000000000000) ∧
    ClosedState 115 238 (0x20040000000000000000000000000000, 0x8249ffb2410000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 93
(br 107
(br 88 (k 6 13 0x81cc51b305014844aa1a6688f68a024de624c4b3490f36911b49e02908b095a81cdc8bc366226f313063b3918280a649695e81ca494a7a8a95b09) (br 104 (k 7 12 0x15152497a828e87f1bd1b3140423aa19897c37eca26e86ded674ae5e284998e8df46c8c4f486d452140532284f251d018c92d94b04a0a5ea4891a1a9912519526a25251ba3c1ca4b12b4a128ca52669296095b15) (k 7 13 0x2948ea5e2d4ea4e891a3b49266a22b6ca8a883ad4ad1568dc8ca545632a14a44bd41594b59ca528c85ace48ad251950820d96a52d4a13c8979463fa82a54cc0443521404f2b4832cdc96a071b4348f204a0966724352127290a8446c0532434286da53d1cb6cf51528b018c898a5519404dd94b0424e90aa2dd1ba5ad3495c8c51c554309)))
(br 102
(br 100 (k 4 10 0x4e8da3c8fa4090a60b7519132a7) (br 96 (k 5 8 0x46c0481434214973ca3220e97a0d32d121a4ca9c8f95edd) (br 76 (k 6 15 0x1f52f5051d242234bdcbd41476a24bc8d5074211a75c6907bc88f1648326c7db283aa0e7d232ad26c7256d1f50519128575049086aa8b3b1d8ab4420c9b68a7256ac42c55b09) (k 6 11 0x568dd2b45958ce46e89d216034913a46898a72ad26d6279425190514bcf28ca12425491e51946880a92795a4591028d98f0958b44a7))))
(br 132
(br 82 (k 5 10 0x1215692a8cb2cdf31c47d15659566f91a4cc8ac8d8ea12324aaa4b1) (br 77 (k 4 8 0x29a5f4549717add13ec747cdf) (br 87 (k 6 11 0x4bd1f37cbd32468ad23469a511a2a692a6f97a699965f266b4a3e6fc542b5a26997a971375148f2ad2a5493a11e9d2f592514ab23c8323542dd) (k 7 12 0x9d6493d4a5a28a9448ada4344cb28c8c47da29591fb19474bd77259611428fb452b93b7447d472ada24ca5c152d129ca28a8bd27497b25ba4ba1c2a5a2538c9345ba2141d4816896a5e996a109d47d9669aa4aa9964dd1f6e8af9072f2869ca7e62c9264fa5f))))
(br 142
(br 82
(k 4 8 0x31e326ea84df2c4256528caa4c1)
(br 77 (k 6 12 0x49d1715e8fc1d151374c6bea3a2e8fb44bd0832553747da2c12be93a0e8b8de49d174f92957b742324c9a21297ebe4cd3e345298fb1c2c62a6e91b43582df) (br 67 (k 6 14 0x2a4b1232648f24a4fd5891a1f4471945f1ad3718e94a54834c92341d1537552d1131185926e840c9334cda94a2a83a6440c834ca5cb50974ca35a2cb08aa0521184dd64952a7) (br 47 (k 6 12 0xfe418eed115220d92609baa133691a3e83b2c242a11e461648c940a524c9528c8792844faa4504971d53d456ee94a65a27d) (br 87 (br 101 (k 5 8 0x83a2a994652920e8ab2464b7483ad298a2a9489f235baa9) (br 80 (k 4 8 0x13948c8fa6f311069bc1d1525cc1192dd) (br 74 (k 5 15 0x3040d63ea642d37556a287240ab254a3294b449d) (k 3 5 0x1d55260891cdd32d1)))) (k 5 10 0x5d63294b4424f151b50748da28ca644296323f2783927918a1255bac91964a42eb45baa9))))))
(br 147
(br 82 (k 6 13 0x40480ce463ca418ea165c64d3080a332f0fcaf47d966f9a699252699ba4dac44044fc65966f9a64a962a90995092a94936c1) (br 77 (k 7 12 0x46c8143498a829088f15eb211ac148c8dc5532436320ae395051594b442c4f210ac1204b11e652dd2f48a9ba0be6eabc6f23cae5345ec8c86c1d1512add4f90324d1758b24508ee5ea3e47cc6b982b97d1f4185ea7c8f4b646c7) (br 62 (k 6 13 0x48cd31a70725cdd119689524517a6e953411ba54a3448d1924683a63594a5a2549be69854b449d285ba5e97741c41b7592af) (br 47 (k 5 8 0x4a5a29520c8f1a29c9ba40d92a106691b2c4ccd340e5e2a4dda0849b456287) (br 42 (k 6 11 0x1325596ad129cdd2f4a9324b10958097a5892f2a4996889caa4995084553250b448d1ba8aa0ea965992af) (br 37 (k 5 8 0x9334d0317a649964bd779994d324c1818ad69926af) (k 7 14 0x15686a52af246a69824a5ba64894a8297b446eaa4c94050f451825888d4bc9f2c5522a6b232e7234cbd3063220c8f32d920b56495280cbc68a028d1a256ac50f3106eb24a94065e1524ab451a375624a5193245498268993590cb34e32465936d578b44a5a254992588dc6e89525cab2d5a2344d35499237562106c913294a02d11626894264b74455526e8a926592cb1a250ab55e41)))))))
(br 87
(br 172
(k 5 15 0x9f40e4696a5694a1aa0ad73759d5f55d1726edf)
(br 177
(k 6 12 0x12352d434556713d40646b5a5696a528acdc57f3651646b5c7c4dc8f91923535415ae8b071a26e99317)
(br 182
(k 6 11 0x86aa42f64281a2a86b2486c64242d1295012f4c14c886b45015491f37e32465214c569534c13759345)
(br 187
(k 5 11 0x123436a2b0b45494052129286a42c94a448d2b43515549074353d4ad1f4559247e5331)
(br 192 (k 5 8 0x5849d2ad0d207374a454a428ca52344bd32d0329a80b4d324bd9345) (br 197 (k 4 10 0xc98b9be838ad97a4c83dcd0334d33) (br 202 (k 5 8 0x202994e4a91bf194a48bb24455529c9452ad6143632948b115d9331) (br 82 (k 3 5 0xcb37cd32c4c1) (br 62 (k 5 9 0x509a2dd5a49741c325012a686325012a519c8a524391b31) (br 42 (k 4 7 0x4e486aa486b248aca4549329ca0264a5345) (br 212 (k 5 10 0x252d12f4a1404a91a2c1374c9192ed8cbcbc8acdd1f207173794b25ec946529c691fb997b31) (k 7 13 0x32483a2e8f20432d529c99337192ab25e8bc348cd848fca430632a48d1948285bac1345522a4df304bd34d3213ea1344dd64d1494a32404df304bd34d326494515c811929d2ad374348fca663bd123979be22edd25d4d48e3e3060fb322e6492f27c8d91ad24a4c96e92e34e0e304bd2344795686a6ea9525294e4435624fb26639f))))))))))))
(k 6 13 0xa4a533747c47d3e2bb242b93e64a02c709f2f66e9589f8bb745893751d194fb7c246c74e54294a32699321424aa5251b1cdd26d622028cb2c95548a16091919701264a9306b2a5)))))))
(br 128
(br 107
(br 105 (k 5 11 0xb5a9ebbad26ea9b0d46499145989ba8ac5c49e2a4c9bb1b) (br 111 (br 141 (k 3 4 0x525635cd43) (k 5 15 0x28c5318d2997aaea7906a19439bc843053149ae6a1c9d6326e93c5519)) (br 141 (k 6 11 0x7f53cb793ea7aee8bd0d2f13ea7ac6458ce45cfe831933353949e5ea78418c6bdcbcce5f88bd3c8f1ecbf3fc8c266ae344b126692524832665a53c5f2732f2fd42a3) (br 81 (br 177 (k 3 4 0x90c5d3722f23) (br 171 (k 4 15 0x24c634ee5ec4aeeb28663da8721465154dd23) (k 4 6 0x24294a332f22a94cdc90a2b17))) (k 7 14 0x106a197d7f0fd4f13c2b9bcbf13791a86cb923499835cc2f25f436fc571828aa4e4eaf08655af61bc5ec86af418c6b9dbc1ad065ed1791d8c49d4d91aae48d574192365891a62609618ac9d26439fcab84c92f57d0e4e50d5b5ed5758d061828a933274990e8b)))))
(br 111
(br 102 (k 6 13 0xb326c9226cdd29d6268d248aa3686855c552f4b51b43692acad27915a31d2746d6260ce44093a4b48fccc918d95624caf86aa42bd5652636245394e98f19) (k 7 15 0x90a2a8ccec2fd4a21a9123e96acad11f45893a9b598d12762b272533114a4d926dd0832ce4e49d294551f98b1c1ac9329cb111a86a464e2c4919885b2144ca851f4ed4ac109193b4c2ad364a9420ad949332149ca924f0d455196893a4552747da6af))
(br 105
(k 7 12 0x2369087b236bf53c9fad91b598cd27caf6e90d50d3951e62236c74ce2b2708da42b94b95e9395750c5cce5511734548662162b918e54abc5ca36cd8a96f1fc9f13a8698e90abdbb171725792b1455c952a4cc569098deeef5b376ae2423368ab952499a685dd5fa7ae54929e93a8a8cb36371f)
(br 95 (k 7 11 0x9a1e8bab94eca2a372f45c2ad224d94a5ca5b27146a0a668d94f5dd45276a7a8c9710e25923a7c6e5e27696c8cb324c9ccce4e46ca38bb342e64e13e4eae516246b958d2e8d84864f2324d1b25e8fa37336693318d4acb) (br 99 (br 147 (br 153 (k 4 7 0x28ebb9771ad471ed624e68357) (k 7 15 0x5ad3923f1b15b304ddb287f47c8fa0cf6a09625dcdd4c467630cd2becaa091f122833d9621067b504b1d190c15cb15af0660e2ebbe4c16bc1ab68ba0eae65b26532ef73026e6e96a8f57b288cd5cf628eb9265624f83dabcaf95c4da7cb19c95f53e37232365083d9fd9616558e8e9ba8b1b32e3eb3)) (k 7 12 0x8aa5694a333328a4fa9f1b2be4f9754c69f2307b2c49f5de429484fce6464e5318a8bd565453363737246999414659a2c47bb184857357535494a6623368b1f26e24651abccd53ca132e7228d6d335318a8cb2f4cd8da8b17)) (br 139 (k 5 8 0x9f12691a5c2e64e6690e8b15791dbc5c99b1b17216b6f60d1f9198365e86af) (br 143 (k 5 7 0x48cb5aae55ec7272ae93ccc4cd9a58e4f1b2464f876af) (br 163 (k 5 14 0x1454c448ccd2e48f57d16a787e2f92e338a911659ae4873f93f27) (k 7 15 0x246af2769193b5793b3fa9ea2ccc4ba8a29c8b25d9b1b07b3fa9e4ce5e4782ce5ea08b33d93e7f13e672628a9668b246bba5d722648f1a2b0a9e2995ab93e828a74ad2ac97075ba87d1d67256aa45495a469e48da1a7114f919ba4ba045588d5495ad166897d6ca7059a3ca79787e29d3e8b13e6713e97528a28b63f90c3314c358fe832aebb8a8c8d773765ea1ccd5f27)))))))))
(br 88
(br 107
(br 148 (k 7 15 0x9ba56a350c9312f59d5e95a8e9b89f6f58c579fc4989357c9c8aa4e4ed7757e864e509a3a564850914b2d97b4c2349968897a4e7729dba56b7c344b92b65b1b04253e304a32396b47a1a46435279c96f59cbf8d856a731549cc148d0d9b8d12b5bf03) (br 168 (k 6 10 0x3448691e4e9a6991274b61a5840923c81c353726e1913a9b99f868e6633924e97b16919234bd274866f09) (br 138 (k 7 12 0x91c6c8f6888f98d243229d98881cc66e6091e8dce469a9657a4e81a6e53eae24ca5a3681da481ded571423c8aa5290a40a8e72474cd2b456cc5a212691abc7f126a1a4641c9cd390ae45f57249ede14ea31ac8326e6e37cbf20c81b4c9b28e3709) (br 144 (k 0 0 0x0) (k 7 15 0x10322e93b4c97a9ea31320852548326c924cc6c8f2e692d12364e61a388164999e9baaace52ac12c24e857a5a81ce61a16955efe379615a53e23a7b24d2d45edf032076352cdf34c26e1a34d7327a3cc49ca4eb2a5e1a31b275372e63a1bf494e6464de6309)))))
(br 95
(br 111 (k 5 9 0x14256a7447c9c8e33d2b4d184a3b1b10926da2329222955b29) (k 7 15 0x7b429023887f328eab92944b8da5aa2e9b10d9893194898ca64e1fc81a1ca712a2a8e25687b42a4c9d0f68b1033f9fa90a5d722e45ca1b292a522244872ba8e9fab984b4cc109d4590d2ce068d9222a895284d1848912f8869fc4ccfe35a7442a2d035c936c9))
(br 111
(br 99 (k 4 7 0x52a1222c6b43b4459a5494a124890e35ab4a1) (br 96 (k 3 5 0x57b74b324495) (k 7 15 0x3744da84092a54c5272bc9b4265220440a6e6e0f73724d290b2a51462f96649c24ae4a5373289b8db448d93a15a53ca51b2754a21e1212aad4886eca49557b4c689ba53936568ad3742b612b4b4502242d1374918d8dd2b53acd)))
(br 77 (k 0 0 0x0) (br 105 (br 87 (k 6 11 0xc743497ca441c971ed038f890c5d1f49e2a94ae477132948974a44ec5572951a21072f47e524e972dd) (br 92 (k 7 14 0xbcce457525334a52f2364b65ea193350e0e93915324d15052f8ba142763da6284ca54797a4e4552f8ba4c4b496a9242a86499ba98ca547979476396d0321245f1612e2fe6c51e632d29b6fbb917b1a4e4be7666c97a8e9da4ca3a5f2d5bc90c5e9f1f) (k 7 15 0x94b4493b7494a36a70949c45929c83988a74a929569ba287292a5a24b642a51498d902438a563c2421290b44a74e4ad8d92f45e1a4c4ad374c94eb34948b229a83accfd4a88fa428d98e93ca4994255a91))) (br 89 (k 6 10 0x15f4ed0747c489728499acd9449d8a550909294cd8fe142b43ca9509244ee4283f8f25190a419fab950dbc9da664c53993893a47393051ba39514f60e2c693ae76b48e3f2d) (k 7 13 0x432b4b928e5312da3a766b15a478ee2145b5c98c8f95e3b877218772e4a66152d0769545cb61232d212439dc852531f5688b23c8fab47731c8ca115a5097210791ae4ad8f856a527ea1ab9173092448a9728fb370647cc11730718f4ee4e8da0e96e3412a5a6f99a0c848949214a73a3d05ba793e4b5178fa0f5b0ca83dc4948b621d5e535c842ae50656cee04e94cde8fae4af42542a3)))))))
(br 83
(br 107 (k 7 14 0x5151b8ca1a4e51d435311031961b199e90d4c521ad919a892746cbd13e479be9bc0d2d948951c5198ab045288328c9360a2a90a8427b4d45542375292f533092365ea4e9b83fa8c17cf6518fe22d4b0334e8e18294cacad18319b2840d1b94994adad87f12669a3c6f10649a7e2ab9) (br 101 (k 6 12 0x1a6274b513a8b8eb2499252a917e43aaec1abe1a7312b4dd21e5e21d3b9bc2440d4245a948c85556d3895a32a1aa2a371954a42cd) (br 105 (k 7 12 0x954649da4ead2d4207192154a6e88ac659a9908759a0e8a91546e122631d424dd45652a904f92797a3b312cd0748a124359a22a9340c7743b245dd6524e9dd351b8f817ca5bb9bb1fab93b2ae9ca6648c9e8e4cc95abea3c7e0e2771f4562e24d034b44b5664b54a24dbb2910b331570deee9dc7e5eb9) (br 71 (k 0 0 0x0) (br 111 (k 7 15 0x4c4dd4563a20d031ed1d1267d8489d264b54d8818aec493e8ecc55b12f47662ad97d1548b24a50389fb1d455924c9422ad15274b38494abd09d45499534dd6489984840e1a8dc650954b3449e32c4ad24ca52ac929a2a764a56b57d3747c8fa5ab9c9d5923f450ca55ced362543750255a6e3a464429524cc359a1330d4a54ac1) (k 6 9 0x65e6645606b911f41d155ca444e62a2fa0e608f6a91155cc2422c7f99a3622cc61226092a8b4991b26d464a4519824dc7d1745606c9))))))
(br 78
(br 100
(k 7 15 0x4c4810a3579264387b48a84950f68a9ba9b0ae97891cbc5727c6b19aa3289494a4be1731d27e2a0ba7ea4509116873692746e0ebf0a314d154cc6b22d723b8b94a87b27d1d4cc951ad1e146671f5174d85726c99c7542c709390ab0a9a83cc5218fa8e949394862ad307b4c5234550710c5f8e87b4749e9f45f8492334c93a5e83ccc81c7c6eca5155793140d2320f3351d2924298c5572cb)
(br 92
(br 107 (k 7 14 0x285411b95051d24f6f66537a19274df23312ca8eb122768ed0e8252ce4a0c848da4648e4e28d0348e6e49d45374a597ca4908d324d2328d0394d6c8ca8224f43646629c94358cd346d2328c8a94a91aee8ec0e5347) (br 110 (k 5 9 0x8f96c3fa1435936af28447e82a4ac22571f435172966224e42d315ea390a49a3ecd) (br 102 (k 6 13 0x48c4849159a9a91cbcbf31d3724297c1c4be620a297cc6ca908b312697a0941424998ec7c98a822328ecc491506674711d9092234ca348d03bb93124521a18a08c248944504e2bd1d72315) (br 105 (k 7 11 0x49c9114a59c853125f071334d6ee97a764ec81ddc81a4f3529a9aa5f9198893e7e431f2e25c4998fa9224f1fa0a734727226541909075853950e6315276a2a62127214c5452464e14abbab659a632fa793149d15a3947638fd2432f46e3f29) (br 95 (k 5 10 0x97295158192691c7d4724e97a072910745a0733) (br 94 (k 6 11 0x11b2471f454459368dccc389424554142429a3220a8238ca49a4cd152870a0e290c6453aa92112e91ca4cacb) (br 101 (k 7 13 0x40c2964298a832715e263411964e91d3cc70a7c9cc759a8681a473703ddad3b93a362438db1898c64652b6062ae971fd2746d2629e83cc4a191c7c28932a4a8218ea2d0493cc6534714f41e6241c83ab68263642484ca63542246ad46507d39234ed7b24250af72f53c5064f4731c98a4307b9ccc91a062834f2076141cad1082d98e711842dc848ecc493a3e8ba847715) (k 5 9 0x4d85b5985b1e5464c491456471f4cc3e8ce8ba148fa525552923e6635936af11547d4635936a1))))))))
(br 84 (k 7 12 0x465a6a52bc50af441d2f47d3345499ad291a2b2957855d454ce32712530d2e6869f54acb08fb2cdf528fa43b742950765a3e2651e2c8fa5f95a2362acd12340c97a3e7d0fa5f11f6ea32a5659be47c4c597336697b09) (k 7 15 0x40caf24daead524c72cca52f42668aa3ecb334df252d76e887244dd37ccd35d5a19a115aaa1acd12ea53895a32b2c65acc29652d78c8659671935e429915a5e933454af08756a2a5ec247d6591f15e3eb2cdf6e93147448c936e95b1522b196b8bd2fcdd35e42a1))))
(br 73
(br 148 (br 107 (k 5 10 0x49d0398856d0d398aae437e2ad12644c50dbfab64a8955cb045ca5e4bd826fb7437e0723) (k 7 13 0x2e651cbc49d163fa0651b251f1a2389724db04212b92b45c95b311315c92256d6c9092115f715c8a9254d123d0edd978b92468e21d155f897ae55b172909fadd46e3ed3098a2b27097939a76b48d4716698cbd72247274be121bb2f4751f43b2c64820e3a93b4460afcad488dd84893cbd1d43841b445a91a5e9f46eab55e0e241a92d118256b742d63a4fb245aafd36df)) (br 143 (br 111 (k 5 9 0xa12b44865e9d931918ba263231532f408cd424af2bd1451e9eb68cd8490e4da4f1b) (k 7 15 0x3aae53b12c7d21c4f946c926cc12128d91b4ed465993656b345f9492b483254bf3768a2bd4f14f25a4f4714da0a3a3dc5ca6cec5ec4cf23651d55e5f69e9dcbd7217c95abd1e12f5cd3c5f24497b35278db4c52d33439230c1d3d2e4389755f2633d2c7f32633917270be9393149d159d9a363d67adaf6d31163f9a7335c8870b397c25278d91ecb)) (br 138 (br 141 (k 5 9 0x1091a31d0d332e12609a28cc9c4da4f071a26099317) (br 85 (k 5 13 0x15e508c12f4a122a82198912fccd2f4c18e91adf45d070a35c92246942d70d1284a99392ecb) (k 7 15 0xd745d032bc5f8d1285be1bf5f51e0683a2e32d8427c8f9383fc5da61164b9a7275f81cb1643b4c99b2e0e55d0310a3e9fc5f09ca04453e97a2048b1ecea42922af10228a5440d4b51a4e48a842bcae144bf23cf6ad0b6579469193981a7daeb9))) (k 7 15 0x12f0fc9f02aa472f53d724bd0e7f46c93d1c67090b765ed3304304b3a78b3439099d8b9284c12e6acb44cb34e4ebf0459528db2cdd25ed35c922579370715ea7ace304b348d5697a5a246ab938609baab1ba814c63a1666ea731dbe8912bd2d48ede908cb8953774e9b21c344bf3263a93a5b4715f8319a4395f2313993cbe1a3349121c8ea6e36df))))
(br 138
(br 53
(k 7 15 0xa315eb39bea7a5683d0cd3127658cb218a6d1a862e4c9699466bd1c31cd7419963d946a19a649cd7a3e0c50d33659be6b88318d8f3b057a04515c8b968932549931711f659be6bc8c6899222c6711f41e662d8daaf25d962fccd305be14691ae509345ae1ec8d3068318c530535c99260a8d8e25c7912a51ae49497299324a9235a675)
(br 48
(br 63 (k 7 14 0x3db7c212af1dd166f88b318509a27b818b991b5c1dca631942c70cd0b6af15e9dccd8e27dae8312340d7e18d2363aac3d9164a48fc8c3bac76b35d062e4c72996b4ed2310ec1a471b31cc635e06cb2523c83da948322c8f254ad2bd728491a12da0a3aa1a52b94c992d3) (k 7 14 0x66a42991966e9ae6998e31ec22bd1f2164231d22b91ba6f8b96397ea113e27c7b2ad22428972336d4f54a62471212a8a425c8f34d0f29f4a942d10374a494a3655ccd9669aa46b98ec1091284ae2a4f6c9))
(br 43
(br 63 (br 157 (k 6 11 0xcb206d734c2448d3056647d07419a6c71ae459a663a046fa0eab0af659826bcdc28d356b9a6305be65a7329) (br 145 (k 5 7 0x1734f0dc5299a5f2ca6699696c9c284c747d9651abc51996d7) (br 163 (k 5 9 0x83ccd430cd6f9a665d8c344b930546459a665b5c6b99727) (br 193 (k 5 14 0x14f167272bc939a681b5c34c93b5eca20c7b32cb328d0750cd340c579471f46e8235f136b) (k 6 15 0x1ae9398c939ecc98831ecb332cd74aec651857b2e86819a76b1273d86640cd3b5e9c9b95e4ddae9386fa0e69d8caf26ed749ed79b24e5789647c32cd7a1c9ed78f))))) (br 100 (k 4 6 0xcd17e69997771be83e245c99b65) (k 7 15 0x57a06838852bd8e5f939698714c596b907d5c9ba6f84aae58e5fa842bd575ad3b9ba8e4ce4e83884cdc8146d296f8ab26c530ce1d89e63142b320d8e40c81abdae1e4b96997ed115e23eb9294af6397e1728da323ca8d7b485aec1)))
(br 38
(br 63 (br 70 (k 3 4 0x285291e4c1) (br 79 (k 5 10 0xa1528ba4914281244c11e440dae5199659ae4c9) (br 34 (k 2 2 0xcd232c1) (k 7 15 0x212df37451906d7172d332c64a32a0a2e252d1304c92e8c99c8c9658c746e46465414a49da6339192cb48f5a7b182388f248a121757b32da2648d1324678919a60a121bab93342e4cd2bd0238942ad3d8cd2b4a13045d32467650911e5a26e84b92a5191655a042d0e4911a291a95722fccb0e4a5345422e46eca582146a123caf304cd245931d)))) (k 6 14 0x1294252228902428f212228e254d4ab44ae9ba4c441344918e8951a31db2891228913d8af32cdd31d3eb90d784a3268a842bdbe46529252a320dae262b94e58ec1234244b9334f6c9))
(br 33
(br 63 (k 7 15 0x31caf34c8bb5c1e491204a5568ba3685d304cb9eaba2b59a210874c9523288750922450bf2d95e6590a2b5427b12a6e8ca196209d4bf3345fa54652957237cc734c65d1c658d3b5e3cd70b92a6ca50e9e65cec54c5da232c2e57e57b24c718edd1b5431d10e669228d) (k 7 13 0x182dd5754d4b45c98254b359d0994d5baaea9a36a5a9e86d2e484b752d33443411524a8ca6e972509ec1c43c902608d41d688408f2d1244c12a52a328d330457b5cc732c32b35722e5ba28cc732cbf1b5431d1528d))
(br 28
(br 63 (k 7 12 0x2a436eb4c163460cf463b355d2ba608c72e909336f6a7a72332ba609148f95e42942659ec196d1324c18d8d332c993246b996d1295722cc7b32c8318323172ae992d363859a672725b472733b94c7437582849528d) (k 7 13 0x214c9574a1304a90faa6a5a368c16b55d6ea7a3c884b745d1b47d0bb5d4b432b3443410b946d295f864c0d2d214a16f8c7578b946e3e7b1a65f9ae1a665d3d5f17cbf37e8e28ec734cbf37e661a699d3c94a66bfad8c7244a12a4b94c4c18fc74948f28d))
(br 23
(br 63 (k 7 15 0x214ad15a2a4cd304d722d9465956518a5599a637cc734c832ccab1a76b45c660a18195e51b5cdf34ccb3d8a93048b41196698d363a7c1741d3346d688ca264a96e8d12a4d73e8cb28cd75080e8521e88275264c93341fa52651327d07a20a95731d142549828d) (br 70 (k 1 1 0xa9) (br 142 (k 7 15 0xc72fcd734c24572508a1689523747160d1c57a06d3b1ebba2e2cd0334e8e51d0345d5691efc34e9ec7afe27abe5f9be344b9374a1b7eac5f9ae48d0334e8f9709f2ad724c9225098254d6c9b9bf330f25c952849831f) (br 79 (k 4 8 0x99374c118e5f9ae3ea9a6eae4a9) (k 7 15 0xa917260b755d1323e952cd5346d4b4305356e8da374faaea9a96a7a1f43e8cacd1b460b7442344794a428ede28d038fdac69c5c659164d8cb26ed625d1c1f410fa54a5a4f49ea5a7d37683890bf5191665a0640ca31ba0ea5a3ed948b7708e2e9969c8bf32eee32d39d687d194b93771223c4dae4c12a6ca7b)))))
(br 18
(k 7 13 0xa118ecb1732d1bf0305b9d83ca8cb3508c934e06968d12e48d284a9325974703197f575364e4b53b838cb9b8d1374a1325bf330d347a6e3258e48509465728dc7c559462e5a6106d72acbf31cd3198cd324a930491123892285b2bccb284f631c810a52ccfa569926eae53e6156d1a2848d53d1944247968a62549f44899a64932264fa52ae43053254b763a284c12a51a7f)
(br 13
(br 63 (k 7 13 0x57b4519284a9304d71425799635ccdb29ec244ad3de24638b669956172a55984cb4c4c8bacb2ac334ea608bab310965144a5175390bacb3d8cd574c12a48b4119a40d5751d234ed961ecab2cd8e41cbf47c5c99317698952ccdd6f8a1305af1d1ae64996698d363a7c35ccb4649950879609528d) (k 7 14 0xdf16691b1c63b2c65c0c81b4c84a629ca326095264cf43453250a3227c8f5c95264d6c34c3fa78c74f91e5f903285574b5be57e5c2cd07a08df18e9fcd9031369fbb8638da9f2fd5f37cf62a51a2e53149c91206cd234d7ade0c5187e3ba06699964247d35e7a34cbf37cd7addbc9690a65a4e5f91b31d3b8385790a65a5ac79b83cb4519284c96fccc478c13258e32d7213e46c2527336371f))
(br 63
(br 70 (k 4 7 0x1ae65a324ca843cb04a9) (br 142 (br 148 (k 4 6 0xd737d37286ada8f272075f2733b) (br 96 (k 3 3 0x31cdf172d7) (k 7 15 0x172cb28c4ed5168a6290a1264b4c68966df142d7079425a22042d264a55c95224593432062bd3b699466f9ae142d734ccba182c18e9928491205091e5a2335925487d5cf146890264848d05895642d204c95ce441e5a25048156572549935d))) (br 79 (k 4 9 0x15e8190345946d7324cb34c419a6c7) (br 160 (br 34 (k 3 4 0xcd196a9574c1) (k 7 15 0x32d6137d3950c56eb4368bb8d1533d1395c9532d25b290a53ea7a2ed74c11aea788b2ccd3d98b3d38d32cf1e258b931f36558c750cbf35d0328cd32cc6996747c18c734ed6344c10c539174992a62e331466596610e2eaccd712d430b63328cd3b595634cab8b93747cc79d83c189092a4ba9c8b9175967b)) (k 6 14 0xc92a434532cd304d715a31e462bcba2be72658af304d72e45cb34adb290935caf49c595ae68992699974315e50a7265f1450b0529df89ca9a56e45c53055d4a75a7b0ab2e4ad4a4f789)))))
(k 7 12 0x8f19a60b7cbf32c3056629946c734cc91429690a659574a5439397e5bda75f51b51d3b839494b4bba46cb9b88c8f2d1284c96fccc34d1e28c9f1ec57b2cc934cdd5ca6e1a246a652112ab9304c96384f91b0949c46b36371f)))))))))))
(br 105 (k 6 10 0x2b4b5102478972158e584af32e522134f8db4466a126ea648b825884978cc99c769e28f1d60d171eec61ed5e25ea6a670969676b91725799ac9) (br 111 (k 5 11 0x46a95663591651b4494a36bf324c11ba324ca63902cd) (br 95 (k 5 9 0x18d2310e64acc6b22c3ea76a330451966cd1724399acb) (k 7 15 0x5792212e5727d1d5c99a4a48d56a0d730ee5051e3194d41a369dccc2349f418c72315a49d5d46c854ee66919ec24529304c9b5a762b4a54285cc9c872b4561e9091f4b94b99ab303d92f6311d27e4e8dacd3324f0326281a3294c8d7248cad1ba919f45f84829c0d230f681a466317264acd0e2e4a6a5e9dccc4a494cc5164f98f2329b03578992cc972b48d11e40972a966b2ca3)))))))))))
  · exact (br 97
(br 148
(br 142
(br 163
(br 99 (br 94 (k 3 5 0x7eae519304b1) (k 6 15 0xc1464b13f44ea2a4492245491545328ca1258cec8c9224ed62849344ed156096284e04d106f1fd4f9db0277119c2b36344fb1f292588ee305ba4dd3b43d1f68a332d)) (br 107 (k 6 13 0xbd5252d4ec89a6e96886aba9f2fd5f68cd39dd2c6895316e5a4957b1b26e504c18db2ca4a868ca1a9d865a5d5b4fc9c44d1b49c4f17c6f23efe2738749ebe46d31305453f6df03) (br 95 (k 6 12 0x495192569dae509087adcfd58a3284b1497a4e87a36d108c99d9f12f6346d270ced14f8ee2a2a69a30fb3aa6cb) (br 135 (k 7 14 0x4b4bd4ca365b9fa44da4b09625bd351524a8d89b49c5122a44a34bd6092546c86a4ec14c87f2d4a35896184b7440c8cded4e4793ed31312cc970899894a4ba7cb74555228c4aa5c7f23cb75c8939fa352065986c498b30d91fbb2ce819671f60b2c146b0a5cb7658cb97a36d1) (br 91 (k 7 15 0x2fe538ee7f2fe8f67d6f2b265d3c9f14d586beb7b5ea7cf465dd54b28a938fda4b023f5434665a34459b16063446b65cbca6966465096892f659766e9a624ca94b45a9ba65a5c609bb9fa589ec0d5d5264f1f25a65a3f37) (k 6 14 0xdd4e4c13f4cb197bf1967e8cc86a32494eca2d441fa2bedd3e2327ea7d2ecfb0e3f8c5345763f429d5260972cb346064bc7b698fd93c7d37))))))
(br 151
(br 91 (br 88 (k 6 13 0x3c87a32afa96ae45a53156d7e9520c26f315a55b49cda52a9c5ed21a692143d6698b449090349d1b1268fa5c46cf643a691bad8be23e971fd66c50eed724e9c8af87a5a24d2d8da3edd) (br 82 (k 4 6 0x182a70cb5c92284a74bb) (br 76 (k 5 8 0x16a62d342e5196295268accc112b609a28f98add) (br 70 (k 4 8 0x24d222cd8ad1274b5166a90d14992b5d9aec1) (br 28 (k 5 9 0x4bae4a93446d2cd3111f5c98a3c96add087a4daec1) (k 7 15 0x9340d4eb9244c52d49d2a46bb042ccdd5c96a2cd52464dd689822626eae4b52a4c134412146b92d4a93048cb44345666e9837d0789d378c5274c6750b33753112e40d4e815c895314916896a2cd5235d82150dd25cb3275726896a549822106d18a972cc4ba3edd5c96a5498223293315a22d)))))) (br 107 (k 6 12 0x2c4a521e93839c3cd32eea628ca734d3e1fabb28cb7b4e569311b49d3e5b0a54998a588e64b57616b0d464fd938fd8d9dc5397635ab61c8d349d0f498993f4a9306b23054abd1468da1ecb) (k 7 15 0x534c11454846f1fd66a6b14dd34c28d4d30531689661830d425ba28cd16284094b2724e53c0d96af0bd5aca559c2c4b9a6b4cdd3154e29ac537462b44b3edc62e9d2e5ad59344a71a26ee1d0e1967ee14c12929eb74316f6a5d364e3166f0f30e818fd40ece438cb3754e0a5c3a9da657e6f1f0a94b8ce28d4e9382cd4d58a131b162fd28d8a2e51912e3d94a93ab6a94c59623ccb28da2bf)))
(br 147
(br 157
(k 6 11 0x13d484b113e528dd40b2c52a6429d96b715e22a9f6bcaf5fd6e6597f431212fe1a81ce421e325898afd)
(br 193
(br 126 (k 3 4 0xa4b1d1929ac5) (k 6 15 0x908dda6e4c81903c9eec52afba719cc9b76d39ec49e24b0dfd751a281a7a86a336b2f6819828691f3917b4351960d0cbf0dd3453d6396f6b88f3457f1b))
(br 205
(k 5 12 0x49b2c62bf51b21a9ca865f85792e6b94e9521d2129abf659197ea376b)
(br 211
(k 6 13 0x4dc19cbf52d635b9812f56352eb34d5f4cb0c1a4a82fd2068fce45f8bfa7c6c86a42849729c9734b4bda187967d754f4b14858232e8fd2d3d21f2121cbf659fa53e376b)
(br 217
(br 175 (k 5 13 0x1a22f6b397eb1d251f40d6f4d07f4a8dd27ac25fb2c6ea1a81ce48c94d62bf4a59615397f1b) (br 55 (k 4 7 0x14f43486a32c150d393f51b) (br 91 (k 5 15 0x2e42ec4e489a653a95a164c639ec63a5c63d6cb7afe9097eb33048db746595f15) (k 5 8 0xdd4555b2079318e2729e8fa1e5fa948f91e87853a553d485967ea3657))))
(br 223 (k 6 14 0x17b0c9d24af47d032fe8fa9f6352d6e65d34fd4e4c9ac681c6ca290343672a190d40d8226ebaa96954f52121cbf658a6a8aa5cb53d2f49ec0e36315fb6b) (br 229 (k 6 13 0x10f53c435036097e4f5212fd968d9fa9f166315222c439304a52a4913d9434673232d4e43da68aadc5ed03a68a6c0e7229a9513cbf658a6b15fa52d6753e375f) (br 181 (br 126 (k 3 4 0x29ac5584d0ab719) (k 6 15 0x21ab9684bd91f81a1b394642f7654b5735bd0c68a069ea1a8cb0413caf4f8dd435196ed9f6452a21a95ba8b8a56b257d4f9e8a79089329d0e5357ecb0b3cb565a7a7b1b)) (k 6 12 0x1639343c526369c8a5ad8da609ba8a9672c74b4f5212fc5fa945a9bab1e2adc534c1584fda4a729ea6e4e4c156d15b8d64183497ea369ca2b7d)))))))))
(br 135
(br 157 (k 5 7 0xc734438a42d74dc5f9ae29d374f966cb29662931d6b3eba962fd) (br 155 (k 4 8 0x16ecb496f76b16b205965196ec534d53) (br 169 (k 5 9 0xb7a7b4f47d09161afa32c11aeb3abe34e3f2518afd05ba9e92498bf3458544d6159e5b1b) (br 165 (br 193 (k 5 11 0x1975ec9f57d966ea9cb7abfb721cc715f81a9ed7) (br 211 (k 5 8 0xb794eb72dfb35f453b5681adf592065bef64392e376ce2beb7c0cbd68dae57cb73f58f6b) (br 217 (k 3 4 0x9731cd72bf67) (k 6 15 0xd7326639aeb73268adf55932e35ade8f94e4398e14ed5ae6d1b5ecfb2e43abf036b8dd536cf6b1a24b95fb395f638afc0c4f31dafcb2de4b90e63b8fbf)))) (k 5 10 0x21cb705eed6b7a68b3dac2fed6b735d96565fa282fd1aecbc1d3ca7c4c49b2eb79971b)))))
(k 7 14 0x25b3906f56686dfabec14945254d54d812bd3b32e2a9c853d2d536b59f4ee5a32e12b71a6af91e8196b40da120669a4e4a8c90346582534b334c5ca1260962c77e82fe9651a0697296b1a9d37658a5ac74d32d390d14269a60a73031096999662bf47e9971917663ac6959fa8c94d2ccd110ecb81dac34dfa8cced6f1f2965e865a7c4f19d6734cc79d9532f4cb8d8cb9ba06d7)))))
(br 143
(br 137 (k 2 3 0x13731cbf) (k 7 15 0xc51225cac4c13646ca7a58cc4d10beabb3912232b2ecc97b252a34d2075f1bafdb38cb2bc3f6dec7ba90367d6f2bc9295a5caf2689973f5fc241fb63b38a3d8d3b9c859aa76331e5a197b1d9ca327d31818cb3f4b1ce6ea2129ca92a0a63035fc044fd674f480afdfb19))
(br 107
(br 167 (k 6 12 0x27e2de2a80d342fe2a80d0c32e7aac97e2cea1cb5ab25aaea9b81594bd32e022ecc52de4229b592fe2b1b) (br 155 (k 5 14 0xad946659fd4d81a8e40d76638bb93a875f10354cfea3dfc479035248ab2cff3f) (k 7 15 0x24f6754ca1a3646d2550d13a38498d72744efe40eee32f27b3b5e9f0d64992744efebba3c25e3629a8da8ea1adc8f152ad93afd2b14d8197e0bf1961a84a268ad3480a133993d7cb392621b674ad3da697f2123d8f2d9aff6722a426ce952765462a2f612b10a95191ebf302b8982549633d92884c953d9c8a4d65272ca5e9970927a5fc66862a7bf21cbbaed9729293d1e373f)))
(br 95 (br 163 (k 5 9 0x3f5392b48f2c6cb15a65c9c364d132c976fcb793c6c8aa9a68a728da12a3) (k 7 15 0x58d3b0d99295a65a87772b2b1a76565814ed63b7927671018d941484b1405fa1594bac5194256e1ac275525c9fc46e7a9ca76a093ea4c051524d9645486a629ebf5392be57a92cb6c885292af926cb0ce35adda327276b3aee3f449ab71b50e4f4f)) (br 91 (br 155 (k 5 8 0x8ad9449e873b524cb0794f49c95eb132d4d6297f32da303) (k 7 15 0x53d514b4b1cec49ab65d8de2a4d1194a69269111e579eca1a9b151263458a8a93eb24c519435153597f53d67438af32cc51ac5795287ba94f2bc2b4fe4ba9e1dd4f57b14dd18ed158865c34379672ce9e4fc6c32e9ed795e344c1afc667a2027e93ca1982a69fa910c73055e7b505154264327)) (br 99 (k 7 15 0x50d1b0bebdac65d4bd8db5ecba7ab3d7ca4ae696a3c7ea128aa276f2762ed3b565438c9598d8a4a33598a9434349dc96133f1faa19498d88cd0d1b3f67f4f1015e95e96a762f713254b12deadc848a9623ca274d6084fcf70d465fa425139c88093f4389f5925a955d43f69e47b5e9fcf4b18dc9c578a32ed9756c7f51e864553f2932140582277094564a22aaf3667337) (k 6 9 0xd13754d1156ea9abab0490a8281a13390954f4b14858a6ebf44f67e8193d59d131ac873f9674f52144ede59d3d486b6cb)))))))
(br 151
(br 142
(br 143
(br 140 (k 5 7 0x28e965dd84a5976b93263f4734c6965dd4c61ed2c9ab63da62d3) (k 7 15 0x2925cc0cfd584688a89a2b9515618185cb45fb391fac126e5b847e4dab1ccbb4b99f16e3157e54a5c4f17e5b1ba7316e54abcbba5857d2c2cd5e5fe4c6890c52dab5793c5796c2db567f256a3ab8b7d44a912e5797eab94e3bb155f172b78194755ca694a6ea9cb74dda7091a62e4a9304d18185396ab91025cb45fb31))
(br 98
(br 140 (k 5 9 0x10254d456127a9124f5b2b64092230a248797e5b95e68accabb1686a4f23) (br 144 (k 6 12 0x2245fa1e5191b5b9fab11096b96e87a646b8cb5ba1eb91269d95e96b446b95e87e0c2dcfd589224c8b743d722bd2d68dbc2fd61849faa79a351) (k 7 15 0xb732d0327ca72b62656956cad95244adeb097f71388a3264611c4b0a56b92fa5aaa6a22a30f2bcbf2dd222e4ab4dc5fa6f5b61451b0a4ca249bc8c4e4713f57e5bacd630916d60565526b615f5b5269a56d975be465252d40e8e9e95b4f6e256d4db08b7135032beb22b6a32ccfd2de12224b3536a2d1)))
(br 93
(br 87 (k 5 9 0xcd2a432b223f4a2224a996aca8ca7ad111268a12dd) (br 91 (k 5 10 0x4c5214650913d5955749a924665a4c53d81b4454a12a70d18da12dd) (br 79 (k 0 0 0x0) (br 107 (k 7 15 0x86a12b12a6892ce27a748ca1253531375a6a5a4f5110ab98875357349a5ba11195eae79724254a325251b2f6138d0a7d2551429671dd2b499195eae78310a26ae649a5a5edbc3761260a7268a6246499304fda8d94374bd8498248d278c8b3a4c7768a63470dd849a298a333d) (k 2 3 0x121374d3)))))
(br 88 (br 163 (k 5 7 0x40c5f9af31272c124e519256999b0925a132931dd6e5fa1ed1) (br 173 (k 5 8 0x1a3391276b95e5fc25310d12e58b54e125b85195ed1495fb51) (br 178 (k 5 6 0x33487a5abeb448796edd13998a9284991375a33d) (br 183 (k 5 7 0x8dcc457aaf3914e6bb22599a30909d5796e8797e425af51) (k 7 15 0x10d157688d79885b9ae87d4d6121e93ae6a246c5cd47564ec5c8d72dea6b0d4742930dd4f56e578a8b4d7e547567f2a25c8b4cf61290a9c46e626894d5a61243d273f481a1e7eb4521426a3971ae599095459a6e86bcc52d5c98290e345a4b384a622bcbf35ea383))))) (k 6 13 0x55d0f095409af09245312fa8c8f24c61e6bb44b0a6246cfd14555e4eaf96ea8ce58217b0f28d4b49cb935cd321a56c993064f3d8c8a6ad2334bd2a67b61644c89c45293a54a45711535184a9d21)))))
(br 107
(br 141 (k 6 11 0x2a701146d94f46c8c52dca94f527809275365a32cd98689cb14bb604b790d6c17a27aa4c52dd572f64f96f27809495153784901364c52ee3347) (k 7 15 0x2b628e8e214976cc252d40521126a3aa71926ea296c670b297a6cc25210d951e1286d173ee7a5a4dd35534bd1b25e8ec1dd4c7727b2b3390d4652e0ef0151c90c66aebb2428c9214658f27d721df4e0993b89eb1564a3d361aa2c9c314bb3661296a42365534d6325054d8690d0424b151a9ac586a4f414e5354b486a6b21b290d4e67b3f))
(br 91 (br 166 (k 6 11 0x14932d2d8d95f0128e9ea030d49421b594c60260c0ca7a5aa2c7c0bdab65c9350c6b808d13768e5d9032ee3f09) (br 175 (k 5 13 0x4051f2ec81a1a8d93d4954fbeac4237bf6ad5180b2e5dade526b69e94b5920284a328da8735) (br 202 (k 6 11 0x5495a5cc049d3151f12780ab646d21465092a5768fa1c1ada26e8b2c6d2740d8a4e8bb90ad1206c55da3e9918b4dcb980ab68fcd4182409d4b91353a8b6024c893c04d64e976a5) (br 67 (k 6 9 0xc518abb11baca4e84ac446eb2b6a8a93d0480a7a8fcd48f98a40d1b9a91a2ecc54cab221ad1374c558dc48d8c52ed324695b58a3fcb) (br 58 (k 6 13 0x5157d27a375625dd6484a8aa1cd42948d264dd56535808dd5890d2e58a315765be3f71084a9f715892746e6a4053d242c52eeb3cb) (k 7 14 0x435a26e98ab11669ba435913a9098a8113a8f976a52121bb012333d206c52eeb21259ba4259d656d49d45a09014f51f50e6a1a26ec04b11574b94681b14465a262aed1fb8884a9eb12a2ada7a8fcd41ac6180a7a40d8a242d13157759e5a645d8f610d689ba629094cdc4a7df5624053d47e6a2d)))))) (br 95 (k 7 14 0x1a2a6c0454b64c50d9a68d949843a4f0151d654e8ad28d8a8d08180881bf4a388649a071b2ceaba8e4b93aa36c83d9565795251c059a40596bd37ea8927ada7a54d392a75749e0335040a3ca32b451b4457b2e02a5055b15fa1fa90b64e221a90b650a40e4a5691e11b4291e9711eaf68ac459d774b8ee17215a5c4b8ee7fab9462af4554d5e1dc7f1cca340edf1f) (k 7 15 0x4dc80a4a614a9316130346468a4221290a3286899b7b4486a12dd5d858c252d4950d48486c658a133094b525484546faa9c644c9630d6c903262a4a830d495199e82b48f2cd3a166a52c61b27098c9d2d86c0d8b0ab276ce2f5595064e18a6590cbb4bdbc1df46bd9669592b2cd3b5727281957adcde0255cabd15530a984a03371254052e0c5569a3094066f6f8fabd1b)))))
(br 154
(br 145 (br 143 (k 6 11 0x454fd17263a8b395042fd4989a828ab6531139ba896d8d575b45cce53bb389c97298d5d535fa27011396697e18f39b3a7a2dccd4f59719) (br 155 (k 6 14 0x4ac92aec1fd7647a36a7adc972025da7c5b9aca6a37271035babc50d1b2dd255db1ca1abe5789f2bf1ea7d6c8da4a23665a075f5fd4f5ba4f97) (k 7 15 0x4f597030935fab62b3031dcfe2fd2e5d8bb4551e5595b53d8e57c594d981afea65468a23c8aafe375720284a9a9c9b27e8b71b28aafd722b65ddf4ad3f4bf5586ca7afd2b54d226ad9b33963868a5b5b4c4fd17ed91b2a0c553d8d8fda2c9c425514b5254f44967b1919656a37156b925465514f43fb571523684a3292aed8e1fa8ca4ad924b5115ac5a37154f57f3f))) (br 140 (k 5 11 0xc0ae232ec247cd72ecc5595719ca4b69031da33932e3f5b0b9344c78f97731) (br 132 (k 6 9 0x455470ee57b1cbf1478da56afa6e4ad5f4dccb8ab5c2bf1b31d37ad8d132e2b2713d3f4a8c96d30f) (k 7 13 0x11b4b458ace8997f1f13b2fe8eb3abea7b5c6ec9c92a367e8819974716e8d9971526ebb16e2d54165c7d7246cfd23e5dae5533111f3142e549abc556e43cb0979506faa991f505312de6e93c55960abb1e2b1f35d279c95f2fc9ba1ea3cb49332e362c48f9ae879ec4e5318facdfad11724555ba19969c90f8d9fb21))))
(br 142
(br 143
(br 140 (br 126 (k 6 12 0x31cb0aa66997662a1e538a74b58f4b182304b348da256cb348d8b6713b4ad23a2aba54663751456895248ca529d72bf) (k 7 13 0x995145f891a62a35ad3ed12e4294b54c9a25cb1c5c8cd63a144f4cd4ca3c246d1a29722e58e2b6b4a64bac8d5f5c6ae2e553b595f15339b0adc93aea9c89f1eca50bf40cc4b3b085fc0d0f49c87d2c4b90ea35c9395d45296761a289ed5d7f5d561a9b2c55ccba2aa6b089da9c6b2f5611fd8e23d9ac1)) (br 132 (br 126 (k 5 12 0x12754d3b0c71b67293a7659d6c59e143890258da4b0a934d29aa3a569dc8ca5) (k 7 12 0xc53744f95e5f98ea313e5357e539c428d8e5f9ec6ea14c28b94ca3ca2a6ea08dd594b59e8d15b53d314b9172dd9c9855a6c211ad11a2dd2e69ab71025889bda45fd6d236285cd358556da626cb96389ed45815c5bb2510f55ca7a88c6b6a6e34aa096a9729d522e4d15b8611c491224b96296123cb91413470a54b3652f1eafcde4ecb)) (br 104 (br 126 (k 7 11 0xb7a8b5b2ce89a8b2318ea29734d2b6c2a9a91e442fd66265854b96744e9a4b583490799da8abeb22958c1a9b8d3165a2c55756e73611795865a56dd9536729da93510f21e962408a2524a94698396aeb31) (k 7 14 0x63972b2a9e918fdab5742ea46b2c0ca9966b2a9f0f0a949e922342a67b414b6c2586a257d3b98b04524a4c0d6e2e6a298a274d24e9baeaa693d4b6c22772740d0fa095157e62cb18e6099628ea355c5c56e6993607f4c902c898258b4ab7c2b1e2a28c5c91e57d23a2adca2abe0739)) (k 7 12 0x1612c4bf18a699bb030fd639ba4d9a662c4ca4c54a4a7243d039285b92b26d8eb97e85cbf5222a2af96ebf658cb44cc4262cb31572a9093d256d32ca94aa4a6e97226f49224a91ba65ae6622049eb1cb913b51ea254c4d2740e72c1))))
(br 135
(br 138 (k 6 10 0x13b5c95eb70b72d95e81b445b8a4adda254cc4a4932ac972524a92e6622e68229254abd2d40da2c105496e5eae6629084c9fc35aa5272dda2cb2434d) (br 98 (k 6 12 0xfd2453d49492a6f0950465c84426d2548b74ed853f5625cb2668a42b316e5cd3454521244b984962dd) (k 7 13 0x4d9125c953312fc9910d989665ca4a2ac55b3492b1d824cc6509092b5cd331e62a0a126885b88931d82929fb312fd092c2479327ea36d1a392134498b051b3f6cab10bd1229d236898491b2dc9990952989492643e8e3412b2449533118e98a8719608cb2651b6890950c5bcc4d1292a0b04a497b1b1692ce126ec95633d)))
(br 155
(br 99 (k 7 13 0x21484a62bd4ed2d0dd254b7282b99c89d97ab933662524892644297ab9908950b0ce65a5eae5620fe44d2444d82518995256eaf29b3b262269132d688af4ecbd84c544ecbd849156093b133412c49d68cf42e50a3b97a2f612bb) (br 107 (k 6 15 0x15249d2157d82304b76043b4ac9f8a8c14c68ead88dc848aa8f31b2a76851539ca6290cb427d9359e364253192af44f46f53d8a8aa8ecb) (k 7 14 0x2373d56d152422971514f3d29a454bb4f6bf6f0b793ed18d9a747a481fc6f53c8f3bc54b78c1426bea9cf55bab88ab456958455e2b214c4b7a8f099d8a58a3a76d166a631596915314a765adc62aca484c18a8292d1485328495315274cb3156eaf)))
(br 107
(br 163 (br 104 (k 5 8 0x113115a4c6c58a2b2d4ec5b9822edfa9329e3791e23d6e5bd7f53e367e98303) (k 7 13 0x214dd4b49340cb49ba5ad8440d6e409979122a4ca46a6d448dd048a9764e4b749562449253f4cb54cc44fa9e7ea5a5862a29a4cac53d2bebb456722764c93ba6ce6922be5b17a71a0b0458444d46d22e64657cbb4f66228ca7aed3d60c6462a2a5a4fd256bdaa7575cd0a1633d504a6c9d2b48e922c54116958a83492691b48cb648d26163253f57a2fab3c6ca6ade0709)) (br 147 (k 6 11 0xd11095ba86424dd9298242636b11199ea9c4f8f6a691246e466eb149eaa2ad8c1494fdaf98357d4fb7892cf55137aec549a212a449a28f5f468b1cb96085ec24d18d99715) (k 7 15 0x11b4ad235451527a2258a5851b8aafc4f465c56763145bc565640e462aeb12069697abb1a2c55949ca6291c56374f2324ee2a4ed13a8dfca997a49a0695a7640d2b4ecbe40c9e1771b3f4de50d2b5ad3b1392d54d2b50d3b5b88a9fb3b40c40da29ca431ba7dbca89134ad3bb78932e48dac57e2333d5469f6729a44d3ba892b9e93b48d03535392de2a2973b4f54348e9f5f)))
(br 95 (k 5 9 0x5acf4a294ea9484d12e4908b73f5a2b11233f4b784a422dc8968b1425a9dadda265a4315) (br 147 (br 87 (k 6 9 0x152a734486a12689fab10b7304fd689babb102489fa9096e589a2c51a29098a54890b74d1609612ad9715) (br 99 (k 5 8 0x60a4284972a72129095168a7ab10b142a5a5eaec254892e582305a211296b44bd8da1315) (k 7 15 0x8332c81dbd1b0caa2a367771c5da36b7d9c6e9193458a8adfc46d6f514b9435a26090d90a334f12357cdd629762e62a3f0b946d624e92d1de2a315766f16269824ccb689727f34e2a1628a92ed1375768f2367e8cb315150ee2d8e68da76305975f3f84e9727fc783f9fb09272c11327ec86de256c131ec1c8465c251947a9c46c8f2762a344dd5d897454dd628a9305192cd4e9f))) (k 6 11 0x55c58ced2d5049ca4a7ecc44ec3ba9e72a090d58b0413f3b44d4e5dc645e8b13bc2429eafac46b23c899fc893b8899dc995d93ad1)))))))
(br 107
(br 94
(k 6 15 0x11926e638a3a7b195352da2b0423d5fab95f27d8e5d8b92c4c13654d5067f250934ba06cb29e53c6f23c4face378ea9291e9fcf47924aa7a7eb124e2e5192152ebfa3a424652124e8f5fc90cfd771b)
(br 88
(br 95 (k 5 8 0xad49c365a71d4873fc6c8d95a126add5d6f030858d91e97) (br 167 (k 5 12 0x3648d9b3154b531063ab2a9ace90d245b4b637011154b5318d95b03080c9ca9316366096f0d) (k 7 15 0x5b95a8da4b032ae4f136a891355e8626d43bf84de3eee5b84c8eb8f2ae4e2078f2166e8f2ae10dacacaa69fd4755e064058e534b74e64e0ff0358d4749c5e51d5731c55c9cde55cc72fd7cb2a36172639529bce5433051b8a8b2932a3ce468b2f1b2b612968559531b3061a5064b3f)))
(br 82 (k 7 14 0x5c95ac112aa49125cb64d118e4dc9d2e6060f25196eb3d3d7f27e362dca69571b5f8c789c043f9365b96553602898d98dc845153f31e762ed562b4c132d43af8b2c05324f42fe3765b89154f501acc64454bb4069a26e93c04acc54518be9faee370d) (br 76 (br 160 (k 5 12 0x236a8a06a2a5a90a1b4f17c8f2026c98a9f0bba8975a39b33f) (br 178 (k 5 7 0x1827f26ebfb5e9f2874f4fc90a729695780a134d) (br 184 (k 5 10 0x344bb24d794855b4f4d924aabc0440d7f49d3e9fa9f4d) (br 190 (k 5 11 0x10944c8f2ceafa4e9f2133f5fd4f28e35881d1d5749c63a3c9faf88fbf9094b5219f90d4b69f59) (k 7 13 0x1514f490a12d940490a025d1a2609b280a34a497290a7296a4a8495f2074f80d349ea1a35ed94f91e4b6fe4f67e49c8f206afa4e9f21b7f21290a7b3fa6ee4a8a7a495b28091b55d253a8d94051a365394b525424afc069ba121296a1a8c9254654f4352d80a439521a96a4a909214e52d4950929eabc069b89))))) (k 6 12 0x1318d9969cb64c13152d455252be5fa27012121b268a1cab4eeb236509ba8d13657e484bf2a2558eaa6a761374d21c93ab73b2be8432caba39278b12e534ab8d976c520d0341)))))
(br 95
(br 143 (k 6 11 0x2a701514d13649f8812bca3ab9254e54d81d042dd96afa762dd6da69faa50fdab8f64795a65880a62fd4b8a34fc73a38eebd1723d91e5b95ab1) (br 163 (k 6 14 0x2aefd0435edfa3ddfc8f2b4cb19621c9c7eac6569412f64e4f1b23f99c73149848d94f5393f519b3a4a66a8a364d11a2671fc97163bf2dccd93c6c424b95e94aa3) (k 7 12 0x1b29ee5c8711b237975894a5715721f2e579ac24a8db6562529fc6caca9ea2a364c54651546da7516ae55d25bbeac2b93e338bd4ec572129f4b943496ef6f0d95146295e81a0827c9765c04ad314fd141405fad95e815e5b9ac9f24d962dda30111b338e6578ff155285ba36d10e24f509505fa9cb656327)))
(br 99
(br 143 (k 7 12 0x16f3b5b4cd05c9a34d5b9460bd58dbccd56856ac4bd92c242c4bda89822a2b12f64b132825e8cd4d8b3ce49baf85be9b094c496d3c4e5314b54a147394c5254b562b8d8d6f0105ca76b1989b22c4a584844d5d9ca5698d36024e5454f6ca4c4ad5ebf419b57a09827e97b19) (br 159 (k 7 13 0x8c88d4649da389b2748db78a6a82c142490a2643ae4ff1514d13e59e5c4351c7f4c91b424fd4654a23292e5d475be8251c435eb64519252830d36509456de2e45cb653d25a9eab4fe28c7ed5d1ba3ac486a1256a32ab846c551942672365572f6362c64abb) (br 155 (k 7 15 0x9dadc17a5f5d88d2c4360bebb21b2e10edeadd7c378fcbd9625d90a9d9b21774921458b64b2ceebe7f2028aab65d90a51e9251c58aed7a8f1b2366de364fe364bd5da7c524d92f6361b31544d014c6af4f0d18a8938bc9390e0224e2f10db209921d5a59c04c14f4d93f962af) (br 167 (k 6 11 0x3f496a62a2d3563202a4a331b11b1ca2aab8a4c04d9ac91a21cab57d62464c13f4a4c6e822b71b5e949505212931544e9b27) (br 171 (k 6 13 0x424a1c548aa134717523313a3915147472eede8f2de8a94d49d395149cc95313f42c4ee6c97a66c04a1c6cacacb19a3d7c406de6c9625beb6af) (k 7 13 0x5dab76733e29b27970f28999f58d4658eced78ce8d93b5bd1c28d4359e7650d155365a5e8a32dd3e4548acb53b132d92f41fa26e385629943b396e9f93dbca38a1aed97162a089a454fd5e90a2ed1596d1f1e29aa3cb4a3af6de8f0b1166d9456de2dd6b50d39adabc5169a405199ca362c45891a6f0912cd624c93cbd13d2c5b24f6929d97a5f2c65e93e8de5caca7a428b12ed7a8f2369dd9e8f5f))))))
(br 91 (br 143 (k 6 10 0x13d15e5197681ac4849093f6ea40f22173393f5254b6ce9ed3484a2a3357513243accbb1dd6728eae29a4ca8acd3460741) (br 163 (k 5 9 0xb1d249cc0d3b32c514ee286995355f4790321ab3bfa9e535414f53f27) (br 167 (k 4 6 0x46c5054d4f941b391b4656727) (k 7 12 0x265714ec9dcdca521aa296349e6eaf0b15ca8a405159bdfcbf945536b6a1a76256af24aa6c0ca1ceccb9bdbc6593b2067f1763f13e4e0bb52a9aa0c9d3e29b0d213375795bbfd9c80901274bb4548093a5da2b374c8bb456e249d01b2901454bb5293b2bc9c9fa8dc9d635f11e3bace4555e2ec21d5a32a567f05c9fcd1628fcb78fe359766f1764ba3c40d3b80a2b7f22a84abe6f57)))) (k 7 14 0xa697b0358c8ccfc5ea1c8ccf44fe12b7a0367068d34bd9fc4c2273f2cc89d4d455bc47ab87ea333f58d53282a9d5d6fb38b3cfd0361c32d3b572ef6f1cd4523d2e3b901345034249320684ac468a13150d1315fa505965055a9d084a076f7e881a2add60881d048d2955b65aac44d754f5fa81d143469a52862bf5630d9394d15b4320684ce42c76f8a98acb080a64a52c4fe32cad4695262909b6c7e6eaf)))))))))
(br 132
(br 88
(br 98 (k 7 15 0xa23c91adf41c94a365598ea313728c53ae5be5991541da60769294f1b17d295fa14246c8cdd1b4a4890caa0a52b96f89726ca96b8df41d1b4958e990b329cab2fcc709475154f25a521645291eaa226e99e44b9288bf50a82fd) (k 7 15 0x4c94983b5cb3152df292bf132c71524de15793f44d83da4683b5cbf1a69b208225992320e91e94d2a3569146b5bc8d331e9217eb4b7cbb27c9911e4c8a6c744c9446d2509747c1dae5997e41c55639a634c69a0e478c69f29cab2ccbf3d9467ea8412e636b8b3669276386398cbf24e6a194511c84d547b4b2250cbc8722a93698a3a76c72ccd37e936b9))
(br 80
(br 93 (br 79 (k 4 6 0x92b1d2318a69cbc93a0f211ba79) (br 73 (k 4 7 0x659f48f1cca5334669fad7) (br 85 (k 3 5 0x97adc8f3f4a3) (k 6 15 0x35ca347c8f8771ac7d25ca597834a3c9d29c832647d13315294973c9072964237546b706f5bd1f6391e32c8f6b92f3f52128d6f23)))) (br 138 (k 5 10 0xdacf4495e4b913ea18f631c81564355b94654d97611a663a64ce8cb102a998e9bb4e7b4d) (k 7 15 0xcd2fc91b5c4b8ce7e93223727464a93f596598cb28d6e156cb5f98ea71ae559ba5987ea9d9663a2416ed728e7a2ccc76682cd6e9a8568c9533d65a74584352645197efd2a5276586b5b9ba13b2327cb729d8e1036154d45694455e5a71f1a6638c75196e24cb76583b8f3073748924a4631cb728cc0893438d651b2e4a34cb731ca318e2116e794c8978c7a396ec2a5cb2a8290c1c4be8f5b17e65c8dfac5)))
(br 72
(br 105 (k 5 10 0x1359ba362bcdf5c98ec50b9204a54991f1f09762a7a92a9a5996a3694b29) (br 110 (k 5 10 0xcb28cab2bcb314649a36659662e49357b153326c8a94748d8ac7) (br 99 (k 4 7 0x2251527611b252653e4556e49646c5) (br 101 (k 5 7 0xc518a5f8c5c89444e89d1cd8b4123e9e835ae47362c64b5) (k 6 15 0x22493093455071724ea6f235188d10e972253e48c9f13a9359851a748524692c6cada4b295f8484a32b9724eacc35146419262493a5f1ed234548da52bf5bb14b5)))))
(br 144
(k 7 13 0x27a64569b0b149e9692d6c26515b2b723628834918f566c2253275448d26d3310ac56e84cb147ed44a7a4862a6aab57d3b9ea244da7a4c9fa42ada8125e44a6e5853a26430a9341628316d232d841139d24ec2a2a9add50652b9)
(br 160 (br 92 (k 6 12 0xc2b6a3e9bb150cd4ec7d2916e4fa9c69952930a23ca96c514bb093242a9a5b6ea534f26698428cbf1e4cd4994e81) (br 102 (k 0 0 0x0) (br 64 (k 2 2 0x7d132dd) (k 6 15 0x314fd0c5b086a28e25cb332d6e9da46c5208468a2c52c8614fd628b8b16da412b2a392761329613f4c299048ca2993f58b4910a7e863b153d18a9d4cc6418e53926874c86f9045b94e49a6546dd)))) (br 64 (br 92 (k 4 7 0x659ae6ea4d290dd545be1ac871e5ae63a9d15) (br 140 (k 4 5 0x34c7d2a29e93a991966f98e47d7e89) (k 6 15 0x6518e2c33d144fa9916ab49691448d2d64a89093d44ab5da4a9ea660bb5b9ae6fd857994a3e8a829498294295160431d4e8ad85a916532152874f454cbd12dd))) (k 7 15 0x1127ea4a79264629128d2a497899438f24bd725153354b740c54c95244cbc99d2d3d6e8dd1e8992e7226692f21ccd2a51a18a4e8df32d12274832f0df32d3b4b0ab29dbe639ae65afc4e95ea318e55b3424a65a24dd97a7a66984628bf33512691a615f2f28d8a11e993f63228dbab90978ca468a86b28dba5aaa4a351)))))))
(br 140
(br 96
(k 7 12 0x12f28d1353a1e83b2cb708944e528f9761ac23d2611d6e7944ccd2bd4e334bb65b7c3352f47a2611239d84df99889ccd655468a19b33a99539e824d1ea9cbcb748d7615f2f22647a7cb725e9ea26932ec97882294f2899c652d70894f9568994628e3e5ba46c7)
(br 92 (br 98 (k 6 11 0x2b691cbcadc4ca309f6f96648d5e32d6e48d076390769a442b29741d23438f237e5e56e26810794b8a334cc783a46a1133b0b129293341) (br 83 (k 5 11 0x9a9eccd9da5e335565bb7c9f2822dd654be6225d31a89414c652d713ec7) (k 7 14 0x10ecb0e24cb5c37d0e4f8f248b1ca0887abb85196622244d4952256c51e4a7ec8cb30d738a943350a7ecc6669d09799a713f499da81c4855f94697b2c91b1c28d6e97b4eda34c91b34ca052e757e35a5ecb246c7334651f51232cdf09232cd3334e2428ca9d3ac7c4ba4e49c1c652ccc3d9666887cc4a50fd55d432de6291ccdae838cb4bc83887e442565afd673363e93))) (br 80 (k 7 13 0x51afcb709d4592e5192229d0f398a7584bb2ad4a89b2c47d7e32e0e28a4eaa6cb5395659976cd0b798a46528a51fa87a5f3153879335135d84ca5cb741d2362891c94a2a65319eb5c38a4a9992f2dc9f8f97641d8ad31faaba0e918cb2645196e9748d07628fd4e89f2acb75d94ec7) (br 72 (k 5 10 0x47d96669368910239b145b9a6658e24d839b156627caf26cd64788323cb31c53a99) (br 68 (k 6 13 0x6599a63a64659ae7e8538567eaecaf37c9b314c74ca045a52341dae6597166832a26d713acd4c9c40a794bf507215ae1353d6599b31) (br 64 (k 6 10 0x53b5c9b1076b9961959d69a7a7117e699f432e0e4ba46c51072947d5da3e4d94e1c4a74e89796e970d3438f297c1ca0c8d8a99) (k 7 13 0x49544a93347d1d44cb144c889a65076b99a528c535c8f31cfa5114e4c851952931672f18a63c8cab289644c9413f432966991353a3a835d3251629a4428bf3164a7e8c54c9e4274623353db4923a886bc8c4ea950747c4f5254e9d5292eca7548f27109d29cbb28733d89292af3a0df999c52db0853a52d732dfb31)))))))
(br 144
(br 96 (k 7 15 0x4a5150d72d4b331d6e938934d8b51e5133d22a9ed8448d3d449c45ddb44553d448793ecc44ee2a45551ac8b0c5491ad64996f3d54692b489ec3c5c5536373a16f3749ec3151571394b742dd515d98e31d27999592662aa1) (br 92 (br 138 (k 6 11 0x16e4d9a79d052c51f4baa9ac88af9aeb754cabb08cb98a84269a634d8a79175bc8fb4116e224490b1a7a56449c455d85be2dc9f2ae0edd) (br 153 (k 4 9 0x12d644a15e5612053126e97c6d13) (br 148 (k 5 11 0xc89347d315a54b4d29948dda5410a9cdd4349dfa87de487a26dd) (br 168 (k 4 6 0xdf16b1351362c3c57ca7cbd8afd) (k 6 15 0x3f5716c46ab0cb59d644a16e5495a449da92976910f8ddceda5b7224494b49c93bf6c249e935b246a189f57e0e89a1e6fde441eb6898fd43d07639662c32d675916e5495a5bf6f))))) (br 76 (k 6 11 0x9b2cc439224d91b41dae48d3b63b142dd51645795b57609f83a26bb2c67a998c71f48116f618a83c9fa5db5c7344c89a6d8aa1) (k 7 14 0x4a44289da5e918e2df28d8b4918e276794a48962d845e5493cdb41c4f2949295a51b2d5133d292668d731cdf3f51331049d847144d0f6fa36246df34e0e4a546dd1ae8796183a5e41e9a14b07bc9fa314146c2a68a35894da0b12493f69222a4569249ac883aa2bb0715dcf47eccc544fda4a75153484fa4655c1d2f1ec234926286acb18a5396299bf512a1))))
(br 148
(br 96 (k 6 13 0xc726c1ec9f585ae599366391365a2444ad26586fa4c895aa833d0936b9664d996638cb44c945391e674b4a824d1f5256b93d659c4519366b8af26cb1878792c4a38a8932054726cc72ae26dd) (br 88 (k 7 14 0x9f25c3510c5f4544fa24b309f2ad274387149d7257b7421c9b3753e49d5e1ac578f6b91dcb36fb4c7e89398a8727655abc495fab49525058a912e5be37d253f5a6bf2ec3144e8d4498844922ad89c5756f897c3d321570f40e4a50d278db5c3f51b62a7a92a6212d2250f4718a25a7d72c7) (br 76 (k 5 11 0x9714edd29515051a068ad86d20c88ab7525526a24b4dd309220c2b4aa34b5d453926a8a8e82b9) (br 72 (k 5 8 0x32cd326cc54b48d06fb14c73c8928de9d24cc5a083eb2cd331e5ab9) (br 68 (k 6 13 0x586a32d3744b4dda8ae3691ba6398a790c2a88d732879a1937312667e96a1ba5ad8471494fd408205fb61d08cb308979c45ad857519725186e249549a88cb07ed757932ed25ab5e62a9) (br 64 (k 6 11 0x1251ae9ba4e8fa1e43d4e8ab744ba2ac50e2a686526cd75e52532cdd498a925632b5cdd26cc75383ca26973751526d8ab9) (k 7 12 0x3744953a62aa252904b49ba5a8c5496827e842a913a490a8a62b94e976629a46e9fa3744994f2d13a53927415c98418a851f43287a9db4941314325a5915052d3747da88c21ae5acc4a52368790f35d26dd45552711ae698a76e8fd31c498b094ad7539c42a5ae1952524d15699ba63cc450d256b8936998f415c86f9ae549c58a79)))))))
(br 98 (k 0 0 0x0) (br 92 (br 138 (k 6 15 0x286cbaf74754ca3e253b1be8dd7d511426e896b3575566c2b734c639ba69a6ca93223e8612c6821e87d3cb3a29dba850a250879334a1141c4ac3cd268792873a3e9ba71) (k 7 14 0xbf3f4dd226d731ca897e12747698a3b4e1e4d9075865a10fb4a5b4707ba3b1cb30a14b68ed37eac43f5635b2a24ed951b10f5f8a16e569a599a8989b3f56232d122dc9b2fcc7538cb1968dc3d273320696a1e2dc7e922878f65b946bf6f85893a53bf5352dd8e24abf24d071fa548e22a47a96a25964bc54adc2bcbf7ea5a99a1e93126b1699bb1f)) (br 152 (br 84 (k 6 13 0x37c9b34c21cab245bebf23638a0ed7083c95ae21ed72451269a14fd1965796e23cfd43d8f1fb5346c7311497a365b4ddae4b5335bd3743d1b2adbec1) (br 80 (k 5 9 0xb48f28f1c45da8cfd09bb5cc73c8d231c9b3f512226d21ae63ed692c1) (k 7 15 0x1591fa8aaa28f977491766906bad52da191a35cc77e8cd4da243c8535595e686a8a6a4db5c7e966df448af0448f2932edbe97a0e8db5c6b966c109b449663c976cd0f2d3389591e437d1f81a5a8794779525bab1))) (k 5 10 0x26cd70bb11ea2a4dae63a844f4796b98e7d14e499762662da6e8db5cb32ed6231d46dd)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2.main
