import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x400042000000000000000000000000000, 0xafffb8000000000000000000000000000) ∧
    ClosedState 115 238 (0x800042000000000000000000000000000, 0x826fffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 137
(br 136
(br 107
(br 128 (k 5 10 0x14546ca1a72a8d5d5f2371f2deb198f1732a608c14c8bf31cbb24c95264a72ae2f3f) (k 7 15 0x151465029ba364651e374a64295aa116a4657a56a64a892e569664c986c11355daae639499f937293358d8892664e1bb3f49c5d98e9fa4f3184c7c5148699b3193a369ca5a132af30cb32b4b560a1329047a84ab8b8409ed771a48f902a15a94e4f8b52f61223250ad582cf))
(br 103
(br 79
(br 132 (k 2 3 0x8932cdd) (br 90 (k 2 3 0x60afcb3) (k 6 15 0x17639a4e4dcae338ee4dd0e14ecebb98e2fc3fb2cc33309d334c199a03790fad78bf404c248d3ca7)))
(br 61
(br 196 (k 5 8 0x5455586a3614eb316c87a2c9c5395a80cfc50d5586a8b17) (br 187 (k 5 10 0x439ccbb9ba7f332026e9971710d5992e4357e25d96b5424a7) (br 214 (k 6 10 0xa6aaa37737272a2b0a8aa694e50ed6aacdc8ca033f28a9b909a692b4b537beb0629ee2404dd32cbf2d6cb17) (k 7 14 0x65ca2a3654555afc9d3f17f68daf6ce66c3af253cdc99ac64ba3661d9f93a3f6b09fabca7809b26e9965d97e5ac5c29d332d5093764e9f8dd2fcb3196b529e6e27295c04dd32e2f9b16350e4e9f8d1b96d7b673361d7929e6e47c5ab0f375f49bd6529cd9455553f152849034d15a5ad65358bf4450d515554557c84a5696a6299a8b9b93943515358b91b2ec9729d179ba7fbf))))
(br 52 (br 187 (k 4 6 0x9d24e5dcdc69c351b16ac7) (br 205 (k 5 8 0x4ccc72d50915a65c5c1dcb331e66404bf374cb8b8b38496b65) (br 214 (k 6 9 0x9ca8a96c5d092a2a7a3f6b12d5162e4b69e8496b232125aa3f292569695b5456b99aba284cd196a93662e8496b65) (k 7 14 0x24e9fa3663d3c4c64e9f98f332d5092026e9335148f65c5c244b4cacc7a7865c9d3f2de42cdcc7998a2c04bf374cb8b8893761232d6b6511b49cc7a782ee6e9398f651966ee9c9ba4f5f26f29999314356a4c61215a9fc04bf374cb8bf44544a8ca51b5164e63a3e9f8dd32e2e2fcdd212b32d48522e5aab493a568db2ecbbf)))) (br 178 (br 25 (k 6 10 0x42aa4dd334d9152669d453a123188555b245a88f275522b4b3489b2375922b4cb196c931842aa49d2d4c9364912e8c71ba65c5d2645) (br 16 (k 7 15 0xa9374cd244d919a8118c56a1c56aac549ba669b22d11921552669d41bd9642b244055546552489b25a84b4faa693aa9374cd11248942ad2b848ab49d334dd364b52e88936491318cb64853ab4dd364b5438a92d4ea45) (k 7 15 0x24aa4dd334913644e95a6c9ba66a045f98c56a1c56aac54a126e99a4e90e6c8b432c9d21552669d447d9642b2498a32868a93660217647a85ba2744eaa5964656a0fa89244a118c930fa5a94e8756914275526696a6c92315266a04ae114c61525a9b22b8c645168a9374ad334b52e99249d1f4fd2648d560f))) (k 4 9 0xbf374848ceb3142549363197a43ab43fb2cc1)))))
(br 139
(br 108 (k 4 6 0x12316ac11565483ecfd4f0108f1f57f19232cb) (br 128 (br 153 (br 99 (k 2 2 0x30cd5) (k 6 15 0x9d1cc6b56e6c56a3c9517a9b0c1cd99aa132d8930cd5336bbb12619aa54afc54a624e4cd284a9a69453567ea7)) (k 6 14 0x26b6f34c9bb1cb79599bac26a93563cfca1a7e4798f631599cd7434ca950e73572c66998eab9375bd619fd445397e15e55ab49b29cbf34ccd468a72fd862d3314e6ca6a99745)) (k 7 13 0xc146aee56cf66aaf2b2afc424c92a4549aa6498286aec8691a3daca61a4c21a1abca757f330c7539314eb2c17e98a74812ad0d4dc5db1e66dd042aba895e4c90abd1662aaaa498c257e51498cccc76593f55d31425bb1f)))
(br 143 (br 99 (k 4 7 0xd35694f01246cb24660afc5e9425d95add) (br 83 (k 6 10 0x29a98a7e6697b012ae2d4ada6aee49d33ad9492b5019f8ad1167b69d6b98afca694d3d8a2a76a4cce62cb0a92ed856ed123b87f4fcaf2ecd3b09272be9eb3) (br 95 (k 6 11 0x86a93334fc48cc1a2a9a424bb988a19a78354e7e99d5c5bc6c992a4c34d5998bb34e7f7713f50982535335153f988a94a55a5e5295154d868c12b5bb270c9665493666629333bc933b593f46d8737) (k 7 13 0x5da7f3727e292a8ccd3f9babc19d6b0f633d7c46a7d6617a892edba224d908e9ba7d972715a2257353cad20dbb5709b2bd6646e024cd0946dba770a12ecbd6e93624e9f5984fc9d1b659fc6e9665a992659762b493a7edd2cc99a126bd8793b2d5e872ce9f90e9baae27e8755c9fcdd5e8f)))) (br 147 (br 108 (k 5 8 0x305234fc59a9c4e91a3061abf31c3796a2f48d1aa7d5f8ab28a48acd4e6399719) (br 93 (k 5 13 0x46552869424e9926a982bf099986c157b74548c15f92ead1668da9cc7) (k 7 15 0x438de356becdafc9f19760d3324d66325ba65891a62911bac9304a91824d2626e9857e374ea2fc9727cdd3fca4569314357e324bf6e9312b46991a61b742b251989666eafc8715a9f99a740ad2fdba98ccd3ac72622ceb61854ad7e57d973117f5b2be4fa9eb399a7ea7))) (k 7 13 0x1432854ebba624c6ae6eccc29d7725e32d92ae53c045395e9faa25bcabaa4b79529d27ea736666263334b65215255ea2bd87d376864c53f37633332d577371019fa3614f3799a534f09b465358094e5d9236c8bb2b4a7132539af355674c667013667ec7))))))
(br 101
(br 135
(br 128 (br 153 (k 4 8 0x1ad099a6a377730cd52376729a8d9aac7) (br 97 (k 4 9 0xb691e4daf6afaa35726291a568da5cd7) (k 7 15 0x354274b9aba366aac22a4bd2e5162a46e5b4b9312a6aa535229472ca5e97f5735cc7298a9544c255d2322cdf5d136a8a6a548a2d5cd546f2a31cd5c38c7b5a64a296146d2ea389ad9d553b9513558f4f))) (br 108 (k 6 11 0x20499284c12929ed44a8aaf8913b4ad37abdfc509729add449d3551cf6b28c16191546d8484b546798f1b) (br 132 (k 6 12 0x98c9d4f2bf2b4d51b262a2a6b295449ea8a91a9e4f6526b98e2aec2cf56b5354f93a771f24e63ccca2945a6927b0a36cf) (k 7 11 0x27b715444356138aa240b2467a841668aa47293890250ae46b89f475264f4dd3a8b5b0d4f264b54cd124ce2a67b045ac9f3551619e8f95eb564942274a3a2b6b5c88faee46a3ab5608ad354c930454ae4609726aac31519225d533d6186a945545825097264dac4dd7249d9263d366731))))
(br 147
(br 108 (k 7 15 0x11530430d614a582408e2248be1ecc3a8961544fb3d0cf2a6c15dec25f52d9ca121ec67d94d548e7aa10a72acb0ad59e21739585296089cabccf59a470d1512867ab68da6351b1918259a2a8fa2e5298eb9) (br 132 (k 7 15 0xb7decb542c42d65a78abababe577222ae5cd7d6b58d5db095da8cf46ea7b290bf57e7aa999e8ca2aa7cac94a3e4a6a24650250ae34308baacb931d4d465424a567a8ccc4cd42a8cd4aab22cdabe5395154d554d53d949292a294d7e662fe2a2669ed7c57eaeb5aa2a6ae2bf8f85e9fcb54cd9f31) (br 140 (k 6 10 0xbf31c5f95e63ca451d33bb866aa29ea84c998b0aa718e5ae67152862a440a856a2a54e515435862ecf) (br 148 (k 6 9 0x1bb51186376665acc4a7ad642d6a57d3742e6616aaf25cd761b0443582990a733cb62bccf24931a290d9990d5ab2448d314555e2adae45499cc57e4558eb9) (k 7 13 0x1575167aa1254bbd8438ac30d3744f49f53e162d53367b0428e9ead53367a2a8f853afcaf27d334545fc7c4ad6a99a2ecf6488b2747325c67a3ec1508c319e538a75fa565ab25533113a27d238584551f5f95e63ccc55e3eb517e6bb0c5fc5e62b9)))))
(br 141
(k 6 11 0xe69721ca70c12a4a15a8a19988753d1c364c167cdc29b2d50d3380852a9ccf948a91434384c7c94a0216b4729c6ed3e3284b1caba6e4685ad1e32d7)
(br 99
(br 140 (k 5 10 0x53d3335c585b25dd154c54f372628a88ba670117b0b29d1522a53b667216b394548acceff47) (br 70 (k 4 6 0x123868c148d42d94c4ad) (br 133 (k 4 6 0x1b3471334785b1bd5f1709f609b3372131f) (k 6 15 0x4054f4dd1f0695955327c471546380a528491d6cd4426529424d9a89fc8fa46969b260a6284db4a391f4dea61b3174dd1f349394253f35))))
(br 75
(k 6 12 0x1cc96a4695a171757c8b886399168ad1c6ca5a8acdcbf20284b5c2b94e42cd9247018b90ba3896c04a1425af571574ddae2d5394559f63)
(br 171
(k 7 15 0x7b13f1f51d1713351602539b261c6f858a719c871ba6f12d51533af91c9996d1561cc2a128ac8e3e28b013641b88e4397d545a715c8733917dba8f1f5f8a736523192609b294c7e6e2a2af9c45c942809830b235aeaf0989ba6f11c6096d1561ca7c8c5a9722d582d757909455335f9567f)
(br 177
(k 5 9 0x59d9707f9996b4719e266cf267152655e4f88945cdc8ca028aa5ad7)
(br 153
(br 63 (k 3 3 0x253472ce4c54f1f) (br 103 (br 51 (k 4 6 0x23caf056a6a874757d1f) (k 7 15 0x38983875356f29ea3898983375454747ed62cc6f2ae86a6abc53e722b26260a9a0c13d8ef3711cab1bd87578dc232608ee39cdc98937bf9bd5e430a14c5519b9315bce6afa3e4f0abc386e2791528f3957a9a5b)) (br 143 (br 57 (k 2 3 0xbf53537) (br 155 (k 1 1 0xd9) (k 5 15 0x80aa264a124e9b31711c870ceb3a9d5e4fd7c8bafcb5a8787))) (k 7 13 0xb490132509a6855c04d9609ba1570111a3895a9d98abc28f395788f2ad52152c94648aae551284c13666ebf53cb6a32a896b5cd375dcd5534808c1859aaa6abe2e10b3562f6b22ed3aef4daf901356ce57c3054d4c55f17a3a9e73))))
(br 138 (k 1 1 0x137) (k 6 15 0x1674dcd745c4ded63044acc227b3cdd5a48ccc6c2a193132559a6d1480a9294a335d1ae8ba6e465315ad4348e8aa6d441bd872ad232a253cee2ea38b5365439b9376b97f392ce42e2e5f99e47daf09))))))))))
(br 106
(br 107
(k 7 12 0x8aa048ab048593aa107f1c447ed68bc9d7250cc54921e5d9313064e4c4c1266862ec5796ac131e17292d661a2e5a9326093f42d43192be26f5fa2a7e8da724fcaf5853da1831e731726e5162f3f8c92947d2385c04a6aaa1c6f2b6a9219a458b51547f5da1e8917ab99889942e3309)
(br 95
(br 140 (k 6 14 0xa1c3a9cc32873342453ddc5aa1299d1cbaa36c712363d3d6b28a9fa3663977371b24494e2d4ad5dc5c5c99260942455295e894a7371584c127a46a85b327) (br 128 (k 6 8 0x4fd172664566e4ccbb8ba7f5f28a9ba3e1ce7e45d8eb6a6c4ce3e30e1e29c6f9f9395153f8b966d3) (br 132 (k 5 10 0x4e91a89a6ada06ab6a24655e9933111298d2444a468ab1a9889a29cab5ea9ab9) (k 7 15 0x12350b033d5850d246869672d47515115b8b02b09232147350d24434b9408a748c9b1554364ea1b654339044c9cd35389b49e3e49d7626f335e62b3121a22a98c9d1f6a53b1a70f5cca49e972aa844cccb545e62364bb4567225489184b594b048f8b68ba7e8d9764e47331d364ccb59768a95747e668bcc49ea2a96a7286959b0b644c5999ea5a86ca64ec9))))
(br 99 (k 5 10 0x8c8d31c4792455a4fd6956d238582fa9d234d98242d1b4654301) (br 139 (k 6 10 0x9cb34a684dc04bb989019188f26cab2d582b913f335315d9864c57a56c578df3d47d0113f6c97a8fa243f9167b5ca9c4e6029894254a32ad) (br 135 (k 6 10 0xa924e54915152935791eb915259b644c54d51533365730911a69853da6af1549f5ed7301202a10d380942ad) (br 87 (k 7 15 0x46454cc4c109b4f4ce4c4ee43915a38b348c8cb0447e66534bd246125acc64e4c484a63279f8d94553147e6eb92668ca628f93aa1084c9e62a6ad2123274e62a49d3124ea159a9c3054d48d3193c34177314e5728c942ad27e5262a98a5301) (k 7 13 0xfe54936b92922ecd398a522c3494a469cc566a7236a12370d1861fd722f4b95150d4a531539430126294ab459a6250a1227264a3284cfd4d25a9f97a3d8bd44cc48c8bd98c5494a122a66250acc98a526cc354e1195ca9d5b27)))))))
(br 141
(br 128
(br 99 (k 4 6 0xb913e679ae27cc39b94754e7f19) (br 103 (k 4 6 0x1565697aa70cd569565fd3cc1) (k 7 15 0x5c97a5d9a6a70c32ccbd2ed4e9b9bc6699c468c6699dc5c9661867b539fca2987a18eea394d5ae669fa6e8f05b1c54e3fb2eb6a1ca294e53d2951533aba8e2af3351c9710a50a3e56a9e7e186a91547111e5994e50c666ebf12e2f499afeda5b72e2a6f617266a7ebe30c9f2fda70f27e1878fa7f611dc9fe5d3da1853d1c9dcfe32d7)))
(br 96
(k 6 13 0x33c6b84d1748fa2a5dcb4cd4757219e712a55a49cd731dbb293246b97e67c644cc952d57e59932d9)
(br 86 (k 5 8 0x4cc999265d9526789998ecf2ed43190dd29515245725c55329) (br 76 (k 5 12 0x47d724890250a1aa725c50c3c4896152b1c639428fb745d9278f943948bb4a632d7) (br 66 (br 107 (k 3 5 0x9c91a9ac2519) (br 110 (k 4 6 0x1615c54d10264953294e519) (br 89 (k 5 10 0x10919294a44954344dd7f192e464a128ca1a5ce046c8a75cd841727f3249584a32a1) (k 6 15 0x8fa9c52b1c1c49d6c9923652a2a4a55a63214e915c8b9464c22e502245192e70222a9fae4d93254db086c9928c9655b46d2748d84aba99cfc972954d50afd0d)))) (br 56 (k 6 13 0x955853912b0912ad917a6cc642fe129ca326ca845fa9d0d1375f96647d4e87ae45f92edd25284a3247d42d713350ca1cf52b4d6122a4a16c8972fca733cc7949379c8a72849bafcc78c9ae8f) (k 7 13 0x549726ca325d1246bce54d1454e53d84a9222ab9163274f68194a32648b9434b36cd846ca528cb4206b0932519364c4abeb6a6a3fa328fb09191728696653b644492a539726ec24ba12a6ec2449c652924847c269a9103da6663ae6724d5755244d6934d28693ce43d97b31e73812862ef3d5364f61848bf2cdb219ebb95d9fce467a7ebb9b36107f6793e5c91e33dae490f6528cf6b94e5c94e32a1)))))))
(br 96
(br 166
(k 7 15 0x2cc4b6168aae435cb39ea84ad24e18e57ae4b335e1649d7667a770d27a67a2b551175db748f82e61e42d8f794c88b1170fb5863a669e55d454dc9bafcbba6f0f1514fa16c7998972bcc7166d7618c755c2e4ab5797f33272abcfc4af028fa76abd162f0122a5a966c92024dd272ec5b6e31f17ecf9991f21b896b48fddc18f519c952aca34a8a871d8b85c9129c953711729c885593258633cc947d6b31)
(br 156
(br 103 (k 4 8 0x1425ab5c9b25a5aab45aafd4f17b33) (br 107 (k 6 12 0x13755d2712325d37579574dd1e4053e9fa64aba4f6b24e9fb0cb7a8e9ea7e9398e4dd4349e171709f85a7eb5) (k 7 11 0x1332d46cae4ad266dd28e9f89fc2d19127274d57251d3749dba4055ac7232232bdccd4f9b933938931023491ad94dd6a9fafc2bcab30c99a7e9b26a8c857a7ea185986c78089fa6f0b3648ea16af5c847a7eabc042ef368ed1cb99569bccc4660293b1dba1ec8d2f69ba669ea8ebb0d246a3ad93126b5596251a55c7bbbc057f17)))
(br 171 (br 108 (k 5 7 0xbb458c24f51d4062e5aafc9e87a8e95594a02b9) (br 128 (k 5 12 0x514545ae63a2a9fa1e9918f6b11646aee85d3c8792e5798e6bb0c8fccc2fcc799a8b17) (k 7 15 0x31c49d72b48c3549131f26e8f977474978b986bb2b2bc97e99c54a29364dc5a94f91956af9392e08f5cb0c939529924f4f2d45ac361e42d8e43cc75684f8aa31a64b542d436b9272a49b50d3353c44ad57f2913386ac217694a2abf30cd7186dd98d44156891d4bb42dba86942c9))) (br 181 (k 6 12 0x1194c68aaeaa36f23eaeaa37b58d1519e22b5342cc394a322cdb3270c354d1d948998a99e809b30f05f99f2956551464d9938b645ec645d274b51f33e6743) (br 186 (k 6 11 0x1374c57b11d8b986bb20298cfc45e7ea7d8d5d1013658630d165aa9f0f1864cc5498894abe332710b4550116b29c79176c90149d298fa7743) (br 191 (k 6 14 0x14508ad456f5161e5d8d9938d99fb0c80a535d53c49e52b511f4c67e93c5c6192745ccf5e91733db22670149d298fa7743) (br 161 (k 6 12 0x45ccf1276b94733d0b4555e45d454549f33e0224e5fabcd794e3c49d7e2e62e67b64187294c64f2d13f4ce02187272ee531f117a2a5b3b) (k 7 13 0x31d154fc85c9c8baed0f1b2374b92d6f231cd74dd3f619274fe2e405194a6ba672b6a9937b792eb1a2a45c61ca5193664e1b3172d4c39f8b522d8712ec3878364679392e87a7eb522c93c5cc3d39ec25c7322ede47d375d94fb189930e2a2631753cc39f8c9b0e1e8f))))))))
(br 156 (br 76 (k 7 11 0x142b3142b92a250b7414b61285726e88f59c594348ccdd4f29f3f80b1c2b4d331cbd26c14ac75ea86022bc91b1d7217a30d8f01203336ec5ca4a7a4a9ba2a240aec2b542a8cf49ba2f0b8c8712857209f93a169ad85519494724694d5c4d58eabcfe02d7) (br 80 (k 5 9 0x2774555cb591eabb1e031711780ccc31ccf80d3cb5) (k 7 15 0x4dccd5146b90b2ecb598715b086bcf50d585156050214e8912799a753d2ed1598ae44086396b61152815cca41865e89d54972af5fd4f23c86afc448f2978b91753e7e1023ca3d674c50d63831d5eb99265ec5d9f01))) (br 161 (k 7 11 0x1712655128447ae24cd424cd95494ec45561b2a764fc45a7ebf35c4cd475797b174ee621af315851fa4ae429c5dafccf47d521233755e4f88b5fc9c93976d747d732928a99a7e4cd7634d6355c8fccc8f1765c99a69cfe2e4f92e12f4f5acbb23ea8c5d9f01) (k 6 15 0x117057a2d4e49a7666ccc99d150f4b4bb23e638c7878b797286a8b1f51d3743c544d34f98685b1e661330f18e5cad31fb58bf4dc54b0ccd1a6c7a794f678c4932acccd6958d572d254d449ecfe2f01))))))))
(br 135
(br 128
(br 106
(br 105 (k 6 10 0x4c9724aa3c8327c4f98f5b11227699abca330c51add731f16e4555a5788b2bd72bf1725691a4e9122bd32b3) (br 133 (k 5 11 0x95a3694a6e99d14514bd94a2e91b5c8fa7e99d35511726bcf521) (br 168 (k 5 12 0xc0adaa7a8a4889761b329926698d64988ab27d2238a24b716661922d9) (br 91 (br 108 (k 3 5 0x4f96650ae4af) (br 148 (k 4 8 0x48d3f1ec711e4b325cc1) (k 6 15 0xa123e304b33f885088c12cc3612915178a12b4951c865c5c8b30c86284ad204952688b4cd4130cae4547b12a50944c1308559436d155a507d5095b8935ae448986334ad2836d1557279))) (k 6 11 0x32cc32e49f196af11b61a66b31216a579348f230ccd44859abc87244d74c9b226466a24d9c491548d1f4dd31486f68d)))))
(br 141
(br 107 (k 5 10 0x145505234fc4fd37468ae3da82264bf59986b70cf31d4a66982305425c87330d235b9670b) (k 7 14 0xb3304c72fcafb2e2dcd323e9bc2ca398f535069e53cc727eee52d5d13e31ea685a834fb68b742ec6282b74dc59c2c59b4eb2b909f65a6e5997e34c53e82b75ccec2e49747a6e31cb716f6d4ee3e4ad376e86707d54a5d171ba4badd9615285a5d372569da6e8fadd6634ca2a3ea95fb0c599426e8b322e61a5c8723e9ba7ccf54854ab4b3152cb2e56e29f1f25b378585bc7cbd2e4a0acda6cd))
(br 136
(br 107 (k 5 9 0xa49124ca52bd254264895666ea2a5263b043ca9234a52cd) (br 102 (k 6 12 0x8f92e41a56a926661a2ed34dc34a5215a9754982cb0699064baa4409e55a9b182a4922dd266bca8237854a52b75b48f61982b30b2348f26255725d174dd52a1) (br 97 (k 6 12 0xbd05f4dcc72de3e31cb79589d2a4934d88d26cd32dd1ead08f9b8d95b92eb3115568ad5e9454a49d5489d6cafc565314eac2a289b2de52cb) (k 7 15 0xc122ebf27ca0adc2f51e5993a4d8b74d66e1e54963a5231d6f4a5373492919f371295697ac7398b334ccb3e8c74a5371a6bf374b343cc44cca152cc198d142366627c8d505614de76c0961bb961b6846a834fb1894d3eb231c99ca6622bb3352e8aaf))))
(br 101
(br 176
(k 6 13 0x12917230d4f5ae429a8b74d6528fa2f3b1219da9e8ad8c53d298fa7aa3a2f0b1636191fa793557e76294c12e4b712eaecd68a30d9b2b12b4f6daafaa34b)
(br 166
(k 7 14 0x1ae7b5949f42ca094f42c5b8fe85d657213ea0ae6764cd4145d9a45dae16e6b97eb9296b5a1699a5a8f61dbc2e4af294cd4fa1625a56ae4a7ab266a75877d0a650ae2505714c57225698a3eb3ae36d2670b2e335546f24ad2d5c6d24aeb345132b4a923c9b213ea09869b5ecc0aba1ea4642add730d)
(br 186 (k 6 10 0x53c98a6685d6c4d68a5169e4c4cfa0cad4b2622db2b52d5f5468a1af6f2e5459a8b4b0d5d94a8357) (br 89 (k 0 0 0x0) (br 191 (k 6 9 0x1aea3276a5dcc9da16a5a9f6317745e62b1a8a45e77331155b9aec30b75de9eae91fa0a2e117b7a745fae45497257d8256933295158757) (br 196 (k 6 13 0x2534b56c45e62acac733131a0a932b0ab2e5ae8b97e294beb17153756f3b27aac99a23ca535ede4c52d25b3d2df415c8c365579216216b5866575496f4f1735d26267d04999493b45d1f4ae1b57) (br 201 (k 6 11 0x851c4b1d054f3051704494b2923cb9609293890b2dcaf2fd5ac31024da64a795a14649ab6825050b263774ee6666d6542cd78b8af58d4f4ecd74c8b735d876b) (br 206 (k 5 9 0xc194a8a47972c3172a2a1b170b94da645950bb9b06b18d2ddd0b9991f52d6735d876b) (br 211 (k 6 10 0x10b4ad7311a85c8d630b9609322dcbf56b0c24ca358cc32c7779d8a39594f45d478588fddcc342e676b) (k 7 12 0x28c935cd234cc919296eab68a899a3e95b748956d15b5a645169e42d63a0a2e6189d172af2a29aa1635b1cbf33ed6ad28a30d172657230d4f94a1a216a311a85e0c95d8cb1a173311e6bb0ed6c1306b99479185ca1b2351d41b194f62e7626a85a8c5b5cd6395945504bb98658e833b14195a3e8ba8f0b186b3a568fcced7b1))))))))))
(br 96
(br 176 (k 5 10 0xb9276a2dad873341bd46a9b26b191f4acc24cd3c4a52b3092e66a2a4ae96c326a4365717) (br 181 (k 6 11 0x1374355326333145bcb22b4a43a1352bcad26cdc4511526ca64a2d6428d0b24d7358d53458d74c895a3cd72bd864362f57) (br 186 (k 5 7 0x50dcc57e04bcad31f594acb642e58643545a7a2f57) (br 191 (k 5 9 0x91a62bcb0c9aa8a9ba62266434f2a291a2b332ca4de766cc5c58d23a78b96197e4362f57) (br 196 (k 6 10 0x53d3345c6ba62c72ac3352d5c98e55df44869ebca6753434252bea1a9b61551a789b35d5315ab9618b94362f57) (br 201 (k 5 9 0xd723eb9a7ab3966c30c2d5d874f2162ad0d5b91563a8f332565f9af17) (br 206 (k 5 10 0x534b94acb88a26cab22b53d5cd6735d2babb0c3da568aaaf1715242a9666a2b33) (k 7 13 0x1172e24c8a26cab28f26e22e61dbd725598e366fa5e5695668a86adcb4af21c8a24c93baca8c5c9835cd632a32311426d519194c6cab2611b2a8a669e15ead10b56a3c8fa5647ae45cb5d8617eb94362f570d961aca6a45cde569366e248d336854f1c8a228b79545214c977ac8b9ac691d3c23d5a6b92d2b572c345eafa7))))))))
(br 91
(br 176
(k 4 6 0x244992b652a2a59ae4d9)
(br 181
(k 6 12 0x4ac9520c56ab68f47d4f11f3d99e9b152dd28452986bf216d72c6b98adb5d4635d2b47c6ec2d862fda757)
(br 186
(k 5 8 0x10a57a44a1264515318f942b9186d909bc2e9eaea2e364af61a8357)
(br 191 (k 6 9 0x4ca2f231aea334c57b0c8597742e664cd3118515a09415953b3662e42d321ae4dc7c5c934d92bd874d) (br 196 (k 5 11 0x6bdbc52a2a91ae454933294342b68f07b5c94a61afcb335ede14ab91bac72aefa266b94c61b4d) (br 201 (k 5 11 0x6ba654f5051727685b0c47cd9136cd2ccbf999ae2fcd78b8d74c88f26c6cafc8fa16b335d874d) (br 206 (k 5 10 0x1ae9915e6cb0d171592b3776b50b366663662e364a9618b935d334d) (br 211 (k 5 9 0x8b45cc31ae99186ad25a8baf630d179dac61b257b0d0b918c3959374ac50ace674d) (br 216 (k 6 12 0x35c98c8d6326f3b1332b30230f72e4885986b91c4a1bc93223e57943455bc57df5524357d13b45e8abeaa6d247c98cdcc7436924ad4f58db34d) (br 166 (k 6 15 0x334d7276a78b26ba924cab26ccdc9bb86ab23e6b90b50531a78b31ed314566eb926ec72f2aca92548d71dd326cdf4d49322a4a12643dae6f227e9dc7d174aed2acd146c90a95b02ae92f0d) (k 5 11 0x1411ae9910629a46698af618c3218c345c9a34cc32b8c34e99ead)))))))))))
(k 6 12 0x15e9b8de51e668bb34b30934788aa64a957b0c97045abd12224a96194a34d355cafc3c89d5c85098532c71372fe2ecf)))))))
(br 134
(br 108 (k 7 13 0x133a8a52b0b04475215a448d8582b3182489922d44cd0a4495ec1265662cd2a49c8d2dd715852123a5bacd42d523a9d92a50c6c91a6616691c9d174cd5e54521354a8a9290a84c93063a545614846130586cb0cb91929145aa2fa36142d532c9996b1b599124a582b9) (br 100 (k 5 9 0x46ccb13398ab255e524c91f6ac9c24c90b3d964793251a6cd3) (br 96 (br 103 (k 4 7 0xad32d21bc9e48916aa0a6729) (k 6 15 0x2352754409b4f5721fc69724e35f234b7a08614f5325053db4969b0aa31f276939332ae25ea2bd9fcabaa29b16a4c95361a9e99c9d272908b2d4c32644cd5c5fb565251d3b4dc9bca64289)) (k 5 10 0xcb07929693dad96569126accc29a4daccdd5c91267c84afa4e5b912225ab29))))
(br 110
(br 136 (k 7 15 0x333310d32dd329890260ca434e5250a24908c998931aa8c357533224c935d31a4c5499a7e9aaaa4c692cf544ac864ca4ac923514e89398e6692264a74939ae898a85bccd1767cdc42453cd366a4e84a6481284c94e893ade9d54ca4ca46bc6cfe1ae98cd46ba627f18c60a34d3498c96793b2da48c9c94b5c5ec25131f) (br 141 (k 6 12 0x322b0b033d13d53ec254ae32927ac127a9ab24c0922c8ae213256a049db06531f142c0ae2475923257295ac294d244fd4551d294ed358fc849098337) (br 96 (k 6 12 0x47d3745c9ba56b5842e6e8fa5757618aa94f9ed5c85cdd1699ca44d55142e529584ccdd178aa7b6153410691a2e3e61a2e999174ce2b31) (k 7 14 0x47d7250cc4cf0c4a9ab8a763e9eac28a9455ac9d33d0b19f3d2632b21761848b090298ae4cf106a994895ae430d4d5cc7d3790adcc904eec33d0b3b0a8a58581a4cae1231d6113ab0b242761266a8accb169baa66208b42533988ad408ad4dea2a926433a7198b2453d49184814c52b64d86522f433e6e95a168fb2485a8642cb))))
(br 107
(br 152 (k 7 13 0x1093351d1726aa76918b55ac8b30d0944c7c6a9274d572849274d456ae5093351d94a4c30512a498d4765284d44224a1848adc9cad24f4d5ca742dc7f4e94153e5284cf495a46515376094194a420e2cb84b3c49ae6b18b91665ca258632ac14895ba08d58ba422b4952262315) (br 158 (k 5 14 0x93ae4feb495b1f4dc93454cf067cdd2b608b76a93542e372954549196a691f8d867add7b09) (k 7 14 0x252d53044263e47e82a899e608aac7e22a11824993ab49128aa3e4c89aa2515256cf888c126652ad1798f88fde526ad82b5271f309455044e912b6ac230489bcc7e425053f4d6122aab72570b27f352b7279492b8aae415b1f33d154491f2755142d4246cb745485a369aca57258491a8a9fc7d5133e13492aa4c88ba82cf4564248572a4867ab43061642d6e9aae6522aaa4b3d294562337)))
(br 101 (br 152 (k 7 14 0x284a9324d5534648bf498fe44ccc5498e5b8c39a84bcd55f1dd132916e93a6ab092717ca5b793594b3c5ba2e99c540a15b936b920499a468a94a59aa44fb253a0aec1af6b5ab7571724087350add47266adc9cfe49d4719c8f17260b1d264dd616794f4258b60d6b56d7b52c4f99e5fc9d470a8cccaf3712784ad6355379999d131f) (br 155 (br 149 (k 5 15 0x16f52982a6b66c1ae659ab6d9223331493362290c549aca4a0a530b24ecf) (k 4 7 0x2d623e968da16c3276a2a3b8322333)) (br 158 (k 6 14 0x3045a867ab6d95095a4557216709525926093b56653613548496e52a8a61c6ca4a834d282a496784a8e52cb3a6b835ed2bab90930e3627613e3f99f2751cb75994661e4c5ba169ae0ec31f) (br 164 (k 6 11 0x5154d46c8a8b96c99eb716e671dc50a8288ddc46c956c91249a2b8713350a22c7212336b92b64233d435726629a3da2ac348eae22ac34cd231b377247575b8b348e8e28d1548d8f1f) (k 7 13 0x2a4d928a6ac44c1192294af2829da6b096c9612754546d9e999094851112651967618fa8496a9a28b21325091674185896b66b632509998c126b6194a2a48499b23090cd475822fd4a8a9674114d9094184db48aa4264a52849865181fd6f935988aadd0bc1d863eb923eb49124c9520af31cb790c7d722e4892645cb0a95aa6522aa50a748933e22ad))))) (k 7 14 0x98c8d5b14533e12909b34d07f5c9437516f5f537a6dac5c96a6c94361131449b29088aabc9f2dd72225422e592d51414d4b75ca5254ab4274cf225526a867aa48496a8932692424af49d424dc64e75ad11b8d17b6d145549934d98848a249333ca156c4491845a4e825996b324d95a55144666253275ab042947b305722dd3761854a7a8916649a8469ae6131b))))))
(br 133
(br 107
(br 132
(k 6 14 0x11b2dcb914f8d997274a45da4e17a5c96b3d099255ba67ca4a9a8f278d8a7aa71b31c9ec9d966ac7d354e49185a9732717253b1caf6591ea19225b9ab2b13559c2867b1f8d9964adab19)
(br 128
(br 141 (k 6 12 0x1454b52148c67a8b375dcbbadab1dbcc7a6ebfadf672429ba474725a4a557535535054729b37a28539863bcb6ef1f26f1712e679235b953538b761852a5cc313950a3e9f186b7608c1142a548d734f) (k 6 15 0x2ccaf2e4a12ae9ba2ea7af44dd4f9ca1a9aaae949374a63e9194f30d17909455b48fdad5d23ec396b049ca524de2e8fa4629f395152990b542beae246afb1a2e48d1763b2c91896cdd76b7))
(br 96 (br 140 (k 6 11 0x1395453722f6306fb7c851519e3a92648cb3578ce1273939d2ca5a6e971328b8d0a47454566e5163ebb121b09379cb1c59d421fccf5e96f2434f658cb2f68e5155351d435dc5767a94d3e3f1b) (br 144 (k 5 8 0x5091661a2f6112d534ad5863eb909f2863e8bb74a086522532544cf2256a53d870d) (br 156 (k 6 9 0x1372ae514c79bd849bd6c9bd3d4322e22f452d48ad5cc79bcf454c932cd5e49d374a52bab94746d176593760495c9e5b0d) (br 168 (k 2 2 0x21b29) (br 172 (k 4 6 0x2833753d431455d543a0a2b2b) (k 6 15 0x1434acc2a2e96a570d0a59268ba5b3d8fa868694550d179b8bb0de9bc9e56b9172328a14a9baa1a6e4b52b869275756355d4b4b67a992569eda51509ec9c9ed163ea7a861bb274566e9589bc9e1b29)))))) (br 80 (k 6 11 0xb348c55d27bcb0e31d4ea096355d27a78895554929a52ae63e4adbb2109731eee46c65abcbb598cb46d9e46c4f5378d95f4f47e4719) (k 7 14 0xa7a873918e4dd3d9cd848d9614f4b55c50d9ca0447e368a95b13ab2d34b345673412a2a09455d97228345a59393558e16f58d4f6e99f415c48fa04b0a26368ac649398e8d82f5331b8ca9a9116aa0a9e8fa2e49c8dd3c6596e535695dd4f8d9ab1f056c6e3edd1163f8d55d95f432825aa9e8fa2f190a716cb55797663cad7321)))))
(br 128
(br 97
(k 6 13 0xd94b4af19617c8f1fd4e5b8cb57c5c958d95146f27caf3366ec7031d5ac12526d2249b2d2a7236a6b7455d5e8db2cb3a28d352d1b48e9f1f)
(br 102
(br 143 (br 167 (k 4 8 0xa2ca45351769a86a9cfc9fcad23) (br 187 (k 3 4 0xd0b12a726f17) (br 192 (k 3 7 0x584d5a2a9c8b5ad17) (k 6 15 0x46ccb3556b3e8de1fd4e45a2e870a745d41a2abc9faae63a6c968cb5e55d23665d04a1c5e8b9f2821aaa75e5175068b9511b50ccba0ad616e659ab4553a2f8b)))) (k 6 11 0x1575152d2f43babc32e729f8b728acb59e665154f9b8a6d5d3395c5c2050da184dc5c8b29cb39c96e2ce3660b3c355363bace28a9b1de6e538a745d96c7))
(br 92 (k 7 10 0x4e55722caf4cd2d514a7a7e698c1182a14fcd35793f1eca553c5c8b92b4d94e2732b56e7e14aa34cd5348e6ec714354d2314ed39fa964a6361f4ad1662cca5c3b2aa71aa65aaea1c5c30552a5d3c8d9662a56e65d068b1f) (br 162 (br 77 (k 5 8 0x4cd424bb04cb2a4b311f6094e598a329cb36799632d8eaf) (br 72 (k 3 4 0xc12a4b311e53966af) (k 7 15 0x22e99ddd6316e32d834f26e28cc72dcd347844b3d693b8c733d4e28d336591f4cd66af18e678a34e5425391f6596632cbb14ecf26651b1d4a5f18e33c99b2d5e599a45b91f6399e6e8cf659664dca69ab1f23ecb2cd5e73169659aa31c63a3ecb529f45399667a2e63851a3ccb29cd32cd5e87))) (k 4 8 0xc134cbd4dc4da3e3bb3ca732d33)))))
(br 110
(br 96 (k 5 10 0x8ccdcbd23a93aa2264958ca4210e35997575353e4751f1f26e959278f996c723264a4317) (br 166 (k 6 12 0x52453e3e93a2eb9044a9cc707f2567ab78f93da7ab62368fcf52148d335159627a91c7e92a1c2537) (br 101 (k 5 11 0x19e971cc7f58c8bccc4dd614365216e619673d4ad338490d90c9c67a8c42542c7) (k 7 14 0xab91eb7a8c186a3538ce9bd2cbb142cf45c49d374cd02a0a86b092b50c28b57a0aa2b8c7e121471f4ad43586428c820d4a669715cd5d52287092a4b950adc909762e4999499248489244c961850a657527a4c942b784891284b7668a113da793d4fe3f0929f1d67929584244cf8f973414364e2133d8b8324a1a293d4fe1293c7d8e19b195066f1b))))
(br 134 (br 89 (k 6 11 0x33546306363392e2e45ca84244996c94296b064eb726ea794d58596af0b729e8a618a0c6e9e8e9213252993c7c8f9769389b2bdb249d92cf) (br 86 (k 6 9 0x11252a46b928abb8bb9392e4e5418b8cd243276791f33d8ec10cf2ee8a11319668cd1e4896089cb064ea1) (k 7 13 0x579aa66987194a42bc939392e4dd2763927679198bb044cd2758d59578c12d53619e8fad4c18e91f61b6445d5e33d6a61b24c389ea5aae4594646c69a36b78f8a2a5b1f57894a72b711291abe4e16acb4ac60cdc65a572728a66a4f1f638c1324d94642d582af2262eb9232948c3648a196ea553490a2572a7))) (br 143 (k 7 15 0x5794e516962d73f48e1290b542a546c993766945a597628c8b5dd37b7d0cb697a568bd2b54e848c1668cd2cd694f98f1b0a75190e8b91e6796e10e66c6cce46c8f2dcfe3989badd17b7937252a08c348e135728a66cb4b7c8428eaf7b57860a8c26ebe9348d8e31ca726eb30ad2e682a2a6e2d9075314e57b0e4ecb) (k 7 15 0x1b31b1b253a8c8b2bc50e7ead94a60c5c4de728db1c11d6ca5260cdd09638aa8fac9955998c66189757cb94dd66af0fe57b1c84a8290a9e4e5bcaa92a56ade99d3c56a7aa2b364ba6f27678a124f61142b0b24c15045cb662e2bc336728d8a79bb1c5793684a3a8db3c304cf9992e24d3363c5e32cb))))))
(br 143
(br 141
(br 107
(br 132 (k 7 13 0x29c4590637aec5da8c6e8379ba5fa7495a9d722ed42b70888cea9cfe862834395a52711461843797ebb27ea6d7515a183aae4992f4d50b76e97aa1c494351521bd8aea847522d150de4197eb7b69fc2f5424a8a15ed128d14d5e5295c891445ba1762ccdd4e8c267d054220c732d6a3acca0b0e7b2708b4f5726a99a5e91a2e53e27cb52f5224f4b337490a25322ec8933d4319) (br 128 (k 7 12 0x5152d5053f05cddd454eec253529485455b577b98c357512304c32f69f431431dd06a792918259ceca7cfee628f2d4ff362c2d2ae5499b97eb72a6a3ad65ad4f5e4c35167629545375151724c95330cfe8214b4f19b4594a422bb775166f19) (br 136 (k 6 11 0x8ad25194a4948c23a8fe9915a4c9ba5e93e6aa2428c91869322c9124a9ba56b044c912c485e9123a9769bb04cf26f3f8c8cf4fd4f51692a1) (br 148 (k 6 11 0x14122561244245663d93f44840a833f5294f4ed412dd35b48b4d05bab926b212329aa4e2fe65cf46d4b4bd374fe254a55d99ec1) (br 96 (k 7 14 0x28ab4d4ca78bfa2d95612d6a3d74618b34c8d65d99f5516b3506ea5a868e4fe1325a9fe7a464b51a41bcfeb926852c64792b94512a4c94a7f3087f358519fe2a28c695a59f411125d89930c851ccbb3fa6a214bb33d6f21) (k 7 14 0x265492dd351ba5993f2cd76448518ea3f9855dacd7729ea0cfc45946cf50c649da9a176c35e4bcad66a30d4f5b8a745489205a126b710eadab1a30aca8ad84aaacb210ea5d94aa18c84f6d29f9ba8ac669250c4ee869d2ed350874dd215394a0ff3d5998d2ce7e28e2a4557719a092ab9))))))
(br 132
(br 110 (k 7 15 0x2ecb351c7755d271766597a1195da4eb92cc93af4cf3d8ae264bd469115049161a9c2949528ccf29cbb8c95318cc3938a369b1c2254a5e9724e966504914ed52bf0c35393a0fe4ed05114c853d2b3f9468c94da2d05715482b8f67f25542b7) (br 101 (k 6 11 0x2870a2fc53a6aeea50a5538a55a57e89099aae51aa4d9a0ae288c549390e16c6f5399b52d6eb32329396ecf) (k 7 15 0x4ec6467a6697b151414f62b775a49e8ba5e9ec504816859d5a67a5ea9452a2a890d5121b2ad65ad83a0a52a39ee7e13d4a947b6cfcda244a923443a845a9426aa246da68a12e4b3afa509ec5c942d19064aa3c549225093ab7528549b252a556d5844e97ab9464a0afaa3a773d8a85bcf5192859ebf17a668cd4f9492dd192833d03fa1cf65ba857eb3)))
(br 147
(br 136 (k 6 10 0xa72cc94a446599aa12f294952ad19e609866599b1918666922dd0b333726ae945576eec299e6e86cd15812469b0d) (br 148 (k 6 10 0x294c93046445feba9ea8b199f866acca5304c7c9ae4608c15999ecb0aeb620cd0572504715491264982dd) (k 7 14 0x24d5350cbb5cafccb33ca5a7ea1a9e29ebc987812f371306aa2cb3dae84f97e6399ec1182913029fb42a1a2915284a9a86c117b54e2a26f159f8cd60ae48a96e3057eb30912a54e5d99edd14e67b2e83190bb5fa7e5e9322e467aee9fd155d0c130d7e455655cd063361172659774fcdda29655ad3b9eb245f942182bf5c8afd3d7914f6b182c32d53d2da9e97a65d0632d9)))
(br 102
(br 103 (k 5 14 0x29c5bb7430ebba32a28a701a085b98f4f3ead62254e99ab45094129e02b31830d) (br 99 (k 4 7 0x444b9324405ba4067e8ac645cadc8d) (br 91 (k 5 9 0x5c9224c85994b015255288d146e8da528b91ad668a977190b380976c1) (br 71 (k 5 7 0xb92cc54b2d0d0bb438b932f163258640511326eea7232698a3e7d855ad4f4f) (k 7 14 0x8f3721a57132670a62a6222a5862245cab57358676484b912156ae6b0cef3a264a93247a1668a9419f9bb3b17651a7ec38c921504c9444aface9a921aaabb19bb83270a26e1d9d27f19a784cb7480cfc88d368aa710d4d4d319d665697222529264b9539dc46952404528dd45546265455d9171917265cd428c71809166eaa54e87)))))
(br 97
(br 162 (k 6 10 0x5bae49b8c15bc045bacc5bb2c5db7469a321849f9babb1669faa73e52ca917abb9b89aa70c9c08c9ae85ba833f2cca553552bf1195ca024d4b757d3726e5bd2d5d2edbac7) (br 182 (k 6 12 0x2fd57242888bf6c8ea80adc90953cf89a4fd5713ca3b5a9c6e95ac7172658536028ca43851354e9b8659a67f4fd6e2dca74dd7e2b58f3b) (br 187 (k 6 15 0x16f4fd4f0bb9d837c65712ed063da9d674dd570bfcecbb539dc5999619ad65a8a72cccb9d9fca7a1c5196eb5a3c80966659195c86634f725aa6e9f) (br 192 (k 6 14 0x2dd1929a94a82d31678cdacc9d7cb3b2e63d4c61f6e5d9064fd6eb395f9b8ee29ccb3f8a94d4b743859a7ea76dd6727eb74dd3e1b2b71dca761d375f8a72b58f3b) (br 197 (k 5 8 0x14b1cc53aa56f63c8cdac53b2eb396e63d7c439193056e61c532554e1dcad29d8f3b) (br 202 (k 6 14 0x8755c4a572889826ca02b72dec2aa6af96fb5a9c5395a80b1c4844fafe5de1d3559d4e59d3543b2e2bab7a9e6e29d375f8d93056e68d8f3b) (br 207 (k 5 12 0x2d7879db6e34d194d6cea755d370b3a9d378ca6a8723cb59192547f304bb9dadc86a9ec7) (k 7 14 0xad1ecc126e53acd0d374659ba32d4e5f98e55ca731e9ea504d5ad375396e6385390e5baae63934a916e8cabf6b2d69eb91414a55357f0a5a8cbadd5fb593730ab5ace9b94aa712260adcc79def45ad4ecb96f6dd3f5baae2b4b963ecc4398559d6b538a957425797b5dbdb74fd6e404a72b58e1354fa1d3717f2ed6bc3b6eb3a6ea70a53f982b731e77a9))))))))
(br 157
(br 72 (k 5 8 0xbf17e5ec04dd2826a93e3049f3556e5f915639bab9) (br 67 (k 6 11 0x15260992bf31c51adca0aa66a8e23fa6a1fd3e24c835f84ccb5499771918c7f63863a6f413556eb9) (br 62 (k 5 12 0xa71dd3f03fd04d527d66b731cbf27e5fa25153740cc695c942549b2648bd2de02a5) (br 57 (k 4 6 0xd55cadc2dc475c9967f26ebf) (k 7 15 0x1b24c992a71dc7f19656adc6eb1c5a8a153992bf1ba2bf8716652ddd45a09772834559ea66a886c65352a53e29cfe1aaa751d375f8a292a608b33fd049f3556e13f8c9a65bd048ca6a69d4c9f63ae44dca09aa4fa9d7229cde2e4ee14b411148d3f84c8feb92d56e282a993eb93558e5f28e2fe6e22a60ae58e69)))))
(br 92 (br 182 (k 6 10 0x29cb716abcabb8b0398ca6a319524cd6e8728e9b87f3656e73232908a95756f772ae2a449906bf4394127cd5538d929d01114b7a7eaba7cd55b83327d4b5758f4f) (br 187 (k 5 10 0x2a4a19534f15d604a98087f1d6326ca420ff4127cd50cd6ba7adc34e028ca42464dd4069ea7) (br 192 (k 6 10 0xa72dcc1b2657ee63192669e2c8ca6a319525ba1c22d7e73053b753f2ce32548a35cd6e0d2dd29453acda74f) (k 7 14 0x474d4632a48cabf4b2dc439525b97f9f33e67d6e266b7d989becd3e730bfa3aae2be54906bf4389fa254d2ccdd5049f3554e0feb7abeb5aaea3d04a08cc9faae9f3556e30494ac2a4a035d52d8f4f14e5f9192a53e2a4319856e1854b1b97364c54a4d0e34c9f2dce61ba60d04331a444a7e9f3569f8b)))) (k 5 10 0x2fc7f4d4632dc5b93e5f9cc29e02599ba5faec2dd966ea034b574658b55f93ea9))))))))
(br 107
(k 7 13 0xa35ac56e42b4abaa8a2a84d0c2e68a84a5b233269d92d95a46c71aa88821d7515334c39115faec16f0eb9a8d37a18b0ad7195a4b99d9092026ea6f114b6473f22a0b95198e5da0d879f93716e9baecc7adad695dbc80972404cf4dd694fc91b54a2d0d6b8c92d304d550d4d9085cb16a2d0ccb356134b)
(br 101
(br 99 (k 6 11 0x2aeb94750912d455575fa9652d06237269329652d379da56d1a8c2a34d4468a2fe624663a8494b2fe77331425c9828c93d6ca0323) (br 81 (k 6 12 0x45537109a6a2b4b256b59431b28d26cb5c6696bd9235ad2b5ed5f4d519b79191553515a8d0ce9b26a4dcae66af20c2a473a294b50ec29ba1acf) (br 87 (k 7 14 0x25690a6e96d2c22e96538d65fcec4468a8a931406ae96c8c235192dca96de96959cd7b28a90888a0290d151527a95a47094756ba5915c986348c424c64252b61d2f0ebdd0c4488aae4d58486ac663a2476f22b379896b44676276a5adf4d2a3434468b33) (k 6 15 0x9321cbf29c8484d916bf16e664790e5393c4cf6ecf8adedd7e3714e67096d153b5fe1c419264397e53dec1cd3b998ce53dbc969264398691a6757))))
(br 110 (br 136 (k 4 7 0x13b4244794e40dbc9da9e988d384b1c9dcdd0d) (k 6 15 0x4c5210456af3120572508b9a08b9908a2aa6028cadc2849d94b012e56b5ba329914553d3b80972a094553d3b90a1343324989924cd4da0a428c88ea3c832fe86c1)) (br 134 (k 6 10 0x88ced1d2024ed5b88ac234ccda1d155717e18280d144668b7753d5b5128a50a9e6094580a3a5cd2d2d) (br 128 (k 7 14 0x4cd3f5755546541484ab8c72fd574feb6bd94d305374869615a5b9ab4d4466630ca50b9334c344977356f6b2abc6094ab715e52b3e87450a55b8d5584a35aca294ab75696b186b5add721ab4d584a52dc44c454e5acb75f8a7a1cecabaf6a1a962c2aec64b9535351119da97415167e52ca1cee434f182a28c74dd458885cb133354521a68a6ae5ab31) (k 7 15 0x4752114b306c2d50ad9fad29194a608af479334fcaf1fd6f431726ca428c9734eec25154f4ee8619295244bd3045391e4aae4b522a44a6c9d0e6a16a95530c5d9a654cc49d986a7a6319888c72145ca2250aed1518246572a95693f286516667f5ec9ba2d571526cb4d6ebf)))))))
(br 145
(br 139
(br 128 (br 152 (k 6 10 0x1374344ae736f17b9cb1cd30a957d47534d39cd8c6aade86d5c31d375be73510af31c8f56d7f65831f33392eca94357e4e54d4466f33) (br 107 (k 6 10 0x9b947390accde7250e42bb0d3dcd474dcbb9cb1c9cd2c88a7a9c8bb33d4f5666e6394733c47b1f173f0cf53e8633d6f1b) (k 7 14 0x55d434fd1bc49ec4de72a1a36692876517e95a6e25c65abc6cafeb22ff3e4e543ca86b56f164ad3dc0865abc972feee17359b6b0ca1a8e9b85fabd5750ca59f8c38dd3ca78fe4cc52c6cd32ed7e50d212873952d33578bf9fcec565774ee86b393f46d474ee9e54461d654f4ee6e4cd394ed4f6593946656cd))) (br 108 (k 5 7 0x5b9826594250d731915e2b2af30d962bc9146542535194b5730d) (br 138 (k 3 5 0x13954460a2284cad3d) (br 103 (k 6 8 0x2329ea62d72128cb748cc3432e3232d1b6e93746dae304c94661a6921a4fd398c8dd908a346e128d) (k 6 15 0x1273546e9af395444457e09fcdd915b6a3192a3314ac98a869bd6d3d6b9194ad5b27298cf5ba5451986aec4657e8694526e65cc53d4353b33)))))
(br 128 (k 7 13 0x624a7ae55d1332ed86186b72a54327d7266cdc9fa6e32d9a61b1c9b8b6a873f1378ca877f2feba3782dd4364c97cb9fc5beac5b9ac485698cadaa1d1e9e29e7f0b7a7eacbb4dd86d70a1a79662f4c16baf252916cf) (k 7 14 0x149222909af373649398e6b8b94243068eb3a6ed749c5fb1cb75d83068e6194f51e528ab5d370bf21c9727e528ac9d121115fc9ccb1970933427b4f50865ad58284b5d9e186bf17ab317a63ae5b31911950db22ed8e6785a9864cb6432db311939af0d)))
(br 147
(br 141 (br 134 (k 5 9 0x4f4bb30460b3c245664499e32cb333cc39cac2d92ca6e97667891304cf6cc642cdb311) (br 140 (k 7 13 0x59b029eaf4cb44459891445bb650a55f92e599964f8a0a22dd2229dcfd4f2927e2fccb31e529313d9f911599ba60aecb297a888a1305116b9ba4acc5a4cb350d96cf2969b8d7112b95e8bf31d260dda19ae9bd05a117e5bb3e63b06761ae7f1b4c765c549eb1a5e9474a53d2831533cc15f853d4f3d6345d2f416a489536d3e8ba9e97abf5993d23596d9) (k 7 15 0x8ac44b7972568a1b3e7a8aa8e1768a99f0930459a2b116bcad29272549925068e2125c983614762a20529244638abdbcc72fccf4fe1264d84c105d99ea12ae48aa4998489d97abf53d7260d0433d4531d4260ce67a4e66edd))) (br 134 (k 7 11 0x6a997310cb98cccbb2735909dce57e57850e72bf545761966bce59ec111d30d9629daa4c899acb242fd96ad8a1986cb538bf5d8cb15ec1224c967c64534c1374cb56e66284c967c444cd5e6794d1aa42a2443b04cf5f93956572d9) (br 140 (k 7 11 0x88afcc717ecb286698bf31cb9262d5998a2d0cc713fa1b5459687399ea9c53ab656e565453d6b943355115faec52dae0af40d0d3365ade56cd34cce6223434ccd35598ecf15b2dccf286c15f8d518f11538529734330d96d9) (k 7 15 0xcb3542eda76a941b0a8b4317ec3287631aa4ca7284a221b2bf33c3657e2fd8e2d8ceb78d95799f3320c5f97231ea7a9ccf51d3357d0c57a9ec365cac444cbad85f94e5ca8a449114eccc64b3c98c54a0d1e564cd474544e4c9b0972a2cc68633e9e143315044ccc331d6e65c2465b249cb067add))))
(br 149
(br 139
(br 107 (k 5 10 0xbb6e9818aab667c253128a33e728a8bb31e62c1286b78c18aab71114367ac719) (br 128 (br 153 (k 7 12 0x294c117e7b15d4129a26eaf2feb2cf941ca8a72feee17f59436dac314d9c86996f3946541acb34665aa27399638cd2eab4a7aa1ce61ad394151edf3121a34d4d9c9aa63d7f2fd6f6588cb055b295b345) (br 141 (k 5 7 0x14311e3f97ec329ea2952a19a6b929e638b7479594e59ecd) (br 138 (k 5 7 0x7b1a565286b6a7ac315ebf8fe5fcec9cab2cd2ae5d98e69ac731) (k 7 13 0x2bc56b34b91aa619a65653529f190d3acd7e736f06a9b2d350e8a9de1c65d6d4d69a4edaa2e45792ec3a84d94ee865a4d95148cb1c2e56ed350ca1a8e736330269a862a66250ef2ac8a912e6e912d999ed3294b1d7c988b9b29459ed0cb7cd673571866799a4d585a78c0a9e4d996af29e5f0a6abe8669e3c304bb579bcc7a3c9cac2ab9a76f15e6099669b3e8b4b)))) (br 110 (k 6 13 0x17e304ad4455e444c92854e44931444c94eccd5b09d4ce12a0a62649833d212182af31c88afca799a8eadaec32e128c992cf18238a7698992245318489dd55354c62315) (k 7 11 0x286609aa88ccd472725cb64cf0d54e63264a221aa96cc450e671915799ce444b65721773119f11304a2a731956c3431d7e5190926731325114e9312628899333539314668e16e9acf4b92da36a3b192765ca3b0d6c8c1444aba6663cc62a4249b09bd2d4629abd6f0a35793733136b795e9746d9ecb))))
(br 107 (k 7 15 0x5b52ea5dbc8c8a32f4b384a5260b3cbf0889824cacd83222a330d6e51d158c8c14a460cf4cfa1cfc50929a3d9c5c932c090250a2260a435723260a6a8a8b3a3a7b372a6a1852d47192dc60d0d9e4e88894e67c6467a2260ade534f) (k 7 14 0x61adaa7a14ad305112525d9b28a909a3c6453d73010975f8bf4d68a538c3a78a91c5350a56c9864ea2ab716ea75c95f53d3f6686eadca98ecdcafa9e5f88cabe5b9a74f62c3f9a777a38d9212a2a3aa7b74bf1722dd9b019fb1c9986cc64a92dcd34d68eab9194d66e9f8a912956a826e9662ad4f010fa539ba59a671926f0d668a7a6e43b2cdd8e869d1c94919a3abeab8b79fb745bb2e12cf)))
(br 153
(br 139 (br 128 (br 95 (k 6 11 0x46d375048d91bb1b0c46d7d356aa556ce4f56786a32356b73b2ce9eaaaad9119bd140c1cca9b392edaa638b9acf392ee1a444bb4e68a2a5512de6f31) (k 7 13 0x2325cabc5ccfe19cc3af91157888cc5599ba9cc715ebb98616fa31ac98ab2539ba3c354bd44662ac98626311a2a6c30cb91129b57afe9f8773f89b0d93568a98886b75862255714572af478284af6aa6e86cc457a7f590d5334b9578ee499425353f6cd154f430c74d8c74fe6f5b05f29ebe519311bd8e16f398de2d956b731d1e4f44eeaa30d4a57ed77329a88e5c98ab21ecd530d5fa2d0d5ecb)) (br 134 (k 7 15 0xc33354532d3b0a0c757751686af96e67b04277394dd7e65a8b5117e3f9762fca72ed7244922176b922543310a72fd3757ae69d9aa29d9667c644dada32e86699734ee32c90ada18cf9b94e658c35fc4432e3a5392261a764e572d9) (k 7 13 0x4dc5153798ad3393055b165539766c96f432869d9432bca1922d94ed825b939276bb6a93130d3b88afca08bf98ab64254128b31a18909922ed82af1828daf42ed82acada30663650c3acac632663119b85ca8b43264b715b31d26c14ec98a77118cb74888afcdd6f31e629a857886278b6bb8ce8d98737a18a0a63093067a15e549933137464986a5182d909babd4e891435fa4c57a3a84b3e32cb))) (k 7 13 0x232bf232cb4045b8c1534dda291932eb253ccb1ba8aafd8629f0129edd1830d32d9a8e85d98660a2b192e623cd665add8f371ba1558493bb3986276a72dd67a795959d4fa1c64a7a3b375f93714f8ca6ebf6394f15751cb729e764ed4f5cafc66b1e033f14f84a869b91d233096e937475964761acf))
(br 139
(br 128
(br 141 (k 7 11 0x14317ec32866791e63b34a794fa1b5ca78fe548bf5bd4f698a0a229cd3e873b088d3e764e5aea1cfc51572618a532d439d8a2d0d3b6bcf49f9a651d3f55e8634d439dc841cc539ae3ba8cc35b8c35cebe35cc34ee8737) (br 165 (k 7 13 0x2874558c6eb4a5eaab4f29e6b94faca862af4f2af4356cd7a2cd51526b3f14fa2a6b3d29e9fceca1aaea69ae30b4f28a8ad0e7250d7356ca1b5e7e53cd79dc84a7ae661861a9f3944632548acce5755849dd36a29a86b9875958c32e8cddd4d578de444d967d168737) (br 173 (k 6 10 0x50efea797f635bcc72629ea76173315154750d3b90d5c4797eb7abf151aa3166acc5191b33788935ab8a5334b935e873f) (br 177 (k 7 11 0x2ed7f7f27ebf97f7359d3719e334a524cc34790619eaf5353f0cd34caf6788f49ab5362f4c333cb712661a3d3720dba09351d3757a6c578f237a3c835c9314dc57a77212734526acb8cab0a32bb0bbc6b2eb2cfdaf43) (br 181 (k 6 12 0x26ea324c98dcca78b75fb4c578af6782dd4e5159e49a8c4316c7f1196baee7e4fccf2dc8361da743) (k 7 14 0x272b7abaa8b4d574fcbf986bf262a7a2b6712661b5c57b2d370a76bd5e6793114590a6e57e638f24c9aa63110b94e4e1aff599bd94d99f93b53c868cfdd93f5167aa7cc45c98da2cd6ae2bc5eb3c90aaaab95f5d9659fa9c5cb3ec39dc9f99e8369d0c35ca59c96110639dbd379f890a7ea714e4399e9b2fda64fccfab98f73))))))
(br 134 (k 6 12 0x5463aa3ce4a39b29ecec19e69ce551a1cc53719e6cd8c53d6f57e629ba775b08c983395067a5d8b96cd2c64982889b267cb4679b2a0a231b) (br 140 (k 7 11 0x2fd1106b4de76ad865a8cd356d4e17a9da42bba1d1c27eb4a6260b5d7665d44a19aa4fc5c5513754f4b9ccf413d9fd0dae5f88e961848a1425ae1cd5f4b65ab6cf061add4a3d912ad9aa6089ba1290b55392dd115f85b99e19f4357d2cadb1d96d9) (k 7 12 0xa3a2a9ece433cbb50c845da7a50e72b90bfad93967a2b111438aa8e678ada8f43c1ae651ca62731533ce6455860d38da6f39286afb241425d99eb715e63b2e3a9cc267add0b75ca9a9c8b754a1264915889372865faed82304b9535091771118288cec172af445098a86ab0511424b95d911304b94dc5d99f459fd0dae15e9dd5cd731d9731))))
(br 107 (br 134 (k 4 9 0x1834f55e02a397667adc5d99f19) (br 140 (k 7 14 0x11127213f8d69539a0abb01143aca77292533d277150cfc9b06b1894b3d3f4ecbfcb9a370c9fa7a9aa5353bf8cb525654ee8747276619434a53ba3d9c0d68f14a60a7cbf2833f808bfa38bf4fd762f4a0ceccb3062a0b550a2265a8caca8b43222b367cdc50e729da6e1bab4ced399e89129e5226ea514a6a95d5cda4518f24893266b7437986b5b3e9bb0451a873f809294f4a0ce459cdd9f4f) (k 7 15 0xa1225394a4c14d44d5114e488a72c1678c14e4b98a8c19ecdca2a8ea09159f9294ec10c63b78bd32cb9304fe538ab67d3c1fe9f671725e96619b862cd2e55d1c5dd15b0ae7372eeb6a9f3fa196f33cbf0c6619465f9ba17e7f0bc571ad821cd9f4f28630c73a7d9c2ccb6e1b5e5597f472f632a86a78b4ce47d9e97f3f27ea797e27c8f33d3fa1cdd6f01))) (br 159 (k 6 11 0x1671950c9c9820b75cd3ca7ceca1c24949b28ab0e32bf067b7565a789da9e84c657ec722a4553d6ecdc3354f9ba762765ba9cb328234c9353ae57e27290a6e59b359f01) (br 103 (k 6 13 0x10143448632968bf29e0286d3c4368f5f55c809b29ecdc53c7d5692d4e5421134f538a31ce6e14180a426494f3753d661674f14659a87378c93955d2d4de1acd0d93061b1d139a7a3309) (k 7 14 0x17ad9305151726199a29cb3af91e1666f23ec62869f13f4d2eea6d7e8a5ccc329c97a7c04528b960a9a5bd3b5b62a8eafc5f9828ab2c4049ea9c2749130c9959982d92ed6f0d0bf8aa0253cbf53b74a791934d7e19b19659195b4b734ccd80a1a30cb1986dd18638c066ec7)))))))))))))
  · exact (br 136
(br 137
(br 159 (k 6 10 0x7d34ccd2629aa324b5594ad32264fb792aa6ea6a8ca5a4d52d4ad335d26e2fe629a94531e5a5155d4e5354ecd556632df26ab8a6e9dab22cb4d4ee5b4f) (k 7 12 0x54d3b15621da69ba6a8ca5e992aec3a5ea726a9ba9aabd3c69a6a8cb7c29e53a3c735d84594e8f1cda66f8a755d6b14ed312bb4aae9ab7e6e27ca6a2c509364fa644da9c66b7d8e1629793ec734d572d29eb58df53e5a2d73756d4f9aa721aadf55d5d9daa634c4d5bf3754e622ad6b2fe5f45))
(br 107
(br 145 (k 4 5 0x1414eca0cbc63cb42658e558df39) (k 7 15 0x4b5354e51517e6ec7d2f14f5667e92a629c85898a639aaa2c7d3f26a9fc95598794f97d4c979ba4bea69ca5a98d8c5055da285fcfca2a6a97c3d57a9832cce2dc3ca322cbdaed5655d0f6acec8ca62176c718eab96a2aa28a2cb5394551f5652f4c67f43))
(br 102
(br 111 (k 6 11 0x12b4ec98a9e9dc3c98cdd4526e69c549b931879a7251624f8d2c4af24ee723ccb469c7c8f8ab3567719) (br 146 (k 6 12 0x5dc8d25a91953879a7690b6d155d4b6d269153879a79912d54e24145afcdd2d48c50b4ed27916d34cf37925e9ba8aa8a2b591aa1148d354bd50945354d23c8e21565d1148d2f55319) (k 7 15 0x13f54519156b0a332d2628cd14a5ac64b686a9a328fa5e9189fadeb0a6f2d23e8cd14fa55c91c3cc72ec8a4fd57296a9a470f31cbb29898a470f55d4b2ecc730d3c2466ea33394c54bae93b48c2cb63a1a9a98a969dd765a2772d4dd1947ef28a96354d5725ac734ed68b25e98aba34e8a8aa5a5763223cbd9c9155152d464c228519388d3284f23749ccb56211f2d4dcd327552a7)))
(br 152
(br 67
(k 6 13 0x34d231a6ab29691cdc5f9564fda655e6e918d955e969cd4c3fb54a5d146a86a9bca5a2a96a8a371146994653a08a334d1628d4e314cf32cc16fa44bb)
(br 62
(k 5 8 0x2dcd3354c12f446ab224b142f4cf69a468794b50e8a5165a9b)
(br 57 (k 6 15 0x15348c2bea6cad3b8794da595d9fa5aa288a534cf4eca741246a9ac6639a647cd333d368b11f33e969da47252baa6a5adf) (br 52 (k 5 11 0x1569d99e29d0496a2a8b37c18e9baac634eccfa08a343e4a33d162755d4b5be9b) (br 47 (k 6 11 0x11e612b29da2d955e443cde45d3c8aa9a968ba36a9cdf0de4ed434dd955e487d3d162fcd35390f58d3b48e4a4b5be9b) (br 42 (k 5 9 0xa0d8c53ddc96d3c6acecdf0df4788d329374093f456a654e8a639aa9b) (br 37 (k 6 12 0x36549124795e4535748922a8b112a737c3fa1e15b5d68d950d5aede5162ad45a093936489539450a3448d56c8f34b58d3b48e4a354c1315be9b) (br 32 (k 4 6 0x16322cdf21e9fa5b3b53c2ca72235126c8f29b) (br 27 (k 6 10 0x1234ec6598b4f14c639a6a71529da2a8b152df0ab43e9e1fcab516822983fa8b41308ab34cb75382bb3fa9a8aa9564d992869afccf32cc7314c1355be9b) (k 7 15 0x14548d2f12da5a466faa74f1412835f1d67e5052553c96b7ca7cde96166c1afc5e99ed38f9932ce1e2973f47d0fb58a9cdcd34b50fb1869a9d5d53d41a18a99aadf16ea795863c3d3991a6c6f97617b154b66e2ad374e6a643dab3b))))))))))
(k 6 10 0xbda5d631fcb1a8c59ac614ed5515534b9473f12b4b6824591f4b6bab5a9e91c3c47d66499372049d6299e658ab58c6554d37609aadf)))))
(br 145
(br 132
(br 154
(br 99 (br 101 (k 3 4 0xbd294b92df39) (k 6 15 0xb129557a6aba2c53aa109d69521536dee98b935f565bc86cb8ab90f065752155eb6678a131576bd30235e7287aa349)) (k 7 14 0x55afc8f27c5733c2f64217a58a74d554eae971cc2d9fc67aaea319629b5155c45af639dbc5ea76b7d74fe196b2aaf6f218abe5cb2dbcae1cc2fdaa5c90c65a76b2aae57c189d2acd554cd614a58aacbd67c3c235421393f8d667a3c6a9346370c5ce057a2e553356aea4b4c16ef63fa4269972485aa2844e9666aaf6debb))
(br 146
(k 6 14 0x14d5d54f52d5117a5c94b55daa2de9b3b0bd2a66aa3555a68d532f122f6e3312ae17aabaa66cd64b1624d5a5a76a898f2b07b23655a35535e863aaf5958b1339)
(br 174
(k 7 15 0x276abce54936498a96a3a76a1a934d0ca6c9ba4e8fa2ca7d53447b75321f495274d91b2992e8a9364629664e9b2509ba99348992fc9155c6997e5daa44290f55d323c922c53651b4115311b31542d28a33155746d96722f6d2ce53bbeae22caa9ce543a6850ce446d36624e63250cabce4bb172ba9245d1768ca14a1ada5da654da0af4a18992e4bda0a9a204bd2e5656854d50662d5)
(br 170 (k 7 14 0x55c8dd251910fb797359549b1aa231eaf4118eab8a9334aba969a2be55b34ab9428fd3428cc747ecbad23eabe2459542a4a3e34df56254e825bd9d594cbacce4196a53669a0b734e9aa11a5625d557a0cc413c652455750636d38ac9331b5073246d4143f1619491505573b32ab28b1a699a5595155e8229abf26ccb9d89dace86d5) (br 182 (k 6 13 0x204a3264b99c84cce69290a62bd08d9ca4298ac431e734114ba0a32d5165b394f50c8dd94a9dce8250e42506621726eaf4ee2cb1b3557d54e921776f52d0f8faae0f2d6d05394c5974d) (br 186 (k 7 11 0x4c6d2c89b531682485490bb62ce542bd292acaa22f57d9cb345298a28491504815eb74a4a82d285ecc4d5504ca525411a9415c5cd6a5535252a1625e9ab316e5492f6a8b4b392aea9aa341c2943204a7a86a4d05bb4d) (br 190 (k 6 13 0x5a457c698d5a53157a468bd6ece4a4d440c7a4af48d9cc64d2aa28c8bdc2a9341292c2c841976747ca9d2672ada42a7a7634d8552551196834d) (br 194 (k 6 14 0x2929cac4d51199ca82bd292a0b74625a50a550b4b519c8b79080ff5f34cb7508eeb12f4d5696629d8a5a72d32dcb8acab9d46834d) (br 198 (k 5 8 0x293414845ecc4a1a929d86517450b4a9dac4bd98a834d) (br 166 (k 7 15 0x35c9b2fc2f4b163e6290a92a1144b8e94a4d04695c1b3a3e5957146d53a08a1506623031b35553a4a5414712bd8f2d2b82acae2b4971a48d456c589025ecc58f4845293349509aad296f276a1c6cd546ad39d05897aca8deac702a1696621433132e42284cba4a82651799ca42a1a765c5a16556552682dd) (k 6 12 0x3149d9348d9c8cea8662a4ac43cb545a4a1a4a420d4bb3148d286626741d0a331d49cec65a509a55a3456542d2a32c59c9ad4e4c5a0af429446d32bd9c939a8953a48c74e682dd)))))))))))
(br 144
(br 167 (br 76 (k 5 10 0x27aa3a876f664d554d3707f2ed8e535aa4f52d8daa6d714296a9ab9) (br 55 (k 5 9 0x96b34b944ca5aae9b913b790c3a8a255b7e571acd5913b79fc899aecf) (br 48 (k 5 7 0x5ca95592b2bd17335172d517a669bab69a59ea5a7d) (k 7 14 0xcd2e4c4949a69896aa6bb10bd2ed42629ba4b543899739512d8992d5cde45952f5e91ac4ab21a5791e51935cb99a92f50d3d172abcd5aa7d2968992222519668b727d471fcbb5c89aab2bd27ad53e8a42ee2652898d25196688f1dc7f2dc875c88d20460a5e46af44d9965cb54fa371574b66a0d210ab25cd957a6a89a9aaa6c4caca32cd26ab9459148782b99ec7162a3b78b7b3636ab9a656e9653)))) (k 4 9 0x25abd5c4d52db3556450a5aa52e4ad))
(br 156
(br 160 (k 5 8 0x2cabd32cd955c4bd1f6388fa6546b495358eaed731655a373b) (k 7 15 0x2852db2cc48d4da7623444d949b6696554d72bd4d45d96d575956254d2f6aecd5596b86ed9553625355354a2a61569b2959e5893e97b1cd909f6392ec3d5c1bcb1639b23fafe67b4e2658d1b55e76992e69d93218ed72e466a766b972a9d657a18ed74ee6b25))
(br 141 (br 102 (k 5 9 0x2a4d34b46ac64a7cc4594d52067a98a5a7d069d64a92e54d5e962465ab25) (br 82 (k 6 11 0x13d525314b455712b689ddc549a19558c85dadd434646e35d194ecb9228a5adf43464a7411424491e4a95a6e87f5ca2ca0a7a506324657299) (k 7 13 0x2aea4aa650cd5aed04a1abf4f05eadb4f576828c96f2ed410c6479774f9e89ed3d19a18bd2c65a27a8cd1dbf65d832ecbf9d8b15bca0e5c10e8292e0cbb98ae46787f17acf11a5e9aa61a08469ab412833d4b4fa534bd2da5756e5555d6295da1d04aec648794733e9f3d4c85897aa95ecbd94687adcaca82c51aaa0c664ad7))) (br 155 (k 0 0 0x0) (br 150 (k 7 13 0x2f44cb0ea7ad313294cd1412c4a0cd4a093292b4f4d878a918485334a797f6fab88f27cd72fe96264bf5d9252c49aa8258d3ccd44da6b9025dae8999b7d878a6a8d8d24696162b944d3169853e825057ab2a6b0f2be9797ea7d2f1615cb11633126ca52644c97713336deab2deaea9626576172559ba60a64bd0bb4ca8292ac5ae35d4a504b12966227c61d6f9aa9b4f26a5ed76262947d4959ac7) (br 146 (k 6 15 0xc16595b1fccf5ea3eabb5c5346aa9a369625ea85cd6e57d5a7022f54110b5747d1e2c4f2b92b246b2ac4959655aa23ed554e9acd) (br 160 (k 6 15 0x14d4f4d955d595742baa95a559366deda94a184732a569575722c4a563975627326acc4adaa652e3e54eae5a6ca31e92d72d265c8755479296fa2fb89715b11c7325c9ab3b) (k 7 15 0x2e454d655e9aa172acb5ca9c4cc1a3e67cee6aa6a935d14752d4d4ed49aea2c6caca5d54b55c39942d2afa328f2b9173b7aa3139a8b7a3e6baaf35a6a922e68e156abcd45e962b926ac2b554d526774f1aa11e55dbcb931cac9b25cb54a6abaa49146aa9a530f261a795d53565bc85ccd5715245e91a205ab5d2bab2de4fb31)))))))))
(br 151
(br 135
(br 160 (k 6 10 0x28b3b4ad5b177566b65154b5253f9d93b95a8cb2a76ad95b4ef46ccb1e2cb095153b29aa2a94b9958d94b6cf6329224c6b33db39dac61ac9333e56b3) (br 146 (k 5 10 0x1932334b17a67973ad93f95aa709515311aa5897a96b3425b5bb194659aa6d7) (br 132 (k 6 12 0x4655f3155117a58d253129298d3452531a69ab6d0b75454a548a5a6842c64b72a57a2a5633d326a595262d145253f51cb7d357529b4554626518b9cc519526962f56514d6bd26a735) (k 7 15 0x14b58d5316f3997a42a2a2f55313073296269d972275ae991ae5caa630273215152a6263707389a762a54b9889aa65ae5c9142f4a9898d7a994c9697a17b1352e6a2e4d74c98489a765b93b5c91352d7354dae6f0b96a97a18f1352e6a13f134ec9aae4d74c9f4cd))))
(br 159 (k 7 13 0x28a9dad6a72d666c64d70a14ae96b49ba27ab6d64acb55358cc244c53b8aa5a95d045f99354dae2e68a988bf466124b4d517a46b42c4c659b250bd4d632558612c4955965a145355613f9b24b9bb5f31d691aa9ac661313) (br 99 (k 7 11 0xbf19a5c9373769e4b4bf376d72112d4e69e2f4d566a831919a6bc545f9356ba624659b252428a8399aeb7d4c9ed8c9ad0e32a08bba577358d7f0912db5aeab4ac65654da88ab554bf3768a464c533672135536f6b1cb55125aaa9bb45a78528526cab6ce5155e9aa9ac661313) (br 165 (br 75 (k 6 11 0x335194ec559425152b5fa762f4d53356d5d5358cc244c53b8aa8a96a57410d74c64284d3c1cd3b559425f96354dae4b59b25) (br 81 (k 5 8 0x3344ad562dabd4d633090ab8cd046de428fd3c559ae8499b25) (br 57 (k 6 9 0x1ae928cd4f9255fdcc334d78c9425facc90a576305f20cd733cc3afee6426a62de92b0ebf33ec68b) (br 51 (k 5 7 0x35c5297293212b5a83432cc49aa6378c635d0618d7e8b) (k 7 15 0x1768f99f4358c47acc58d4f47c1f5ca7647d9a514d95de1c498ac5adbf908d762c84ad6a0d8d531192fec663458576f0a733f3eb79195c52b091538de3b99e63b18bb1415db5ccfa1aa63705399f4354c6e2a68b5aede4325a9b8b935c29ccf3657a5dc26326e93c06f4358c932cf3e1268fae53b3342cef6bbc38849af193749e5b))))) (k 7 15 0x4950908f4ed372e5555e94aa0c6492a1259ad63744f633094de860b9a0c554513d8c9426ea8b0948484c952bb192d2326e957098986ec25255ac6ad8f2622b7328dc31372fd4e37613135ac89a9ea2a134313b2e4cd8aa5a9ca8a9585ea9d0989a4b63c3aec515214ac464dd84c4d776f)))))
(br 160
(br 157
(br 146
(k 6 11 0x2c26aa8a51cfc51a7f4b196679aadf2bf570f26289d2f53950a6e2f65a22ca32ec53d2cdf5585ea851f5fae4968bd354ab5ccc452c49b491b2c73f2ee8a2ac9d204b92c54657eaed7)
(br 149
(k 5 9 0x37ca327ebb3746a97e1737d584a8d14d5659895b77a1ab973155157ecb0f)
(br 150
(k 6 10 0x2c2ab1962cd3ea7ae5452be98ada9ea866b95f5b5732beb6d3d3dc2931aec6ca190f5cafa2bb3150e3715)
(br 140
(k 6 12 0x4fc6ab62b0d149eac2b1afa27b85b2adaaa8dd2b56d2e67e55559614b69bb53a2c6cb695a5957a6ece537)
(br 143 (k 7 14 0x54ccf89e2a55f67cc52dd7f1b2d2a2a72cf9fc9ca8a51696a32bea58b35faec8d9aaaaaca3168a2a4c52dcb9b26a99fcbb5fcfc55515c48b954ea2b6a86df2965b4a2a8f2657d7f4fd4b6cd6627ec5aeea5a7dbd53ea60c6d9b2ea917259aa6c527e51966a9ad2b7c1c3c296369fa8a4fea6dd) (br 135 (k 6 14 0x2ccbf2b4b12f4b916d658bae9e5d5260c7f33cbbb0ea2ad69fe5d6e1af5554d4f629bf6ad9770ccf58d53afc6c8dcdd51) (br 155 (k 3 5 0x5c94b1b51551) (br 141 (br 110 (k 4 6 0x5babe53d8aa1c246797ea7a86d7) (br 95 (k 5 9 0x2a6abac641966a931aae8bd849735f32e67b3ec7abe59adcc5) (br 75 (k 3 4 0x18b09294d7) (k 7 15 0x2f25b98aa29524757c2a67e1fca3ae9699ca8aab166628c650d2c6b8a15e99e35cbd6296c285435c94357e126b994849965c9ae6f2beb68ab53d39a18b1629e4625a59fb1e4f69eb68a1afa86830bd558912a4a15298a284952cc50b161250cc52adae8d)))) (k 3 3 0x2e4d51beab)))))))))
(k 7 13 0xc75b4a9c3c8aa1e95a4b5927252e3252d578793f52d5392869ae50f96d3c5cc9bd96323369935c69ddccf57cabb62dc9aabaabe67d4e3e28e67c7e574527e9b957a18a4cae1e8fa4b3127e2333fa9a86a4aae989534fe1e595535265709))
(br 163
(br 154 (br 137 (k 6 10 0x90a72a15cc90a72bd5245bd16515794c85cdbe1232ca9d96ba1176b2cb4f17ab9c26425bd752cb5d8a9492eaa8a8b092db7998c3cae94e5545fc3e133f) (br 107 (k 4 5 0x2a65996f51d2ca9ae73f) (br 132 (k 6 15 0x43d79495554c4aea72a2af6b9adea4a7f19454beaca5e8699e99d17ab9aae4a5b4a99726aaf5738c9578ad2c5fa2a2f53f526335b23287a624662b3b2aaabd0d2b) (k 7 12 0x10f4b4a9c7d2b296879724dc87ae546172a325d0fc188fb7c99494b9599194557b52d0f496e6a1cec13bb9b06a9c3d3fb594e47ca9c85bea50d35c88ca6eb9a9a865ed5d545254e6774f0a5a86b92258990a568fa2a4954f87a9331)))) (br 106 (k 6 13 0x6fa7e8fc64295bebf4dcaea130f21f8326ea591f4de1f73236a5a1e988df9bd8c11faf9fd7e87aa2424d78c8df4da4c8da569b9454fe324dc4d43) (br 94 (k 6 14 0x84a3e6eafea5c6c9d2e452d098d97371087c24d744e3646cbf52d0f5593a44e6e8d10f25b1b2756146a6fbf24aa7a12dfac4226b1a87095ad4f8d957b09139b9736514f4261f77) (k 7 14 0x46d154e5254ac84a9ec482fe369f8fe4ba9c5b9825ca6495a3edf1ba669730953ecaa50b750ecac48bf3753e2728acb52b4c50929696a6f25468b727cb94cd3443d3fb591f53ab246d154c52b47dbea78bf2365ca8a62c3d314ae122e6a5afd2d4de4ab1))))
(br 166
(br 157 (br 110 (k 5 11 0xa55a5459ca7a17ab750e131b25a9ea13134d42d31b516729ac7d2b) (br 135 (k 6 13 0x594d558c5e5558aa3ea2a365e65a9ea6496a6aa2a9298d7460e5aa4a7a98d3c4d53d95a8a5154b8fa361e4b996a62df1498d936a2aa246d5198a6b09) (k 7 14 0x9f9be67a8b254e53133e67b2e3198b1b212aba7a1be62c6e2a9ca264e6629a93f8f9314545498b1ba59454553944d1f4aed2bf14553e7e6faae61cab55cb5e7d8f2f6d992689a874f2fca1b7e369586fc6d7d2e62a16eb92a4992f4549328d92cb41bf2d4962a55e56a2957899772e4b7172c565c2edbe37b1e67d0e3737))) (br 132 (k 5 11 0xa9c94a2cc6970f53cd345453e4269a631356d43) (k 7 15 0x121087b7d5d4e63e2862a95ab94e6434526e9688fae61f4f17a50e926595d53ca4dac9cd9c9bd7d5b1766fd0c2c69e539beae8df576bf3f968afae74f4b56b908515beb5abb0f29e57132264ad5f47d5787a96a79596264331115b592d52d15ae92d43e9ed729e9f94b53d1f56daf25)))
(br 169
(br 154 (br 105 (k 5 8 0xb2c659121e92a429cd3c57e3f4517a8fa4a95a2b31067c3d1595919a1a9709) (br 110 (k 5 8 0x4ac8fa1e90a56a527e2bb0f55d3f8f91f90b5ca795d53e1eb788cb0e994849bd3e7f13) (br 155 (k 5 11 0x37d1543d3fb297aa4c4c6faba87a934f24289a928acc498a268ca4b3b) (br 140 (k 7 15 0x10912f7b27a56c84aed14b294225ca945447956a7acab9d757aa48d5af5739f9458fa770f2765d67e14f3fc993fc390935ef6b7a8c57525878975cd5d17aa4c3e12a2909496774b22619f4f17b094964244caeb5d09bc913424e2c7) (k 7 13 0x27f134ad1f4949cd54aca129da566e4b94257d8ad2c6ba125c93d5093d11b4f5557aab816c73899735d2276b18e2858a5c9ab0914989b669db7e560792869eb929e52b073b2d6c09792e6bad78f8526268d5f4a52e45cd662a23eabab2d753c5ec264b0f))))) (k 7 13 0x1253752b4dc0cf1b1fc975394b43d376f8b72a4b32e612a7a944f5154ad1f4957e879ba9bac45a53958d3f8caae12ea7173255f91b47d2b6ea6e4651587af447c8b1366bc954b5f8a7a1266c6d4b47e3229e84a8b19544df5753d4552b87a6ed5))
(br 172
(br 157 (k 7 14 0x18d5e6be29cad2f58a5bc6c5c9365ec9492cd52b15f3153592a6217e31db55f8dd2c4f5452beabcd656574df53e628dc3c87cdca5a8a2645694a8d292b3a9f65212a7afab6a4a9e967b2af49fa964fcd7426d22daa727f83bd93d8793fa2b563630b454958f5c66e21e84b549fae5614dc6a8cb459ac648ca722ae2add) (br 137 (k 6 15 0xaeaa29c9459bace4e68660db307fa757e7e8aa578121e9329eada8621f4f8c95d545454fe6f6529e9bdcc5961e6f898e0d7b5967e57e56cb0b5abeb3a9f6f878ad4ae8b49) (k 6 11 0x98d2ca5d95150d3a7aab8155c5152667ade232d74c4abae70628a9333ee70f1215ca1e98a4b370a12cb195c9216b86ac6612988d355cdd8ad0ca58b798ea29ab092e5318786ac2537929bb2b)))
(br 154
(br 157
(br 171 (k 3 6 0x879ba9bc552d26f25) (br 165 (k 6 10 0x9faacbf374c593f425aa5fd7757e8a9bc6424c5195ccf8cc3c46b4b3123216bb2c666ea2cb45cef651a6f25) (k 7 13 0xab354b9a2a128ac655522a92cdc3274589a2b2d1518f8b2d454995a321bb518a97d5855113e53cae58ae65a5956157c8ca56c99bf6b2f289d7509a2c3c9caa2464dd35d134ae8a1737b4ad159691984aec54496a1eb9e256124ab0a7c92ac5655588ca7cb15957229e84c3c2f6aaadac3196a91347d194268b3f)))
(br 137
(br 159
(k 7 15 0x1092ce4b9be879a6575435953753d51c19bc37c9a5550f4da6e62d37c1a1c4dcea43932558a74277214eaae2d37c1a7c5556737d5d56d4f426e226f2d32f2a5755b26f4f29d095e8aeaa36f62d3756f07bf29e4b4936fa13b32b6352449736532e9e60d4f2ecd35392d4ddbe43cbd46613a705952e2a8dd715bbb9a6531bc92d2e4a91ab196f919ae94543e135f)
(br 161 (k 6 10 0x2cb4f33d5f137bdb26559375d9164bdbcb5aee3f92d48587af965a7848a654f28a7d67b4c4dd4249a924dca52e44bb1e5adf) (br 149 (k 5 11 0x87a13492ca18ec99a76b375a756f13514e4ada6e5bcc74dcdd29296b4ed745) (br 173 (k 5 8 0x2faa124cbd57d490a1bc8b92df6b4e58b2d2cadd) (br 175 (k 5 9 0x15d4b4ab3745ee5ad3093dfb070f30622aa4b06df33ef62eca733da61beaed15212eedf37) (br 179 (k 4 7 0x51461d7bbeac2b7a8b2d) (br 181 (k 6 11 0xb7d15615753d262aed54969bac99655cc4f99663cb61e1172d698515424191b2d5553734dbe2f6baadf0f4254534e334f) (br 167 (k 7 15 0x1214e50f173376429696f87e4da321e0c7b7c652d0d62b8ff0f37c1eb4f279b10f5e949b899f7b2caaaac22ed73554dd43ede486eabd90f84abaa8a72a48b0a72c725c63a6eb0972df2f6bb0d2469625cb4e5b83) (k 4 7 0x149b2d453d514a4d54a8a5aaaa8b5d)))))))))
(br 149 (k 5 9 0x29652d572ca6ad45452bf498794b8ac24a582e8e26ac24df87a3f31) (br 173 (k 6 10 0x58cb52512d69abf1f1579b8a334cafa333f52d439689921ca557e3f4512d22d5557cbf8fa2a92b5c8ca8709) (k 7 14 0x1ae92d3cb7c2469996b9a2b3116b8c85c9ab19848c1b5cb96ad6f5ce9ea29832cd7398851966cb14659af5575ccc98cbc1aae5733e4a8ac3c96949989574650f4c68b37096d3c264bd60da6afc7d7253d6b2ba16cdf4869eb98c9454fc9f8b3a2aef191566e8de45c85ae8a95727a2f290b1cb93557aa4c64a59a6abc56125ad6d57d5745490cde6343)))))
(br 106
(br 135 (k 5 10 0x596baa79bf31555095153d0cd2f6aa8aa6e9ea8b19) (k 7 15 0x1092628aa8b1b1726b967254ad1faf861d6992cfd134ad1f4d89729c8b5baa249551a5afc5e99a568bd9b3555a6da424d73362a53e7a595096568a58d4b2d2a5a12b8afb554f4bed164a3354b3073f155bda966cc6c6caa315213458fc64555438dabab1aaea8866c65252452ba2a9737))
(br 94
(br 178 (k 6 15 0x1191464b97e5396213984a9f19574a7adcc550cae6956321d022fc5ba1c91334931b21e51a965d862c6d2b4b67eab19e5fa9e87cdc8d8fe51a7eb9) (k 7 14 0x878cd4251b1b2c2ab4dcb9109213778d94f9b9726921e5d8dd2fd0f409435b579555194e5493484ccb51919b39525254251b7d14e92a12b124a29ed7334a542466a128d2c6362c73223e8795d495093484b6329cb35254251a58c6efa2128d2c6c21a4452c57243d3b89))
(br 88 (br 78 (k 0 0 0x0) (br 190 (k 5 9 0x43d4555549425154951f0d78da1287a568aa3f65) (br 196 (k 4 7 0x17e96a1e6ec6c9697e87ae561) (br 202 (k 4 8 0x4dd9d43d553344c972cc8b9b2a732d5b4dd) (br 208 (k 5 12 0x29ef24cad32d5251547d31424b499a5ca13252d62635f3156d6f8d74ca9e5ca1365) (br 214 (k 5 15 0x46d6352d3f43d555152b47d154c48da56aaa3eb6de53942525) (k 7 15 0x145bccb4dd15a264b95a543969ba5d19a6ba128d1724b51fbca9e2e54e84a9431543b589cc6d494f5314ad1547d6b5388dcb54b4dd314ac5cc550f47dbe27f2d5253147e9e4f613652628f91f538d72e5394c9314ad1543d1f6f81af718dcb50f4ad4947ef2849554de4bb9))))))) (k 7 14 0x25a58d0f8cd1437d4f4251a1665da9c994254f8c8669bb09264a753d6e37457a1c6c22c9753a9e6f93337051adc7f1675f50e3643e2652d0f8aa6e4b53798a5652cbf53d0f8caac9ba965ad0953e32b9)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.main
