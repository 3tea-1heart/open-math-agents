import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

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
    ClosedState 115 238 (0x2000040000000000000000000000000000, 0x6fffba880000000000000000000000000) ∧
    ClosedState 115 238 (0x40000000000000000000000000000, 0x2efffba800000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 97
(br 110
(br 141 (k 6 11 0x24e4b98e8f21e93abea7a9ca58c71d81d92e47d9d8f31f16346a763cc729c7c87b1e2de3e8ba0c639075b) (br 136 (k 4 6 0x226acb1c4f94f2714e4191f0f2971f) (br 91 (k 7 15 0x47e4e3092e990b145c998f89947ab46384c9b34519b094863e87d34276529a9b20c29396a9528d322431f43d639d23e27b1e2f93e87890c7d1e0ff1f49c8f63d0f53e4c93a1e2fa9e3b90d4191e53e246c851a7b37274c74c9637f0933651f4c90d58dd423d7f53e6e8798f6b2569b92d479b361) (k 4 6 0x4ae3ea70738f99a9f45c23d1f4c97ac7))))
(br 75 (k 6 13 0x44d1e9928d1b1468dc5c20c998f91f3653d47adc494bb9ab11226a30ee31b4663c6c2c55788a37698f8519aa8dc7d37a7a4e2655e47a9c0ca5ca8c8f8f95e27ca346e2ec5) (br 145 (k 7 15 0x4782bd11aca3d8f3726f1353c15758e534d355255685196255c8b2aec789ab4cd9c939a585bd8d1396c7c2225ea3e6e578ad35857ab62727113639132de3e93ae427e3e8db145782dc7356ade8f2e4c595a3f0f) (br 91 (k 0 0 0x0) (br 173 (k 5 11 0xa3448569525199a4aa253f1f314b923615e4f9291ce3e89a255a46c47ab4a35c8ad2e4bec7) (br 166 (br 47 (k 6 11 0x88d9c2b4a323ca744a7c4792a2c54e28d72c713e2b4a71b4a33548f8fabd4f08953906224d94797262c3c08d1e63e35a1a8956a4a8d9ab17) (k 7 14 0x4191e890893b876146772784e51c6f5dc4789ece2648f4fa5624c95d1d1128a9c346266290628e40a6a1fc7c9353c5c6282355a1dc9f51a245698a31a568f8fabc4266e15e4fcde264e65608989a12a0ab44951e1f9468dae4d18f86b126a78bb1c27d5a23f815bc4f5751e628733348fa22578afaa91e893022799aae9454f0f)) (k 4 8 0x1392a51b21f1123cd5254b9)))))))
(br 106
(br 92
(br 131 (k 7 15 0x49d332669ba4f2505b4f20a8a37d5a4a12d64b45066e557d5b68ab2c643ca2658893c84b144efa52cad564b1b69135b559514ada69214fd6d49d7b3511b41a2695899a2eaf22e99cfd5fce8bb9f45329c2327e472be59c58938de459434f264a7142b54953327e99e751e14257a9c992d45797b25237335985ea3cb725ecf3d) (br 139 (k 6 15 0x47ccb23e23e86d355e6d09965ace536262bd772ee3e7b2be57828545a6a32b4d3d5f2bd96958a12bd4e32d57242a5d363e32ca5c7d379fa5c6590d95a3e2151f53a1e89) (k 7 14 0x4fcad85ecd46f59889a6f8f68cb391859dae7eaf2fe9da4ea38de12f3757927a79374ce7eb71235361225d3f48e9e2ce4a2cd235a93529a51895a76a3c9a3647a5ca6a24aaa568ca6f3f132b35389f9f52329a91c24919672529d6f1f2de428e6126cd27a851cd5e22523938b31ec448f659a3d0e267234fc50acd6e1b56927a8511e8fa25272768f95e50acd4f0f)))
(br 132 (k 7 13 0x43caf2ecb7334b528a2be6a47cc749d0f4d646448a38ae55b1d0fad8479942911e792369aad11e25ccd1e74ac891a8ca541fd0f364cb638c78f92e5b85564e8c8a387a3e9957acc18e469b69a12758b35694b846a64cd2d4b72c566a7) (br 102 (k 7 12 0x2842ad424a9662255b0743c0728c9f44ba0e8cc5c8c9854258a52af13a4b8ab4895a4a9668cadc328722c95a23e42926b12ecad448c2224e227244a1c44ac4ab24d4241cb743cb11b45a48d9f92f2909358a2522a7) (br 137 (br 83 (k 6 9 0x5da3249d1f44899464db3f18e5dd345795a142894656a5893f232af638995dc1c93abe2bc6f57c8f4ca3e47c4b1548744962b3) (k 7 13 0xa12567eaf8feb309921d664a9428f0998395a479060874c96b072c5424a86f2d49aa4637a76995984cace6eaf2be48d323786f5aa9f1f13f1215797a5dc1d964493f41d5a4ac5c519161172315e45c1d421fc4f1bd1f4484cab46f21d1e4a8b4cfd4d24223cab93c8c3fc1d962643f8b59fa1c7347c1bc754cabd66c7)) (br 72 (k 7 14 0x5bc952154b25c2f4d631cb73c96252591365594f52115a5a9e5424a86b11e792464ba0e9fc8441d5e2f91e876585892b3f292c39124c92b0753c9c12e4492a50d6c4d692ac9b3071b294cfe4f4508728cb12555f3b) (br 157 (k 5 9 0x11743c28d965692a25cb5538a3484439b24ac9c4ac7d1159962af) (br 147 (k 7 13 0x132b32425aa9c348e246902ad08d43642a11321ad433d1428b94e952c4838a13649715eafa1e37a65662cd122f4c72cd1e14245932b34a88b97c5996e8f27aaf61c57df4265754f55ea7dcd96284812645167e8909d23542409124cc1d4e8716653881264d619921278a19e8b34a844932b329e4795e26722c3afab9b2c44a9d0e7d) (k 7 15 0x5b96aa12722ca3243caedaca6d1d3524d334513559a9e6592152d42690a1254a3927454c9c4146ad284b390aea438b3a592ad90fa2a8a72b68a8110a41d1753e9643a7b6d2429e9462d4c75092a21ca36590725d4f6313f6392520535445194860e8790fa7d64b1))))))))
(br 94
(br 102
(k 6 14 0x20e911c4af21e212459069fa471f212b35ba364f5194b52583ae483a249f94f0bc4b93d6e1194bc5d078f8b3878b743cfe41d174384ea2e894fb2c28cb324a88a5e0e8793ea1)
(br 137 (br 131 (k 6 13 0x88a6b3f1225d94f5f4753e8912e516244a14c96a8f1961f51e3b97c2049d43842a8cab2cc8f5c9227f13257d47a791626aa3cfd5f8ba5c4b8a39f91ec711e10e889f5176289d5983da8e9945d5aaf) (k 7 15 0x3ece4cb444479464f8b98fa7e62847d345f27c84c7d3f5689faaec3a656b4ccb547d09658b54fd394ce22c719613ecb47d3f4458f2715a31d462d53331cc588abc28c7b2152e628a3aae97568c74fd1f6585095b4d4f84fb2dba29aad2655f17)) (br 132 (k 7 14 0x24b0f4e4b71ba59d0e23d46a58c52bd622dd173590f2dd07370812b6b920c8f314a1375460e6c72448db14af2e5620b7a6a4b3b4a6431f2465ba732b16e2bcb78f88713cb128e1eb322e27b2763946484a3878c74863ecb) (br 147 (br 88 (k 3 5 0x10745cc721e8bae4af) (br 144 (k 5 10 0x12955c28532b9584ad2bc2ccaf4a6aaafafa91ce4579225cc1c4d49ddc6b65c60f25) (br 158 (k 6 11 0x27ea784947dadb1d1e4fa1e8720e5995aaf0822a90f5c859b3ac3a1cfa5793c2a456ca5223e8ada3d1753d3f43d725d) (k 6 15 0x41d1729e167a797cb7a3ca5cfc5d9678327f758392e16a50a3d2b6393e8ba1e87087838b32b622af)))) (k 6 14 0xb14848f28c9e946ad11f10f1b11f3323f3f2969cc860e20e41e7e8da5ccb24cab10e7f146af8b90759c46d634e53383cf42329ca5e3e83a47215b88f2de1eb923e878ad2cd5f3b)))))
(br 91
(br 132
(br 110 (k 6 11 0x4853333428d525a95a2b4d228d426c8eb41069aba364f4a321e9a9912a388f25153d568695496a1a53329) (br 89 (k 6 15 0x13b58a6a94b1e4ec4b1cd294f91f3708d4795567d235fccb4fc9c8db12ba899366c24dd334d52948e9a92b46cb961494a136716bfa56484cd65c3c4a51a4c84ca5248ab48d335631f) (br 83 (k 0 0 0x0) (br 145 (k 5 10 0x15e2bc8747cdcc743c2b6828c8a0a9ead3465292975336731f2732b10e66a3ecb) (br 180 (k 3 4 0xa117246a5ccb) (k 5 15 0x32c163412648d569424784855a3b8d6419525192a5c9431f23e8f3d91f43d974d))))))
(br 102
(br 136 (k 6 13 0x125185411bc8b0ea7d20c3ca528ca9a83a9c5991622ab48fa829291f235665694ea908b598dd41d4e4a55ab128243d1f50596810e24f94e498795a5294e4591f51f4693b5489ca529f2aca924d5ad1) (br 88 (k 6 11 0x24e9fa1eb308d6e966a716653a1495a1e9bcb49329a8b91743525baa521a2b929f16374b341c7c4b63eacc1c378711d4a927da2af) (br 148 (br 64 (k 5 11 0xa0c7d1761d2d4ad370ad6585720d1b8fa6edd14f8fc8c659ec97) (k 7 15 0x2b5393745163e59d340f7174de9a8d8b39cdf4a6a369cd945992a53853a2e5f2cc7b5c859aa4b9215a225c8facd0d489d42a59659aca0952f8f659ae4ea2108b94e68cfcbe49d6632d173d89d1e4756e8b46e9965690a24cf2689220b91add42112454ce4852bcea39122274752b459a44d22e4753c9a2511524e90a459a22cd2212ea921491274dd3a9743b9a24a94e598dd254f22cd228d)) (k 6 10 0x29f1f22e4fd6d49e3e5f1ec9713747d52acb74488a6d05255481f682a9248b21a24095341594f229c2ae82d159521206722723eb4491166b28d))))
(br 87 (br 101 (k 4 6 0x25d4d4348d0a99aa524ccf44c91b21) (k 7 15 0x1230b917e464bcac27b4527e99a3291a434f1622fc9d4307099588b1508fa4ed471f1468687d5ca0c1ed0d5c96a0fab92d67a2e4b590a3c25d070fa995c86f284995896a95086a7a3e97e9e938889f52d838f69db442826b4093224f2325d0726e95a3e83a652a46a22ad)) (br 92 (br 88 (k 6 9 0x104835d53308b1ac5f8fa5d2308b3463e7b27e96a7693927879253463eb309d135422734558d278f893d165b07) (br 76 (k 6 10 0x13747c9ca7a4f521a7ac69387d23ca1acc1c4f4ba278d61f4471ac834386b51a5c4a89690a50cf5212564e32ca1ac91f11676b3) (k 7 15 0xa7ac74d1f43e92b6729e9da8c86d6487cf44f52d269393e95a14690df451a436d1711f77b3d2b2c4d344d2432d3a94d2044d2b48a1074ea7a9689a3c946752b4a25f49dcf54d4b49695a549465392e812e87d21428d210d6da4969a269d52d2b4d335047d3b45a6b3a1214ba76fa1e94d2693b49e1a12630a552156a5a25b3f53493a6e8facd233a92d1ed2325d0329))) (br 62 (k 5 7 0x13d097282dd43a644392a90a342a4d12d50f3505aa8b3f43d0f11) (br 57 (k 5 11 0xad2853d4845994eb119632c9e41d4e598a727a63a42dd48c7b2cd1e37a1e87) (k 7 15 0x2cc6e9a2a998e65a56598dd48d2b2cefe8f25668996539660f6b5514d94851e4ac90c1c9748c7e25b074acdf3f17123e0e37ab65267e55ccb9192f4f166928f691c3c434ad176b21d67a9092a2cca758a44235115092a688c0d9d3d5494f588814a490a35112c5225f0569a3294a9621662ce0e95a3c3791168a2f3f1a26e9974f24692c3d0e69)))))))
(br 79
(br 88 (k 7 12 0xdea78ad538892532546d111a245a8e3e46c7b28d1f8bb3423f2762912598215666ec9d4e910d1246ad8f906494a3a471f598b353c244e85ad8e53a2e733355a212b8a6b1f21cc72454628a669231f0e64888e53b1e2313083224a18893244c8322546af) (k 7 14 0x13250acc8919a8493256b74658888ea46acd4f32c56a9d9a56c66c452393c3c9fc4c32e4e89abc8d850b3509a6ad2077284896594656d35615a62632d39494ad26489538cb6ec5c22294a1caf93a125352927ea3c46269b94ec7))
(br 76
(br 88 (k 7 14 0xa7a9c4b93a8b98e8743c378fe878c51aca7555265550a5b5272b63e096919b54228292c7d0f27e87c9e5ab914f4ad378ba3e87cec1fca71be0e2862e1cc8710796a229f9bc3990a2b52e7f63888b1e3f131668ba1e1734d2cd4f09036a5b07235424492a555a2274d61b4972354eaf) (k 7 13 0x1bca389a5c9114e7f18a5c9228f06f538b924ca1123074789f2706f4b9ba9f8fe83c5c53c3c2370f5bc7f84829ccb379cc911393785e7d0cb399223e9fc4f89b1c68887a2ebca5acb35912242cb2a4bb3e91e4a91727a96a9b075c90744542af))
(br 88
(br 87 (k 6 13 0x8ba3e8948c47e9aada464bc941dc8351a267b13a5492612f391a4a9629064492a508389cca321412d9b3731d4e31442c7ca11ed73070a924da25a9122d5425154f11) (br 99 (k 6 11 0x29d074948d91f56842ac649d5ca1ac8ad93ae44452b93a1c888b9838872f9073fa3f1304b96691c7ca15691f1bd4709) (br 75 (k 7 13 0x4fc2223fb34ca408ad4948546d7239c7c5394269ca35d56113f5c93b5756a4a1734f4fd378dc5c9f92d1ec93a5a851254d54f5051749e3ead5c82e95a9ea5ab92cd2249c4594ea121492c7d2d24b116694f45e2707) (k 7 13 0x146cd8f89347c892cd731b167250938f91f9f84b5731f449baad0dd66c442167e6ec9c2b288d151b4dcab6686f5148887b93cfc55d9b4f438968de49956852b4518f6875c853a2e5acfd4f0b953d4e6f89824d72872440e2a7508d242a5a88a3ecd3fc1c4ecc5a691b59a7e46c912048dae5464fc893755a1666eb36230f))))
(br 136 (br 99 (k 5 9 0x8726f4b06f488d243899cfcbe278cb4dc8519d073fc4caf) (br 135 (k 4 8 0x11e87166a69426895acd28caf) (br 83 (k 5 7 0x23c93a8a42a1c5a94256a4443cec1bd223f942cd) (k 6 15 0x19b2b10ecf913c588728f2a49f02b6ab221e8a3f92e398b54883fa7e87668cd0898999ad128a89a855f07)))) (br 148 (k 5 10 0xd662d3d2ecb4fc47c3c27ecb4962eaf091abd0f658a756e372721257a26c7) (k 7 14 0xdd8ba4e87b2cada47250dea78fe478c52855e0a5730714145c84a26a70af93a12c743d965696525a579234529e2451e3795f2713f6589729e5a5092d2851e344b92855f1312229ecb898b94f55f593360e2b2a5a7b274ed0933636065cd62e9babc56a36c715e96a83073369a812369286697c7f8b85f23c538be47c4cb2a5acd838cd879070c533489839ec8528c28c854966aa6b2d5e8d))))))))))
(br 97
(br 135
(br 102
(br 91 (k 5 9 0x22e912748fa9446a22dd48c3f9064bacc59a4652aa459a46d1) (br 87 (k 5 9 0x274d122452a2e49d17409a32929a3696644d1494a2252b0441aacd5) (br 83 (k 5 9 0x4e9ba448b346ca4534dd4895260c444a4ab489821cc9d44a94bd112d5) (k 7 15 0x24ecea7a3f2751c609ba55c5ca321223e812347d548d238888aa4f24898213abd28cd52cd129709dca5ba2cd560a9598b262e6462d9462c5c472952e670cea38b32252e6f17a53d3b339412f68e47e4e2448126d2e7f))))
(br 81
(k 7 15 0x2de5588e4f1cd472ee8f8754f45308e65226ce47c8f3149da5e5be86356aeb3d948f98a132de4994fbb86ad96afcd18a4795a5cae853eee60a5eb4e0d934ecc1b472b50d2f170a9354bd4b8a2cad8f25dba25d82a722e314894b8674253b51c3ea7684a5d1754a7caf)
(br 144
(br 147 (k 5 8 0x11a5adcd1f13d6aa5385172c2b049a9554f6525eb74a4a8e9e96723) (br 183 (br 79 (k 4 6 0x8b96e4f084906c2a78b31e51297) (k 6 15 0x25f1751c730bdb38a6b26a3cd5454bd3b8b96655d23958a7c6c4de4d6327a5c4b9bc4ad474b8ce7f143344ad59b1e95a2eb7)) (br 75 (br 210 (k 4 8 0xd54a4a6a7a6e89f4f5b4469bb591bb09) (br 201 (k 6 14 0x18f55c8f65d1f23eb1e7ca1e0c4490920d9c265664f85c45d129e9178c8948b9663305359a2e4fa7a8c9127913b50c2fb09239e9178c93c9b) (k 7 14 0x59a2e7316ca79371b28e9dadaa7dec449b24ce04959664f889267021729a6ea9eb6a76a28d926702250b38d8b670c5bcace653d6d25252ceef633236b48dd45ce64ed4fbdb027912b4ed4f5cf862d899b193c133818db8639af6b1f6cbda36224d92670229d6d2f52b199c358c9fc9))) (k 5 9 0x1baa71fcb706ea9d172dc9f488b33756a2cd6948d5f81))))
(br 151
(br 147 (k 6 9 0x1454a5ba60a9cb18b63988f3f8a0d8ca0ded234b8d792edd2ccc153d9c48d3b4b84bb74c1539234795f9724658d7b1cd1e252dd2a4c15395f7f) (br 183 (k 7 15 0x2449e37acc8f398feb708e4796f17112d189f45ee659ccaa1967958532385e59cb32872b27f2e1951e5cd4317a50cf26ecac8ba244a17c731bc4723c2f14c6618b0950d3b58c822eeacead6346c9e97) (br 84 (k 5 13 0x16545c5b70c95a2e7327b1ba28314c2ccd9c2fb19979da5caf05e91afeb710959982a7) (br 210 (k 4 9 0x84eadc34ecbbb46b3d8d1b4b8e64f) (k 7 15 0x2bc5b9cc5b94e4f2564aecea19495653b58d090afd1509d58b659ec68d93c175326c9724485ca4ab29dac65156d4ed6316d1b27894a4ab29da1216d1b278cc27a768b9176fd95aca12410a7609b26a972529e70297)))))
(br 53 (k 6 12 0x15d11f6f29f270b35391e73123ae8b729d52224dd13cb3398a723d4f93cf43c9825492724eaecf493a7a430ac6c9824f2a53e378a73f83fcf51f67) (br 87 (k 0 0 0x0) (br 179 (k 7 13 0x1845c94a971bc4b9fc5993e23556275728f14a4b982a70f2558b60f24750c3c9f493a12b31663e9052e3786a97ab309cfe25d5d49c671cc688da409e51e2b2a7a12976955d24a91c9ca94f83e966971bc4ba4e7f1523ea9c2e4c13ca3c9f3d) (br 158 (br 39 (k 5 11 0x5c8fe5a9a22cd83811cc59aa491d74356ab2708ba3cb34b8a7398b354923aea4e79) (k 7 14 0xfa9f63d176748bb464fa3d2b2764ee56b98b7bfacc152b751c975992ba1e7c1bcab20cb727c6a3e96629e9747e0c609522a56e24693a86b32872b4b823a5ca94f85c8da4a62eae95923a18b325743cf82fafeb31f48b93e95a3f76256a18fa59bb6972a4a1e4f062514f4ba869594729d662cd6e286a3b46bda56a7a5d2725673478cc5dd2323c47c58c5a56bfced6d425275988dac69716c7f1ce8641)) (k 5 8 0x12324629c9f5d0ff6f11e4fc9c1b2b35b89d344ad539cc599b2489aa235825c89f4ad4a97)))))))))
(br 139 (br 140 (k 6 13 0x52a0cc127a9da568fa6a2769ef0d7b694cd23f93909ab64c5b354cd849654d5419ca5c23c9f4bd2ecda8c19a9aa955e51aee609bb33) (k 7 15 0x5791e53a948dd6c4f92e1394a57d3455c56d69abaf75549d1b4b8af47c8f5295b64d695bad4c111e47c8fc989f23d2f9392f23c23e47a94c1242b54bd5cb72189791e23e4e97bd90925f272d85bcbc8f3989ed3c4bcbc908f243a3cb78d88f1b260a7e66dd)) (br 143 (k 7 14 0x3748f2d44b541b3b1e959c3247ab2479328a8cc6d3e97043d59678d897c989f1fd8f2dadc25a8dd5d2e256975bdbc12e5ad9d8f8dd8c538a75989e319cc95ace31a36226204b98ca5c4bb7496c8c48eaf6f4f96aa32465b9195052320c632d52bab851a472bb1abc335136e8cd2d71396a8327) (br 91 (k 7 13 0x3744af562d8b32d6364b6f646ede27b1b63da35ed2bb1a5c4acb3478b3376367f166730dd3f91919add39ccc4b96aada9a91abc4b827d1a599fc4f19caf16697918b396723a08975045292f235a85166aa0945436b29ea65a7246669064b9a3294edbb27) (br 92 (k 0 0 0x0) (br 87 (k 7 12 0x11920c8d0ee9593e59a6687283972465bd6b57086d8d4596a3258e464e56b47145484cd21a5a398b6506f628a9693c3bb3487b1a5c4ba9c6165ea7a7a90a264344319a89a9e13e3c6aa1ba325286a7c99ace4623da329d7f44ccd4f65a27a94c8e8327) (k 6 13 0x52aac9a9369727a6691b0fe1fb2eab5ccb9a5e5e252b297a7faf8591f5793169e47866a5eab02c4707fc996d3edd05b0fe2dcbc4ca3694cf497335bb41)))))))
(br 101
(br 106
(br 135
(br 102 (k 6 13 0x24c5f1e46f1eca52cc0ad22ab29e2744792a128ba5c409fc25ca54888ba5c915cadcaca3284a525cabc5652551632234bd2b51222522a7) (br 87 (k 6 12 0x14d25c37acd231224694358c8348cb34b90a53d094ec85d2a4f2111a1e8599ad2e42b4a1cd3348cb393cbc4853d4288d29485c09232cebaa3) (br 92 (k 7 11 0x1cc1ce9f1749c4708bd3449ab430882bd9086f264b545e5e45d9911cbd24d466dd2727693c5c3e91e0acd693d3e7a9705ec84a31325acbca7cf52e7f08ba5e5e534ad908a528493244a78838ba5e7ab7) (k 7 13 0x16a8ba9f8129cb70c25bdbc8ba5c58eb6998972de4622eab24c59a3cb725ca752c9c25ea728c8ba5d4b3b126938b34b8fe2956e4789da9aa1dbca6e94a6e048549e5e5145296a479e6ce4d5454957d26a93a4aad0823289a1e55b4d122bd908a717a568bd2b4995a94a972154709))))
(br 145 (k 7 14 0x4fca7a5d3319aa7d1c1dda34fcb32092f278632ccd666c9c66a9e4b9765782d4fe3392e57aac4896668ca484af64eb712e5bc7c2acb52867eb3a3e978b546529ab8b53456b9084a64226caf898bab50a55a9e444eba99a849793851a5e9725eb514697aac97a264bd572725e5796a89c7e12157394352910d50a333325e8fa37254259ac713366a3616e57cf42bd56d397b354464e49d5d55e2707) (br 166 (k 0 0 0x0) (br 140 (br 131 (k 6 10 0x97a9497a42af1662f542b927eb198eaba8a15e3f98f6f998b35dc4c4b91b15e63ccd172668bd1445d5e4ba3663c95423c972cd) (k 7 15 0x7751d66af0cd4255e8dd6c44d5e9d99a84cfc8915e66a1292a5c25d5ea713d9f855b0e3796a4e5433f55e264d56d2b4bd84852913335e5254259a24b093365ec709e99b3355c66b1ca32ed4a2bf2619ac719aafbb8a350d930a3ab98f774b8a3d549aa5345226b6a8b3d9f8a19439fa5caf19ac7adc5c4fd852cca5909095b49dba93b4265e11317142a74259b1f)) (br 92 (k 3 3 0x5b50d166af) (br 132 (k 4 7 0x2bcb753d1747cbbb26ad9677d2b251a276d) (k 7 15 0x4f5114a4a7a4243a7a51abc4be8b5927ab3ab33b30e4b95b2dd0708ec6157636cca62df462ef2f56d0753ee653d21566a65cd1731a664bc7f47c8f25d6658c59ccd5f2718e97a3e8b8c74feeeb493f5a55e599355153d4860f13)))))))
(br 94
(br 137
(br 139 (k 6 13 0x12f4a455d5d545093533f4bc642c2a7c667e93aac2c33f8c9578726693dcc4fe335f534ab93551e4e9fa66dd) (br 143 (k 5 7 0x91ad66e89cc8d6a0b59ca532384b1c4b96a50abea7) (br 131 (k 5 12 0x91a326ead653a664fd2f5ab1c63d4c1fd3f5aade29d8e374a949c5b99946ab2be91a9a9d266b9) (k 7 15 0x27f2d151525435a9555354e48d4d376122ae6614955a665a92f2d3745e55d424b5238ab0b787bfc64464dd4c94d8496b239f8a4a9b2d4cc5596a96b0eb09baaacfece5ad23424dd535332473fab8dd1bb731565396ab5cb4aba5eb5a124bd6b239384bc6493a42bca668cb745355d375325ac8e8ec7))))
(br 102
(br 135 (k 7 13 0x49d1751ca31264485d0f74d848aaa748992850a4d8350ca38ba5c1430914d171f52e670a92e49124c894b9dc4e95627e1b88b0914c7d4b9fc0eeab20cf62887d425174b94a49d091c566b70a12363694956a71125392511240d34714454228556c7) (k 7 11 0x12727c8ba8414b0949d42c7142a70a525d6e46cb9838a78f94129d332ad8f2d1074a4b731cab538c7929334fd298ba131913f46cbb47d6e4264e13f338390926630a4e29b39485254ce12a1213191094654248aad8f23))
(br 147
(br 144
(k 6 9 0x244895252929ea494faaa7a5553d639492e60f230b5ca4334996620cb360a470f2aa183295e66add)
(br 151
(br 67
(k 5 12 0x176831094956b63a2e53906730a796b6641e82d1a4cb34cc3f92e5d8b54258e4fa0f23)
(br 53
(k 5 8 0x59a0e9fd044cd52a4a525252984b7463922d19665ccb42e56f23)
(br 32
(k 4 8 0xdd18d332cd2321254a529129259a52a525ab9)
(br 25 (k 5 8 0x41c39b1ca718c831babb98283ccc839330aab54258e5cc8cb3) (br 18 (k 5 15 0x1327d23cc513c83107b304c2310da318cb321e92ccccca728497323) (br 11 (k 5 9 0x9318c832cd4b7327253e13234cc41ee699a46b9) (br 46 (k 5 8 0x2d4a9224c1282969ba5aa449a9419ea4b0915b4ccb35061e91a5ab9) (br 92 (k 2 2 0x43d2d) (br 132 (k 3 4 0x56d4137523) (br 57 (k 3 4 0x23ca72cd33) (k 6 15 0x2dcb305b18d52a4a529122e5381494a366386423129488b4118c63717c551666923640a5241d4a7d)))))))))))
(br 186 (k 5 7 0x27f411065aa0f232122cd559eb74ab9bb0f0b34f5ba41e466b) (k 7 15 0xb19072d48d0f2d4dd26691a3d9d2525cd548792e6e96a53acc92a124fa2e212a725d1741d6a14f2d48f1a2cc93ab87324d8e48e6618e5992e5b94e7f23c9f2674f25a91cfe7a2d58d31d330fe4793e9fa9f3dd693f5053d4cc59b748da7a4f8b94e60f23cfa1c9ea82508b99ccb313e47a7f3d6e8c727f3d9697327b2dcf93d41e466b))))
(br 132 (br 135 (br 81 (k 5 13 0x664ea49956972522f98b17156671dc9d0572ad2e339fc4ca7c4b87d264e6c716a54942a7) (br 144 (k 7 14 0x9b1cc3994d12525278c393175252a8a64ad4952fa5129a6a4a9adbc4c9423f96b8110232a326ea1453535a19664d6461709f31ede30b022516716c734b96e13d8e538cc398a1a4697374b5c98c23750a2774d49535b78a6ae7025d) (br 151 (br 32 (k 4 6 0xc6418dc23cba7313e5397d3b) (br 25 (k 4 7 0x23cc514e4789e7308c5f12f3b) (k 6 15 0x4b94e4fd9c9ecfb164798a3714e11f6f6dc54e04ba7304f4ba2e3b93e5397c9ea9b3b0be5cdc739a761709fb78c229d5225))) (k 3 5 0x8da4a7d2668f26b43)))) (k 7 14 0x1669fc648daacb527e5da37232de4b9575353d5494d4a53250b74b38d68c965909199e9291694fd5b3986e43c655f05ad9c7723d0e52525534ab1bc8c48ede5da7add97b1c91a4a2869720d5f1bab4abf4d48d2597863c8d19284832d4a7518dd2d52590c7c21ca350a7e18e5da669fcf5218c8b4ada9aab69fd056a11eb38d643cf49493350e9b2f08128491a6ac22057d94c85bb17)) (k 7 12 0x275298790f535258fc841f4a128d2987a0f3d11b11c9729e5e83a3e12f2f25ea7253218784bc1d1f43d464fa945ba3e83907969332824fcbca34861e267074fc91c7c27b199fa371714d4a425246331064225c8f51c3e9eb9)))))
(br 82
(br 91
(br 102
(k 6 11 0xad28661e6641b7497213232aaa1a3f0f2529ccb4166ab234c22ad3a418379570f2354e910732be66848718baa46e9564191a20cab2b8dd43d193a94ed1)
(br 144
(br 150 (k 3 5 0x4a54d29c4cad53b) (k 7 15 0x94c9d450d509174995d4aa94d4f5956257d15f35a18278eebda7e73b195547ca61a24093e6b15d06424d159c3c2ada7265299389d25d72534ad84c8ca2ada8693311fc18f6abc24a734545a68d99a8b51068194b741676d274dd9aaaa9e859ab45d4f6cb19))
(br 151
(br 145 (k 4 8 0x25ca6c254f059b1c8f30aa7a751b4372b27) (br 89 (k 6 10 0x93ccd1b28a8493b514a74261e43e7e2cf3329d45233096ce3643db320e4e7306b21d3984981a2a4ec7) (br 65 (k 5 7 0x1cc39c9c35c3c27cd69709f35abc5711f3c8babb) (br 161 (k 5 10 0x12b39ac69dc3c514e6c728296a1e20abc9faec4a612b79525dccc5352984ada43d33a2a9e33) (br 177 (k 6 13 0x21e27f5523c4684f55d9d5b3b877a7a561acaf43d1f569418392b8c9ccc58c74cd421cd3faa92db3a3e53) (k 7 15 0x5ae8a84b1c41c9e57c9c56a331b0ee95c3c0cd6a0cdba96a3208e4fb752d4642627e098ee1dc9e7313fbfa8eaf31d56067a55bcbbc9e1f3321e2314f3b8af31d272de93c3e664318b8797609e2f9cd272ec62ca793c3e665324e578a95be1fa30ab4ecb7a8b0f2e66659d3384a9f83))))))
(br 158 (br 67 (k 4 6 0x23296a473f2bc93a2f4f) (br 60 (k 6 11 0x45d2349c8ca4696cfc48c86419669f095a76a297393398c0cec9aa5694c254f4286b1f441d0cb35494f48d2e5864f0f) (br 39 (k 5 10 0xfa479acac95687a8243d2ba6ccc83d4c4d52d4ae1e638674306b87a4e83acd23) (br 32 (k 4 9 0x10a54a4f0f21e972d4479671917293c8cdd) (k 7 15 0x1524bc3d0731c87c9c5727433a9cbb15e9988516673274b50e6a925e1e4cd232ce4e838d12e58e6b0912e95ab09769c91743e5212e399aca72ee6a43ca148e9a0916a6394314c8348cb38785c5a9524b886268ae4e873152af19cc72a6138764f98e973594e5d894517724d4515f541d390f5154f41f0643e524269a33))))) (k 7 15 0x48c6f24e8bd3c91c7c8f22e83a4ebf85e49c2fa791e465235790724f4f13a46a1a5a9ba49e468ccfc59a7c173933987331ede2e50a48d2e93c3cf20b52ad195157d3ca744d166465453cb746e89b4d4349e1bd7f53c8f15aa69ba869e4ba31c7323c91abc25ca692e3e93e1e83a9e178c72f897378c74f9e4d759)))))
(br 131
(k 7 14 0x25f3316c66a5e43a4f3f19a43c6ca3053a2f1354c5324d2322ea346cbe971414b55f2fb1c538ee5193f2a49b4b97705631c4d8e6f132888d1222b52269d99a88cce5a2e62a511999ac8920c4699a41de4a18c8c74ae46232874f4a7a8e82af)
(br 99 (br 77 (k 4 7 0x22542a188e25c878697c508fb0f) (br 35 (k 7 14 0x669477709ca28e61ad13669bc1f1422f2120de8a334e61aca72cc7d2841f19a6f89cbc4c90a48abc6683e25d813365f6705f668ba9795f5f0e629c9e334a32f93f89c5c398f611348d5b434ee5395b599432f2792d48d5f27) (br 28 (k 7 12 0x212a0981a299b3f2be89c5c96a468dc9c8499aafa4e8babc96a821ac892855e2be2e2f21a6694244c59c24cd2845eb3cbc514998a1a0c9ccd0d7099795e4bcaf8b93c39b6ed2909b787d4b95e42881424d16695b28296d864f0f) (br 14 (k 5 9 0x8495e159cc27c4c89a5c852464bc9798c9e246638795f270b2348f2849a2cd) (br 7 (k 5 10 0x2794eb3cbd5f17c338be44c573f077434b3284a718e5f2719a15a4f0f0ee5085eaf) (k 7 13 0x146979cc872bcbb90e57b34b7a2e2f95e5346692e57a44378be5788e7e2229108d2f2bf065385fedf2f2bd5327c4c43866d5b3b8b643cbc9727a1e57c9c18539848a313ce60f44f2f95e14f635dc3717caf6685a94f3f51c6ec5e262468997c53cbcb196691c3caf9398c6690e14f3f45d2f13e2625e869424f43e4e28d5e09f093345f2bca3a2f1321e57c9cc601)))))) (br 135 (k 7 15 0x9d1acb504f4898284e044e95a306279e46b167219d858d2927a3615cec5b2365e85056ca519489822148d50b345096660c9c8b94e2461644d519dca72b49ba18d92e4a726eaa29c30d3d0945c8d3589348c35a8cfa97242234d649e5e4b9468f07718c8bb06a9358832859a45c8533546af) (k 7 13 0x4352b48c66d1ca396360ef69995c424cd9f87627a56870ee3591ea0a9e84a5c9c93248a225ce5a9993da0889266774fd1191c9c4d5ba50d534a632a08738d88fbd88cc4c4346ede465464fd134bc8f9384be664cd46a1d04b0a871957c5c898a2d04b58d9535cef6193504e73f0e637a72670e72f23e662046b2826e97c9fc6c89a5c9fd3c0a6a78ee448c64f3992f2f23e4ea7)))))
(br 79
(br 85 (br 136 (k 6 11 0x438b64b9470707725ca749d9a9ac3c66a5e5185328d0ec70c76689e31a864190e51abc5398e8390e9b06ecce0e5398e4bd4fb79934ce4f13) (br 148 (k 5 8 0x9d94e4da4f0f2bc84a5e93a26c70dd2e91943d023750faca6b17) (br 154 (br 70 (k 4 8 0xfb2745c9728d0f2bc9b) (br 76 (k 5 9 0x4bc794851342493a7283ae436a7a3e93aaf17244ca357a0413d8e57a1e9b) (br 52 (k 4 7 0x14d1427d274dd0c741e4641e326ea1e81) (k 7 15 0x6e9bc93a1e270a33e8656894e43cdd3a8c743c9721f4d48cdd37863c1d2743c4e811ba24456b450929d0215232969ba51509a08938db3f5352341cdd408b49e8813e8c13695a49ca325ca96e8e4268793393610c3594d1320d02450af408fa48a2613c975ca1251054903274892743a125c9365d)))) (k 7 14 0xaf11766a464d850b34a357907083cce5e41f06b990c20f5599a7e6894c31d074f4a75318e8da674315ea310757a3651a0d03411ba91897a1293b1d0715e4dc3c5797319136ddac87d26cb92bc579ac4d9e457a8e8299)))) (k 7 14 0x13d1e4a12468c8a2cbd3da093f48d4d9a9555a54148e52285230910f9da2ea68a7c3d2d46652284ea15a628fe379023ea5c9127532b90ce1e4a16397631c67244bb9ea6c1023aa22833589eaf1ba1e4d112e6e8755364681a091943c4f53f87a3f232cc274ad20d023c88323552dd94894a349d2329134491aa622cd))
(br 76
(br 91 (br 87 (k 5 7 0x9741c1ae0f3309fcbc4f35c8c4ba0e9992b91c844ba4687) (br 77 (k 4 5 0x9e97c9ec1c0f3276390edd) (br 92 (k 6 14 0x25d07156aaa1e426468cb0650519ba923b386550519ac9742e89d8c9042f87d434ad4b8fe4e9acaa9428c9354ee5b210fe0612992635967231cd1924b2d4b90687) (k 7 11 0x1674110d97c8c83a7e59a472d2470f10d569a25acf5210973445698aa120e4648ca7dcd4141d6a5cc332cc298fe359672320dba4fc8f12e41c7c919672f4f65a87159145658ca1e59d2fa0894a830f2855546566a68ad1194ae7ec743d1f48431d999aacaa6cbe4649c87a4f5913f2a6825069a43e525bdb7a2cbc556524be9a4bd4fa092731cbe43cf5bb09)))) (br 99 (k 6 13 0x1e53d4849e97c93a4249c7f194f2911092e8f27d28c45cf21fd0f9389e49e429b146af12f4fdba57888a9b3f59d2741d2f91848e869ca233f41d174bcaf4a63206f5de6aa6cfd2715e3ecbe5b13) (k 7 13 0x398be3ea5d870629849695b991ed2eb91732705991f09247274ba449b14328c18ab951c3d2744d2f172465194544d4f43e8e07695d1cae48d134b81de5f234cd2111191c4e4e21f434cc60a8d138babc9392d4652789889a4f2d22651a67191469ed052357c1c4fe824bebeaaa5a3ca1e90919314dd8487f4da26a7)))
(br 73
(br 91 (br 136 (k 5 8 0x790cc91a5a870fa4664a3c94e29d5247cc768b349b) (br 70 (k 5 8 0x12f48425d0229d1f688b325cceac28c842dd54b349b) (k 7 14 0x28b2f1e53d12e54a5e9cae44b8f69ea472726c2f87d4b8f66eb34a08c791a1e9687f1ccc725a975c8754d9232cd4d84cd43352e2f9ba335173d8972b8ab20c972d4dd3a85aa04a912eb91088317cb32d4dd16891374b52b4a92e472244ad334d12e4a2106b911f918be1f4612d52e6ea04ba24eb3144652ac9721e63a3f2324a8b9a24dc644cc87b35524db74d329))) (k 7 11 0x1419fa272925335235270815c91753c54902cd1030907d31502b94bc3c4b89aa5e47cb44bd064e4261ea714121d024d92993a2613c6f4bd4526ca6a5f0943e6a1fd0f142cd26c29e7e938d197c4e22c70a329c9731e264fd2f31ca091a7f9383fa057307))
(br 70
(br 91 (k 7 15 0x99a472f59c4d5b250511a4a72948d1374b5aca1d2123e8790f21e91c864e25d0e9b20e5992e21e3faaca18e62b8fe9724a8b8c29d4083a90f47d554b652b2d84a0acb3949487a46505bb4d24a53a823ec45522472946c3fa1eab24487a5239acc9b0ce5da36a768b341cd2325d0e5490f2532d465231c59aaf) (k 6 15 0x8d9464ba833f57c7719a2f1472f123438b53454d4ce26669fc4b859c9d133f83f92f2797a9c89a4e53c5c45c339a250a9d9a4dc3c8f094ad517899171dd0e252612827d45d9a2d546af))
(br 136
(br 91 (k 6 10 0x5931e4629cd16ea5a871651147593a6c4ba0e9990691831e4f2325d0eaf0ab3753a4b892c8c970f3414b4228973ac652224a97549a2cd) (k 7 14 0xb33042cd0e4d99add2565152da392e505331372393abc4cc99dbc9b43848cb33f8be873352f939132cd234b89751889a4f2d5554148d5f070689fd0e48c871cc699789721c5f16a37a5e53a4468a46698984ce7e83c4d3649d5e2323c9841e4c2a11225092e6f25a93c944647548a9c375194e936d166b1c24a970631bc75489a250a9c83668cd28d5e0fa6290250b35370f))
(br 148
(br 52 (k 7 15 0x25d6745d2725e8ba4eaf22657891669a262982c721e43e7e2449d598b92a4910b387ab52e42495d3c849a32747e4627459a464bb34af26e320faa910945c614ed274d5023ea748f3449b6eadc40a4653d1747e322ddba87) (br 91 (br 46 (k 5 8 0xcd2149d314b92a4879068c96a2d52e27b0f47e4626dba81) (br 40 (k 5 11 0x16653a1257a449d043c24cd4e91edd15e48ad44e94ead1665692e4eae4d1) (br 28 (k 5 10 0x30ae4711e45995e91043a046b4bad430ab443c973759a43a7a90a6ca71225390aa9) (k 7 15 0x286a9906c2aee974d4b2cfc8789796d3455a325f13f93a9e3361e8fc8c438fa4d89766b749fa3211e8caac6f59a461bc238deb3879065a884aa485244c52d52e344b56e9d417d66a74b913a53ab4b5409a223d52211228caaa968832ce1e5a8424cd4e9064d91e812a5ba2d)))) (k 7 15 0x43cc76cc25e1e1ee828c9ba31c4bc3d2714eddbea0428d2e6e90fa6e842041d87a3215a81344c16ed648792d5d64f350af44d8e2bd0f93c8c505193762e25e1e49d0f538cd2d4dd2b4c53058e3921e376b23766a24e89b1c8f2bca71124b9070f4092753d0f9191424e87a5d4d3433f17256a245394647b750243c48abcc73790f4652d3766a31d2791944a090225e2e25c59a9e1e4249b102cd44d8e5d)))
(br 64
(br 166 (k 6 12 0x41d1f09b2bd235bc3d2d2265396edd0af23e2eb3a1e53909638af26e0e31d07d98c741e460ad2861253d732f1524e92e274c52a5bacd29e84cf56f41) (br 172 (k 7 13 0x2b683c649fc3cdd27e839ba668834cd0e375073350fc1d042e6e32327a49d07919614954f12f074be32247274edba2bb3f49d2387893a3254d834ce3658d339792f3dcfc49ea6a19469712b5798e93b0723091c9ccd97a86dd1339395e5cc1e82ab) (br 178 (k 6 14 0x424b93348c8f66ea1f7310e90f0c41ee7b31ba87e8d930cda0d8d4354c424cd3a9093350f23107918d129d5d969638c9ba8790f29d17212c727e91c9c93c1e82ab) (br 184 (k 6 9 0x2bc9b49c2a55e63b35090d9b68ad2a5793e90f41cad5c8ada296d574ad84cd423d728488cabcb94265e9e89d2a59a1f4b91b29b25e90c266ab7) (br 190 (k 6 9 0xb50cda0a5c66a6add06ecbe76b3a42669ed231bd4660e9690753e4649d3b6ea1e2aa47a5d2724f2314e63b744dc1e82ab) (br 196 (k 7 11 0x49d3b24e84cbc919bacd22e9dcd46394e8392f4f4a3424cd3a9091ac97a1d6727e68b348a335092e86926c2d4d1b6abc54936899f48995e4292e9392d37552911074967a9695ab912f91955adc266aab) (br 85 (k 7 14 0x21cc73750729c358f243ace4fc9724f233759a4520e6e93949646750cd28f1ed9a8e426465d0dcb336d57672424adc5d2f1a989a8a5ca77078c9274be5a41e828790744d2754e4645d27584ad4edbb351063766624e84cbd7559c8798ecd28f5a2a4a7464ba27b1950483c8c97cb50f3766ba1) (k 6 11 0x33466b8a2e9093766a870c18ea734cd439790f9e99a9acec9799a25d073766a3344ba0e6ecd7724bccd2666ecd74317))))))))
(br 67 (k 5 9 0x41d5b4fc63a0e1a327424b95bc8c4ea7a97ac65bc645396f2d16edd) (br 91 (k 5 9 0x29a9ec247d2e4164f29b2bc2e67a6b22e536122843ca757210c7320d5f2f) (k 6 15 0x3f92e47cbd0908f448f2ac95284cf4691f53b26cb9063c8d0f4652d9794d4f6b2af15e5ca8c49d8e83a5a53a2e2bc57a5ca758e32112c723dbb13)))))))))))))
(br 137
(br 106 (k 6 10 0xaf2929aa224d9274cd5737132bcad29bad44fd4b5166a2ad4b5167a9b8991bc932f457aacb59996145d5b5553d58d6597c645e4d190a9723) (br 88 (k 6 13 0x4f53349c9ca8a5ae7a9acdc538819bd5445895a734d60c7537939538932e5112bd3215b33344a755cb411659dad432313e53a2e9713a9e97ab5) (br 82 (k 6 10 0x8b2ec93374334bb24d431948c4de2e970994993eb52668b89129d2b12295dfc28502b98d647379770d6539bc5ec5d3f3f896aaa6ecccb519ad12e717978a12555eab) (br 94 (k 6 13 0x4bc9cae2b5a929aa22a1132539165d99a518a74bd2f2d2f24feba4d4abdf62e99c645095e2dea1aead72308b45d5a6287f4bccd53aac45e326c8694c92155499364fadd07d508ab4895eb5) (br 136 (k 6 13 0x284ad12baca8b3f0de2b9fd2f14e9f15a50a443793e488fe5f1834ac9199aba27da26915a5989cd352f9994e2549d68b345fe665396a3f93e9b1a2609365a98aaf) (br 166 (k 4 7 0x256b6949aca8a4895e99) (k 6 15 0x4995ec1174a3214998a1b78a1515599f8fe4f83ecbc3b9bc6e1dc82284be5b496cac653485f1fd2324d3624c854895e9915e1455698a5acb4930faa12be6a81)))))))
(br 102 (k 6 12 0x45d1149d422e56349c979689cc953334646b10a191b5428cd549d429baf43552320493a66a550893c9523888a52c4d15794d2953949e5a5eaac5156d5594a6a852a84ab5ec64446b23c9118c912dd) (br 92 (k 5 12 0x1e89a4ea829392549d411f49d5ba844b892a5d620a54ba6ab193cb450c8c4cae31913650af4b5) (br 87 (k 5 8 0x48cb12dc9b28c9398228c91c9d424b5a2ab4644a899275625597ab5) (br 77 (k 6 12 0x1214cca4a7227b2337643271564cd7b4b1aa9517f254fe1e51f771565ea7a90db4939aa5ed8c48c9793899a7c7f0fea5559276ad64a3) (k 7 15 0x27a969aa5ba8451a5cb5146dd1774e54997b66cfb1eafa7e0f8fe284a763d7767c7f57cbeab09396a462f468a945eb06b89ad6a3d8b7284a5354b5599762f5ba28468942891e4992cc3fade9f8d11428897b3397a95562ac559ac7b2ecbe294569662b4d152aac9706348d565b976dd348409320f35f4fc59cbc6b1fd4aab0b35596a1d54ab1354e62645bd3f2672f17d56a526e9196ad52f4fb27)))))))))
  · exact (br 135
(br 103
(br 145
(br 141
(br 101 (k 6 10 0x484bf16e55d433162e1469b3ecc44855752d5f9dab2b1a944bd52af98ac3a2e5bc24a3b0e8baae4bd8a5febe56686c3) (br 161 (k 6 11 0x11755ccba5cb74dcc56d16e2cd4d0ae4b96f3d1a3214dcec9d89dd06925fd21acb342433b4d8b352949669ac495174ecababe98d65365654a77) (k 7 12 0x282a9a969fa775769c5567688a529293b98a7b17092cc56655c4ef0ed3b2eab98eb3848b724ab366898adc7755cc71498495921e76bf4ddcc638aecf52552d214d9315245b696c1d052f848b757d6d5296f25d4b424d1ac8bfc5c4d9a75721c4ba2e569ab09212a55657e22e5668292a129b0faa334c928c784acd9b5b)))
(br 106
(br 101 (br 137 (k 4 4 0x52d4328747296b5a8727) (k 7 15 0x7117eb70a52d5b224912948a5348a33ecc4b385e2386d5f8bf1b882258bf244aa2f8d214a59d9c5f11cfb270e2af8c64ecfe5ba4f0925e19d1725d1a17e4fa5ce225cfe17f314f54393b0c468b688ea19c4631fc4b957272dcd645d46af)) (k 7 14 0x18669cac7728e2b98e34cab93c4c4ed46899871f13e22d3b9393b4455618690a35352dd4624c8b27cb169a26bf1063ba268f8a344cc34948b5fa545f946698d347d5e66a4e2f452a64b589a848fa865798693a2644556d129614b2ae6a3f9a7673386e4ed090e6af3b8c358eae2973528d432ac63116d3638ada972f1323c9126cd0c546b69dd5e4e425273356eb3))
(br 99
(k 7 13 0x419a652986294c3598b730511495361874d8fcc45989f4d8a1a6cb334d87590a34d9296296ecd1665ba561de5f0905f34e862825e94b336226096f434dc9c618c34255a3145698668a6cc1a18598ee5358b2b2ae5f13)
(br 134
(br 148 (k 5 8 0x9da4eb722e566aebab2c5d662c0ab2156ad32e1289d34a3aaaa9a569fa8325) (k 7 14 0x2929ecbc9dd5c90d0d2522e98986136ad1e4d923ea9266125ad5d2ce65c2626264952fca1374c53a8c34c50944d034d13250d6e5698230cd12d509978bf2b2cb22c9326cb3ab84bb0cb4c5c2df0626cb3abc269aa5066a263ca8d592a6864c94334cbf2cc84d356e2ccc39798292ac497ab2a18a929579565492c4799893d32cbf5656b55e7617eadacf4d17ecb2af2f8492f4959b41))
(br 148
(br 146 (k 6 10 0x1674745d571679a9a75927b8117e59ab2c0b345691f5cd3634cc32ad7e55cb72ad662fd5f65cc456e8ea99563155757e969fa6a4fe5628cbf2dd9709) (br 136 (k 5 9 0x14b0c3a6abab2cc42fe2ecd1a65babf5915b32cc9d96929692da3c9cac99aa5a5b3b) (k 7 15 0x1271dd172124392ea3a2e2bf6751d1722f35315960cbb390ea3c4d81565094c91722ea398acb51d342bab7cc581564994269ab708fb0d13a6b0430d1798b0284ab214b9a98a57cc55f2638158c59d7e90c9d3b2bf5965866b773149d3b5656e49ccd2ce8fb0d8357)))
(br 85 (br 169 (k 4 8 0x44d2f2fca32dcc121289d3525) (br 197 (k 6 10 0x45c3386ea38af5b868d976765d2b4bcbc8b96e44ccb5e4b3cb8ad2bccb28cbe2dd17bfd0c659b298a12669632505b58e2ea39672fe4e2fd273356f11) (br 204 (k 5 10 0x2654a50e82bab2c50e8246adcc11416592a5f94259cbd250cdb1927336fb11) (br 211 (k 5 10 0xb3a57312636d564cd12e6695f7d4252716bb3b0ea3a4f13) (br 218 (k 5 11 0x5298666ab4b394156686bfaeacb2dc4c962c112e9396f2f19b25127336fb11) (k 7 14 0x5face59e274d22695cbcb396e6696593d0c66c946192bb199a50e9b112cea095919a51d04b122735a18969b2ad22684b2c61b04a0a12b7a68a3c4c5f967272dccd4265e22e4bb0cb72bc5f966cd49e224264b7d0a5b2d934bece5ed4bbf95bbaa56b59134ecb398b2733686424cd928772fccd5362215a629665bd34898b19399b4319a84cbc66c4484c96fbc3)))))) (k 5 8 0x59d1724f4322cb729645cbc84c94978792259aac91f84a4e4bc9b50e2681)))))))
(br 136
(br 141
(br 102 (k 7 15 0x7156d7515c1f55234b121f692ac95d8c879625494646e152b326c8a464a929d0450e82b59bca4a523c8e28c919508a3608d31ec93256a32cd52a718a4d952349193889b14aa9354f226c62afd0226d6260b0c50ca1d34f2564d2a2b125155d535b9625524ae5317) (br 97 (k 6 8 0x12f52cbd89b69a33372c6a3b2c62a3269c7c34e9a968d3accaca2931257064ad31ac98f47d3745e9743) (k 7 15 0x29aaed644993759d2c4a4815e9ba50e9a60d439694d5b52da2a9432ca3b19a65754d4b6761634111fb5a76a716228d7eacc5d365358d5b4dd162bd4b49628cd317ea595faca6caa2b45d3752d22ea0a6cbe15a6ec5c26d4556a5b41349bf62cd52ee565758ba6ce62ab4b2552f3e8a314e45a829b4384d94659adca950d4b31)))
(br 105
(k 7 14 0x55986b12bc98945565629b13655a8c122b35593728a3f8b2812ad36cd252559aa1528aa8c54ac4bf0d5ae8c2c0a2b596195e24450a6ca4a1cb12fe4e13649a32429465baaca0a9abba2f37232d51868ba4b2966cac9895949e8625aa2d052566d6c94a8a6a855c7b58a6c53b0caf1368728c4da92bfac8bdb0cafc194d16661a2e7328461a2ecfa7c379868bded9b3b)
(br 101
(br 149 (k 5 8 0x4bcac9675dec6c309497f599da6caf14d949ab312de6a97f27) (br 161 (k 6 12 0x514d54c42acd55156b93a3e9fa6a49e634b117a2ab2989599da8ca29aa4fd5615a5eb54abd28d52ad672f) (br 173 (k 4 6 0x97cec246965fc9ca59469b146af) (k 7 15 0x24e2b4bf98d9d7fa5b0c4bc68d454c6974759d878b25e1aa55e8d2f0a53cece9651acc276a2a4f8b1612fe4f675fe97932624bd4747d676195957e0c5fd2759d86c183bac255d2d677b12f9d931296aca5a97cee525344c6baa6a4b4ba285eb0ca56adccc1ab2979274c494afa5368a49dab7347c61acf7fa5dacaca5e5c4d5584ab514af8ab939e46a8ae47d3f4ba8c9fcbe9763))))
(br 149 (br 89 (k 5 10 0x13b1431ee4e3b94e4eccd4bd6eab0c355cdc4b66230d252859a57cb75de4ec71865299ad5) (br 81 (k 5 13 0x334bf0c74dcd631531539374d97e23e5fcd4c5466ee66943546b231cd52aeda354899d96ac3) (k 7 13 0x57de5375345b8a697831d0517494a76692f9dd8c349aa97a4c538b14d94a57a7645ca74959a3353b17a9b43099578c52fcfe4ed598c93b9792762d815dd3b2a2a6d666e2b4c52fd6749c6725c33a76a75594926b4d1498cd653b9493123e98cd4569a253c9d19137ac90e66a96bba6d8e19aa7254d12fdaac3))) (br 165 (br 161 (k 7 15 0x5153735431c3cc5d67539ec3654e62952ab22c6e8ad3448bacea73d91c514ab93aae4c6ce495411c5190e32f4d54d4c54e18e2bab4a79b9ac92a6a98a5e5f0ab1ccd593a4a9a88998b362ad374965eb32d6a6a8292c7c28e6e494b8c9db323e92e9d9b6384cb1c97558a2c9e2e9b) (k 6 14 0x4f9168b8d559dccab136346a4b262b0fd2f28d3e1397d5554dbd8a364d2f8b92f59cdc49d164f9671f)) (br 177 (k 5 11 0xaccdd1f2f6ae8b09ab274ec639ab314deb262d7b18ebddad3b45d9a45c55a9cb397acf43) (br 181 (k 6 11 0x63d375fc9b13ebfa9d1f19763a4e2b4c59b8c718d8f1aa399ad3b2ac3ca76a353a3e5eca322d3743) (k 7 15 0x1669bb3618cc5538e645946ab2aeb7a6cac99a157a1c5ca1a7d4e4d85fce6d59174359859e0cb7a332f5657f5fa3f3b05333706bfa5eac88b2acb3127aca6255b1cd527698cdcaca6e877b0a3b4e8ba5ec735537bda8acda3e538cd5ed362872f14e8fa04accdc97ab3293567773))))))))
(br 139
(br 105
(k 7 13 0xb7556b2435559ecee6f4d13b5f94ed5494a9a7eb58ba49829f164dcec5653661d94565362dceebd3666e4ed0924b37b9c6c578c32bc58b344ee6257adc99a68a0b364a4f4cd19aa1186bf6a94528aa0cc4c38dcac5397e30c539425fb5461a4f2595d9c5ad5e1b2c32bd4e22e6e276a2abd2730d062bccd3b84d48d3ca3254ab41e53f56a64b093b9ba1a63a8c3167666a8a98c6d3743)
(br 101
(br 161 (br 87 (k 5 8 0x14526a9ea4f4b564a29ab2128a38945908672f0ab4367698a8aa3) (br 147 (k 4 7 0x36490b4abcd6455d042949190b54bd) (k 7 15 0x18b23290af2b4a9a0bd2f2372126b4dacb0c28d869b0b7465359eab218639e4c61e046121515908a6da5215165e629794bd593e8ab514d52431b3152228c8da8a8ac85373b0d9224c36aa36a28c7b4b3d4bd21c598b31))) (br 141 (k 5 9 0x97a96ac93131677730575496d4d98aa32da25f8b5498a17ea94a48d3152b4befec3) (k 7 14 0x4a52f4d68ac30d6af2c297c25270a99eae2629aab0a8a24ab0b0e4f6709ea5f2725f0994ade2ce22caf39c9dab73109242a526d46c99864c4af0c19acc590afe9895997b0c1acc590e4f1625e51b550db9cec4a52f849255ce4e2638364d739dd6c57853696ac9e4174e2a6cbc20d2e45afd86c9861b550d4a6e6435292ad26504bd3542068a8697a949c4d1ae6c9d344d96d472b)))
(br 141 (br 97 (k 4 7 0x24c6e98abd3646ccad371369b8d95498abf) (k 7 15 0x5496e62afd3750c84a7650ce65ea9c5cd43acaf23c8a1548bd949595053728cb99cc5097a62d0e622569ba8c4dd47731cd53848a1a2833521c59214c98b430c551aa6bf9da6c8494a277431cc6354c518e6a9c25454da2c5f8a28a2ca5254c6c75b29ca2aa6d9cac98a7773133434da4c26d3729cc6398bf17d37518a129e861ccee2576513343499371326698b439d9b2ab)) (br 149 (k 7 14 0x25ea6d943349b5094f4326293a12832cb531425f8becfa8c58cc6419dc58c9b49eca930b52fd4a9389ecbe12669373b09b318c54194649abc93a628495ed9132609aa17ea325252ab525304c749852a9cad2d4dd20cbf3557a29c83578dd20cd5305b2c3) (k 6 14 0xf63594a318f2559a26e98a494d50d6af28cbda4a6094a56a4c3569652af54f4313b16d4e314dd22d7a29cdd6ccdc28c28e6e63af493a1a6c6290d5855aab9aabf)))))
(br 151
(br 137
(br 132
(k 7 14 0x18a46c3b31d669914a9a929294bd4d526ad24ed50b335676314a9a7652ace367324e9aa8e4a54546d267b14a9a92733485499aa830c54c94d4a55a4ecaf6aaac2ccdd315324ecbd56927515aac30c54d74a46726465351cc4c9426893f024d50a5349acfd51515524659aa3166868c3dbd4e29c57b385e9fca9464c518aa6a8b354ba4ecb)
(br 104 (k 6 10 0x1ad2b46c968879d95ea31629a9ec9589751a0c3551b0d63ea1a5bd290d3151b9b92d366c6ab1aaa3ab29aacc354e217886e94b6156a2cd4d54a6c64377651ca749d66cb) (br 97 (br 181 (k 5 11 0x2d4ab0932bd1a55a9c9d95649ef64ef26832549399a41b7455a36c5146bf146cb) (br 195 (k 4 7 0x2a663c6c6b5ec9b966bdceccb) (br 216 (k 5 11 0x5ed1b4ec4554e9387f16d2ecb0a720c952ccc54c8bf519826a8a7376a6a5cbdc9d9795) (br 223 (k 4 9 0xafd3a6aa76dc872373731d27) (k 7 15 0x364af07f16d2e1b82d93d4e5ce4e49cc659b2d7b2dea9abf2b2a6a3c6c544a59bcec524bd364d5958af558bd4b4d98d8b32fa52ab337343779d98b46cb314627a9cbdc9c38a9a9765e544dd7719c8729cc74089749cc7528972c2a749cc74992b2accb9a8dda3659b2e8fcd))))) (br 90 (k 7 14 0x24ca32accb0e64ba4e54a9c518e6418f65596306d96530871f4af498af658dc314a355af61aa63acca324ca98d94704f28ca759acf6f2a459af72765e1c2c54e9398e2ae6e2ad270931fd66dba7e3bb2f0fbf2525e96228acb4ae6a465abb1166204bd1b28cb550d4a5962ce3695891153634dc3e92254acd57a30e6548a949d262b4af315561c56349d976b) (k 7 12 0x46c316369aa8c21abf3995ecb1826691a62aac2accd21caf538a7398f62ad061c45fe9563658a132c59cc73999a57a9c4ad4e870cd5394d476b2362859631556096a71cc7b146832acd28e2b1b2ed67d)))))
(br 141
(br 97 (k 5 9 0x24cd95397f2b23262cdc4ad4ec3aeeaba8e256bd966e3a9d875defecb) (br 102 (k 5 7 0x51afc4ad46a74dc296e655919316123e8b1d6caccdc5ecae82b3) (br 132 (k 7 15 0x256a70e6b1afc2ca48cec1dd19469ba730e6bf18eaba6e8710e54cad6e08d54cbf39a56b735439c64c7528a9d6e8eb308552ca965d66ada4c9594e5fa6ea4a76ab0a524cb354a322f58a0e7730e6b327b634ad6ecb) (k 5 9 0x58cb765853e1cd15dd6bb983456e8cacca39bcec2e6bfb2d37c38b3204acd8d83a0ad731))))
(br 101
(br 161 (k 7 11 0xb72a49752c6aa1aa28b751d734f7173107361ca928c9752cec5654a514916aa825ec9c3994665d2e28f0e2c698ab297b39315668e15951ec3af21a5952d313764ec326a465aa25cb751c6aa832735921534b31988151d46af) (br 149 (k 6 12 0x606124b096acb66cfa8a7d091b18dc5dd9f8497c2acd54354584cec4bae64996651a942053118b2928aacc34d50ecab4bb0c59946af) (br 173 (k 5 9 0x55d4749c117275dd4db98732dd6649d3fb19473b) (br 179 (k 0 0 0x0) (br 191 (k 6 15 0x424d153e9db75dc0dd2856f0908b5ba94af5988b28abddcf0e16673bb92e16777b18a5499473b1162cdc753ac6c3aeec3) (k 7 13 0x73d1946a5acc2dcb39de0c166a7a59164bb0c9d9576cd4761deca4a8a52776ac8d1424a721b871dd77122b7598c3a69454ed3128b096fc59b44535aab0a529fc96977319749c538eedda7f4bb9dac4c68e1a2a7598ee9fa4ebb861eaaa5c9d774fe7763))))))
(br 97 (br 157 (k 6 12 0xdd2f54e9f2b35325cb5ab2528a568559a9cdc8b26e4b8c51265e9b3972ad3753caca993e958f6459aabf00f3274c9cc494a4abac9574dca7175aa24e733548b2ac9ba4e55ab54a43453b5526b3) (k 7 13 0x2b597465413442bd4e2e61195ea735dacab22c45956b314a29d1514e5fa5c8ad5d8152441966c74989bc54a912a559ba62a5d5e0faa1a62a72b4c522cbf2cd7a424b312ed5305b32b0f655916358be4dd25598a7314ad1acbf17a6cc94d10a72ad295998a98c24639b2a4d06574b)) (k 7 15 0x1a2b70a2a9466adb598496a92a830d1a22d6125799ad521266b1c4dd779d82a6ca9da93415ae6216354c6e25b17653654914e86a7aa2cec5f8482a56ea4d0525668cbd0c9357aac5299a578be5f8d516f0d31d66a3)))))
(br 148
(br 137
(br 141 (br 99 (k 4 6 0x16a55b14a4a8e5ea5b190bda3a56d3) (br 163 (k 6 15 0x2aa99534d2b0adc96a9eaab492baa2961aad7c2b49f2fcb530c9b11ca78f8b5a497ad315f2aa61d26baa2c64576b690866d75635d692a28bf466aac523f53) (k 6 10 0x57c65936d9ab252d4d4f4ef7769ca5a7a872a6262a6a5aa2d7d3bcb859d7d538fa9c2cd8f68d7b9dac624d6bad92d5753d516a62b6b1cf4afd4eef87))) (br 106 (br 166 (k 4 7 0xb30a6a298255cd47f23ed3) (br 186 (k 5 9 0x49966659572718d2f498b0f3d5ab22d2cd48fb4d19) (k 7 15 0x4f53524e8c9562bcbd698a74a8ab0b19d97ad34657e68dac31b35b5af63f8aeb1a86dae4e8cb2c31b6b6866a8ca8caa99aa2a1a9ee9cd38ab34c952fcd1b5898b4335465461fd27465979d24e69a329a8af2f4c32aca3254d124e8cb2ed7931879da625750da395d2bb619a9879ee24519564992a5f96665abf7f))) (br 101 (k 7 15 0xcad255d565634f54b1668faef3b21a9eabb472cf2b16559c77a5aee2ab352f290b1eb2d164e958d2dde761a45390a9f26b671dcc5dde8f6b27aa5a76655812968e5dd6749caf8a32fd3e2fceeb3d1ed7892325a98251d4a2f298d2d4951d45b5dd4b5945b3dfcdf8a3e6d655ded6ae8a747d7759c59d1d8657c9b47e134d) (k 6 14 0xa35894aa721ad12fc1ec6728cab538a96188721b6b08fa6ed649956338f65194747f2aa715f51ca6439694b4da9eb0c4355e5ea3e55c255b4d))))
(br 141
(br 97 (k 6 10 0x16b19a4b8cd468cd2fd5224c812b58a2bb458c8c769c7c5fa42aca3ebb85fc64c55ee8e566becb0b3ab8cecb92e638a9a4d1f539972b) (br 102 (k 6 8 0x62a6c4d9a6773745198a2dda66ec7c37912588a9848a992acc5664a2a4c584afc2cee628cb31aa58b4e3e34cb1a8b6b54e56a7) (br 132 (k 7 13 0x162992a65723e54e565dd96b70cbd2d212fd26b59215b8b0c7e8e344b1d2b14558792fcb122cc74d8fe5751a6282cd2b4cb162bcf4bf54dec9d95b5f94e5d4bf4ed218f93d51656d313653a56559975f) (br 152 (br 82 (k 3 3 0x2d4a92835f) (br 67 (k 3 3 0x57c5fab6d3) (br 62 (k 1 1 0x13d) (k 6 15 0x31546b9926599a62c6bebba6c9ecec519a64b15fa5ab29e9543394e6397c2ccd3a0897929a44d96e4baee73)))) (k 5 7 0xc7967192d75f166136bfb98d15043154649a6d964863f3b)))))
(br 105 (k 6 11 0x6199b2b1575dd0998a4e57adc5ea3ec0ab2a295e2bd1f61a632517a49a3e2256f21495162bf2ce56424579672badb54a3a6a5b8a721a58afd21b585bcf4a990d6ad66af3b) (br 157 (k 7 15 0x5849588fa576b2d659a3f9328d7f6ab0c5cd63a594690ab2316aacf4a32c75948455a334bb092128caacf76230cb329651a7a5fdcdb3ce94715db0d2ca3292ada57212ba84a82ada573dc98b5d2ca326a96c8461a56b9cf7124f52152cbf5ac9e97eb729777bfb2c9e9aa1199eab290b66a314690a96d1acc5197eacd8d964ac263359ba56d51462c73d5f8bdaf38b2ce9690b2d8757) (br 169 (k 4 7 0x26ac31356196f594248cd14ab) (br 97 (k 7 15 0x84a4f675bd1f5fc62a8a2cec693ab34718a93893dcd3e31af659ddc2c36723eb0acf8b5fcf35f2d62ca65aaf6326fa3152b7dac65ad7b39a96b32cd5bd8cb62949516325ec65b14a2c674e62519cd8d1a424cab34d232d526aa0c94acace90b2ebf2b) (k 7 13 0xb1a8b4d584af52484a4e2eeb3cc4c7ad6bbacf092bd272969088318d7ea295f2bb18a2cf4bf12726ca5498e61e5272fed6a3d2ee6212a295ec52ae8fa7eb1ad6a3cd51951b2c234732ae4e5794a314a92ad9b84865956639ab092bc464b1929aacd16e659ab311ab9b28298d7e56b3)))))))
(br 137 (br 166 (k 4 6 0x98aba57587590a14c8f37908d5566309) (br 161 (k 6 11 0x7b32c46aaca5af64c6d6aed9cb3f1cb5af3a72f60e6cb1a6ab53e1c8c942569a337193454c094b214c8f2988c3575b2bc981296334711955a96c7) (br 176 (k 5 14 0x6555461e8e9da7a9f981aeaab896a479155b5abad9564b6afb19145366bb79) (br 191 (k 5 8 0x515534adab5ecb3b4ebbabf4b14552d5a3b9a25fdaccb) (k 7 15 0x14b212bcb767b11995a8c4654ec3ace93a8ecb17356afab6a3eaea5652d795b56354d5957555bb921de8acaf373187194ac8fab4a5a56a3b2cd18a844d2d5528eaab6579426636b28e8fb56c5af65e6969592b32cc3ababbced5f49c5c6cebcd2cbcabb4747caed56d79315d5b6969eb0652e8eac855e9ca3a98bed2d6f49d1f58d3b574a5a4eb1acf594acb3a3ebc8d18ad4c93ac6aed56d789))))) (br 105 (k 5 10 0x109142599275fced1f0b12fd3d5dd5f318a12c4ad2fed630cf32b0b15798743) (k 7 13 0x43c2451abc84a7aa6a9498a126c95eab04c6aeb5c84a39b9375fd7e2a6bf2cd218f8bf2ccd1958bf344a72cc579b25ecae9615b2128c8947c7914eb334686c3232989615656b9394d4f5319093d494ab51455e76a2a1257c66962c2a6c84bf8f9314ed2712e45946c3244af9585656d5156729b5f4ba8ec32b290a7b3b276a2946af4c686cb))))))))
(br 136
(br 97
(br 95 (k 6 10 0x3751529a6e92b91aaa8ad645254d999178d94945c8da664cca7b5a474d95cc491a572729a55495c7c8ab173e18b5363d7bc192b4553753555accec5895a6aa9a46e6345) (br 143 (k 4 4 0x9de0c95a4f672764d97acd) (k 7 15 0x334873144dd464399a8f0a34deb2669629b09f9da6645e3615a4c9b26a9a359156b1336864c4dd2869dc5716a706b5390e4daea28a55a9d637f1364f96e50c4394658b073b53dcc50d1e1ba2b6631b262ab53d9c28dba1acaf1fd5a6293622a9399aad3151e162ad23d6e334b108613a2eaf1baa6e3ca6d4c4554daccec9da32933654f2b)))
(br 77 (k 6 14 0xb307ba9a5649a468b88d98f2345e62bf2bc196b54cc8b45c65d657f3b28c0fb19508e240952cd24624ea2d6493a8b753353e3350e27c931275a9ed7e1134553ac423d9a5787b264af21ca75898eab) (br 102 (br 94 (k 4 9 0x7d1fc71152bf23c810b247a843e94238accb1) (br 106 (k 4 8 0x92a84b1204496b2a29e4a29a45395a58ca519) (br 85 (k 5 8 0x2cc911028f102ad0b348d1a5195ad129c5395eb1) (br 79 (k 4 6 0x53a445391ad12a48f88db45255994eb1) (k 6 15 0xd1284a28fea70ad2fd3a4190a4391e4695e5184953ab328ca7488a75888d23cad68824d964795a9b97e7b08d3993a18c87134a747acd52b7))))) (br 87 (k 6 9 0x68942628d14194eb10c5514a7589ac2b50ac091221676a293b8aa8c1f8ce3d86c9229d284b1252ad6a88b9ed2b07349d595aa668bced7abf) (k 7 15 0x2c4bf1622e8d63c89fa82a6acf1748d2b5f9cc28ebf31d7a558bf5b9845f946589562fcb15baa42dcdd16e87ac97a2475b32c4ceb6cd899d6e4665adc8bcac2466695a46d55f87b0f52b29296a6295a669ba875b2ad632715b2dd3150e4f4516f5e9626a8589bb5d556b21aabf1815657ebd28a55515516b2b19386a8a62dc9313ab693afca3c1cec2dcd5439467d)))))
(br 106
(br 139
(k 7 13 0x5794283106b915e5bcac5ae6662d4f91933458cd1b309514c38d89e9fdab60cb9d1c6693daea4e8acce7622a5bccc5795afc42ade66885364a14491b0895c9b36b112632675515e99ca49a97e621b31b5145fa433b142a3b34af9f866dac634fe2aa72422fd214ed45579214564e28e121e4a74a5094644f94e89668a3334bf2dd72cb)
(br 145 (br 95 (k 7 14 0x6b22c92a7a909d418657ab8af3b933a38cd1ccc35b8af44d8f4d061488e632d5793a2666986578932551f2d4af5c8af58ca410a9149d1316eb9336b66183dadcc72986330cd251c772dd333f847946499ed5ebd11b5ba8e93861abeaf3b) (br 92 (k 6 10 0xc34799c53d1e59d1c55eced1aa65995f2708f1cd5e258ae254579425ea3d56499dc57aae2b88a90a8f24cee7f0a122d968f86694656254a128d66b7) (k 7 14 0x3b99350c5088f6b63c4c6b06f28c9f11e26958ee3f8d68909957a3e335428f18e589865ba5448a7623c9393a123f850a453e5b88f8fea385642a2a93c4ca30eec7ace6b5784fa44a12259acb13e3651f23c7f27cb7848aba7d272dd9a27a994ad5eb3))) (br 157 (k 7 12 0x90d5c576c298a7aa2d1cb493db0d64ada624cd66b70b759858d66629fc6c17e36d6eaa86a7e2d25aa835d15789ab365556636b0af4cec2ab889c7d3d4ac8f94259c869a5756354521142aad354325690d5e6247cb1564a7a632144e7e2ccceaf298dac619722e4b15b95f438aa4f35) (br 160 (k 5 8 0xb5cc54f30d2b1278faaf534cc5ca125795923f4f50e2a4ad5598a7f35) (br 163 (k 6 12 0x30cb3424909629ecc44f54f46561535562e5315dd4db596b5e51953c9f65c4c4662a9fccc49e2a9fd4c84a9e61865a44732bc57a1c57aacc38991332c9be3cb7a4f73998b34fea729) (br 154 (k 6 15 0xcb22cb58c72cc571225ca12a7a19139f9154fe6e93927999316bda164cb35358f959132cd374aeeeab22a454b3a195f4f5152ce56b7156a2a4e4894d84d4c47d5a5f83662b2b17c895392b50e62c3) (k 6 9 0x4cc57aac4f974870af55dac55a4c49d268fd4c24e9a2fd5929cb998b0c5399638a664cd7232cf62e566b7)))))))
(br 97 (br 148 (k 6 12 0x2b656932dc55d539592b5ec6d330a32de5655abc334a92bc9faba8e4ad8e8b857cad8b47d6e55caf47e4a14c0fe8fa7a13a362c63a6e3723) (br 154 (k 5 8 0x50c50eaf2329a98aae218f647cabafe46b715747e4698a4f25) (br 157 (k 5 10 0x5194e3dd0ca1c8c3768691a6428d7e53a471b04e9b2a76ea565f8f68aa46b7) (k 7 15 0x4ac7b2b49b46c8da644c956af0dd4cb644c84d56af413695a3e8997ebd569620fe4f95ead4c8adab85c95a4257e8faf4992c64a23e991254b57e8fac56e12d47a644798ebd2c421d175e962bf8dc8c55cd9988f68a92b47cbf55c96aae6ca3f2518b4ad7eb70c72a69e23cc7a1c6e4741)))) (br 88 (k 6 14 0xad46d3641a7caf10a2e55abf24aaba865095e998bf9d8af22ca197f3b8aa7e142abc6d334548acec8631699afd4310e4626ecd106af6e84890e830e693afcf6b7) (br 85 (k 5 10 0x12128ccd4dd2b1dc7f21caf1216594e3362a9f8862ca3368246b2e4632cf6b7) (k 7 13 0x12b26d2129e59ea69ba572509f1ec7128c5cab57e4254f63c6c5191b28e423f8ee5799b431464ad7e5954123519498bf3d8ce3b8de2131b27499ca5194fb2c2e4af6586695e6b242cb2fc849b234a6a3657a949733128865abc4ee82a9ae4cd8a84c97a438fb09196af11b94b35ba2ea99afc8308d2f507432464cc839d8e657b2cf6b7)))))))
(br 106
(br 139
(br 103
(br 95 (k 5 7 0x29cb127688d549dcc493c34519764fcf71f34217eea349221ed2b29f16a1) (br 80 (k 7 15 0x13f52ca5a6a48a434d18e5397a5add44d82799a5752d3f5194e5a8fa48e846394f8b0a6aba9e8e4a7a7a52d5a95a049ea572315a86a57110b3359c8816c97d5b4408fead33632af14e5e88146511578be2bc61348b12153648a0cb6a8a1362712cd206b40a46af2acad2f4fa99) (k 7 14 0x8113528c8157a3431cd93e94b2ee3e2bc7f2acd6991463ba441f5324696a6690a58927334a1aad22a716a5881f502a31e49f2c434a6439a453f56a0c5d98e4895652ccd5193e16d2b0a6ab53a24579b2515314a63e50c6cdac5790b2b4ecab53a544899a5885899aaf2acc7b58489f41e5a5234b19ca1294c7c46cc493c355a9b)))
(br 145 (k 7 15 0x23e5da6c7728c5da2c1f43eab532428ab488912ad364a9621f485204428869b24455a557223491255195f89b1ecab50abc90a7eb185f5687b2ad21508aba6e9fb2f7b6ad8b5acc5cec8b2ed7e7f23e2f9362bcb5508ad2ecab658954657e9f156a5a562393651c5747d961fc8b4ad7ec7) (br 152 (br 180 (k 6 12 0x4dd894ed4358d5f555572caaa93f9eadb47272a3ecc58ccda2a6e95a8e9daaaab8af27cbf5fe724eccd3667f11) (k 7 15 0x139272892445694ed92d6889336668eafa6abc8c76c9474d4a75ca84b1aae36529424b9111a2a8e9f88b2ecfebf27ebeb5050d368e4fe6ba52c6ae939a69575356b17281444a3a6a40a22af27ebf9128e234a117c89af95d63e1c5353b48545b594d9aa224d5654ee8f371452c533949358491114eb7dae723354d2d688ce5424d48929d7355)) (br 159 (k 7 13 0x14d435112773509e4f8fe378b9438cb13ea35f855a847563a243f8de4397e6394d434da5115740a225fe6a21c9aa7c6f659355586cb0e8ccd6765f2229aa8e0c25d93c5d88a3095c5d91d7e4d4bf2f847e6a32e8e5dabcee378a117cbdb16465699d976bf3f82673512d1150a1abf4388fd1c6f44493cd53e7b) (br 61 (k 6 13 0x1154286afc58a3e5e97609e3faaf1f272a28969aa84408df0d5fd345fa1c2531f1ac91569064d840967379ad1f5c97e4d4992e54207f9ca061aaf17e1429aad6bf21e9b77) (k 7 15 0xa5cd464652b4d142d99647c6b5790e4f9555a57f2143410e2fda69e29eafa9aa737828edeafa9cfe196a78f8a132c9d196569434d4f9115fd4d284cb07523542a31470d47d7e0be43d3d1f15f47d4e7f2d29f23e86afd27c989da8e88d550d2be4fd9caa863ce5298f8d686d370a50c27eaeaaa86a7ce41fdb332c5f9a4ab9cad694a6b4d13e5fd2ca6a330949eee89))))))
(br 145
(br 103 (k 7 14 0xaf132ab244a31622fa7c50c675aca34c962b326e59abe8fa9ea5a7e27e4e8919a2f51f4445f3355a8f13259a544853f9b8490745f63a4e11e9931c6f49c4c8ee638df6b1639ba8e93c25669b15a4697a2b4bd3495f47d4b2baa19473f49c93daca5a4f4f3e87d23c915aa849da6eada561bd365da4ebf) (br 99 (k 6 14 0x2baacd0d4910d5b52c3793e47b2e5fd1c4268f67196a586f30e8f5728f4f156bd936c1886a3a57371422ac631beba27cab5aa9f3f09f65af6ad91517c894d9871f) (k 7 13 0xd955c56c241bcab425b2c687dabd754f28e27cabad96251c6f0fcd6b513ec3056ce5154c89b32cad8496a4dcc6a798632e556cf7b136659775752ca7cfcbdc553e30c4aa7d1f1f0a39767b30c9f8485d9fc95466728a84fd6c84a9e61d1c618de432ee4e26ea3a770930d4f2734b4563e11f2ec7f3ba4eb515e7ebf)))
(br 136
(br 103 (k 6 11 0x95a4e5797aa124ead17d195195699a43542a70a78697a156a707fa4906a13e92747cbe10d44906a721c8f398a1578ad1f4bd48ad426f1b47d27568893654ec3) (k 7 12 0x47c93e6c448962f49395e63d750f470af2fe8e9bdac11657a7e4e13e37afe7e8f9ec32c53438c63da6621d1921a56a254e2fd3329e3e9bcec23d8350d6b98b2657ccd1b29cd767e51d272cd3f6395e9daac2fcaf47cc7112b4ab66224ebf2beb6c3))
(br 157 (k 6 13 0x167139a2d1c43a56485455ccc7d2d55a394fb3945586bf3521a90a8629a5fc554b0cf4c515b5ac32129b459aa373755c5859ea6cfca197759d472738757c90cde6b1f) (br 163 (br 154 (k 7 15 0xcf4fc9fd552b4dd4b4642cd8e27c63d6d155de4e264ad2c481365492f59e8fdf42fd1f198de3d987bf0b357a724c4b363a7e9ba3e47cb5a86a715a9b232b3679244c4b36393157a6e2d57e8f8bf4dd1f3d8af55855515310f6259027d0faa2a629b2459ea1156258ae4c4de4f9862bb6b4ad5b1428caba95d2d6367a7e4ae6e8fd9c166a6a1c6f30d7e1bcab30d8e8b) (k 5 8 0x13d6154998c9c5569aada6259b1c64555a6a62598f71f23eb9a925e99a5155529ececf)) (br 166 (k 5 10 0xa5942a2cde6acf19e15b3561b1d574fc33e6b1f) (br 154 (br 97 (k 4 7 0x12726e93abc93afc5dc7c57a628fa9cb9) (br 85 (k 5 6 0x5acc753c93a62af4fc245b2428a7244b15095ecf) (k 7 15 0x11f5854f4dd3f50c18c4b60d1f3387d26c91284285378318d1e4dd27424f65193f5dc631ed83c490960d5f53d1fbf91f4fd1929f4b9c84d977831ee86cf05ea7b3715ea4df4488fa53a84a487b46696ada8695d9ca2a7ad7a2aa4ab6a5a8695d7c4ac9b5085e91aa12b5432492bb3d3d9f6b))) (k 5 9 0x10a5e8992455ecf15ec315e2cd9e5f8bb5f186c7ab757186524af678bb3719f1f))))))))
(br 103
(br 141
(br 157 (k 6 10 0x13e264b529d66c7d1c4fd3c5a94e2eeb561cb129c4fb0e6e16a5894eb32bae1a7c5ae3e8e29ca2ad67f11) (br 136 (br 97 (k 6 15 0x56d4364c33334556eea5b662b4664af7ec99875e4be66b4e5ec6331d77c18a5df5bf2a456e4ccdb5cdcada971f19b47) (k 7 12 0x17749d471626c97651d271d493df6ba990bdae2a4cdc9bcad5b57d474cdac4fd6f57d4728f6b58855a5ab1c4859a575f5acae26ed398ea3dad3e4649f2c6eea7087a28822f4adaca6221d1f2f8bd2b4dd4b52221c56a7cfab5)) (k 6 12 0x62aab4f57c662499abd29eada862d56fc7849336d650ebf2d31eb5d24bb8de49c5ab1f1f1f1450cc498fb0247d9a42890b369347)))
(br 136
(br 150
(k 7 15 0x4e53110d5a8ab63d0c63ac34b2d6326d0dad95c79674528a555515172a29647a7d77538d951447946a73e8a59ec556d69da7d772c56a13bbdd35455555170c9daa3b7276b5e4c95c9c9d8cd59cc7b59a119b6bd1d2d87372f2539372c56aaed7c63ac24dc86de4c75a9795385ac34c7586bb3f)
(br 159
(br 83 (k 3 4 0xa5d0c8f276a3) (k 7 15 0xb7ac34d18eb0a8a24f0d585453ed74cbae68c91921a668e6bb62cab0a3a6aba9ad2c98ced5a4645e9768693ba29562ad8ea14d886ab2a2a8451555196284c94c56a32b0d0dba316a5cdd0d514a2a8d7f1705d94d4323ca34f8578e6ad434bd3d8a12fd62b5))
(br 147
(k 7 13 0x16655936ad284508fc4194e31cb53654515a646ca1428eadb5949ddb4e2b55d1f4dd6ec56e9d3214ec73650a5308bd14aba5ab6958619ad2b06b2d966abb58bb4acabd399c51536d49458c97756ec256cbb2acce45d715255d0da6cdb49bd150d569375550b430b529d3e28a9929cae18e99348a72b4cd61a3c2ccb11b68a13345ae84719c7d244af08f4fb1eb389e59a1d6a618ab434c7aaa2dd162e7b)
(br 165
(k 7 13 0x14d2528c955b496a6c95961d1916d569a44163c5c9ad1cb6ab6a6c7c5acb561c94d768e61d434ed355aebe47c4c55a66e1e6e29ab1a871f0a1ad7652dec32c55a284bf3169a2fd1966cdc8c97f3518b47d5a8c9366297eaaca62f45)
(br 168
(k 5 9 0x4342d5558ba325950d95cdc63c7c63a6f470bdacb1761c8bb0e6e8ca6b45)
(br 174
(k 5 8 0x51d434c4436865365631d454a68f3957c4ecbb1eca398e53a2e9f30e8b1f)
(br 177 (k 5 9 0x2862c54d95c5d472b2156cca9365a1a8e616ab372d64a415b39336cb375562f45) (br 143 (k 5 8 0xb53653731c167879d936add159f0c75a8aad0d3b5cd675862f7b) (br 175 (k 0 0 0x0) (br 163 (k 5 10 0x2d34d5b5874d44df269d942cf969a699ab6b0f45) (br 162 (k 6 15 0x1694ed35535312ca6199a14da1deda728c2fab0dbd81b296266dac28edfab2ceb0e4d878b8c3d956b59ccd5554d98cdd5b) (br 173 (k 0 0 0x0) (br 166 (k 5 15 0x5aef66194f3759c0535acfec0dee2e98946638c24c94f6f2fe30edeb3c8d3b) (k 4 8 0x17d43498d55432cf2326f2b4ed49))))))))))))))
(br 156
(br 139 (br 76 (k 6 10 0x39a32aad14a29465a9b2ab0ae4089eb6545486b25888fd169b370af958b62bd5607950dad4328d36c706b568bb26e3e4286ea6c90ab57b29) (br 66 (k 4 9 0x26e94a1a55a8c519fc2b6536916250b1cd9) (br 61 (k 5 7 0x15686a8494afc5091f588ab9a8a2c7e526c9293657aad) (br 56 (k 5 8 0x86ab4c52845098a1a4772855ac4ac46c98e1068131d46b0af4a1ad618aaf5197b29) (k 7 15 0x17a589b2364576b162948d95ed0c314b55094e56a768f93b47e9a31cab9a80faad2fe6e8131d7a3151f2f652a30b14d4bd5094e4a57e47d3526e63af529176436765097ab15694ca6a6a18f4d5f5294d63e3b854a8d7a6c974568c8afb45434c7a6847d0258ab66a1528fab65267))))) (br 154 (k 4 6 0x63cfd1f276968bda39815163e5164f29) (k 7 14 0x994fc0c36ca4299accdc8526ea315d3493e61962c723cbd84ca3cad5642ed328496a739b84ded6849869b52c9fcad8ebd2962c56530e6e8f95d9fd344095a19ca5936a350e3e49eca28c712d57a2a48133449d86309a65a1873751d273d851d463fc250a16a54c7cbd4b51e4dc16b099baf4854b45eb0296d3c2d64618e9bc7c7ca2abab3d1d332914da398f48c5190a56d3ca2d1e533b)))
(br 67 (k 0 0 0x0) (br 145 (br 86 (k 7 15 0x14b84986a31868f19b4c9625bd4b4b52747d865bd8751d274fc55b1e9e243278b96b4312761921a78fa8b8c75a89dc25214fd2da6e4c45d629a9494852d94896a134f4fc9fc5e9b8926e2434d86dfc4269a5966a50e5227d295edd42d34d9b89dd34d95962e2f64f6b) (k 3 4 0x52c9bc5455cfd2d)) (br 148 (k 7 15 0xbd5253b2bc6929e8fcb54515d58d6947e12426962d31f1698fc5d65a2937969174dcb2a6e42a928fd2c61a6f2d22f2751e8645c8fc249dcb527c49094845951f8babea491751e4e90d0cbdba9674b415f27b3d0c968af2f5494b6864915ea4b353bb5959244cd23e66cb486c9c8fc26c2ad) (k 6 11 0xb12f4bea428ca969f9094ad3148457a3f35a68a1ced7347d615892149cc726290d357aad16952d5a93a14908a5cd44866eaaaa33b28b194f49aa7aaaa333f49e8699)))))))
(br 97
(br 139 (br 136 (br 147 (k 3 4 0x2ed4b4acbf) (k 7 15 0x5ee9b37169a6ced5550d4717f1ed43a6a6b331199993e27d064398e4b936539475fd74948aa93b395c6de4ad8eb0d5ca6a67510dd314ad29d5e1a5878f97e5351f5dcbf29ab7a3ebb9ec20d5e4f97edd99d2c23f674de72ac9672fe520fe2b4bb4f93668a24bf17e7b17e97b485fda5575566345)) (br 86 (k 7 12 0x52c6b15ebb2ac948af469625ea8c4c97b7506ea34995799c1333b2f53e5fdfc8f848ca432a34bd26433653891464897a4cdd55e7b0bf8f71f4369a6ed8498847d475794e4fca48fa62afd14b931e9b5717a12abb4ec5da34992f55e2bd8e534af4c54f43) (k 6 14 0xbd2adba289129f1b23ba5c1ddba3e92aaf29c8f8689365c97f39486464a6d29893b5a5234c6ae5a6c247caf17a5794b8fce69aa3146af835b747d28d5e4cd4747d7e7b))) (br 136 (br 143 (k 6 12 0x28c9d68c93a2c9b2eea3aae278dd93a7c7f13648d3e8f0a34fa5c4ce7635a9631976d18bb4fabc1473b60d77448a323e624ba9c59d478d8d6458d161d5da5a46c7) (k 7 13 0x4348f19add0ad374a3868462c8ad364b52f51e892ee972eea3a769ab9e27d35dfcc523050d5b475793e5aca3d2d2b05f56c6d1e41851d1edd13c5f27d360d7476894725d315385793f6b25d23116a8d1eaec704fdad2351d2b6e967544cd568ad688a3a2c6e92e91a7c91aefa34ad7e23c9b3458e167b797f312654f27)) (k 6 10 0x47a7ca3a9e8f91f1bd4f5c8a3a3f3947b1c1deae9b9574dd3e11ebd524af272ab95f471162d9371f63ab45788f2bd5b2723e9a9572af1f56a4ebf)))
(br 85
(k 7 14 0x314b116a4fd271674724e59dad62c716b93a9d3b1435853927d5a2663f8d64dab58e1bc571314fe662ba7ca3a5d965787f2bcc7196429466295a464ad508a154a7c3993644922344a13146ecf633a6d5e28c672b42f1acbe0beaf3f8d1314a126c672150e2447f28d2e2b58e2149953ac62317)
(br 136
(br 79 (br 88 (br 99 (k 3 5 0x91a2d6b16d1b) (k 7 15 0x68916379a4b5a46a395b9d15b4556cd9a6e3448b4b96750d4eab8a755f4e25f36c79394feee2d68e91c7c5aa66af1314fe8a574d14ceb614f5f2f76618f4e46f36c78a7b5aee91c9c4fe9aaaaba8693a15a51c353758766272a5aaa9acdd0d585294cf3a29aaca86aacdd0d21a4ecfc45977333f8a12d4acad64a531cdacb692d25096b4b5568b17)) (k 5 9 0x914c9165aa671f13b9989d5aafc245325aa66b5b1c638e64ea524de32284ff17)) (br 76 (k 4 7 0xaf58c5c91c7c8f29c15f2345d62c7) (br 88 (br 145 (k 4 7 0xbf4fd2d49c9cc7c93a6e274a35aabc5a916c7) (br 157 (k 5 7 0x47c9717e5acdca714b5561ab09874fd554d68a5a66f17) (k 7 15 0x8525caf29ca32565d90e66d8321c6331efe15551467b329663ab8bf376d6a18a1e6d835ac632e8dd18c8725cc73387f31cbf1bc5de0d6b18d5a2969598d6b51c5c5f854abc4e9a498b0a9baaa2bed29fd145accd4d916519767f0bf509521b9a24e9164d9465da1cbd9764e4bb3fa5e2e7b))) (k 6 13 0x7a29a323fb124a425cfe29a3337274f71726f2322e9391bc4a1c45a3c9189d4de2e45f12af22ec7))))
(br 101 (k 6 11 0x12e3d8bfce90e8cca56f12e459462b8f643ae447cae3da7437aee2fd1f2bb1c1bc4b27298ecd9d6392149d3332a32b093a9f) (k 7 12 0x27e9731c9f2841ecfe909b221d8e5d85ab75234d822536c74a49d4f87d31d3b19335a56b926d5e25c9d2621ecb14bae4a11293dafc58b1c9f51ce4b289f4f67215cb127d8e50d754c6524f565464bbdf572246af27cbfb593f09fa1aceddb08a1b1d292bab9ab96107324652972fab907b596525ca6eaf0a1ad74b2bb1c31f3a28d61d989b3fa7e9aad))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4.main
