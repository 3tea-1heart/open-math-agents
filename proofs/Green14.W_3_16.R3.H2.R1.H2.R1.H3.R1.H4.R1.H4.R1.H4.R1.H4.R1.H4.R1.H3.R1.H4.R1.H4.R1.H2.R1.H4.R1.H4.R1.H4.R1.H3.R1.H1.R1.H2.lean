import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 115 238 (0x200040880000000000000000000000000, 0xfffb2042000000000000000000000000) ∧
    ClosedState 115 238 (0x200040080008000000000000000000000, 0x10fffb2842000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 130
(br 96
(br 134 (k 6 12 0x5b46893953a9e45d44445295a89236af6879b3272222a3314752794a726cadc5b5314091d27d4a1bd1a4495b19272a0a9f0b) (br 152 (br 148 (k 5 9 0x2869aad4d15045aaf4b0a8657cf45a882ad2871d) (k 6 12 0xa6a353d2f4ad161ba91748d060a353686a7b0689a2f618e91751d2349f328f08b32c8f4188232aae234bd2b5024e5195a465244bb579435363b53)) (br 137 (k 5 9 0x119254ad2849320c49e3288906b52528c9aaa6a228db449c9a24b6a6889ab17) (br 143 (k 5 10 0x50c48d85031928eb0aba9a8a597e57a0c6ca0b544b5a256ac28ca7ac08d1b18954f63b29) (br 158 (k 4 7 0x85a1f413548eca53926a94a728ea4f19) (br 161 (k 4 6 0x237411ab114e52914a48a4eac8d54a63b19) (k 6 13 0x2726aa852922294b44ad23652959294915e93f505392692948d35c6939be95929491368aca4ecb29eacdfc95a6b8d46895d1d414fd2327f27b6847a949156895d84a8a72d54a63b19)))))))
(br 108
(br 101 (k 6 13 0xb0a8250a7495295112925b51d8c9615067a8888cd851186ad40fe8c91a8111a8f46d4244546598a14452a46d2952aec2748d8c89d2c2a15a888c65555288da3b2b3e8a1464659ea1ab7) (br 136 (k 4 6 0x344bd37427d7a688bd5ac645a90a4492b0d) (br 91 (k 6 12 0x1352d423d55234e49c91f490472d5234e54232cf453656aaa924ae861171b23d454a51f9eb4450db13888d2d4a5275452e8a1276ea286c25b445a9e365151b5867319162204b14e9270d) (k 6 11 0x53d170755088b4ad6a5897e4a48f5dd0c2d4b12ee8691d5d4d14f45d1e5390a5f83d91e91a84bd2d4a55d92342c8ca868f9474764e859ed660bf2ee3258a6aa1d24a5a46a7a2e57475471b))))
(br 104
(br 136 (k 5 10 0x4a43551b4a68656549425295ba4f2b12d2b51ea2a53311299392924d6f0d1294c55a5294319) (br 141 (k 6 10 0x2248f2548ca5c4fd4747d0d5b92952513a18569c5798ca8c1ed22235465d8fe5250948d0a44acc295475ba9e9390942d278f8a7294a18ca1a8b) (br 106 (k 6 15 0x95091948b23ca12b71c50b49c23a84ade9247682526522cce293a172b0f65da1622a85d252995d0ca0a86939498f9073d11aa1a4f1315b0d0815192e24c9723d5a2b51a4ad0b22d4319) (br 91 (k 6 12 0xa5624c4dacba52543464e25690946531baca4249411ec732cd5a50c3caaf1f38d1452926569630d10232885ca5451e549a18abca5494263e86d84a2a1b4d) (k 5 9 0x10952459824aa245ca45450f3d9cd464288ca8d1f43)))))
(br 88
(k 6 9 0x11714ead4e456a1aa4ad29cadc4368216ea320d4e4356a4c5393751b8bc4441946538d546ca35aca495844cae92418a14a63e28c8314e41ade7a54d394466309)
(br 134
(k 0 0 0x0)
(br 80 (br 136 (k 6 9 0x554d551444b32aca13610d595a474912b8d91edd0bd6a93f2f327b786ac9d39a8c641968ad046927d1e328ad4b68b31) (br 150 (k 0 0 0x0) (br 74 (k 0 0 0x0) (br 152 (k 5 7 0x2469ab2ca34e44e8ae47adeb709d659459c94623d5b19) (br 140 (br 106 (k 5 8 0x9729e7d18495a4623ecb93a729ead453cb55065632c839c8cb93a2c3f94b32d235191717) (k 6 12 0x13ead58502585752b53a26b6124ea72ed752951ecb28c2747f2bd9623c9d23f615aa46b70a3a993da28a0ab4b54ece49e86594f614e4715e88f1c54a4254f5055b1b)) (k 6 12 0x11b056a74815d440d8545658815167228e8ea73274d6372b1965196e4f53f49e371f24e95a7249e3713)))))) (k 6 14 0xb7252bd2b48c95ab535498a2214665a04599967323d1b4455a2dd112b5220c2ad15a914e971444916e8204610c731659228da22895e84ad269152493c4c408c2a8c65ab09)))))))
(br 145
(br 93
(br 158
(br 148 (k 4 6 0x24a6524faf2f48fd052b) (br 134 (k 4 6 0x93b554716b4d27e93c6d07) (k 6 16 0xaca3b255353924e24f013fa625ba169a94f9694f4fe4a8a98d375358cc6d2b15258a629d09928cbf2d60296a2a8e9a2548b52fc798cb54204d12863296a6345)))
(br 95
(br 147
(k 5 11 0x12d15a8dc34dd2221fcb325e37313463596641acf1907f274962f886318a5359664990707)
(br 140
(k 6 13 0x9d4948f2b51130412e9d6895a52a22808a360b54889ab0d2ce8ba3f292ae5aefe22ba32ce9e83c6c55efeafa2eb3a9e6ea3e2750753)
(br 84 (k 6 14 0xad44447875295466095a4fd0788c34b3abe8b8a38fca456e4a56a73531014569e92957ad957cbb1ebf89dc05259fa2e83a6b1b20e999669d) (br 154 (k 3 4 0x26309404d9) (br 168 (br 63 (k 3 6 0x12a4bac4d9404a1) (br 49 (k 2 2 0x43529) (br 42 (k 1 1 0x145) (br 35 (k 2 2 0x126a3) (k 6 14 0x36b5553365454a44a72a19c371bc4fd78673ba5a28d07af957bda3420c9724c5f51895cfd1747a0e0f21a28501366ea4fd4fe490d54d29dd90d54d29b387494ace4a5453551a2b13a6aa5238b0639))))) (k 5 8 0x495074ac405aa94a8aa98a12cad116250c04c1b6915436f68d))))))
(br 88
(br 179
(k 6 12 0x57d0b92ca41ad5b92d4c1dc6f1e483294af5b9822a285adb5712caf4fe4b0d0689b28d21257896651e4dd2d61a80c1c11eb742d0642d2ed5)
(br 193
(k 6 14 0x135aba769395d5ad3b8ba7ea3c6c56c6b2ce4a6e94795d141287f2caba85a4e23c6311256a8cb31fca38ee85af687294af469274954f4acde2dd0b49c4b3c90728dbb0d12ed5)
(br 200
(br 110 (k 2 2 0x44501) (br 80 (k 4 8 0x8ea23454044fd6e93a6aa3a171b24b53) (br 75 (k 4 8 0x47d312635134695a7ebfabe8fa5b25) (br 60 (k 2 3 0xa52dc83) (br 55 (k 4 6 0x10b2b5cc6b2cc4793a83) (br 50 (k 5 10 0x28c99274689b294a2a8495a4a4c19290980a628d) (k 6 14 0x17b414b4a2880a64d94261a49652435014c5252de364c4d14ea341a30d2049d4060e6090d405318d96e4353134489418f45fd3f51d278693a6a91c3f892a896e4050d36531419449289a809065b)))))))
(br 207 (k 6 9 0x22294c3454a2f31374be96e50c04c2a6a3755280a2e2a4872529ead8b7869299894f57d17928a39590d24a80a34c11e4a1839bb59) (br 214 (k 5 9 0x253252530d24a8e93a94a1b313749fa630108d4a61a4a66295917928468dcc1839bb59) (br 221 (k 5 8 0x13b25253013744961280a530d23694cc46ea1a4351b4a66226b4f1bb0745e4a9592b4a67f59) (br 228 (k 6 12 0x20f4913a94c9492a2294a3b311254556d46b72be96a3cc34dd29e9fa0f011474fd4f869ba404a13760e46d534a66226b4f57c94c5e4a53e5759) (br 235 (k 4 6 0x5ac3486c9486c04dd2629595f45517929bb59) (br 172 (br 110 (k 0 0 0x0) (k 6 16 0x23c8768a0244a3468889418f4869aa4e91c8091b869445b21a92a56809979899480a4a959bc7914f42d2786a5628e6257d1792ad44a9a298a024d57f57e4a972a6a1)) (k 6 11 0x83d244cd2b8498288a530d2228da524ea3a2d61b312824a70a41f368b88d54c94dd0cabd8ee44a0f01))))))))))
(br 172
(br 74 (k 4 7 0x42c94a1a8ae348898259214dd) (br 67 (k 5 11 0x2a75721aa9a8b974ad5b12954eaf6721aa2a370721a4650b8da6aa9d3cb3a573f2535f) (br 53 (k 4 6 0x23c9925c234b61788d1fd664d69aa3) (br 46 (k 3 4 0x131404dd26aaf96ea3) (br 39 (k 4 8 0x4650b2dc41d5751cdd8c92d9a96ea3) (br 32 (k 5 10 0x25c5928232a568a97b092aa28a766f12e8537451d2d2c9795349d848a9429baa3) (br 25 (k 5 9 0x1642252baa88917f129d9bc86a030937486a022dc8d2c9478492d9a9baa3) (k 6 13 0x8f25c5a9a2469641d96698a5665a022ccbedc9bc354998ca1a80c244ba14dd28e28ed54a5452d8a5178479124194a8d474d5a688d5993aa3))))))))
(br 179
(k 6 13 0x12514668aa69d16a40509a08a22e8ea1f532344c120e609e63a183194c54d4054b0d0a35b8f22ae8bcc563a8abe8ca1693ca41fca91e48d53cb24ad254061242b5498885ca55321929354b2429ba95)
(br 81
(br 150 (k 0 0 0x0) (br 200 (k 5 9 0x1aa94a8a8e9f5171430925644a32991094d4854692e509bb83) (br 207 (k 6 12 0x1ba9ad1480b54b6a32bd96f0d27ea3a2f1b1019a96eaf8446daa921280cd4b2abaa9c6484d7cb7ca883a3ea945cb722f1957f5ebd8dd5b55f2de8f75) (br 214 (k 5 9 0x21a8dc2492a6280cd4851478d93add11f4d4dd214fa2531f4d48522a1224b41444a14056b75) (br 221 (k 5 11 0x11a6ec348eb548baaea3c6c26b1b3549d4372abd90da3a5246e6375) (br 228 (k 5 9 0x929146a95b091176ca2222e7f61d5250a02b528295a644d68a51e36374b5869ab83) (br 186 (k 6 15 0x1ba429f4b5425171015a945a79575b51fa0a662cd4d23f414cc6e4348a0de4a4662e435014c95f45e13951016aaaeafa0e56e2f7b0c14066abd96eaf97483a1a6ea6347) (k 5 10 0x9dafe9fa2ed7a8f1b125849ba9ad14469bb0d14745e12234b242a6ad5))))))))
(k 4 5 0x2a4a122ad912e50b04a7a6301)))))))
(br 101
(br 74
(k 5 10 0x1414547121a5652794b049122492a3b3128498a4a52a2ad913e418972c90743567379bb11)
(br 81
(br 96 (k 5 9 0x5721e9645e6b1b16a8b8fa8f4ac92ab32923f0d) (k 6 13 0x2844cb5488911404a18cada11541474d59a90146ad45a95f54532489b288a943f8ce2648111a7f0d69710246a3d6aa92523e8d5849b25290937622ad1428888cb550d80abc88a3a5793e5691ac5))
(br 158 (br 67 (k 4 7 0xa1365394c48d91e86c052913ec1) (br 46 (k 4 9 0x26703194348ca2a91365311524f96e59c04c1) (br 39 (k 3 6 0x13e3cc04a1364c1) (k 6 12 0x9122551205394c457967011064793ec136450a026c9825166252d0194a5a86a2a7923244aa29ca622a60227d826c853e3280d2d1f374f2332322ccb5809b22bc9f608c14c52d4a50d454f241)))) (br 165 (k 6 13 0x4655248982809428f0995ba0c9f1324193e37acc970dd4f90620cb53755e4654527ea3c6c80b552e232a9304991294756a98982a527d1e6b14a5a95a16c995b87625c673596687) (br 172 (k 6 15 0x7f10c8518c37932b320c98a32809824893a4c9068f27c970fe284995a982598ce3052e870993f9064f92e1dd3f2176741d0e5793c4793e4b8b32f50e6095e5d1664b93e27cb34395e6b) (k 4 6 0x4349d11a50906b723cb3))))))
(br 73
(br 157
(br 29 (k 6 9 0x464d14751523aa091a6ec34a0a7210da288d143053946b36b2927a0a7b291462d92ed18b71dd07a58bf9a886d5) (br 225 (k 5 7 0x33aaf5b087ad96da3202316a32fe4a6e94c948bf2bdaa6b) (k 6 11 0x2ce83a7b8b0a633b262bd4610e0b95f6b2d66715f0727ea3c592c564851bcdd3c98ba58b7294ad305463050e5b01f869024458b9485482e496969a87daa6b)))
(br 149 (k 6 11 0x47519262a694a375194c63a535094951a255592fe829ec3498a5a86a32b292541e3b451a284a4a2aecda1f2546a832915e2ccbd296b73c9252dcad2bd464642fa8c975fa7a2352ad5) (br 53 (br 165 (k 5 8 0x5f97a609cc57a04a2a3c62b2e4c66a4c6a28cca42cd7b468bd2ccaf8c9529aa1ed5) (br 189 (k 4 7 0x44488c3486a8e87a3e9ea32d5) (br 197 (k 5 8 0x17f59d1f45d270973767a4a90e5f8bf59d1f2bd476b) (br 213 (k 3 5 0x9521ca360c5192ebf) (br 221 (k 5 8 0x16b67d9718a8cc34518c657a048f25a9e9529aa32d518a9aa3329) (k 6 12 0x11126a93b548f2128fca443a7b0d2da5e487e1a4f5323296a02848ca30484a8c994465247907255594f68a294ad2fcb3868bf28dab6b18a4a90e9e8468f2c12bd462b4c78e2a307151a5d7fcb)))))) (k 6 13 0x13e92a3b450a34facaa0ca428e329a8a354b546ea7a07156c835b98a4a58279a580ecf34b1986aa1ac10c546ab635542b714d462b4c14396d53))))
(br 89
(br 141
(br 147 (k 6 12 0x1f4b503b5b88e730fe5315c3997c5b19c4697e2f88d254fe6b0b63593da7907aba76a39bc5897e9f) (br 133 (k 3 3 0x52cb9d648ca7b4f) (br 167 (k 4 7 0x6ca22cbaa4a3a7a38b226ea4b19) (k 6 16 0xa5e2c9aa33732da9a83fa8c5b1ac7717e87254a49ba809a24cac48ca034bcbab25b4b74d519b9d5c4955754af64953d9adfc55ca9464b7808b7b2a7b070a183a7a5ba3347))))
(br 106 (br 149 (k 3 5 0x1112bc345112c4d6a3) (br 133 (k 2 3 0x13d2c495) (br 157 (k 6 12 0x41c519ac3595c3586c030a921ea33587c2bca351d578ca6a939524b04188e9ac64b7518a3284794692a20d3a548fe3b) (k 6 10 0x202a32c53d0a951a6a9390d496aebf88ca6b4f47c4c9625492b5749ed66b202509522e96215f194d4b110a4aaa4d61e4a32c44c9a2589526b158732c4a91bc5492a6b1d84e8a15195f192a4974b)))) (br 134 (k 6 10 0x1255653d13f53d5b889514f60e56d8b5b64a6b08d429ba2dd620ec4b5f9114c529466ea9ecec375522a8e241d1a8c96f2b0dd5895749cb7aca7b0b) (br 148 (k 6 15 0x27e878ceab86892a4e96a8d2654127cb151c9411a95a82abaa5514d50b929258aa329cab4ad90617e506af254e67656c9516e5647d2785adc9692b58aca4fa1711) (br 57 (k 5 8 0x51446451c95074468a5b27223aa95451992a226b1112de8b0b) (k 6 10 0x466828e97aacc948cc1c84d3492a628cc442a42b96c3ba585896c2da8c4b958689625b0ad4c4fe37925265063b9d8b785925455094648cc1f169d))))))
(br 57
(br 81 (br 141 (k 6 10 0x35e1c2d4ddc3d6cc3e3c2d4b7c3d2c3a866dfafa71d97928a5e2d735bcfc4f475496da4c511628d5446334f16d54af69a96f1714f3aa7a83a3256d6f47) (br 165 (k 6 13 0x84a33451191f56e6085893ea0c96d69cca48c952569625bb54c3a2eb598245e9a9c8c54d51d4668a0fd1e1674fed6c3a2e8fc94c14e6522a4a3c65aa6b119a29414565215a4c93b192a5aa4b) (br 189 (k 4 7 0xa3a2e41d4745c3725cb75b) (br 53 (k 6 10 0x33edbd3d1f43ca2cfc11edacb8fe65c711fea24e5454a58a45e6b5b20ea7a7ea394f51d15baab2c1eac096471fe7eb3a3e8789ad3c9cdfd6747c9ec3eb78b) (k 5 11 0x4d42c48925c91478faa92b4c111e9493ac5106b7))))) (k 6 10 0x23d0712e2449714d625b96c2d4c14c92a19d2e264d530452d6a588ff071628f4f897579ac304ce1fc9cc9cbd2751e3051124e3f23d3e0fd5e61c8f59d272bd6f0b))
(br 53
(br 59
(k 0 0 0x0)
(br 81
(br 98
(k 6 12 0x84a622cab1266028c91988c6c98a228cd144048d5a88a6890146532566130d2123c91286a3280a6a6092559d4743d175887d45d474f93329)
(br 140
(k 6 14 0xc1182d53445aa2e25d1f68a949c9aa9288a52d1f60a34912641f56abc894ad4e2a916aad14a3a856a051d354691d46ea9403246f21789aa231b4a4e2bf0e2179baaf)
(br 154
(k 5 10 0x53d314b4a795a57c251d2ae9fa3e8ba2a84ca44c95e5895256a12d524a83a2e9fc6d45)
(br 168
(k 5 9 0x21a94aa4d51aa94a223ea94448711fd066eac45f9baad11f52cb1468c638b04af)
(br 87 (k 0 0 0x0) (br 63 (k 3 5 0x17e3895a1a562a9) (br 189 (k 5 11 0x304345174492a3e95a45d1f5f982a905f5492e6321a71) (br 84 (br 203 (k 4 6 0x304449148aa1a88db46096c71) (br 210 (k 4 9 0x2ae5ac6d534a4d52b447a7644ac43e932c1) (br 217 (k 4 6 0xdf925a7c6d8b162869026aa533b) (k 6 12 0x86a528d23afcad2c44a9325f93e47ad422b6da6b564a48a4a4e253f16356562c4ad3063663189354ad2c4c1a68b64a4e3cf2521d4b52b4c12c69a5342bc7929388472b47d304b7c1)))) (k 4 7 0xd110168a45092b42a94a48ac492a1a8f962c1)))))))))
(br 87 (k 4 5 0x1aa40dac4a94a4099c4892b07) (k 6 10 0xfe99254304b6214b1114ce3fa94216435a86a886b549499608fe9f10e34421b047d5287f23c435a82d5256093d3ebf21aa9a8a6a97a4f94a1a2b12f499132a5478ce97))))
(br 49
(br 81 (br 141 (k 6 13 0x83ab28ed1d3f53c5890937444ac552569822cab1475114a58a9a9075bd6c0e33fbfb5e8ba8ea794c26b575a93f849a24fefe3156d4669e83a2f732fe4669ead89ee1d9763d4f5ce0f8b) (br 45 (k 5 10 0x15a438fa44c345707d86a0458892aa35b86a3c58848a84b55bb545d5594f6b729) (k 6 10 0x528951dc34570b186a042d61a8f0faa0a1292ca42dd19bcb1ea6b54c78a6344b5a6945a782c92a9a5653d869574fd1e4965217d49494950fd5d2b5aa2b))) (k 6 13 0x489124694219d2e4fac44f21c791626094a5a892a0268a7a93ac49521d1e4f86aaa6a2a1a4099c3f57c2cbf))
(br 45
(br 81 (br 91 (k 6 9 0xfa40a847911b50a1c4397c489c4c51024f57347d196a93142468d6c8ca7b3b9493d41cabd6e1a83) (br 98 (k 4 11 0xd22295236a3c4713c5f0ca971069f23675) (br 88 (k 5 7 0x45c3a8e33528a80a524961a2636d8da344692e405126e8e2a9) (k 6 12 0x2968fc64a591994a3686a3e8d1176aa373506ea971b4ac41942390ae3227ce2404c10834ae962ca3f191a2b89b260d7c6ccd51ab511a5088f15c5f21c9f5aaa486838a356aad)))) (k 6 9 0x435827918252a3c609aa2b88d24e4fc2d4b47ac42345547a1c14c9399c8f5890e972021a2b11e43061a875288cb548121d42b7))
(br 65
(br 157 (br 21 (k 5 9 0x15f0d5146520e9d03f8cb544e8bf09c3f3147f11d46434d51463fca56e3b) (br 29 (k 6 9 0x19c6aa74468fe1fd623457e3558262a8c27b0d8e823c647f1c54d6a93a971aa86858c349faae43ca455ef2a6b5546218feb7) (k 6 10 0xb3abe9f90d3569ea314f0f94c5661a4ea8a6ad5c80a9e9ee4c2be1aa28bf6ac1c4b95e57cc543d478b))) (br 133 (br 87 (k 4 7 0x6a9828899c87dfc938fcc3a4eb7) (k 6 14 0x4f1015890e9e94c3f14a6099c274a5314bd2c6ae2c4ce4b94f5cd194f4bd3fa4e8f222444c1ab91e9f0911e4488ac5155485ab83ec39414cece355458793d9393d464feb7)) (k 4 8 0xd50e3295145a97a6095ec5a5319182c5)))
(br 141
(br 37 (k 6 10 0x10745d3f6ad4f262464c5a7a0e8b9192867f7329e3b2dabda8e8b897629074f5179ad6c9f9193169f8b) (br 185 (k 3 4 0x2849721cb7) (br 197 (k 5 9 0x1974ed8f05f8ecce4790e3fcfc1fd979f94c2d4c18c98b4f) (br 173 (k 5 9 0x13c8719eae3b03babdfc19c771716f470ce2398b4f) (br 25 (k 3 6 0x589fc471ddfd4f) (k 6 11 0x19751daf6ad8326254d4bbf93bd793d5fe8fbb26317051bfb56a986e32f536ac850d90d4f41c4fe3391f7fddcfc1fc8f21c77070fe6eca652d6b8c98b4f05316e6729aa79fc760b))))))
(br 149
(br 21 (k 5 7 0x2c45317c4261a47919a290f51e527f13a4494247a9e87) (br 5 (k 4 7 0x952fd6e2599c23c765f10f14c3353d3a7f) (br 41 (k 5 9 0x25e1a4ea527115e5f2526ad24cc88e57c9440a1add) (br 25 (k 5 12 0x5f99c272dc2f0fc1da3e1793c5b84a8ecfe572ae8f97c2c67e8f2226ad3c37) (br 9 (k 5 9 0x1329d3f8ec2dc763f95c9708d338fe8f0965f0766ea9e87) (k 6 13 0x4751908d43c97ad8be2d509b692a6e8d94264b0d10763c6ea7ad65664a56531a6a734511e634b1425352ca58d5d5f47ed65ad9763d7355d5f47d471bca42dc8d338be19d2ed5))))))
(br 185 (k 0 0 0x0) (br 157 (br 41 (k 4 8 0xc69626ec34d54a41da9e83a1f8b0764393e2b) (br 21 (k 4 7 0x9d45c991db167f28a87) (br 197 (k 5 8 0xfe6894b43cfc43c1c1fdab4f0fea7a1e4360e3317e29e3b3f84c8fe3b43d2e53d0e1b) (k 6 11 0xbf634b1374770d02f5349d17c971db5443935adca46ea6b451aa9486ec3535274d54a6b6330b1374bf13246a6a589fc264fe571d8664b81dc35295150e1b)))) (k 4 6 0x51454a6a62a3329232d5))))))))))))))
(br 136
(br 95
(br 141
(br 139 (k 3 5 0xa32ed2d37543) (br 167 (k 4 9 0x1192da9689722c732ce4e27cb162dacd98cd3b) (k 6 12 0x306cddcd5b5acb34ec4d4c5b5b3611731c1a77572ae399677f3069d8a3359435d868a8c739fdbd2d2aead8ada2ed655d5b2d88b35a763989f5d53b5251d0cd6727)))
(br 93
(br 134 (k 4 8 0x25aa944d3b41c4b5533f46527) (br 148 (k 4 9 0x57ca950d1749cafab47d4652d) (br 106 (k 3 7 0x4aa4ab13451930501) (k 6 16 0xdd2b42a56260c4b66c938e810f915d559a0aaf6b0cdb324d9b29a43e0d8fb7a3c3a90e498572c50345))))
(br 149
(br 89 (k 4 6 0x152449a258c3422d4284962d5) (k 6 13 0x1a5528f15222c342a4d3293546aa5c43902a102ba04b7476c259541868bb8b2849a4579491911648addaaa302da0e48a84972dc458d62da8c4bab5aa0e243dbcd5478d9868692dca515ad543e5293))
(br 69 (br 157 (k 4 7 0x9f474692324aa4a80b54475524b93f0d13f29) (br 197 (k 4 9 0x117145478bd408bd6aa531911edd29f012530d) (br 205 (k 4 8 0xb5abf334c52943c286d6c1c9d17) (br 213 (k 4 5 0x2026324cb2aee28cb36a9274cd3f6b) (k 6 14 0x10f53d5f6fda745ca7e3d8305951f61515294f899a3d45a0896ca4d249549465016adac4a64e8b8a2a536ba1f6c4f92745d1e49519405aa94f2c4f893a66aba0f6b60d1747919405aa4ce53bb29f0d))))) (br 157 (k 6 13 0x9525c9f09f86a8a948b71fd8f0bdaa5051d354692dc9f0da8c418ac2154a4f92e0915b8e262a0c4499c975196c4b929355466b101495aaa2a1a27e52931514cd018689f94835a15aab3) (k 6 12 0x304a52449725244d276aa4c25cb7499cc55e8a949aaa31aab3062a6aa89418cdae7e8398b8b81824ba7d076b2d64ba4c429266ac5e4e1276b45d0fbd9ad43))))))
(br 135
(br 148 (k 6 13 0x2ee95a6333256a487d2b54d92a629525698a76a313b379174fd51bbac25f531c689a2d4daa6a5a5ed649da62a491792a56b1) (k 6 11 0x5a9aa8c95262b107b24d2a439350b73d8a92ba83611a54628d628128a588cb42e668b8a32c6861ec6b32d8b5f67e73119405251aeb2495014a91950d25405461532540562d5))
(br 110
(br 141
(k 5 8 0x306a314a4a92e8b94659ac462a32315199fa122ce4f13)
(br 134 (k 5 9 0x216b53145a8fe5788f5d84cb154659ac42c64e98c044a9664993e5194e5d9271fd5f42d62d9) (br 176 (br 57 (k 4 9 0x8995e5696658c9d07163171973f) (br 50 (k 4 6 0x28cad314b11355a95a5898a81) (br 43 (k 5 10 0x16262a0c258f6c1a168f0cc471bc9fe6c28d035f) (br 36 (k 4 6 0xb12f4bb0a35a97a589768f) (br 29 (k 4 7 0xa72ecc52b4a32c43d8ad2298a8596281) (k 6 11 0x4a8b7ad4ad519ec22d6a6595a9f42c6c912b11425194e858a142d765698a112bb2648358a3c6c9328596216a56a7d0b2c5021f0f622a16629622ecc52b4a32c51e2d)))))) (k 5 9 0x232bb42c51a275f216afebc465764599685e6d87176459bca7a321ee0e83))))
(br 140
(br 81
(br 154 (k 5 7 0x44c3357c89a5c8e93f89a0c4be44568ad5aabe51d015952f83) (k 6 11 0x2be4192ed52049695b292e71b17357c5b5a8ad508c54b8a1244c541d84b9abe57c5b286c21424898b6141862d852f8d0814a4b61025bbbabe2b48eb08c541881508c54752e59))
(br 137 (k 6 12 0xad2f43c8de418ad594574749fb0a3c7319632d7b3da764987b15d1d5d90e59d14a1a665dabe95a765749f2ba69a3ca44793e498b324d424fd06d515da3a7f1b) (br 53 (k 4 8 0x1677316c2d85e599bc8325d0b12e42d0687) (br 172 (br 46 (k 4 8 0x106b525c46d7d204d5475825555d5157a79) (br 39 (k 5 8 0x834fd4741c858cb29c97378a125cb232c85a0c97bb901356c279) (br 32 (k 4 8 0x8d9aa95cb58d1aaa0a8a92af46ac750d) (k 6 13 0x1035f16b732ae83abe6f276831069722e16c47cdbae41a164a501af92e2847d21a1aa2529404de4750d2c8aaca4815150d28eb9c6c97bb8b523a3eaa494af6c279)))) (k 5 8 0x61c971425392e8b1cc7b2cca78b7ced3364d7362e7e83)))))
(br 150
(br 80 (k 6 10 0xb0a548728cb109fb7c4c83a0289a737d0a96a6ce2a626acd145894658555aca4a2a53545d2789b5451d4f95a8680a271b) (br 65 (k 5 9 0x1329ca52b126a85a1c1624cadcc54d56aa327e99a2e98a0f5905dc9d353156b13) (k 6 10 0x28c58ab289dcc44c5a58a6b87173898a35891cb08864a8694a62658947acd7c2ed2a11d62d9d464052557cbb5892789a5c0f634ad4b324d2a899626f12a898b75194f43531ac8a35891322d2e79)))
(br 75 (k 6 11 0x8f26280c6cd50694a93550d4650d4759d278991b204d5495314050da08a356485a54b144ed24a53549c86d06beb5) (br 90 (br 175 (k 6 10 0x2c33f53d2b4ed39286acca43556527e264ac9c89cd43550d95a728089528d4392a6a4354355e662c64f41) (br 180 (k 5 11 0x5192ab75ec56b15432b30b09f5754d89cd41d4d9404b1c488ee2483d294745ef6a1a162b66b41) (br 185 (k 5 7 0x4a5312b2c6a132718b1312b51e2685cd4a49a2568ad47662808ace257b42e1b41) (br 195 (k 6 10 0x18a93a165b20c9fa87610c550d0b4a8c58990e6f42441d6589cd45754d474adb09aa8d8ace257b42e1b41) (k 6 9 0x42d2744c5ba8cb10ad4352a89ab223a9517b5921ab1a086596695564b144efa6f093c4d7aa6a1a5351d584d520e85c368221cb121b5944efa83))))) (k 5 9 0x29e5e95a4fa728f24a98a034526a254a32c65692a02d5256a1a031b))))))))
(br 133
(br 88
(br 93 (k 5 10 0x495394d5154248dc044356e23c999283b9bc978dad4c12566a9458fa2f2d15add) (k 6 15 0x12d046c96526ca030f24a0d128b4fa585b91f4b8ba4e52caf49ebf255a92709ed2d534ce52609b268c961e24f0196896ca4d928296c05098fa1a8311e8095add))
(br 165
(br 89
(br 167 (k 4 8 0x46c8523292ac2a8a125092ad5) (k 6 15 0x2526a87922d3aa18d54a63f192028fa4a06f29d17578d95ab54b4dd11f5a9bb7f24a46d438cddc6ea036f16d49632354ad5aa026ed9c92b5ebfa3f5f2326a942495a26ca030f))
(br 61 (k 5 9 0x4f94e5b9e44b94e5e96e8716e9508f5a97a428aba3d8217a976a96e1ad5e83) (br 57 (k 6 14 0x5ad6a8dd3d4314f5a8f2bfcf423d6a5494e57c045bd9d5f16f1f2328da3ebbabeb3a5c2de3ebbadeb3abf2d17a5a95add0875b95b0f) (br 53 (k 6 15 0x92e5d73abafe496deb382d64b579ca9e8f21423cd94ba3e96a1ec11175aa5a4b97ad5047a9d2d6083f2de15a2e2d92e8f5a94a09925d6a96a3cbd6aa0c0fc85418ceaf) (br 45 (k 5 8 0xdd16e87182429aa23e6c96a875ba0c4f16e2dd0679) (br 37 (k 5 10 0x404d137425b495b45ba0e326ea02792526ca2a4b6026ea541183c93a8f5acb713d0687) (br 33 (k 6 10 0x80a0c41a5d2d43cdd272968a9949b28a92d809ba950b52f51e4f90609929632835b9e416a8f21e8fadd0687) (k 6 11 0xd50774595eb50c141a5c80c3d2d3749ca5a496528a9b22d52d809ba9517a609aa23e3356d6e102c12148f354b7419e44b88fadd1687))))))))
(br 74
(k 5 10 0x475151a29489980a3ab512547e5250845c9515689b21023dadcc1354b380c3c94a02accb4dd)
(br 158
(br 110 (k 5 10 0x54c8ed151b2fab2ab246e821763b0905f57aa0c6d4593a329aa5b01) (br 80 (k 6 10 0x1454763f192828cc2496c04456828091b47e329690187a1c46c798ca82968cc8c982849041971f4cd3b8ca5ab3a1e23f19424f24f) (br 135 (k 5 11 0x122b8ac2a090e59c9465a4a6ac645a97a529ab0110158525949aa4a596c115e4a566d1) (br 150 (k 2 3 0x12746517) (br 160 (k 6 12 0x424dca128082ee36998f75747d0e265253049eb508b5a9ac8492550d158ca0c23e93b2c8b358f297) (k 6 13 0xa7a4e9ac0480c242d6ae9da368f86f32cb311d3571a9aa128fa0cba55cc6a6b430f65dc6d1f4b84ed064bd5c20eaf7f2676745c9e2cca9c7c355073b59c9dc5cd64ed6757c489a31f424f319))))))
(br 172 (br 53 (k 3 5 0x1193750d4aca7a1e87) (br 67 (k 5 16 0x1412a2b38c4a8a9ad748157e56a9933a792e55e765cd4f8dc64dd4b44966695a030f) (k 5 13 0x2fa609aab68d58e95d94a7696a371937487a32a69bb011bb0d))) (k 4 8 0xb54052b57c9984bd5e76afc64dd4b50f))))))
(br 139
(br 140
(br 95
(br 93 (k 4 7 0x41d252b4c108da0a6a11a3d2913a56916d5) (br 157 (k 5 8 0x5b95a9d62c458d75314656d14518d66095c3050635916d5) (k 6 15 0x1a2d53048f2dc0b76aa52a2a0c5f23c966656d2448fb5a8d8354c2da4c9295a52e0e345aa6b16e47a861d926a9b0616ebd18329182d5b58a1dac6bd598f5af3623c54adc50b045096e4eb57168b)))
(br 81
(br 188 (k 6 16 0x62d2c68996449326c9225396e1f46d4b58262a0c6295a5d91c8ea52274c54196c6aa3a0b7408e248b04993149d41994659070f23a304b76a932a1) (br 56 (k 6 12 0x2be8e8d1a4750d12a4af3068e4996f1d152990bb5f4ad4e8a1274a95f4bb478a1d2d0fa2cd44e91ea514b6596e15a8ed2cbba182b4db4b2ee4b29) (k 6 15 0xa52a4cb2b4b7a5a3e9da7ea3b546aa3cb096e6aa4b2923a52a6ab09aa9485095ad54a4b7a51423291a2048f224990d23aa856a53840942b5658a1628d5568a15b89323c83295769d)))
(br 137
(br 93 (k 5 7 0x929336593354daa1ab394975e6f28e9da7e5b20e929826a8c1a9b3683) (k 6 11 0x52c7b0a15a94a9f3142da76c129c3d93a35abc4891a27e5b52c339bd1e274a73d8b53b89f96c35d2d3e0cc1f5e471133389bd5ecb07f2755a5785b4ed8293))
(br 158 (br 53 (k 4 6 0x28a949aa4524a9c9aa68de4949aa5b) (br 39 (k 5 12 0x949aa1793a8b14c6596c6316b5395e4f8b67316e579ec6095e53a0cbb) (br 32 (k 4 8 0x60a7292a2c6acec7b21e6e8c14e4d53cb2cbb) (br 25 (k 5 10 0x22c631cc4ea0c5b1ec22c9d16f179b1aa13b4341cd52eb2d3b1babb) (k 6 12 0xb64ea0c2d8d116f4a1793ab528aa9b74ba93256982204a5a3c2f63c9d16caca3b458391d9c880d2d1f6a9e4a2a5214e6e9e53a23b454a4b625))))) (br 165 (br 60 (k 6 12 0x294cb3053e8319656a72a1a9c2d67723c4320d969d8f625adc4e6da6eaba8e9538f8a72de764e65a94a2c5b98293) (k 6 14 0x16a8f16a5e9225394a568ee32eb52f49129ca54793e57b2c7b132629225294e57a0c4595e2be7293)) (k 4 4 0x132cb0b6c112dc3ae707))))))
(br 135
(k 6 13 0x45d4c9d6c8b3b46c5d2d632a35b54e5250e621ac519eda325162dd1453564a9d8b1355459a8c527b3554d2794a6301)
(br 110
(k 6 14 0xbb46cad1318d88997e58aa4631c47f263432832792865a3d1b8ab6413e57c4c796593554e0e2ecbf29ca5b2e370108eb2cc4ab25fa2c83a4d52226cb2fcad2825fc6e4e11ebd2351d41d1b2758b09)
(br 150
(k 5 9 0x2a6564bf4f636a2cc49ca9e8fa628d8b14e4d52664ad12369c9aa68c5529)
(br 95
(br 165
(br 69 (k 5 12 0x24a389124a94246a6ad9454929256cca483c249aaa20dd5301) (k 6 13 0x4d4c52da3c2dc9618a5b96ed6a988d4fcc52de76830a92dc9616e5489725406d65cf061daa649509406367308eaa48d4d4c5519ac398861b87123ac524ab72da76294d693))
(br 180 (k 5 12 0x4edb26889234a73254a5154245b94d46aa3012a29ea629a8a93450194a2a3561355) (br 185 (k 4 5 0x93c06d68b282a1a0f1b) (br 190 (k 5 12 0x28a9ea6b01455291ab0908e95a5eb6539929a28a92594a122dcd50b4a34f60341) (br 195 (k 5 9 0x27a98a6b011a280a67294548dc2422eb6359433552954d76bda76286a32ee3741) (br 200 (k 5 8 0x1aa9ac04d14a51542494b16cd9094feb6bd8b74d63741) (br 205 (k 4 6 0x4a5154242f78f4088b424835b94b41) (br 210 (k 5 8 0x1ab01203294546ac2480a4a9d9aaa9a5254c735ecbda8e3741) (k 6 10 0x9ac04d12025eca494c2515125405764cd3fadaf627a6ac953124e6ac05159d87f1ac6f1dc9aa2c7313f4ef06bda8e37412665ad534cc6e9d91f4cd9f27a4faf)))))))))
(br 160 (br 70 (k 5 8 0x12a1327151c052912992c74aa8fa56c246c909495015182daec7b20d62a1) (br 65 (k 5 11 0x1314a501425274d428d1e16e3fa4f4d58c71a98bd4768a6a93aa1) (br 60 (k 4 8 0x11d4f48ecc498d0d274a4a1c549ea9b01) (k 6 11 0x142a31dcbb27c931018d8d665917731015189545884a0247a8c8b24cb150d2c16ab72036d22a80dec80a4aa5cd5515197b49c7f4ecd65b12a58892a02b15d9266f)))) (br 165 (k 6 10 0x11e41c7672d10b13148d116519a2a91a3434d64b2923a9a9298f94d41e7a31627091254f686bd89f32ca723c35a2e6a6288b5489aa528d4f54701) (k 5 8 0x4e51f5146ac2480a7260cd484cc44f55d2f6032912951a2725))))))))
(br 148
(br 135
(br 101
(br 181 (k 6 9 0x12704765cd74b1596096755d5b47e02a3182808d62a4c1405463428f93a8d1ed4e52d2b4bc4c5498a5ba4e8a9b295) (k 6 10 0x6b254a344d1f159318f73f232a8941af96e14725d9d2c5296f146b218aa8a3325232b7a4f5d23293d071f9b2b21ed9ba5a277736733))
(br 146
(br 149 (k 5 10 0x955b8a63dad45fe450d1591f5455ab2286a8cd988b234b53db36b321a6c98293) (br 173 (k 5 7 0x16b296b7336b5aa6c511a22d6a86d7c66c931ee97972b351) (br 69 (k 6 13 0x40a8cb71ed6ae98b73047bd387b2df234b0c5ade9753043adc7ba59cd0d0a32550659b76d7b462571733) (br 61 (k 6 15 0x47d59191312b7aaab50de53f4c2e96bbb6bd6747d06465513595f47d674b11918335546964d53ddda3f13146299679b) (k 5 9 0x51dac330bf2aea0ad5464b106930b725acd5314e4c85167f6b18c9aa3aacd4d46364c1499666b)))))
(br 106 (k 6 11 0x16e44d5258c35150bf388bd2949d1e48926591418d189c64b5ab62c2bfcf56b44e764f535a5a9b01) (br 166 (k 5 11 0x1ac8aa1a6ca028b4acb3162809ec49a565ba648ea2a80a8c28e1aad) (br 86 (k 2 3 0x498f6c1) (br 96 (br 181 (k 4 6 0x17d59515113b0c34b3962accb4bd) (k 6 13 0xa5a579b07652d594590d224b73b2ae4b10d404235cd16ad8a7532566309a8573b54c63519ac5397945b7ecab0ea09ec4f55944e76d58f65e59550533a595955eb6830bd1a6f299a8293)) (k 5 8 0x162acdad3f2324057f9e9194c6b33b2761633b4fe7b5b0f658a7b2b1915fd498ca2b4b)))))))
(br 95
(br 147
(k 6 9 0x60a2c6a982bb25a8ed6c4b5194588b59c6c8c95a8de6c6aa9a9c982cdab65ad575dd7c20e328ea1b3b)
(br 143
(k 6 11 0x10111d45b048ed0c4f9625d95216c6b2a74b126bb51c940cd53295471b0bb1829392a1a8cab48ca6a4d64ad5157b5a86b1b5657eb624cb1a336ba595b9588b8d847552519264ea2ea6b7)
(br 175
(k 6 13 0x4f58b4044f64a494b5225914f69284cacc5d4c9ea0224c25a8cb395d2ca5a56b9ccc5fd498ca7a4564a5de3b4324a2af258e8bba1a7a24a5dcac92d6c2ee4b3d8493b1672b2ee32809674ae1b3f)
(br 179 (k 6 12 0x8698a5fd01496333b13b526326286649892ced494af66a894ba9ccc9daa74306ac6509b58a5daf3631492c66773f) (br 183 (br 171 (k 6 12 0x4ed334ad4324aa494bbfa031912b8caa39b2a699a8791276b596b27e3286df44ae96a9aa29da66a1a9b695cc9da4a86a3299a86a8d0495a66a2a86436ef55) (k 4 10 0x12b1b25aa1295d2ca5da4bb5cc5ba32a8d052d)) (br 187 (k 5 10 0x1195042cca395b36b5d2d5304ba5aaa0974b4ae33432973b2d632f253594b9d851c654b959773f) (br 191 (k 6 10 0x2328e892a036b84a2b4b2ed2d11b8c8baa4b1927b1b56676b980ae36455354f7173ba593b50cbb1acaec6d4b5cea757) (br 195 (k 5 10 0x63c92a02c5ceda356d734ccada76a9d0c46eb6b9ad65af36a9a773f) (br 199 (k 5 10 0x27a4ab4692c6d5b135a5a332b14198a96aaab74316ea8849a023720da35ae96495018ca5b3f) (k 6 14 0x17368d19b5919cd9665db171b2375b23258cad4311971ed6abb36cbcfc17d50555cbb36a1c950156eaf3b))))))))))
(br 140
(br 137
(k 5 8 0x304a1b2c5a9765ad51659aa4ee874705b32c9712e5dcec3792f7da3c6d25)
(br 147
(k 4 6 0x99404d530480a92659062bea4c7cf33d)
(br 143
(k 5 8 0x25d7354d5f1966aa8628f1b35543a28d15751d516634b0d1a2ad632e633d)
(br 163
(k 6 12 0xd55fcc3c6c1ad01609aa5ac6b6588b2ccbfcee374b2569d8cb40696b595952636872fe8d91b2dd5103bbf96680cec4067695a5e96a350c525455663637ae64b6863ccf430501b0a8767)
(br 175 (k 6 11 0x25d5d165475454eeaf4b59c12babd2eeea294b5fd499dab23554916b25b3a8cb0892ac2b5cfd334ae964ed3320573ac839c96ce872b2406773d) (br 179 (k 6 10 0x2defe809aa16eac946b592cec4ed46a5d0c92cac0b753c94d5a5825ca2a36246b4f54bb58a4a02d5496773f) (br 158 (k 5 8 0x131169808b527e4a2ec8328c79bfcec98ad34329654d4b4b8f33f) (br 81 (br 183 (k 4 10 0x9de351a569538e8f296d2ca1a76aca0d73) (br 165 (k 5 10 0x9592e9314f3f1255752d9fdac50d334fd97bbecc4ad7f4feef9b2d7a71259fa675315a8ea5b3b) (k 6 12 0x2e6471e4c38593c959b996c2ee7e998abe1d779da0c46d3b4aeeea9ae6ebb92972a64ee6bad0b65dd064be7c4192ed3b364d6a791))) (br 67 (k 6 10 0x1970cb6eda362e374b4cc18f0aeaf77a5824e97575cede4fed72b0c5d2eaebbade95cec95a669daa635ecbd2eee23b4b5cd3f20edf75) (k 6 14 0xcbafe56a3b3b24a599968dcfcabcaca588eb04d523b612aa8aa8a5692bae8c13563b4bab96105fab96641ade55d6fd18a9d5d974b4075a16c9d5bc4755d45d2f3e52cbed5f223048eabb4b406ea79))))))))))
(br 90 (br 150 (k 5 8 0x13d59cbbade9daceafc4c8096260996b0c343163f1d) (br 160 (k 6 13 0x2ddadc4c349ea4b1b4cc8ea1259e1b3f21a9ea0284a3747266ba947a5989436ae51e7ba547c86a1280a4a52d3d8fd7c8eabe92a3f431624aa3b27) (br 175 (k 5 10 0x4351f49484d5c2a6cdd164a4f5474cc65cad0184a765253d16e37ab3258e8cb51e274b) (br 180 (k 5 10 0x8ed2c8361c4ad1351d1f40696c52965b91d9fe244ae96a3a268fcd543) (k 6 14 0x13d5650159c1333d84c9c989935f6029dacf1311380c7c93c352508de5d3592a66496862ef1d66e56316024ad338483153592a0298c249dc767e2dd4344ece475352de8e202c52a4b5d0e3f4b))))) (k 5 11 0x52d3d59cb592eb7a76b3abf131aa2a4c1659699cc343463f1d2b289c5444d4b4f63e83)))))
(br 142
(br 140
(br 106
(br 80 (k 5 9 0x97146b3a97471965195443cf42fa92389062a92e7912b2a8d1a3c4c2fa9a95516bf) (br 96 (k 4 8 0x1524496c2feda92a2641e3c44a1c5fa2671) (k 6 13 0x2264b90e5196a5797e9d0b210eb324e9625d1695a94518d1194611c5766597a578651c56a990bf4e8a34cc24328b525da2b8ac244ce2a8aa444cbf38aa289)))
(br 134 (k 5 10 0x4ec7b2ecba97e9eb0493976d58f6bd8bf9dce45d95151d3d9dc1c60cac9eab2cb) (br 57 (k 6 12 0x143585450c15f9073048f3c8c143a2c5b1534e561516966b28aa9ac2609ec4fd2792e6c3d8b635a0e60a877b08730a6238a12449b254d82cb) (br 78 (br 101 (k 3 5 0xe299226a1364a9) (k 6 12 0x8744d3d0c52d53262d459c931366ea16b392fcc52eeaeb0a8c51a3c3d9615f4b6c58d94c4a7d1e7621d16344a52a577072ba4b942548a92d4bd6cc945f85d9c5321c5316c942b7)) (br 71 (br 183 (k 5 9 0x1252dc5ba0ea1a8fa52a6c1eec5de3c5ba4b791465d8f687) (br 176 (k 5 9 0x53d954241d4c55190f4728f790a12a489184e2bc8512a49f43ccc2893351) (k 6 11 0x141544d114643a2637933a58cb41f36bd939304b750d251ad7753151c7b064fd1327f4349d07a9e2c2dd96cd8f6bd8c15da577d))) (k 5 11 0x19692aa65ba845a912849526cb62716449296f511b2548f34124a5b96ad1))))))
(br 132
(k 6 14 0x8fd6c83aec51ac2869ab2b0932dcd56896218a548dea3ab25bb457111f41d06b15a9592a449afd434b20e8f883a3ea19e858ad61b41125b88d92f6a22a4b51c4d9a0857d2cc246d42dd)
(br 108
(br 135 (k 4 5 0x8b92a74cb20e929970d) (br 110 (k 6 10 0x20e659cc83a4a2d5961c4612c73216c871c7160b11790f531c6fa0df2541ede8f24a1bcbfa0ae24d6d252cbfa4892cd4a553e631b162a8a630d) (br 160 (k 6 9 0x17f531f4988d12d64b6f0b12dca92353a276a6a12e6239434d696378f24686f2dd355fc6c958a12fe4b45) (k 6 13 0xcb3b13a86cac47aec237315baa215398ab2b529f494f4899a9515f5691392cda25891b54e62b5548d108fce55968ad45acc51a5152e234b116e54ad5434b))))
(br 104 (br 135 (k 4 9 0x13b08b54932b7174a50a0a6725a5d644ed2531) (br 150 (k 5 9 0xa18b583a728fa26d51aa44d59a8a934514783a869caa698a3c83aa641d49b7a2a93a8f1b) (br 160 (k 6 11 0xa32cca4e443549d8fdec579834f24b390e63d89d51966b521a8313a5aa34578a95aa5c30451adca5549259c8b528d57a489990d611deb2bf) (k 6 10 0x4f4a52dca19ab3956441aa62ce364ecc462a8660d539cab246d5398aa209d516bab992f4927aa5ab6a8d64ada7686ce6bebf)))) (br 152 (k 6 11 0xa751b062eea68f16a4b97e87a7487c34519665f9ba96c6ca08bf50847ad569b78a6d4e5a4f44f543411255054f45976bf4b63687a1ac1) (k 5 11 0x29f1b43447d51928b59ea1a47d2b49441d4f49e7a30a2b1b50d0420ea147e8262cb42de1b0f))))))
(br 132 (k 5 8 0xb115a58afc8925d01504408a31c6825f91244cbd2660319) (br 128 (k 6 10 0x47cbf43c5aa1f1352c24f075853d8797e9cc951508d608b553d1228d132fd424c913be843d2d132fd7a2845aa9e8916d2973218a04992ce7b19) (br 88 (k 0 0 0x0) (br 138 (k 5 12 0x104a55644190e38b0666284cba0c65511a50fa2c8e2a18cd248ca26a495b391418ca7256aa491) (br 150 (k 3 4 0x5fa26a114ac1) (br 140 (br 96 (k 5 8 0x1f43885b1c512b2a357d2f4c093f5a6b21f4812854a2f27d0b6db3d) (k 6 10 0x27a991842b552810a98997e7108b26502b0a2445a66a388927425518a3ba91b4ceb29e88ddbd5f24b3f146992be9fccc3d92651d1e2622c2fa8d7ea1)) (k 2 3 0x51d04bf))))))))))))))
  · exact (br 128
(br 106
(br 89 (k 6 14 0x16a0c853391233e8ea46c641f4756991942c89b4c8d878d3234da5196a990921348d509648c8a51b446a9a36d15326112369923509a4348b244e321a646c3c6d28a52ad532710a35a906d1) (br 101 (k 6 11 0x123a7acea5a32ac9ac8ba8c5a93d8ca1ca4a728c92943e5eac91a43c9c4a54b5a9355a52987917445295e63313) (br 104 (k 5 11 0x1679da868349c49e574f17c772daae95aa6c1c93a1f1f23297a1f13) (br 74 (k 5 9 0x41d1310b69917452270f1fc89a8c910d22094a34c8d4c922ad) (br 80 (k 6 13 0x9711cb727625e9e51d2735cac5f06b2c6567708ba8b3d5754d27693ab52f3592f43963071391a68a4ca323dac669a4f1f045d066b24e41a567b28c8caae6a20f359d8a32ad0d88a5f13) (k 5 9 0x4648728c8d104a511a699a444e5234a44899762529dc4da699))))))
(br 134
(br 145 (k 3 4 0xb32574f4ed27) (br 133 (k 4 6 0x4b96f412aca2a772d23ed3) (br 148 (k 5 10 0x30ebcabaa6a4b0f2ac14ab51247f43e4e44e772d34c2c66341) (k 6 11 0x294b143cb52cb2d15f25c832d46faae5a4bd2d2f65ac9d316e9a7110a7a78a72beb6d165e524a92c6634115b96a9eaaabea38a72ce4e2be87cad1321ea72cd272de5f3b))))
(br 85
(br 101 (k 6 12 0x24a96a53454c4bea5aa6b16534dda2887d8d0b938dd98cbc42c55616548ff4f253312534535cf48d14d0bd8927e2245e6a1a327233179492928f635365f1305e6fa16a3) (br 137 (k 5 8 0xd10c85ea6c4427c8d2c54245d8b351322290fa6cbc305a329) (br 131 (k 6 9 0x4c4bca9a284dd58898d352a34dbf1116262cd44ed31a689f104b1bc8c54f48b231a2628c53769b2f) (k 6 10 0x48e76a2d1d2722e98a8a1388e938d12856e8312e939113042711cdf49d074f0b1508d64aa9e689ba77))))
(br 148
(br 137
(k 6 10 0x31445d5fa198b4b0cb2ee4f2d13b9692d65976970d4acf4b8b8cb3064e50e8f19096dad9661e5ea6c3c2ec6b5692a37d8a37d4ed3)
(br 157 (k 5 10 0x11934c48e7e9ea8e87a5f2b1114952737d2fb3acc59d2537d3d59d6c8ca1743) (br 147 (k 5 9 0x8b2228cd0d5b03dd9d5988a8697acc87a5eac91a4451948d0ecb196a19631f) (br 172 (k 4 6 0x5753d26b0f464d316731) (br 177 (k 5 9 0x52c46a552f2c53d11743e9650d25444b74a92d43e5e9e96345) (br 187 (k 5 12 0x8bc3cb51a651d0fa5939495112dd2a52d0f5194b57d5525d4143cd3536ea4b50f9796345) (br 192 (k 4 7 0x34d230735694a628a52355229d6345) (br 162 (k 6 12 0x11f5fd6f22e87d9d470d3b3a1ca19479ca225ba5445d47a5a5a59e1ea30ad5a92e87840a55a6a6dd429cd38ba8e87cf42b52d4f56a87cbc4f52d539a2b1) (k 5 8 0x16e9ac3d5516ea1d04d30c5574d3b396e8ba8f23)))))))))
(br 145
(k 0 0 0x0)
(br 57
(br 162 (k 6 12 0x47d13494ac966a6a4aa0c3c5699626563254a75a8a52d5ba1ac95549a2374d158c5c4494a469324a9662249956952629630b0cb162838791943d2e4b4ad5a8872c5a711) (k 4 5 0x51a267d1528cdb4629a359))
(br 162
(br 43
(k 5 10 0x2265da5d274954b43c5a9ba4ba1e69c5c146812a5965998b0b0a321d968996711)
(br 36
(br 136 (k 5 9 0xa91a22d65a7d2fa1d0f419487549a258db45ad74969b54d) (k 6 12 0x4a94611a6e9a4995653997d0445976504dd43e2eb10a137552a4ab29c94134cdd1471943e2f351324a94e5994b2ce6a4d46923542aca9a5498a29d630b))
(br 29
(k 6 9 0x14142d591324495335216b10d14c8d334963110d33488744c8a28cf6589392c4229637937d4d8b8c52b4cb85854ab24cc3c4ccb65e81)
(br 22 (k 6 10 0x88ab268a65795a488d2488a6b192a42b5115a9a64d5118c88ca2230ab4d11a2b1348d314236ad4d14c95281) (br 15 (k 6 12 0xb15654d152ccaf24bd32aca728cd048996644e2f3b292aca721471943e2f3525ea5a7a45ca72dd46589670b16a1a4992a65a1524acb58d0e8b1b6abaa692d3689528d2f09f40a5f135696711) (br 8 (k 6 9 0x564aca329cd0489cd4ac9593756f4ca9254a732f1194e55ace854c66da272ad344b1ae8691944d63258a72a4db4da4665b11) (br 1 (k 5 10 0x25cb749ca0aaa8c92e6e9a687c5c1acb3a5ab24a94689963110dd54ab2a4a732f) (br 183 (k 5 7 0xd32d4dd4649696a29da71119659c2caca925a9bb2f) (br 225 (k 6 10 0x49cbaa969e8a731562acc2d3b0b18bcd42c481227320a95092e5aa0489b4ab32f1a61a6ad549322a52d5a73249d2d8cab311) (br 64 (k 6 13 0x10f4b4b157d5925b4d196254a32c62f4124f474ec2654689963351254c52da5b06baab22854641cbb29d2a27c7b899631115a128da18aa2ccab24c9522661e089568529ece5592656a2665b2f) (k 5 8 0x25f415645da5eb10b74c9528ccd49aab258c2c628d1bea5aaea9a464a92655a464db11)))))))))))
(k 6 13 0x9593ac67d24454a1e8cdb468d644bd19a18be358eebf8d3a7ab659d3d4be5683cec88a5e5d92a2d4a9659a313))))))))
(br 110
(br 136
(br 134
(k 6 11 0x1274649d02cce549224ea529395a44ad6d3334a8441513a1933939058c98ac90d31fcf64e4c93890729d46b115f3f893c74a538a3299)
(br 176
(br 57 (k 4 4 0x344b11925895947532ab) (br 50 (k 5 8 0x2ccc50f67d4c4244b164ab21fcd3315128c932ab) (br 43 (k 4 6 0x262cb34cb32ec8b92e44cd63ba56ab) (k 6 12 0x1792743fa665190f28c7f3153ac911353d1d44da493a3b4913b5909d3f9a638a646492a4c98a324611c4892653b1911348b52466daaca62227274ac35997471971724e626a299a8eaec1cae9dd5649))))
(br 183 (br 57 (k 4 8 0x4c8e244b2cd12c47b14f93a864bd274760eab) (br 50 (k 4 7 0x9318a7b20a89b2c27491649a237d6234d32ab) (br 43 (k 4 7 0x51b2d3b1ecd3266bb06b938ee53e2eab) (br 36 (k 5 11 0x2847f31906cb28d3b1a27b34c99aec32c2793b0e44d4f32e8e3b94f8b897c4c97c74a6c9e0eab) (k 6 9 0x12b0763fb4c83a4c3ba868394e7b2324cc954164e20e9e89b2c18666bb06b09e4ec391349d4f23244b2e8e3b91953e2e16297c4c48d2f649bea6c74a6c9e0eab))))) (br 190 (br 57 (k 4 7 0x34a74bd0a34ea64712c4d1) (k 6 11 0x1a489946c91c48ca0a56a448990e51a64d120eb1132589a24888bd75059984cc1d191dc97a88a7a3b074ae2aab14f34519ae919c48b18292e0fecb1dd56571923893268962264b1315514555665)) (k 4 6 0x117133270df534aa358a3506bb07)))))
(br 140
(br 130 (k 5 10 0xa5286cea72b48fe56aa4a8ac25195a89244255966f95ad1) (br 139 (k 5 7 0xa092268d14a2b24688f664932254836faac6492a9d) (br 154 (k 3 4 0x14f51531131399571d) (br 142 (br 134 (k 3 3 0x28c4ca5559) (k 6 16 0xa95040e6a2268c2d1053b4461505534c8b28c2992347d64828d451232d5232c7bd39cc39e642668a5291a6287d2959221d5248df4519be514bb83dbc264e7610a36489ec1ccb20dbeab)) (k 5 9 0x132346b25e9929dc1c4f60e9cd1c8395a9ca636715a59a7327)))))
(br 104 (br 78 (k 3 5 0x91c953145517) (br 134 (k 5 13 0x16221cb14cd4458aa49cd65274bd3114697d0493cec93c8c6594705) (br 85 (k 5 10 0x1070b1226914ce3a8a8cb82aa4359063b895a5f1d83a2641e4a8ba0a7f20a9292b44d3327) (k 6 15 0x93c753b0a9152a4a64b18ea77511798ed052345c2a5332d4c42827128a99aa47f49e3a919cc568b7b2ca337ce6b0c148ba4715)))) (br 100 (br 130 (k 4 7 0x10d2ac8683fa7662cb0ff4907f4ea14a3) (br 134 (k 5 12 0x4e4456724e6c2b891538cbcb1564979bf310afd154f97963411333b28323) (k 6 10 0x49d3b125558e71d2462ae3b411418ecd420eab8ece447e5e91a3b311434ad3144d5355a8b2d26241c774ad3144d562632f45d3b15))) (k 2 2 0x14ea3)))))
(br 104
(br 130
(br 137 (br 140 (k 4 7 0x16515d1d25693b5493ca437992ab24f53) (br 147 (k 4 9 0x2be8792ecb20c930ca11b5eb6b06bb2ad2b) (k 6 10 0x51d172d6a5a52889114a56d35a567104a6f95a6a843d9c559434745c92284ab998ab3561e2ad22a9176958b15591132cadb38abcb8ae3b8a965d0e2ae2e7f))) (br 143 (br 152 (k 3 6 0x15a3ea3a97ca561) (k 6 12 0x16e60ca4349528cb54549130d1aaa6917a18c95bac26255f54543948a91a6822a68bd0e33450cb9494329b51a2885ca4c9516c251693631435368a40ac2465aa86d3c325295852b505196594f27)) (br 149 (k 6 12 0x57d2f43ca19528cd9c3195232e3297232a712225caba18ab3f865d14c14c5434454b8cabf4725e8eabe8791d59c88e5c4a5498ecbd5f43d062fadc2a622aca32b09562b68a465ab27) (br 140 (k 6 10 0x19725d3145c50e8e4762ecb083a1943b98be37c9c8ba4f6724e49d3165d3c569826fa22a71be88a1a2a4a3285aab3) (k 6 14 0x11d56488ab2a8a468eb2c19254c45614a5972724eb329d4f11728a224a125d569488586aa5964190d59821e6f2ae8e43b2cfe252b992921929b090acb19653b04ad93894992cb17d6f31)))))
(br 140
(br 137
(br 148 (k 5 13 0xa8ad24f5256251d35696a9ab6546671751c6a8a9d9d9761e4b0f1ab27) (br 136 (k 6 12 0x31ad098b1d5948eaac2629fa7637a73455f5253d8b7d753125d7d8ea742b53a509791d49d5952b418a3a7556d5) (k 6 10 0x3d947328ae495394ed074e8df30507b78cb2744351432d2ea62770751c2f5e5571d20e20ccb2ecab8ba8e10655c5e76d5)))
(br 158
(k 6 13 0x2ea1a3a9024e54a6aad45119652aa6a291d48e1a4085167eafa4f43494df9482562e2396e8ad0cb36aa0c2762e858a1b549d8ea84205965d9065390d354d643a5c5ba4e4a51d274df1bd963ba16ab)
(br 81
(br 143 (k 4 6 0x2871d5d4baa2e85ddc64d3d31) (br 165 (k 5 12 0x12b32e3a264f69d20491a3aa7a5665aad0b23a476629dca494e2c8399753166d5) (br 44 (k 6 12 0x45d290d71d21b312168ba46222a72dd1741e3a45d079d8529751130663592b251d1741c5f8e91741e9f9f09dc753183907a78839588b539676712b24e3a2a2609231dac835c76eb91) (br 186 (k 6 14 0x4ac20e816253a98929354a556915b6aba575318e898c756d2b403770a2dde3a6aa161bd0732ca78be8c56a1a2566f8eadaacee49895a32d074acdf8d) (br 200 (k 5 7 0x17795ab71d099144c12463b592eea9a8e51e528ba4745) (br 198 (k 5 7 0x4a4d51ab5914e8ba9e2760e2cd0724aa7b3853d9f3e6f) (k 6 10 0x14332ca741d1714e8be7c54e3a9494329e2e45d114a488d1531ac8a741d171078ea6359cfddc92855a571dbb951b6892a0f1dac95998ee4838d6539666a94314c6b29e2e53d4141d474ed0b45eb3a3)))))))
(br 74
(br 172 (k 6 12 0x5e439be8593b2b0de5317c7725a13a6fd0c88de63a98b2c4749da098b4c6da48c1c2853165926a7) (br 179 (k 5 10 0xad355a5274df0df419165586aaad3a5dc1c8ea4694cac49c7ca7) (br 200 (k 5 9 0x2b55d2bb4b5b49493aa5a3e3eaf262c7462a3f27) (br 207 (k 5 12 0x1bf455693a96ada52e3a98b2c6aa528b196a7a0e95aacbb) (br 165 (k 6 12 0x41ab47d5752d0b724d07446868f98b1d23b6d2822ae3a85895d157b5a5336ad3c276528ecc420e0f3b) (k 6 11 0x2dab2c455d16b0b286bca631d286ada5653ca4b69798eee48e8a794e344c59695a0e539bc8ba171f))))))
(br 172
(k 5 10 0x4a58b5155335453cdf4189a929971dc6aaa74f65911264c137d2553911355255993b48e0e87)
(br 186 (k 5 11 0x8f94f1d14f1128a11fa2a1e6b8ea7698882475314ec9e4c4bb4b) (br 200 (k 5 9 0x92c752948c43a5a4eaba294992449d8e945b685aa2ad523a85aac9da784ec74bb4b) (br 46 (k 4 6 0x20c7b0ab2763a98a774b) (br 165 (br 32 (k 3 5 0x13b1f54f4c49d) (br 39 (k 4 7 0x28e8f92b47d0f45117a2db53118b2760f3b) (br 18 (k 5 8 0xa093ad52a66a90f1d5b445daa859075ad2342d0f4f20e59ced31) (k 6 13 0x514a55b50b53d3110fcba922fc7421d2b6aa468b8a9ae2aea72a89ae3ab6923475412050b23a85aac9da790753cb39da63ad0e624bad9494f4edaa32d56274d54a50e33)))) (k 4 7 0x458f65dc1c94acd1f0f6a7))))))))))
(br 134
(br 145 (k 5 10 0x831524c562c1ab22dcc5518a2a9f4197c1c9e9312165e51b2c9ea5eb32f6a8a531f) (br 135 (k 6 10 0x3253d56464d949fa7b1d4eca29074963a9dd0454af2ac9135125eb4b545b9962a4c549cb797a4b29) (br 100 (br 133 (k 2 3 0xb11aca3) (br 142 (k 5 11 0x4a5b9664a9625815e4a392e93a536156458ce42dd6341) (k 6 16 0x11349c96a4aa68bb9635fa2b36c8b0ebe8a7b732f28c97c4ed2aac45591625865ea6cc45496ea18a998ab34112f556222672f60e82aca633b0b193a6329))) (k 6 13 0x445291665d8b7544a94a50bb99594f4a32c6be2c53d4a50b3795925f394a5064b85ba8d3d2c557412821975f162bcaca6f2724e53350a0c6faac2653951569368891296a97888b4a5cab94a172d))))
(br 138
(br 137 (k 4 7 0x13ab0a629cc74d525a57c97b161f29) (k 6 9 0x91cac5396648e574f29e95cf4a093b9692f44592b1a1f0716196a5e9c8c94a6569ec7491ac6879931f11150517475564bea62222e962a9b089750d413265331))
(br 136
(br 137 (k 6 9 0x11d5f52928e9d15f25e8a50d275e533558a96a92f37d1794cb48bafeb7a0eaf873204a392eab23a9d4a58a25cd538850957454cd534b) (br 131 (k 6 10 0xde419425a94b48cb5b793b314a9bea744194127542525395ad145192a1be954948358862a765eab2b249d5548e922ad52d5) (br 149 (k 5 11 0x1066492ea5a1e9189743efa9d1395ba1654a1e93b54a38ae4ba4e5b92741aacaea4a98a9b29) (k 6 12 0x4eb156d53d2742c4ce4e5496e85a522745d12997c9cb798b2c4ea5298acc53a4e20cb729d27b792729f2ec6927ada162b55f4ecc94fe52274a5aaca5a5f454a66343))))
(br 148
(br 142 (k 6 14 0x11316251a8a4890e2dcda2dd0b5ad2cafa269e8c995a62831929726295a26ab0b1649064b957411aa9895f42cc52de4a97c3c8ba1e244b5092c943e3f2d) (k 5 11 0x534ad57465a828f8c5204b78795664a4745263590a93161e64c4d3b))
(br 150 (k 6 12 0x272b135465a972f22f414ec5babe62c8c2ae4f0b2726a8a6982526c2a0a72ab2f2a09522c932d5839453253921e5ab563e264c150d4d1576150443906d5958c154d612a6b0996631d) (br 152 (k 5 7 0x14b43d2329b412b454a8241cb3918a5b24b51526496f41b089d2a54148ea71d) (br 156 (k 5 10 0x52c56d04c948c5155325ca135483aae9641e822a6a2c1d3d47e471d) (br 160 (k 6 11 0xd5304df5342a6469da4f0720f4916f66464d844192e5ab5657432464b96a64c7c152b15469a0a15499345354a8a8685aae3a0fec9524a94e89956c941438eb2d2b29cb39291d49e3f3d) (br 158 (k 4 5 0xd55354b24687d245590f5096a24ab0d26971d) (br 142 (br 145 (k 4 7 0x2f2b8ab30720eb316eb3caca99ab1f) (k 6 13 0x224a92ca85d244955639aa6494958c592d268abc94952d2b12ea5a755315cab1cec24ad1341eb2c923e2b68fadd0ba5ad4145a8acb2f147a4cee0e54d0b2ac5096e64d464a5149d3563f0f)) (k 5 7 0x324ad534d548c49daaaca9a14597a4685a759351)))))))))))))
(br 101
(br 96
(br 134 (br 137 (k 5 8 0x94c3c49c87c7e52c925298cb437e52549929cc149c9931d12f11) (br 147 (k 4 7 0x82a7a8f8b2b52aa8ca47332330f) (k 6 16 0x91a8243a0a774f4a8cac51d1f82c65072326491991a52888a8d1e0a3165f31232465078ee5483e2c29d6741e3b8114782a5e255054be3b7720a88882d45653163b6d25a8296a4bc4117505878db63))) (br 148 (br 147 (k 3 5 0x89a0a9ec651f) (br 142 (k 5 8 0x4c462c652503f2b232259322d14a648ecaf9527318aab) (k 6 12 0xe2911a48ca949298a8ce5464a23a913d8b93d5368e5753db3cc443d1789a3e8ce2c92a1e27b1751d6798e044d64a8fa3282ddc43e27631534be2759))) (br 85 (k 5 8 0x8c90f83a4e6b13192a0f2f24a88a328ea8c8ea2a8c89f4bd1d88c4c1947751c9749e3305) (k 6 10 0x4650b0893251998c146490b8ca2a22eafa4f192331f828ad27a93a9689c644c6330540893c652d4550554513524cb53))))
(br 100
(br 130
(k 6 9 0x9ccad6d227492931f12d5b51d3e91238cc4204da2863a1023fa84894ec64444654e94a5495d2333337d430d)
(br 137
(br 136 (k 5 11 0x1313e8ee4b98a4651d44aac439cc3168e988a92d52e9d29a96ca44b90f0d) (k 6 13 0x151435314b539454284914653a558e69c8ab98a1b1d09146455cc63b3521e47d4e544c550ece25f335ae8e93ca4476629491d27c9d26481073379291ce968d25e3317))
(br 81 (br 167 (k 5 9 0x44437d421fc674494e19c8741a7438a62839cc83848c5d478ca56ab21644a723291748e3281) (br 162 (k 5 10 0x32ae62991262c95314aca388fa9c875269645d5fbac650d) (br 172 (k 5 7 0x525434ad254a50d24a94a568a929585158c896925694e61b31) (k 6 12 0x5598d3f29492ca450c344648cdbd3a4ad19559024665286cc48ea222971d8ca1b8113592a5288a1aa1a338b2322762296953584508daab4a63b7723296a2a88a1a584ab4363b6d)))) (br 151 (br 134 (k 5 12 0x2851106547e822ca4e98a7714c6588a7295d14a28fec385d87a473132e538ca4e60f27) (k 6 13 0x2a28ec952b47ca9a8aa6ade8fa3b3107d35d053914192a3f2d11d92a3e4ae6293ca4a2b16a1a9e8ea564ae6224eab83c4515)) (br 165 (k 6 12 0x1311cc8153c8fd14a284a68a88c7632466622628eaac8183a3e6b25225b2547d1935904b3abe8fa2e47d314ae8a4f1318ea46889194c51f41cd65d) (k 5 7 0x93949afa5b1d21a83c4494c8c4ea8a86945919459a90d4965359))))))
(br 136
(br 84 (k 6 12 0xad4c51909d1f489245561aa7f22d4243c914ba548789d4ad0d4bcbc0fa48a55564352e4b53143507979744a89d55a324bc4c4ae624a4b32763229cdf49e1b05) (br 76 (k 5 9 0xb392913476323891d4a89544e1ab50b586956a125e4aa4e1fe26ad) (br 68 (k 4 6 0x9d2ac0f47d408c54e956a1) (br 64 (k 5 9 0x4e9a44e95b191aa27475314ab4c65686ce4948c52b4a344e3291) (br 80 (k 6 16 0x4153a86b54a53140f5aa56a1a4e9642b4c54e9136a95641c95a0f59868ab356f2436d26928a6aa1b3920a2895a5280eb1d1650eba92a89a0a2d0f49d2b5aa5595928c93a626fc161b19) (k 5 8 0x29a96ca4ad2942b56a4bb5418a491a5195aa744ea628c94aab))))))
(br 80
(br 130 (k 6 11 0x11a21cdf2d55a811172d57d575036147456a74b0a3e6fc34ab0aa6757d2353da29334353db6ab28ea2622c9ead64ed5) (br 133 (k 3 4 0x5654f21ca3) (k 6 14 0x28c52c4d59514349524698a5654b4f51328c41eb251a9689a7a876a9252d4a74ea1a55c746f8d551ab25651d2b696274df8989d3552b17046b551f67d494552a519454c51da58d54767b23)))
(br 152 (k 5 9 0x4bc9587a3555505232d6979bf0512e37d562751b19) (br 72 (k 5 7 0xcab51c489ab44ae1e918a0c95560b28992aab8c91aa9) (br 68 (k 5 10 0x274812c240ad4a504963a8294b29a88e24650540a72a9) (br 64 (k 4 7 0x4a8beb5294ad22697919828ab35919a0a72a9) (br 56 (k 5 9 0x12aa7a4e9ea26b52b4a504593e4e8ff1982a722c31922f0f4e52ea9) (k 6 11 0x952b456d448588e8fb0f1fe5221b0f4b5234148ea969ea262b60b19a8899d4672a912a208a25295a514274a28ff751054b4aa7a82c655341))))))))))
(br 98
(br 140 (br 100 (k 5 7 0xa2434ab509758889d48a8c518ab8390745c814a5bf13) (k 6 12 0x7b15a6b254a325255a1a4a49548c5721b111d6f24a50d6f8a9a1a46a2255d3d2b47e16c121e4b95634c972ae264aaa425513889134689d44e3aa1)) (br 136 (br 137 (k 6 11 0x15a399ac648e67b15c4495b2910769926814ac324f634e56afa74969a649d47afc343796a1bc51c5cb5359172d5336154f2f906ab) (k 6 9 0x2245353cad286a795aa713ab31593285d2c4954087b4e8a32c49555c1c2553a25cb749d0755a532b0a72cc9fa0d29968b3af8b3919a70d)) (br 96 (k 4 7 0x8120eab47498c3444e1eaa95696a4729) (br 148 (k 6 11 0x42c950d12b6fc4c44e2e53a8cb7087a5a4590aa7519136f8955bac4589465b95a9114e24725435336f95aa9) (k 6 13 0x1254750d089aae4a2763e13a9d9568fcbd2313a55ac31d98a5a157318a8a32dcb4a5a91cc51386b2428cb144d1d64a5a3262a11db4a26c94b61a3255339)))))
(br 85 (k 0 0 0x0) (br 89 (br 131 (k 6 13 0xa12765dc7427543232c28689695ad54349d50c44869433923a8687343622891428ea4613aa121e8ab4e229caa4286233109d88a442ed8b4ec8fcae5e46546c9) (br 100 (k 5 8 0x146889945195c29cf6359cc8290e898a3a4e53cbc50a23134c837a3ea70de8fd1d470d) (br 136 (k 6 11 0x15ca75f4f6959769d0d6549cc9392f4c95329142d5176698691150529489976529d49d508a1449192a5330d) (k 5 9 0x44c714144c94749daa1c49986c65412333106fc6532911356a93a9d850e8ed58e8df48e1aa1)))) (br 86 (br 134 (k 6 13 0x20a899a651c449d927466564a52d46541445053d92b1ed3b44d4628e16143331b5055db041ee0aada761ed1a4b976445a6a923299) (k 6 12 0xa113250c5c699065197723089d44615950234c44a0cbb4e8e6464a96ac4428eb2c4525a2aa7391112a53aa9cc4c1)) (k 6 9 0xc93042a4d63d9171912f989828ca22810d388a334511695883889271930f979a70d08d49d925487b8c9a69d)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 0 := hmem (88, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.main
