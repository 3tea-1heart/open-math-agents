import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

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
    ClosedState 115 238 (0x200040080000400000000000000000000, 0x10fffb2842008000000000000000000000) ∧
    ClosedState 115 238 (0x400200040080000000000000000000000000, 0x210fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 142
(br 110
(br 134
(k 6 12 0xa31c5622c51311264a90b52c892175414e47d1c5524c4494447134844546bf272b544932d11a2d09622c682acad2a492742e222c662c9146389124e4acc1d523c93319)
(br 141
(k 6 13 0x9eaa42ccbf9ed243328bd067ad9292b114f68a8258cac95b246cda513226a4b060bf6899307adaca14e93b467b39095b64d124923da88bb67333116698a8625d4789a1711)
(br 85
(br 136 (k 5 10 0x49d190927f42cd324e8c8fe859a7a7232938fe859a7b524e8c8fe859a26c93269e6497) (br 140 (k 5 9 0x73225525a98926522cb0cb62499ab94f9ca8e4ba8c489322459307) (br 108 (k 5 9 0x29c6144cb5091504a19e842aa5352366295b2c89a64235064491ea392ea3) (k 6 12 0x48c1ca10cb2cf1241d13649076c46fcf54da48a8a7aa91fd322a549266e237ca32a3075357513d548fe99acb442a492a69325e46164d0414f0768a82508a32667b39048aa48d6594632d9331))))
(br 93 (k 0 0 0x0) (br 149 (k 0 0 0x0) (br 162 (k 6 13 0x18329cab94e8f17e4915da3395a4265a250963490bf68d4441db34104ca44395445391b5765a0e2824cb467319232c9) (br 169 (k 6 12 0x15124497996d94c46f94638b44c9051a0ecb68ab628d929dafc839beb119697a0e41c87519be244d94c4a1146d1196adafc85ac51e3b08f659a606b839cd464910732d7e5893128451b44bf2c51e57) (k 4 6 0x34ca32c4bf0df5897a59a2d0b))))))))
(br 104
(br 143
(br 73 (k 5 9 0xa90e23191a54a4e5b1aa3991e869ac839aa4e91f2b1668b) (br 89 (k 5 8 0x2345f9cc46a7423f36398962d4c985ca49ca830d16a5f942d5) (br 69 (k 5 8 0x6f17f4c56a50a3c4b8c9ce93225ca494a9aa8a72a0c349d) (br 57 (k 5 10 0x2fcb12dc2f96c6b1225a94e2fc9754883d4d9b60c4b435824156ecb1630b) (br 53 (k 5 7 0x16a4a9828f30654a830d21654b544369e2f8d5bba26a3) (k 6 11 0xb12fcb705f47d2c4797ec18c925cac2fc2c5f89d4b86308649cc6b547886ad54e3549d1123e8c649d7e8f548438fb2910f0d6081f46d244b625a3c6721c43a5d6ecb))))))
(br 88
(k 6 12 0x107a492a8f29c5ba726aa22988d983a0c0fe85a3cd5459ac10646a2e0e9ea627344c2dcd523d166f9b24eacc35a0e274839c438a34b742d0643cc9415661c51ea3)
(br 165
(br 137 (k 6 9 0x949173185198cab432a616655559aa94c64305565f946438b549966a911b4e54d58cb3558915b4e62cd3a8d) (br 152 (k 6 14 0xc12226f8a95451923557b511a5b8a9545430d2a49b29cadcb7c65579916e153075451951ca7096b755924a190f4fd47559cc46a74979bea1a9b2925e9ca9b530975495b5ba871b) (br 131 (k 6 13 0xb32856727297d0c4b473b79391c6fa4e9498d9aaa9db42d4c9548a4ad52d285175b855a73495451b9d063a189d468d55be446cab29ce14a8a72a1a765165b19) (k 6 10 0x1431b24cadca0aa36d10e2354e504df5bd249faaea3cf4a793a2dcb6a93575fdaa2ee43a9f57658d517f539c86cdbd45274d5888398971757d572670f2de9fd3e8719))))
(br 55
(br 137 (k 5 11 0x77548feab29c4b95653ad483b4ebba8e468ae3b90e53acc4660e4ee2ebf) (br 131 (k 6 16 0xab22d2b41996598e247a8c519ac55e4443d477529c4199643d6464a541cd562d8d6545759d9968d851cac6b46ede4b62abf) (br 134 (k 6 9 0x32c6594e4e50e465232ecf419c874191e59996a318265891b2c8f2cdbe8dc149da3665a9e53a4ebf) (br 140 (k 6 11 0x2cc8f53c9d1665fb5462c8753eaecb0c135506bf8934a905a48b35387353d97431462cd4f9e97f3909d5192a5bd7f11) (k 6 15 0x22323324a691b88aa32d0fab692b41253050b70ad565bcaa53c7331aa23f91a4e6a64e9895454d94a373128296a0a56494aa7054b66287d0c91a8254d295052343e633d)))))
(br 44
(br 198 (k 6 13 0xbf20aa0cad4f10586d0ca0a2f3d25a2b286c14a14b4d95b8aa305115484ea365d46cc498a82baab211b315fc1c94a62a88aa888e21c51b13) (br 187 (k 6 13 0x15144435505ab8d59ca231903eafd134163343115beaa6b79274bd3a6aa370723294a832b16e3245457945717993166fa5fb555853a26abb793a283756254d94a37310bf8ca823060a44e1f0d) (br 231 (br 209 (k 6 9 0x29d5b17e82c654317e8dcf4538cf2b2764ed464ed0e97c1c94a32a195210e5d46cc46595695a3713) (k 6 12 0x13141d964c56f41eb68da5624c979dafc2f93141ce620c979da8c6aa5286a629ea1c355298ca5a41e1f130df46ede46f1305)) (br 209 (k 6 14 0x25a82a832b17f6756d4f25a43e1b43282b2cf51710d5b932659821673d4a5414b5aa88c649d92d518d543a5f07022cba82946b52856e2a8a34bd05324875484e91e5d46cc4548aa388df1c51b13) (br 137 (k 5 8 0x1b288a72a915471196959566aa5319236839be8d) (br 131 (k 5 6 0xa9244b515b39943c587120d5b9da8c8691e4e9aa87) (k 6 11 0xa32768dafc32d46b394e4e5115fa0b1917e8693b51d0c41ada3894e5f9673d2769ea6621d33a39bea0cac50cc62a84bafc8728c94c156e4e51b31)))))))
(br 198 (k 6 11 0x12d46c82cac82c3496a0a87c4c2de0a87a5b310ab5b9be88a7648d29275968d9234165621c3896e60a370586a2643) (br 187 (br 0 (k 6 11 0x20b19252b7aa64ea373120b0d237130cb8c97eada9e12b19a18ab3549d46e26465114a6562dd2954c9d46e62196bf1ad134161a17) (br 11 (k 6 13 0x618cb5483dbc5fd4c55d145f90e97a746a9972946c1fd566a8c943d3a8dc4ca186a9f6f2b38ab324d62754159cac6f96e292a8c14c946541536520fe5baaea64ea373113b32d7e97a263060b0d) (k 5 11 0x252cb98a93052fd0f4b43060a438c1b2d7f190d55f90e82a5f2b1969da3713))) (k 5 10 0x43d234a49d28635dbd1b0693260a2fe4687c34aba864aa0a4397f192aea3a4f2b0fe4392713))))))))
(br 101
(br 134 (br 100 (k 5 11 0x388c28896550582596e4548e283a1693e344c666bc91988a82432cabca52309bc94892a0c7ca1) (k 6 11 0x9ed040e34154a9243cb4d065250672c10d5a096a545654a53d60c64548e3112228ca64414bf4f6322fe22a1)) (br 140 (br 148 (k 6 10 0x2a5692269e92a991134ca637f22ebce744c92a44a638912b2d552b88a9a09326cdd4674e2c11b2d5) (br 106 (k 3 7 0x549135150511364a1) (k 6 12 0x4c493c7c4ad0c2552288d144aa8b7d37245d5fa5a6a21d27ab94f4d686285415468a889351b94d5825bd4efa8f106488a34c91a2a4c928c91265114491129cc92652a11ac150aac266a6a2afa9d))) (k 6 11 0x50d510e4609b264a3460cd4b725246d92889c49893188a528908db26624cada4c6222632960a5460992236268f91b10aab98a8416f3125489948b72646d1f4a924e54a25b33d)))
(br 95 (br 140 (br 106 (k 3 7 0x63c879e89a94b0489) (k 6 11 0x9715757224911464ecae39a1a5d85b325562ae72c12829c93b4acab6092250adc4e9459da1a45ca755977072765bc7d2a53a509821ad2b479414cca75585d9bdb915635a76595de1b11)) (k 6 11 0xa72d44ac1d2b22e878a75e5412d496c5e0f3108f98a844e54941d8295a533d25264869ca6631f0b529d6216b11549494e4a9608c12245aaa652156c128d930d)) (br 134 (k 5 11 0x8fc64a0a72284a92acb534e222c48926652284989433d28d058c907264a364acc97) (br 80 (k 5 8 0x459a68f1396099244aac232d528258a733d83a6241d114c636b3) (k 6 11 0x236a995647c1c558d94ac94cc5668fa24324c183a5414e44b64953060f3d1aa225495b47d0a5131aaaea76359767128a1ac8b478c922556a70ab23cd559a560f19)))))))
(br 137
(br 130
(br 104 (k 6 12 0x56997271dc55d9c4094632ca32b5568dddc6fa361029751d2745cd2108bf20c60aacaf5310a5698222549a69be286368d0574365240a568d894a9377375572f11b59906b1) (br 110 (k 4 8 0x222148a630d3c378a73315a88c5cdf) (br 89 (k 5 8 0x468fa14d3c5891a3e87715c53330718891e65a9c48942b514edf) (k 6 13 0x30445cb55d83ec9c5745c6f29d5649ca3958b529e36bf12a2730d164952b5828c84faa622465124445a957195084ecc5492850d465922853d525b2cb))))
(br 139
(br 128 (k 6 15 0xa9093ab37d5a5a964d671d596509a2b52a6a2afab99276aa52b4afc2f672ac8bda1a8a9f852e7365355715667a2f6763553f2976f2f3459aa53191022bade24d1e32cbb2d556dd) (br 148 (k 5 8 0xbab2c8f06965a64ad304d50d58c8bf64d6756967989a311) (k 6 13 0xe25949f54eeacb23c1a5969928a5955647ab4544d1366cacd96fbb93ea9c1c2a499346cab89929ace464a6ac10a368982d515546458a5ed1a288c9a3454e899a969ae2c8cd152f55896b45ab11)))
(br 136
(br 105 (k 5 13 0xd941d192856641d628695a41d7ea717e53a0e435aab516641d5a6ea6459a0edf) (br 84 (k 5 9 0x4aa028c92d465a25fcac86a023256632519689bf6d244bd) (br 63 (k 6 13 0x142b30a12ad662ada32d15f9390e4ba0ecdb222aee6b4907aaafc2ee1a4e90d5592751e36dd0d2bb93e345ab19) (br 49 (k 5 12 0xd52534b05ac9e1a949ab2b15b1b1ac7312f5393ecb10e2b97e8392ea30d2979aaab) (br 140 (k 5 10 0x2374f49d4715a274ad389ba176553743a6923694ddc8d93a94a7cd524e2b471374d2bb9aa2b) (k 6 10 0x14b554dd544569ba404aaafcc91478db74e214ebf324ab3743a4bcb135457350e21a2715557e55883d54d16491b2adba324ddb98a7264d112f659326aad4852ee5b27))))))
(br 151 (br 128 (br 135 (k 4 6 0x9588d55a9c6a956b516655b44df) (k 6 12 0x25ca12cc93a869aa9c5a8f2af8b350ae632d3b24d2e419772d1325994e29d6a68aac4c9621c4a3265075a9a246dbedd2ee4b8bb93a0e47da232d2b46c932ad4ebf)) (k 6 12 0x6ccf4304c9539bf3127298b44aa9a619287b44b134e5250cd34e6e2286549a729b486896329ac8c1a486896aae9bf0f374549a6a4da6630d)) (br 148 (k 6 12 0x344c917e6493c87a9c6fa732b34c59cbd29e3ea38539a2b525e4e5596b152df5361e29d3b5fc04698d5879bf1516b6598250cc1a39775f5478d9276a98b3561f19) (k 5 6 0x21e2d57f013052d2024097e25ab550899afd8319))))))
(br 157
(br 128
(br 95 (br 83 (k 3 3 0x10d21a8316e19d1aab) (br 139 (k 5 9 0x514570d651b541530728cd6ab0a36a88155964a14c51b) (k 6 11 0x245565d8f24095249d5746d0753d2937d040ba1ecf48d435aa4358241c975182ca6286a0ca15bad428daa409568689728e5e4b5193754d8892d43652d1))) (br 131 (k 6 12 0x5ace54b49ca0a9697a6a8bdf49ca1e8aaa2a5ed42864688a5f990ab88a6a8bd1487a3293a6b531625591a2b33d6354d235424486facd2a569a2d513d1558cabf4b566471b) (br 83 (k 6 11 0x86a5283111466523761b6724c25a5d464c59e4955baaca18c1234b7559277f0b74648d37d1155a1a8dacc869574f10f869022dd19235572b) (br 89 (k 6 10 0x42c43d6e93cbc465aaa2a522b97755cac49daa4f61a4f6535b52c2d5234665216b2f51cdf5594b465ab67) (k 6 14 0x28cdf12655a84dd3442d4d13765e9ea4e4bc6b2b4dd3449528c6eac4939bb59a18a13752f49c3765eaba2f43b386ed66b64b46aa5e55cae9e83)))))
(br 110 (k 5 9 0x151525314e48daa30b10d8390753e3628f1b59a562a7072b62e46e17191561c4d386a3711) (br 134 (br 95 (k 6 9 0x152c14e4a8a7253b4451b2456c6468a32d5292af9194b55f53e66566a31112a256cea1a92344b5bf94f29) (k 6 12 0x56c97dfd06a78be3b8a3564b12cb2f8393d10b2f2c54ed12542c52f4193d3552f838b153ab4428949bc431a285ac8a0a66689932342d2958939525114a4879425a99269cc65e4a5494667ab3)) (br 131 (br 136 (k 5 9 0xa74bc8ca5a5095a2b78646716d52cea485fd9d592c535adaa22c68f45) (k 6 10 0x64aac9d2831b4d4d55245f49529c9ca96bbd4ca5a6b451a29d3562e2ad1b354346362b5aaa2d2c596364093a559bc60ae29894259cd64719)) (br 140 (k 6 12 0x56c2de7a51d0c4a86b51cac50ca15b95a4a58214656983179ca362537727d4188851982889642d22f4b4d48912635956a16aafc509526489ed248ddb49ea5abeade4eaef5b29da2b3) (k 5 11 0xd54448127488dbd7d514569555262b29222a2cb446ca9276222a65246cc53d))))))
(br 147
(br 130
(br 110 (k 5 12 0xa0818cc4611c59250854afcb32ada26cb2c9c93d4e6331b2362c61b111a2ad) (br 134 (k 6 11 0x2ae665396ac123cb716294a3250992b3272a88c18cab229cb594a224652b2fd922d552cb0c1a56c19994e3eab4a88e2888aeaa357166a79494d50d1b446b2448716488dd4c8d2b46944632d1) (k 6 12 0xc9445310cb284b13066256c7c235825b8a091a5917a3691a4eddc60aeb1f6595a32d6719199a0a221771bc9555aa55932529988695759d1f460a34ad4f6322ae49966a1ca449d14949b2a0c6e3ed1)))
(br 140
(br 139 (k 5 10 0x1ba8f12a3767acb1aa1a541235a3354b250d67bb8ab2ed4f3785591ecb445babf) (br 136 (k 6 10 0x5954135459996809a26ed64599ba435a3376ce376ea951ba41d43376ca32d2bbb8dcab4bd237a35dc8db768228489404c16a93ebf) (br 163 (k 3 5 0x11b55c46d5b50e7b29) (br 160 (k 5 8 0x15d2f423eb9d5ed6b3abf3d15d4f49eabba32c9072fd4f378a795abf565674f5bb23) (k 6 13 0x2fcbd564d51ab3ddc964838ab2ed7ea79bc20f3d2fc8395b67b2992266b2dd0bab2cad304d546d4321a969aa56e457e21b4356eb2356ce47c8d97ea1b36659a4ab9a6d527e7b29)))))
(br 134
(br 148 (k 5 9 0x2fd43196a197e8f93c345335f99247ebe2fcb356e475716a5f99287a9c5f94e56992d3) (br 133 (k 5 13 0x3544cee656a9e5399695a5b111a739272d130465982c9) (br 145 (k 6 13 0x5252f564c917e4c555b3a5eac947a4aa280d5c598bb46d7e5255783e0c2f88b5255b46e0e5653d658cb2ad1b5f93c60a02648e4d3) (br 106 (k 4 8 0x13388aa6a6afc2d622a8a932d34d0f) (k 6 12 0x60b2559344acc0419660b261e6ecc44cd4f5f96a272a8dccaca9aa8954979c5876e9a61fc6d22d8d5145a93cb2b1a5acaca734e5a1a49527cbf2aeb7a8eb2cbeab11)))))
(br 148 (k 6 13 0x1232d67a12aac97c2f21ea7b997d2aa47966b7196559670f52432cb32ad6e2ae1ecbcc57e5049697e32d5787a473d4fc504bf97aae88d2531b392d23c9ea2e68afeb64b6870110f29cd15f9631f) (br 128 (br 106 (k 6 13 0x1234d424646a3a1e1f44da090f9aa168bcf4a086b1e487a1cfb6d13962549366da6d2b2b68f2a29b28b8aab3b593666a42d239ca342649555a465fa1ead) (br 141 (br 151 (k 5 9 0x14145cd165cb992ea723c29cab2ccbbb9afc5694e5fab24b50a142cb2edba28a96916cbd19634f) (k 6 16 0x17ec1ab258d05391a20992ca84d12b5732fcb332d47a0cf458b072d06927d7e58b06acc44a7ab62833d65a3f0b06ecf5964e5454f57f17)) (br 85 (k 6 13 0xb1b2cb32fd430a9eecb64e4ad2156707059c1cad344d2ac74f9789113c83d067a4a9413457f2305f96d6397a871713d65941b3820e5ecb3069e95c2c3745bab52d5165e5f92b11) (br 169 (k 5 11 0x1553750f2ec56443aae8f6597e5d8cb2ecae22ce723282a2c5c65aaf0b) (k 6 15 0x1ba53a2d6750d7b246cdabe8bd6d0b4acb332cbf2f6479165d8a0a9f2f55d398594143e2e88d1495966658cb2a4b12ce8a5d95c4588b45c97a730b4468a81))))) (k 6 10 0x2b25fc6c479024e9568d896b551b2ae5625ab14be86d1162478bf558b12fd2f50e36dd14e6e9a234d5b0a75892a8b4786894e19afcb7cbc95558d12849ccc4aeadb495568a524a9365ab07))))))
(br 167
(br 162
(br 136 (k 6 14 0x262a18fa4792a545425395a2cebf59899db55d2b52d68c6418ca9a592f9a9630717e8ca7e2b66a9891996a9b010a74158359cbfbb90b379435450b29d630d) (br 128 (k 6 11 0xa1c7d2b41c536daafc6ca0a7e9ea62a1aa31735437682bea7ab2c646e8b131eb1af34b8ba56968d58ccd44e5353556a32c955495a32ca15d9630b) (br 134 (k 4 10 0x569bf05068d056954a9269a62a1cbd0b) (br 140 (k 6 14 0x504d53263ea3ce56523f3d20ea09929ccc52d0d58b90e504d5ab8b2d5e36a394b4f60f2320e28cdd8b9aa4e4d55fcd41927106b7517596376725063656c142a305283754f5970b) (k 4 7 0x22e9cb74c923e9eb645363e95a868ba36d1)))))
(br 141 (k 5 7 0x4352d17b1110188deca9d0cd32b2ba90752ca5a7add91aa719) (br 134 (k 5 7 0x1191a68cc8ca19a72f26638a324ccbf41d013455311) (br 169 (k 3 5 0x10728669c5d2324719) (k 6 12 0x3768f112a283a6a88a3269c8c65c5c3462a95a5a8290134e462de46c5d4750535273058c87f4d4a94be2220268c552b4b52346511ccaacc4ab2a3a829aa869c8389536f88a5e8a8c92c60a9d)))))
(br 172
(br 152
(br 134
(k 6 13 0x594b152622a9911a0cfd2948c6e885765b120311a094991cbc50d499783450ad8cbe82828cb37d2f94a9b0f293470b134646575154e65f07)
(br 148 (k 4 9 0x44515095acf3f45eba5e8c19ec6446a8701) (br 141 (k 3 6 0x11112b41d6ea1c0519) (br 169 (k 3 5 0x1a3054b51522f19) (br 78 (k 4 6 0x20e6e9a3110bac48b7a44d188c6515) (br 85 (br 204 (k 4 9 0x48eda5067a6ec04d14b468c1511) (br 211 (k 5 9 0xa09174d6ca979014beef8b22b63083a678b8b9079a98b5c622919113765e73) (k 6 12 0x20ab353497f1c45d3548eca4058d4f4dda091a1bea6c05119788ba6a91d9480a7a6ed052f25e2c8aa0297ddc82a2e88a2b6325691923829058a8dd8c87d37623b5))) (k 3 4 0x10545483c6517)))))))
(k 6 11 0x22ea0cbd2b46c1cc83e2e46404dd859334f5238bc652d132ba9a26a88ccf48d53603292aa2751b4a4659a32d2f632a4a03111118cc148c8ba589a2a690750c85a8f2f889118091b4ae730d))
(br 177
(br 152 (br 134 (k 5 10 0x1414149493f43cae2fcabb2c97c5a925351183aa429e5e87aaea3a9283d0c2b56264b4c51e0b51) (br 130 (k 5 9 0x65c7c234ada28b72355640aa6234a1cf652d116264a22dd) (br 136 (k 5 10 0x11b21e9692d5b8fe4a66a54c044b56e3fa86d1236dd0659cc8fa293b07) (k 6 13 0x15351d4110fb2b125eaa6a3a9a152a1c5e83010ab5151747d5380cd445c73a994745d568dc8c8ba8b2d1971f4ad2f53d27b3550e0329)))) (br 136 (k 4 7 0x4b497a8e8da7291c343665ea4a728ba5b07) (br 134 (k 4 6 0x5052342d51524a0a8f01) (k 6 16 0x1b31f10b52d5550e5eafa5a9fa8e839414b54987a3e47e6a4e53f4d62f0112d4f5a20fb7d15f5fab54d21f3d29aa0cb60329))))
(br 182
(br 162
(br 67
(k 6 11 0x324d90d13264682a1719262a8a929c9928c91982a170d0df3449cd04d99789cd04df85c041a2b394e65cbcdf86a0251e3210691c64bf2b70f34e0f11)
(br 57
(br 134 (k 4 6 0x19283cbc2c65f1142c4ba8f23) (k 6 12 0xa0ad2a5aab1742c97a171b2628fc3c5d4a3ce62e3543760ed191a1664c652d0d1664a9524d9838bf4b6024cd0b2b71746d2351e331112d44523989b251d2346d3f8ca3f05))
(br 187 (br 47 (k 5 10 0x13952e3296c5c37e2f2f42c2fe32a4a8634e0e80c448ca3e8dc144065e5f91182a170d) (br 17 (k 5 8 0x17e58c5d0b0d58ba171920283c448ca3e8dc14a69013265e2fe22406170d) (k 6 12 0x2fcb14b45887128cad3563296c5c6fa1e96a568fa372f20296c2c8ca92a189d838d546e031126288a328fa370514d324df9791137e0a466170d))) (br 47 (br 217 (k 5 7 0xc921682c652d25e9ca170d0df83a1b1122e6faf301) (br 227 (k 5 8 0x32485a6a82c652d2728ca170d2169ac04c690b37a6b11) (k 6 12 0x5fc5d3542c505358ba4659a17193248cc148c94ea18df838df80c448792faba0f0d0659ab1743d078c9494653942e1a4354309d37e969ac1e2242d1729cb53457937e039f))) (k 6 13 0x45d2b46d0b43c27365325414d62eafa4685c64689b264a330529a9ca0e85a470d2028ca1a3660f11)))))
(br 67
(k 6 11 0x20ea39bf0d46d010b72a636a9a1e51d6586a2b2f4d4658cb479474be1a8dc4451d0f4fd2f86a3e466a705)
(br 187 (k 5 10 0x6e9a31145d1922a96a0a8caad1b1415a65e16799a934743d3f4be0b0d11f4650d82a6b53) (br 57 (k 6 15 0x5f9a26eaac8b222cb20f1956ca69be812f6adf1c374d188a329d20a8cd4c1930f304b197a3251d2f56e2291c3497a7e8ba0f1b22e45c97c45154148ba7f1955868c45194e905466a6446364fe1b8b) (br 47 (br 217 (k 5 6 0xb2aac5be329d24682a335322a9aa228cc6c5f96597a0b0d) (br 227 (k 5 10 0x5048db791597888cbf32ab12f88a2a9d22a8cd4ca3a0e27e2297c344be231b) (br 237 (k 5 7 0x22d5b2ec55d53c5aac8aaa69d2225fa0a5765f0d22e8fa0f1b) (br 134 (k 4 7 0x28c83afca6a02b2a2aa3cbca3a5f05) (k 6 15 0x4551945c344dd88a2a45d478c91780919e190755c5fc5fa25d4c14e511daaac20a69234452732f55a04445159793f991073448bafc68cbd9988a2a9d22a4ea335312f48e0288a331b))))) (k 5 9 0x41d1713fa0aca4565eab12f55a04344dd2c6228aa7488c6c97a470d))))))
(br 187
(br 152 (br 130 (k 6 11 0xdd1bb191928ca23455bc8b9ba8caac29cbf649629d115444c965a322b5a32905cd9695967335268e4ae7e87a5f0d) (br 139 (k 5 7 0x25b0747cdd23e83a6aa1aa3011a254c5eb22b3ca57e4a52b19) (br 136 (k 6 11 0x4fd5750d4714739c1c56b45010cb29cb38c9a26ea74689a62cf5d51e3280ca4438d3589575f94334cdd97c3432d439f8a934e5f1b) (k 6 11 0x5b9a6a1c34b99a71b47c86a37151a22eacb50d1b8ca9a2a489344b11bec934d198694d46d0d50e032923335)))) (br 134 (k 5 12 0x28258b129ca92649a72f10197ab6aba8e2ee7e9c94956e668ca37110cb2b62282a330b) (br 136 (k 5 10 0xa1d2d055d5964cd434fd7f190b2cb63246557a1b449fa0f4918329cd137d4196a9b01) (br 130 (k 5 10 0x1c575534ad8fa368bb44a0a72dd0a09431f51d969ca3651d395b95b19) (k 6 12 0x46d2b43d0b1418ba1f35165354c95051f4fc2b4d55f947358ba171929aa3a6aa0a332d17ea88bf3572234551506eab389c9193edf48c97ea0b1aad53456932a6cb60329)))))
(br 197
(br 152
(br 67
(k 6 15 0x2a4d35ac9f5c622546524066aa9cfd232528a94d37e0b1f0dd889bf0f0cb4450191c1c2cc95a0ca332cbb5b8cb28cbb2a6f6415159aaa32f)
(br 47
(br 139 (k 6 16 0x23ca19ba8c92f9aaac5394c50d53558767311e3f93e4b17e97aa63996c4788f2b5566b15359e329aa868fa0c9334c809ba8b12645d6d1b) (k 6 10 0x46d23808b729d43869ba1dca5add5168cbc82a326ea031f1434aeaeb395759e5e26aa8cbf0691c3ca5a86464a5c4501919239a9114365f07))
(br 27 (br 57 (k 6 13 0x50c6ecd4d312954d354167e6fa3e97adc770a797a1e9712e3b86b1dd56499a645c5c3464622e2e1c54d325114365f07) (k 6 9 0x37d1f43c88a6a22e522d48b37d5197d5c23ccb9f9be8f8cb37e5eb71963757e8fc5c4bd2a8099707)) (br 17 (k 6 14 0x1624fb372928741534b5c453526a8fe0c47ccb5456e3fa6aa1cbd2308f59d96375015fa3f171970730ecb93f52d53b3a468f9512dd9759e5e50c8fcd4559171934e2e45d2f48e0e73) (br 57 (k 6 14 0x1295053554d0543cdf2369727ea5aa76748c8dc7c25ca7809ba50e1b2f232465ba2a47f234b7283196893550e03171114365e4662e12b112a28dc064707) (br 131 (k 3 4 0x2229525eabb2d01) (br 139 (k 5 10 0xb7659dd9723d054bd6727e2b4d6cd86928a5e4f9a6bf23280a531f) (br 91 (k 5 8 0x65d05719f9bf112ca5acab0ce8258ca4689bea693a2fe1b2f) (k 6 10 0x2a57b1fd1934c88acaa6a6a2fe5268d6b22cdf5465f5711bab93550e5e91e1cbd8fe8c9292a32fab9dca0a9ac1a6a17ea950d3597a4697)))))))))
(br 57
(k 6 12 0xd921e43cbf4d62e8f8bf8dc0443d1b80b749f93fcbafeafade87868a034317ed52868fce62eb3c6459e3311097e0d4165d6e5392f466cf0d12350632464b19a9334d52f88a1b07)
(br 47 (k 6 11 0x10f45d3d0bf2ca6acf62e283072b6a5c5e471917e50917809b264cd45a97e878cb4056717ea1c5c65c3e33290ad8fa5645e33051a28ca030d08ba0ecb2ce3268a92808a1cbe1b11) (br 27 (br 67 (k 5 9 0x13f56d5f2fd2b2369490b43e3286a235710d65a565991eb7126459a6a708dc8e3286a2307) (k 6 9 0x11f07d6587f47a5c47e824c916671a294a1a889dc8f91e23d96b709a9bacb8c8a6afe021ab194163f171418ca6a58a2286a5f07)) (br 17 (br 67 (k 5 11 0x8da522171f43e3286a23571a6a72568c8d1435018f94f9721686a3288d9c48e3286a2307) (k 6 10 0x11f2fc86a02971dc80a1a8ca3e47f6eb720294a3288d9c4cd23506329a8bf3465282a23170a38c90188a1b07)) (br 67 (k 6 11 0x68c7d2b14b97a1694a3687c0480c34b5a72afade4a5394d52b42eaeb396b87c6486a331123286a2307) (br 131 (k 4 9 0x48ecac49aaa0c653526a97c450d) (k 6 12 0x32d0d0bd1f16abf09ae5d969597e4795d37cd18fa5c94a1a889dc80a528ca23670bf34632536028891186adc27f575ac4cecb438ca6a17f01346524e60a275013462317))))))))
(br 67
(br 192
(br 162 (br 217 (k 5 11 0x3646ac64356332910f94abea6a8e5465e9ac04a6a4685c350721aaaacf11) (br 237 (k 5 10 0x4d447d4741e4685c6480ca48cc1497a1680c3480a1b11) (k 6 14 0xd12ae9ca362f60e9a9aa878cb59d0f85c64a6a7297a170d4a4a6a8e9792b9ac0498a1a56e0eb3c446c9353550b8c85d535394bd0b86a524655142d358095b41e23c7))) (k 6 11 0x414456a68f20a8aa7437e469fa2234e5f0d2231b0cb8c8b356ccb8693580ca497a1e247074150f4fd2f8692f8daa632e539f))
(br 207 (br 162 (k 6 14 0x3444fd47a097a64a0a9a9aa85c648c91965ca441e32a4a7297a170d15f94a5e2cea5c7d6f3364bcfd5f4bd0f85c045f9963648c95269d2cb14d60f11) (k 5 9 0xcb0d665a3c5ba326993f82a5f0d25f530cb4ae7e4ad15404cb97a3e83c6c8097e4659729)) (br 162 (br 237 (k 6 11 0x54495c2d350c94d54191ace59d0f85c6485a6a32d1b8cca45063e95a3305232a4a7297a1680c3483907b3ab711) (br 217 (k 6 11 0xdd32cd9256d10cdc7d966aa728dc648ca7297a170d232a892b4fd1f37d7985a6b012028c9a25f96765c44868b59be99d2cb14d62307) (k 6 14 0xc9364cb25687b442f2cb3551b4e63eb39053553d59e8e87c65072929ca3297a170d10fafa32a892f54d3f56c2bcacb3abf1f85a6b0115b8699646e028ca0f11))) (k 6 11 0xcb4ac80a0a97d4c88a2a82a74162b72a48d68a3e5d5118c887cd6032909aece7e4065e8fa0f1b1059fa46a3a1e0de5e2c4bf4f5674be0e1176b32d5b46ce70d))))
(br 192
(br 57 (br 152 (br 227 (k 5 9 0x4bd5b50d3f2869fa5eada0c2b236addd46e9a3492a707) (k 6 11 0x27e8ba5e4beea4bf6e5722e97a0c91a5f4922280a2a8da1b071968fa864a51bba8bda47174fd2f47d0648cd1a492345c8bcbe0fb30cb5d5a12b9534350659ca751e9246e0fdb)) (br 227 (k 5 7 0x4d485a6b1911943e0329414809358cc44b3a0f0d) (k 6 15 0x1394b48bcd4596729fa5a5e99241e462f323a08bf9a93d59e1719038cf4d5658912b4952ccbf29e03292330514b1bd358c9436894d80c443456e5390f47d2fb3a0f0d))) (k 6 14 0x157114152f45c8122a9d22f1b23280d4c465964a95a5fca483c348b857e0ea3c8ca743c65af6676971742e322f301254ad2fe52464ad2fcafb460a131a5a6b07406224bd5f43d6741e1b45))
(br 207
(br 37
(br 162 (k 6 14 0x55caba86ade5d6f4bc7757d6743c8fa57472868fc5c9aa5e4d4cb88a1b0712f47f2e47f4e42cdf47ece1ba80d0d1f8b8cba38919aa9ac6469997114360e73) (k 5 13 0x41d9759d471dcb725e7320468a7517111399074ae5e91c348bc6c809a225eb750ca3c659729))
(br 27
(br 162 (br 47 (k 6 11 0x34ca71de3e88a5f571018f97eb7a5eafadc8c96e9aabf4723280a2297c1c6591140686838a31dc932de3f17) (k 6 10 0x88b2cbf23e97a9c7715a6894e2c51e43d7e47cafc074eb723f470772fcd3a1a3f172462c62286a5f07)) (k 6 10 0x4bd6e4b8ee4368f4927e8fa5e8b95c8f8cb47d438ba8f3312f55a1a8dc1c50e5e46e3e879495d533a38cb50d1f8b88caad0d46e0e5f))
(br 162 (br 17 (k 6 12 0x4bc7747c8fb1eb7abe4167e32e5eb727e859be8fd9c4cece464dd2ff01a190b8fc5c65a3f471464d4b18892f80a1b07077ab90f4bd4ea3905254a35b97e20288d0c5196f1f8b9234bd114360e5f) (br 47 (k 6 11 0x2cc778fa2297d5c8fa22878d397a9c29d338ca6aafd1c68a32868a34f6025fadc4650b6597e16f01a1865c64d14063f17165504d58ca6a9786fd2d3588a1b07) (br 152 (k 5 9 0x1191968ba8632ece5721a832ce6fa3e8ba8f3314eb3d242c4cb88a322c61b07) (k 6 10 0x11f8bb448591f4d62f0109129da2a08a72fe032923e8cc14297196894d80c444bd6eb3a8e83c34466826c992504c941529435a20df0d8893516e4f60c41d469792b4129e027d)))) (br 17 (k 6 10 0x465972925eab12f41b42a4a675328e97c34a59970722e83c6c46e3e87933a38a1b2d1b8b89d23d0d46e0e5f) (br 47 (k 6 11 0x26b5795a872f59c5b8ee8dc7d0f0cb2ed6e20329434ef4708cd4d1f59d436591632ede8dc5c88a5a8ca024792f86a3707) (k 6 11 0x51d2f45c22d338ba6a97a47530a3c659643d4b80ca49f9be918a1e1d9797a8f0d12f5591e4be1b0725e8ba0f1b))))))
(br 202 (k 6 11 0xbf6aa471937488c1c88c341c9aab8c048f91268a0e45d2f54d2920b0d20f1bd286ecbc9ca5f051c94741caec5d114d6e247e4731) (br 152 (k 6 11 0x15d46e3280a1b294d423e83526a6535393051a5893f05147b29624f8dd20e9f596e31110f8091b445ba46e1a83cbc45a3723) (k 6 10 0x14f2945d0568907a8c650d0d548d358c8b186c4494a0eb8a6a47cbfc18d522f3d488b7545354654f01))))))))))))))))
  · exact (br 72
(br 110
(br 141
(br 136 (k 3 3 0x53c6fcad43) (br 152 (k 4 8 0x12558cd4a124cd129e6fa2e97b2523) (k 6 15 0x17f072965fc942cd4341d9d4948da4932495924f6f2b88c92d6c2d12c46894d514665459290b7d5b68234448e4a6453341c0983162a0cf6f2b89252f250d06d2d9)))
(br 85
(br 136 (k 5 9 0x83a5eb525ec92844bd925aa544c8f648d1e83a62b128c1fd92bf) (br 108 (k 6 13 0x3094e5d978ea35a0a5085fc95628f10647992990d1284999e84ccf52b4c65e29a46b457ecb1964ba8ea3) (br 88 (k 3 4 0x11e51cc499) (br 140 (k 5 8 0xd32558451a0e32ca3b0a4ac91966fa0e4f4bf28cc992b449e92a3aad44f566839966494699) (br 152 (k 4 5 0x1a47f1d48d14e26a2ac9) (k 6 15 0x1251492a5250491a494d21435260e96974a4d35256492f28c51b2532bc97db88990da50a4ac9b08cb5353d58464a6452ca32fcc9a8c945fc1eb2d10d2469322fc954ad9341))))))
(br 71 (br 136 (k 5 9 0x48d9b5ed5b1ed0b25e2fd513163292a6250d84b0a337d) (k 6 14 0x1610629a64a1756db08b529c17d275a8652f552539ac4f4df5a8ea62966539e4874cc64a117aa98de24a97997539aa8e264a12c6fa42eded9145598755056ad1)) (br 136 (k 0 0 0x0) (br 176 (k 4 7 0x794cc65412c45ab4531) (br 162 (k 6 15 0x4940425e98b8110b9e90f3f1e5326059217a99a8c6541284b10df64a0a0326a2a4a8d7e54566309947146897d45654f4a74cb4428e4a266ae38a9a978f6344b12f60e0cab32fd96d9) (k 5 12 0x5f91283b240debf5493e4194e4c8991ecbf5897ad90a35f96ad11435fd96314b55cc3f3660f19)))))))
(br 131
(br 104
(br 106
(k 4 6 0x2fcc12822c8f2b72a451e92b5)
(br 141 (k 5 9 0x246ada2abf2928aa8f4b282bca8f5916d50e96d6ab2c1af33108d5f942d9) (br 162 (k 6 11 0x91b646cd04792d4acc64a5a5e284ab2d64a2d4e2364b5a69a4390ca5a94b1e52f3a914464a956d1f92ac238a34979464793a539525598a99) (br 71 (k 4 7 0x8ca5a5a974464ba4506f166dea99a499) (br 85 (br 197 (k 5 10 0x52d7357d2310f9895197a87590eaa8d04a1c648cd957928315) (br 176 (k 4 8 0x995648d504a0d5c2257951d922291aa128371) (br 204 (k 4 9 0x4aedf23265655e54711a4ce9444932bcacb71) (k 6 15 0x14b635835e51551c50d254c519506eed99235ece65ee9e4be4f6f2b2a0f44c496fa095163632bca8e8af0c55d712eb626093225697dbe4bb52a648ce6a7a4fa7)))) (k 5 7 0x65afc5f996a921ea72d45194e629324ac7b59a74988b32d53b61))))))
(br 98 (k 6 8 0x8f5088f4cc641a519478b54b4898db043c81197f314e9258daa2c917e698bf4e8b54958553e8b11) (br 101 (k 6 11 0xa711954adc99304b509a6c8c69d232a4a628898226860d052731aac889191f5325093a5e8a6a85b345149495925953d989494f5316cc6c31b022a5b2d5) (br 89 (k 6 10 0x890ab23d524e94211e995ec642a4b5285564e9494968b11232508a11e53a47892afca18db641351bcb8b5c08f2c9) (br 80 (k 5 9 0xb712629d56464ab0c955b04d5c09193651126898c4519364f228d1ebf) (br 74 (k 4 5 0x111305190fac914632556a7) (br 71 (k 4 9 0x2a488ad4b107321d524f9624198b51956bf) (br 68 (k 5 9 0x8c90aab111324304a95593b19c08b545cf223f2545c9abf) (k 6 13 0x5fc6c832746c992388bf268ab318ee418b3250c93051b27662262bf6c9f455a3629c5f9f483058afd0f20db25a9838118e4b49182988bf549633d28a4e8c9558a9514591929d1924eaad7f19)))))))))
(br 104
(br 140
(br 146 (k 6 13 0x52c6f065974b59e97e5192aab12a6513d4ee7eab8b332cbf878c562e2f2917e65a975312a4397e9d9b29d2465b8eaac932264862c9232de968f) (br 111 (k 6 12 0x539966296629ccb5591ea2e745390665b26990ab23d7d4a4ba38943c28ab3696f4a66389053e868329ccb5591ec114b5dcbe32d1f3994552d77a7a777f) (br 96 (k 4 8 0x29cba4693265ca48f0b718c8d2d8b748e16ab) (br 101 (k 5 7 0xab23d2917d5595723652a2e243291e50ea64e9c45190e99) (k 6 16 0xab4a49d16632849c934192a8f88356d666746553ade8623eb7a993a5d1ec2dc7b398922ccb532aa64e9c46257f6756e8f079156a321d6e99)))))
(br 143
(br 53 (k 5 7 0x2fc9929ca928e3da4649ad44a5522b97ec90e6b3) (br 196 (k 5 12 0x10f545050f2829cc57364a5a0b4120a4cac28f4c45fa741948d5f8b72fcb382ca428d7ed5) (br 78 (k 0 0 0x0) (br 209 (k 5 9 0x1493654124e21d271d8a3c5ca43d95c659be48e4a730bf2d6524ca3c51926d5) (k 6 13 0x3368592729146398f665927452926ca6216649afca341432d7e9e8bf51a0a73948bf2ccae33abcae2651cd4d19325584afaf741a28691d496a0a5d283232651fbd1264a77ad5)))))
(br 152
(br 98 (k 4 6 0x1a48d07b37e96c94b50f) (br 91 (k 6 14 0x174cb14e59b7c87b0eb9a46a5cbca3d34c11b2a8c945a8724694b64a82174c182ca45499294d8453997530bf1e4b0c15234b4ba3a92d34a3c4ee7e8ba5e91a5b1b) (k 6 9 0x28eb524c82b243a8c9b08df46c96b2cba16a5d92aa496a0a479fc2fc8daccab518732ac9d65a343483eaacb52851ac1)))
(br 158 (k 6 10 0xa4a5ea3a4e99c14a8a674b2a32311b93a8f41252b8ac2ac8a916a6935499a0887d257158541564a93654325) (br 161 (k 6 16 0x65c27eab274d5a4aae6457994ac2a3a8377085d242dd6729f22bcca67e2cf295465f632a34f20b274ec4a446d46965454252d6a5655164894aaea8c5d5f53d27a08592a34b1be1f25) (br 164 (br 149 (k 6 10 0x4bddc8da9ca6a369dadc82a9757296df0d960d6f546962de0a91cbca0a4682a5e9dd1c5f99246e5b27) (k 5 8 0x97a8287a9c42d27359422a34b47b2c4be1ea0a46b315b545423591e2dc8f598b73047523d8abf)) (br 167 (k 5 6 0x37d4d25eabd44509923249956683250a15064ad9) (br 173 (k 5 8 0x4fd5754527282b8ac25053349d2bac9b24fe5325) (br 176 (k 5 8 0x325295654115158e9696a0aac84c993274a4b6d1e832b) (k 6 9 0x153998d99f923a2d4450dc46588f315175f89facccb2fe1f29129658cb508a347848eceb9a8d665bd295fd0482a469296d3254b4b6a225b5146ef22fcb55e505949272534d5b57946cdf51e832b))))))))))
(br 101
(br 140
(br 158 (k 6 13 0x32aa4549b2710a2d0d695a93a5e98a99304559415e6522ae992868b89117c5b0e999b351ce6a7dfc2f95357d3f39953a792943a4f252524e956df) (br 95 (k 5 7 0x161495111b26096a8f14e5aa748b8de53aacc4b3ab0a4b29) (br 165 (k 5 8 0x1566b2a65593b77156519cc919574f14753ec26fa4a88a1c3050e2ae9e95) (k 6 13 0xca98ad4a1324c10a14793a558a714e43a2c92d6c32d06b2304d9c8a8c4e9560496487228a4b610b5b0aa2989744c59389444c1ac8c590e91b272295))))
(br 143 (k 5 9 0x24ab4a82bf4c4b304aad48d4b4bf54ca45256150529314ca18a98e249f4eb24948e6c1) (br 152 (k 5 7 0x17ea7d4d6146c606a2c4a86a0ca494a8296a472b) (br 158 (k 4 9 0x990a5a82a992ca41415493a65134892864ad9) (br 98 (k 3 4 0x4452b30529) (br 146 (br 148 (k 5 9 0x2a34b504b0aa2c891243b2499192a0a1e5f89a2cb64c1) (k 6 11 0xb724e99a16b528a6aaa4bd10f2fc7d549322a4b32dd42d904aaac73a8a36858ab05a218df4554d1b9f855a17415851126843d64a8d2cc6c910b55a36c1)) (k 4 6 0x3058117e27592609416ca5349)))))))
(br 140 (br 89 (k 5 7 0x9e92ab70a329d32df13b2511f1116e929434951e23c8b5196abf) (br 95 (k 6 11 0x1890d92d53a7116e1d93a399576116e8f1464e917948b75592b28c832ad1f2516a4fafea1a4a1463690f6125325398ae16caba4ac92355647b04604a2cfd3a34c8b49d1e2755711) (k 5 12 0x7323c9f82b9cc8b53a9e958c18f91ea31465ba4a60cf460a542dd326f98279))) (br 98 (k 6 12 0x994e93146e4ac90bf34d5951d62968b1988c5d858517f2517e928e46f8bf92cc592494b14ee57291538f88fafd0f4b53194a3695b042fd2334d1e324a14c53b11) (k 5 10 0xb72a4d30b13256e519828b0b70e659aa6965b11e6a9ac6c992494959492998d6c94a632b)))))))
(br 57
(br 67
(br 101 (k 6 12 0x4b622b52f4a72dd29127545334a64a4c63283a1ac90c94646911e611256a4c9665bb444491e4293a35546538a75f966d90892154e46d0d4b9325e87143546c1) (br 110 (k 5 10 0xa72a445906c92f51f2fcb325e839bf450b12d8d649cd33d8df85a3c5997e3260f1b) (br 104 (k 6 12 0x535255cd0f37d4749c28c9347d3c28ca79d8d61ad263d91707085a9d461ad271f0a98396e47926bf06aac4b52a5461bd160f615a16a34691e3255b494834c84d1dd4eb3) (k 6 13 0xa3aef5b62c97e5d4f47c988c0d261ab689a16b819287146469c354e132b324d12418b34786490a2691eb33052b0712f49c92ced5b838b323260a2e3e4ec4b11692c1c5b0ce6b23e1a18264c1e36bf))))
(br 104 (br 131 (k 6 11 0x4191649956790a9458e25991e418cb23c714e926bf15695028ce40d30471468c111aa9254ba2ccc12dd32a3) (k 6 12 0x6b54aa26096ecb1058ba1ebf16eb31664799648d462a60a32c835fc3451a62dd05ba0e86358ee28d66444a089f435fc642ce8e2cda337a46274bf4989728c932656f1f)) (br 96 (k 6 12 0x2a42d8d6a32ac5489922c832ad4e4792b0705b1ac8b5fc7c2ad1b5fc345f93141d9296b2c2729ea9c4f1ee3298996234b50a72d96aab83a3ec5) (br 108 (k 6 13 0x4e90a44952b326486a3282b24bd0219c54113a47c4632237074a6629e94b1ac5b66d3b46e4a16c6b22e3e5461abf146429124e90d6491a4cb2c5e90a4491a18471548b364932dd) (br 100 (k 6 11 0x12f6592f538a71c52a255660a2cb5f9bb250b75986b1dc65415965fc348284eadd7f1906e2792a5f92f2fc95268bf3190f504492d4f307) (k 6 11 0x375411c44650723d8a5ea1b112821c6623084fa8c9520e65a1a464659297445196992f622a918a23262cc4711855329))))))
(br 52
(br 67
(br 110 (k 4 9 0x8950992549625fc346ca231b0b15d90a8f) (br 104 (br 106 (k 4 6 0x2fc88c3c83a3f2d4143e977165424a93319) (k 6 12 0x28c5092a5a9622a51e4449923caf450d95664a8c8b147d4c2a34d444c122271b693b42d0644507306b648cc95050f928c1265970d0ee4191e598b73057e2659729)) (br 101 (k 6 13 0xd52d4309494654238aa2c910d6497a47a373111b64a248d837c354546d926a913114a4509295a9aa991312248d5a90a0fab728cb54e90d4cb64868bf47a52c1) (br 131 (k 5 12 0xb14ea2c5491a6a97a5a962d320c931aa469255497a2256264acc2fd6264a544591b35566a1) (k 6 11 0x304d50c145860a2c3b318d6499062644cb645b9463db256617e47c44c9305430d272888b723c55c6723cb750b557f19)))))
(br 104
(br 106 (k 5 9 0x8b25c509565187120d2eb516aa8a24a4aa2948e2c125499) (br 96 (k 4 8 0x32d572b263291468f1570747c549126ca530d) (br 136 (k 5 11 0x98a0e3594341cbfb79ba4b8ddbeaac3668296a626ec6c8cd14979470d) (k 6 13 0x12946c4b92a64942448ab09a23d5f659baa9324890a355a3647a54ba12aa31fca11165b942518fea923c9212ea9254b538dd428d6e1bacb548a35991f465762a58a99))))
(br 110 (k 5 10 0x5996ad924aa08a2388c2c922499156869b24793311222a1) (br 98 (k 6 12 0x82308e2c94645588caa46bbea8a3891e8dc445fa242ac9d46c8f88a72948e23ca642a4b548d0f928b52ad1183a3ec1) (br 101 (k 6 14 0x10721a2764a98aa4d5224142ab2751b92a0e8fa62504bf4161ac9264a885f947410c55114461929129e89d23e62d9092cc45a9c4615493244ca4495318dafaa985d2fca38686f51c5d9491ec1) (br 131 (k 6 16 0x9abf1e44457ea9234b520cd52f44eb2499304891b22a57e8f166275925a9aa4ca54329528d97a6a99235582a1) (k 6 14 0x131224c1324549aa888bf648a928d824c9122dc8d224d53049947c340e298afd52469aa1aabf5a97a449924cc646496a16abf8c886afcb5889aa4ca54146972ad056a8a9324c18684cc64c14c63ea1)))))))
(br 47
(br 67
(br 110 (k 5 11 0xc936414e4ca8d666596a2d591255765fc34658cb5a8a95da3c509416ca624c6231b) (br 104 (br 78 (k 4 7 0x37c650b0c63f91ab529ca9127659aabf) (br 106 (k 4 8 0x28d6e5fa84b320a50a1ea925499) (k 6 10 0x2dc7f2fcbb1923aad4359063d9965996e5da3c53932264953288d2651e57c8343cbf2bca422546599260c28d08f2256a3c9d4c95088d1345d0ba7d1d55227b1948cc943d330d))) (br 95 (k 6 13 0x2848d91ac1354b70d9508e23c906449762ed5220cbb608831bca764c1c1762bd5d82284893049519c536aa0e4ad4b5bc641343f98d421352918d4ecb) (br 89 (k 5 7 0x324d92842a5aa888614454164885265b2193811e5430d) (br 101 (k 6 14 0x28b24d52d531132711928911b64c441129d23d7a0c71923d6a2f592a110a3193a4696a9491e4c9295193e2d54e5db6429c9f319190b75749c6737d1e5da52c1) (k 5 12 0x1bd0f21a47a3637ae687a8c631ac7b22c5b916d3))))))
(br 104
(br 78 (k 4 6 0x1aa950e233afc3791e79099838ce8b9aaa3) (br 76 (k 5 8 0x65adc3c9764a996ab0d68f8f665aa45489e36976b30c183a3e65966a3) (br 84 (k 6 11 0x15479558de5d1d415cab224792e8a0aad299c9828d17e51a528fa54175393051a8b02c87eab5bd0718cb71ecba175393051a8f) (k 6 9 0x4791a4aaac60aec49adc2dd766c96a124d9255823ca848b8558ca8d4460e3390720f1f5ba8c5a94623542b3))))
(br 96 (k 6 10 0x156839aa2bafc1156316d113257f0d47c2b8a3868892648d5591ecb1320792dc1d561e51e41e36c5) (br 108 (k 6 12 0x6b4f50528c1748d979462563bc360a35b2d19196479430708dc9542888e29e88dc956d4f60e988a1275298c8288ea46992a14461abf0b52661a266361e505234a92651edd) (br 148 (k 4 5 0xbf314308bf38b2c30a2499) (br 100 (k 6 12 0x3752a604bb978f22dd7e22443110bb558a29893b5117e3cd044349a44aa22fccb4ea841ae5e3ca0a6124a1861a71) (k 6 9 0x1bb391e42fd076a91a5ec6438942308711d4bd88aa4508c2629ba2f4518f2a188a245190a4793a5d95299)))))))
(br 42
(br 67
(br 148 (k 6 10 0x99464d9026a8d4e3b8a747906494b735499599414151913656d11254353149d92304d9829258ca5acb) (br 106 (k 6 10 0x2a4a183c65392c425e4a2849726897264e2146a12249726506d10a12c4893449a46489344e2304b12264a41afc8c912429b24c97acb) (br 141 (k 5 12 0x86a624c4b150453a85b260c1c41e6260cac435b260afc9593d4950d6ca62dd1b22de62cb1bb11) (br 134 (br 96 (k 4 7 0x538d63d976d10facb176bf) (k 6 12 0x2a4176bf54c4454a645a91a05a878b275235424cb64389464b8751f4dd17505548b544892aa51a1d511185422ed32d11424a892a8cb74bd05598a92cdba264a16597ec9)) (br 169 (k 5 8 0x151325414654d03dc7da28c858aed4b5f8d1364996594b1ee0e8f) (br 162 (k 6 12 0x12556592285323cb44a0b64b0a4a6fc65110a36897a5084cb45525885ea339129c8d6c8cb88a3c5f99658875689196492588924565a22f6326c9232c4d94d45d47a2257) (k 6 11 0x2fcb31b22a4ee50b44235763da16dd0d6419a63d97e598c126511659ba1ba50aa49968d846ca22344b32fe4a6e8b38c8a8932d14446ec66c37d)))))))
(br 157
(k 6 14 0x11112f4f54e4a9424657e465661328320e3b97e9568864aa4a16eaac689662dcb2aa2c12157e97a7b0d0d95053d83a8688c6c41ca38ca723648522483b04bd5f9a2d5119629a329)
(br 147
(k 6 12 0x48e72d10d568d049ca82c10d14f57950982b88d5a8a82d913d83a4a608c1264d16ac64264c94a8711568db257e3752597c44869a262a3329)
(br 167
(br 37 (k 5 8 0x414689824ca3c929076585fb25baab1ba9ea4a83c6c5a982325665fc34444c15fa0e68996d5) (br 17 (k 6 13 0x10512537d076493249507505824f5a2265978caac174bd44552449826c9328f2629ea4a83c6c2a5a25a92a6493260c346c97a4c982d5) (br 27 (k 6 11 0x444549322647522da260a3c41d1937d924c8bf32d821dccb3744d68aac6c860d0d7b34e6288c6c325056e94e26525599821935725ca75fc3468996d5) (k 6 11 0x88aa49912642952444d55e91a4cb6465b04196954bc79414bf5592f4163686b24469924c91132556d1))))
(br 177
(br 37 (k 6 11 0x12a9ea0acb41c6091f4c50d6cafc60a22c50cb558ca94a3620e1a2563e25e6fa3eb795a0ed10ca47956dd) (br 7 (k 6 10 0x23e8394e6b1742ecf468a1a166c9234995591e951a3050a76c9822ad92bf282285514c5416c8cb3158232cc1182c594886b2cc53762225c95284992cc6eaada237) (br 27 (k 6 11 0x15150449542a8a62a0b646598b2908f9c86a24854b2c952e8e24c9aad1252479aa34556c112b41e5e3c8d141e9711) (k 5 8 0x9cb45411933118a4e4d568ca46f92e27976c10d62849f29d7e82b643589e4352b11))))
(br 187 (br 17 (k 6 11 0xa741c869566aafd4b233050b34a8cb8294347d7f9720a3557e4523f150ab4a51b648e26fcbc34506628ee8f877598894ad96838ab1825eb557e4b) (br 7 (k 6 12 0x1110c937e5e5fa0b0d29651a5e82c6c869a259927290951152f1e5052fd929a926ab1a265b54868ee8392a5091f6e8d1598a3156952726cc159616ad52ad7e4b) (br 27 (k 6 12 0x12544432c655f97b50d5f43cd397a0b0d1ba86a4a3060f1b192a08c950932159b0cc5414645999739265a260aac659326c9828c8c16291f1dcb368ca4222a11c4bd3057e68996d5) (k 6 11 0x12b4947747d0743441a848fb744bc954161a559aab321eaf9ba96897278ab4a9464c60acb21a344c12f5aa30556bf)))) (k 6 11 0xdd32cbf099339276711c498cbab9dc64a32869425f9ba265a29712b4c51f6898a929a321596b71a2509ba3757e4a5971717a62982689322cd2a196ab46d9307)))))))
(br 37
(br 67
(br 110 (k 6 11 0xa0b65193442656a648a3588a332d765497f0d0bb2d4a96450f2fe1b6112742c63c890a2ca3c5fa0f1b) (br 101 (br 96 (k 3 5 0x9916a51c351b14729) (k 6 12 0x23296ad4d54a496886ad48f274a31663298a8428493a5e99d8450d153a264a18690d4953145636495514c652c906f5856a5f8a12656e59b442dcbf508a14a48f112975a8b74e932d9)) (br 104 (k 6 13 0x1623596e3d9768f0631c4c92c44b9beb749e56831dc5a992589825dc1c3b91e35c7c608e2478d65d906bf12620d32548ae2dca96a8a99491eb3) (br 131 (k 5 8 0x3241c516359a6a10a16c962889192dcd38685bb65196a91eb3) (k 6 11 0xb722c116a127cb514cb76a93a20d1f19069d5daa55c7b88957565279291e979462842eaa56e24a9da36b708b4aa4a35976c11768f20d7f0d)))))
(br 104
(br 131 (k 5 9 0x13a50956791746b0de5b95660942bf16a4c99255a543f98a4c8992dd1b1c88a254baa3) (br 143 (k 4 7 0x8f4a4d514436547a19be97e8c599266b) (br 140 (k 5 9 0x5d966d514749d3ba1adc42e86c128695b7c598ee3557e47c445f91f39) (k 6 11 0x2cc7723c2e93a47a0a51b2cbf0a93152e4451b4bd3b37d6e2cc59ddd3ba386a933413252d4164f2b0b586b745a97625475414c954947318c9628bf1dc8f2ccd1b2d6f31))))
(br 110 (k 5 11 0xab2f4790c555a1a8db24992a454cc48f13264c642661a47a36d9) (br 98 (k 5 10 0x24a41988c238b25190c92748f92a3283c4438a22992528d956c1) (br 101 (k 6 11 0x24a86aa4892645aa222fd3da0a1e16b0d82b645e9b3310bd549124b53329111156a1144714a911435312e92f3589d13ea92ec971c57e82b242ec8f28d528588f318e2c1) (br 131 (k 5 9 0x16e5193a4cb64c9254c11b2648ad92a60a32d52f438b257ea1) (k 6 11 0xc13244e97a174752f55244833b54a32dc572ad420e2d515d292ad8264c6454932648c116ec95f88f99c2715d472dc7718264afd430d)))))))
(br 32
(br 67
(br 110 (k 5 9 0xd90b15196a2157665851b454153d665fc3492a726ca624c6231b) (br 104 (br 78 (k 4 7 0xcb0fea8953311974736497) (k 6 12 0x2cc91aec6342c6b1ec958b78f91a366a226632234a747911324af4524a8c8a347d4c508a3588cb2fd2e3048d2c532174b51c52554c345997e539825887d5492b291464b92a54932d5)) (br 101 (br 96 (k 4 7 0x9944492a2295a631b24a6fc3529) (k 6 13 0x2fca75091b191641322c91aa18caf47117a8da25314a4494974148ccc53a0b29d185658690d495318d9254c652c9059644a75099294850adca329cb54e8a14f50743532d9)) (k 6 15 0x22c830e254b4c6997619516106699169d23c2c5a63d9171b53c1c1926cc6c3da3cd583acc2542152a591944d4585d298b618283aecc63590669898a8f3315264d0446d3c649b2b55985aacd430d))))
(br 157
(br 110 (k 4 8 0x1074aa5e5197eab1665f96b0d2871b) (br 134 (k 4 9 0x4bca4a829996a9292a41afc9797ed1) (k 6 10 0x2ae62928ab8cafc236d93260eb322294a862fe3217f19959663046554d4546e0ec50ab274d546e0e28c37afd2fa1a7a41d1b54c9d4a66212a4baac9d132d54a656d1)))
(br 147
(br 130
(k 3 5 0xc93452b374689bb19)
(br 151
(k 4 6 0xb353d070b29eb443461add1b325)
(br 158
(k 3 4 0x12932cc5232a0a46d1)
(br 95 (k 5 7 0x13ad12245eaa46596e4b8e2c916a99b043590659976d9) (br 53 (k 2 2 0x314dd) (br 179 (k 4 9 0x2759237a544a8fc5d12bb51a26ea5cd9) (br 46 (k 2 2 0x304d1) (br 193 (k 3 3 0x29c839b2b3) (br 74 (br 200 (k 3 4 0x324a1304d1) (k 6 13 0xe4c91ba8ca3f47152648a4609a23f182949a31b1966e9a2970fe374d1a39455ecb58df245993c6a91ea38522647e2d50f4ba37bb111305926a8ea1d47115d1b4ceb438932549a260a539f)) (k 2 3 0xd1314dd))))))))))
(br 167 (br 27 (k 6 11 0x2842ecde1c8a9264ba18a9935646d113948da3310bd4c91250c443a9a2549325eb64538a75597665b045f489494a122d56495078da1ac9) (br 7 (k 6 9 0x34434d325d0ba688c660d1c689194c5826cc8c2fc5d3558335132265a2608996cc44374c53c8ba2752a2ae5e5fa0ac9) (k 6 11 0x2f4bb232a1132a91966f93283b2447d7e6584915d1b62b0432e7ecb8bf5d91ed90063388ea3a2e3b85719c773586119c471dd4745ede1b4a228e0ed1))) (br 177 (br 7 (k 6 14 0xb70b741e62288e2a0b2499284869bad920e62b044ac443b8a235ade83b445f9a259a362649727cb386929444d1328c5344993051e6a8cb2fcb3344dd4355637) (br 17 (k 6 10 0x32d0734464a5218c6b689b2344bb2f0d1358bb3d13d65a3e5992b47da22cc77869ba95112509a26090730592bf21a8f9ba16671355a305) (k 6 13 0x4fd2f4f487cc547192609426ac7cb311e6ac1c5a932889b260966839425fc3464a22c51052fd56dd15643485c7d2b41d96268b3389bad1))) (k 6 11 0xd9345110d14c52b658d12eca32cc762fcd124ca46e8c183a4b1b12f4149f658d6838955997f0d0995494212a45975a1167471664cadda26088b113311776118541284c164aac509a24c982d5))))))
(br 27
(br 67
(br 110 (k 6 10 0xb12cc41566658955d8752656a28d2f47d07588855fc345f9625196623576659113da168f28298a2257d931b) (br 101 (br 106 (k 4 7 0x1d48916632a114750b6499) (k 6 11 0x132d12f492b2442e4a8cb6483c453d1b2889a2175116092a48cb54653236579595930d11a9a8a38c919bda4e28c7b238d98596e8f192989b24353153e231b0f6318fe47d478c919938635ba1729)) (br 104 (br 106 (k 4 9 0x49aa4992c47b2ccbb25c49566a3) (k 6 11 0x15258932bb1ec3dacca317656c5329d4628d1e2fc8f2bd142328297ebb1ed1f5317e598a324cbf478c92bca4499072feda2cc7741c4dad8c92b34143e4a16c305170f2fd4f0d)) (br 95 (k 6 14 0x43d4f4592669a5525182bb4eca71932b0f2448a76c9523548f2ed8264c1c2dd2919516599271f1825b8a125c9f255aa948bb2cd1f19) (br 80 (k 5 9 0x6ca8c8b1463da3d1b4350f08b1ec6b86876434ae6a8d944636b3) (k 6 16 0x1193249311ed343c20b495b54f56c4d29e1a4a52a3667a1b25ac348f4a66221e64c1e4a3252995a3e1526a959415926cc3632b3))))))
(br 157
(k 6 10 0x1072cca7095599ba1dcb368dd44c5295998a68cf43560e95cbc192ab46cd583d2c6e8b73048586a52284d1328ae284d111ac15591917ad9224d1305aabf)
(br 147
(br 130 (k 4 6 0x1a264c346c9ab1f4ac689bb19) (br 151 (k 3 6 0xcb4f4c534483b7525) (br 158 (k 4 7 0x5f98a60c643057e65b652923287a46d1) (br 95 (k 5 9 0x6590a60c35291b268a526508d549828f1426892a60b544286b54a523250f58d82ab) (k 6 13 0xa1314d13746e98a6591f68a0e305293589e2a4c930483a3ed14a776324c123ed1d68a1344c132529cf8a1304c5347229512a6898b83)))))
(br 177
(br 104 (k 6 13 0x57354ab20a41ea22ac7f18e865ba16cb0c94adb45b966509324ad6c52e3e9ea5683d24559aa4d176499325496683a1a7108f54926559424c966dd) (k 6 13 0x1512a341184710e243592a08a212acb308f24493329142829074357e08d508a238afc5d4150b65882a3d0d46ca16eb641acbb2ad7e124ab23d9662b0464907a590d3765e374f311))
(br 197
(br 187 (k 6 13 0x34511192196c95093241ccb688bf60aac4657e49597290c92d4d9599ba689962dc99a86cb5f95f43e5e32c8537e0b0d2be699ba4969651a5e82c6c304d11c4955f996d5) (k 6 14 0x2fc5d93ecb0cb9fa968f8609a29528d3d4161646cd543457c7a5f5708f2fd2e33e1c6c982a71925153d91a868d8c997c1c24d1e8d9ab17))
(br 207
(br 167 (br 139 (k 2 2 0x2acd5) (br 131 (k 5 7 0x599929534a64cbc4994e6b09245942790b33f94ea3) (k 6 14 0x10d354ab17fa721a6a95612a82c8d2f3bd5c2ada25d99629a3e358ab5f93d2fd6650d5b19783d38cb47f0e571568d91ea71a2458d1464d9306fa32d4347))) (k 6 11 0xd14444a90f34e5e828cb2ed7f0d54c34656928d1254c93060f1b23e8ca1a688b732d7f2910768a829584698ad198a5228cdf8c982ab05dc7d7e8396642d96d5))
(br 217
(br 167 (k 6 14 0x345110c250a62142951e4a32fe2232d2b2fda260aac55d4c2b35122c7568a224c9115bd536c8bf60a3c4967298a231b0b3549b25a992608dd688a75fc3425d175f996d5) (k 6 9 0xb32965dafc8da1a92b2caca0aa59259fabe3452597cac6e8d54a9465fb062ad1b3569697c1c4be1a4165232dab1f))
(br 227 (br 187 (k 6 13 0xa1314d13743061a2b8b3948d1559aa950d14ae442ad1b3552b83236949566aa8c458d65d9294d4d5658d52dd0755afc86b4a949aa252c9559be8dcbc8685f9672b689ba4a4d58f868ca6622fe3305) (k 6 11 0x184d14443ba0e53931445965997eab0b35d916559964f479bd93d416168f1ba538a3415664ad7f0d1a29890b6c8c542d8288c6c5f996d5)) (br 187 (br 106 (k 4 9 0xb341c8fa0e95a9628cd65d956bf1426c932cb) (br 85 (k 6 11 0x79308792ee62a0b24991051348918592a10dd2560e3b9662dd7e15754932b89465a974b765b4451854b257ec1) (k 6 13 0x14146441d966eb451102bcac7765a3215c77689664acbb32c575f8d132ca44acb72cc776898a4c5ba324c13660e92c6c324b51e4a12659160cc14a8dd57cd343e5e3460a24cd32eca1b2d7f0d))) (br 106 (k 4 6 0xd12645e93283996d920ec1) (br 134 (k 4 8 0x4a9469ea0ab31665a992d130460eae9594ebf) (k 6 11 0x61345112c28585b2ed269190bb7a3c3450747d4c17f11549422545d4bc79414bf6494b48d2f18b311665fc653d2af2b6887919685a8cbf60aac57e569e9592b2a352d3d838c13264b1b))))))))))))
(br 67
(br 110
(br 141 (k 5 6 0x21b414e45893d509074f682d91624d5933117e95a6311) (br 71 (k 6 13 0x1bc234999a8de2e926d90308923c8e25a8faa92557649b445496a2d495689331917685b16be93142ec311) (k 5 10 0x266a2d150519196d90a321566658955d8d1464a92656a125468fe54a16a306568a65622157f0d)))
(br 104
(br 148
(br 150 (k 3 4 0x1ac5168d19) (k 6 11 0xaecad1f51c4e8a95aa174b15149d934125c5b952a8992a0a4ebf2f2b0ab6624b358692255619e8a942e5698c14538d6418d55997f0f0996a8bf29d8213b57658cb6f8b39673f43e4b19))
(br 106 (k 6 12 0x139142368e23a92a4ec643fa162749a42d06389e44e9643f8e285a248782d175255a8958292ea90a143e8eac92699) (br 134 (br 135 (k 4 9 0x14e8b2fcb320c6b20e7b5ec60a0e5fa5f3b) (br 130 (k 4 8 0x143895d561304cb37d2f) (k 6 10 0xcb2b25491a4b97e4cd049cb024e6f251ec2ac858ade82c924a1c4a942e222dca942e82235915f5410c2a1a88a998c8c3782ec8a3e134a7b397e2657532cdf41eb24e67b19))) (br 78 (k 5 12 0x9731a8f8df1942c858fe46ad464a8ca1216a72a44b91eb108d1fd964988d2a51ebf) (br 169 (k 5 9 0x5646fab325177190d95463e98851496322eca93587b42d19b7a0e8f) (br 176 (k 4 8 0x44495d442dd2757d6a1ad319697e4c60a8f) (k 6 12 0x28cb307791926bb1766b14659c2c7b16a6f8ce5d87d549461b351494a8cac659be8395149e4b49256a4a4b594445a93319328a491e95a7ab74647f2a4920d946a3293c8cc944488a3caf45)))))))
(br 101 (br 96 (k 5 9 0x92c64bf1199a919a3d857d4443651a2e9922ec7d4cc34afa4a86a4e85c6c46a3293a1729) (br 108 (k 6 10 0x53912b5234850bf2d61a2b9192d4bf6aa3647a8422cb5509122c94e09e338b231a85115ba7450a7a83a1a99) (br 100 (k 6 12 0x4c4144612d4c6184512fc9a5dd848ca4a5a9777d08899632a494995a4b4505947d3a1c6f230acb0d29286a4a98c6cb0a568ca4a496a228a6329) (k 5 10 0x2b296a22b54a4d524a83a1a1d49913a47af43a93a309124c8b2d58ca62a1)))) (br 95 (br 140 (k 5 9 0x5db04b71121acb322d424ab546a88b5ba7455cb760a4a6aca42cd52609428f) (k 6 13 0x53c608d347aec5bcec2692a9294f1b08988a622c65264cac2c8f2449115484449a3191e5de548da965d90c5d6c87923c832ed821bca764c1c5a8de434b741cc145906599271f)) (br 80 (k 6 10 0x3d8d69591669c3445a74379a71b1a63da3c60495a173f16279869074ad2547d196a864c1d2b49636b3) (k 6 15 0x10516f194444cb64919a687ac44c9464ad1f5bb241e48b4acbb644834944d868c98d854c65aa21e8c9a70d296969a71b2754e2a459b64b13051e192b33052b07))))))
(br 157
(br 110 (k 5 8 0x1665a97f0d0df41d2a979465faac92a0e2fe871b) (br 104 (k 6 11 0x41cc42fd498cd0c5fd6d4f1dcb325e3b97f0d16e48c832dd46c19669e97e97cac60d46ba84192b8d28c6f2257e2ad535146546cd5a592d4565f07) (br 98 (k 4 6 0xc94a44c8ab60c6488925608caa2a3707) (k 6 10 0x28d3d4bc32529306be69a82879434349d14260b54ab8cafc4e952649326086130512264d53052a1838170c22d7f9715b5faec79508a0c349d46cab13a559354f07))))
(br 147
(br 130
(k 4 7 0x86b64c923ed13752b1aa689bb19)
(br 151
(k 5 8 0xc94e551364a7a1e5264669c3468cf45261add1b325)
(br 158 (k 4 6 0xa0942d9216c14a4305398c8cb8fa56d1) (br 95 (k 6 13 0x1192226e91aa92248693aae92e8d8b72151b25d42288e2c90dd88862b8a36a089d32d1b374e21e542d94a44191e2469d388712d5aa2ad965bb442d46d43cd9b1a6638992c1) (br 179 (k 5 11 0x314a7434dd1565d89d2a4ab29c7e2a4a13045241f6a31455b44c145eba3592e95) (br 193 (k 3 5 0x1071668394e3051f59) (br 74 (br 200 (k 3 4 0x324a1304d1) (br 207 (k 4 8 0x22246aa499232acb2495a0e8fb4462b0529) (k 6 11 0x2a5291baacb2483a32a130423e5665a0e8fb444c9823468e144d34b87f8df244c9826893c68982949ac50523ab8609b4bb25ef6304a15aa1e99eec6498247da3ad))) (k 4 8 0xa116583ab647906d1314dd))))))))
(br 167 (br 7 (br 104 (k 6 12 0x10d609ab232a691d1c35a164ac445d18cc928e2e9ba64a646a90725e228b9052fd92ab0471ae0e3b92e93) (k 6 13 0x1e5190ab2f622a92225097654a64142ab434714a8ba978c53ca0a1c57ec911f5f8a132511265ba284a78388d65b646598ac1)) (br 104 (k 5 10 0x1466711d4745c771662ea0a519444b87e338ae3b9ac598ce238eea3a2f6f0d61bd4707) (k 6 10 0xba2fc452f622a90a34bcdd88a2423e225da644352a97a0a5fb245e8cb9fb2e355762fd1ed923286a0e2645f946ab46d8ac1))) (k 6 11 0x18268a523044c916d12ecbc8fa0e25d076598a5383bb467a6b1114f4993058a4ad3d659ba4c52b47da29505bb6542355a2314b760afc86a3e6e846aacb3284a91ad6f145a305)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 0 := hmem (83, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4.main
