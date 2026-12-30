import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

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
    ClosedState 115 238 (0x80044200000000000000000000000000, 0x7ffba808800000000000000000000000) ∧
    ClosedState 115 238 (0x200040102000000000000000000000000, 0xfffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 104
(br 91 (br 133 (k 5 13 0x25e9ba671148d1f4d4950b593c752511d6c8992acad2c4cd88aa31524a66c6c8d99b01) (br 108 (k 7 15 0x45c7711d45d3335a476b62c9982f5fc83a9901436464fd3348c375b2828ea729790e22b3349d2f4fcd618d1749d674fc369bd2c97a4699933c592f3d89f9aeb62b17b97a4e9192f48cf69b8ec60c978ee8ba4d3347e963d92c56e5e43923828f65b2469b855566668b0a5828a4c75631b) (k 7 13 0x45c8b48d2546c2bc97a5ab68d88b2735b46cff1f27293a36435059988b5ad4b434a4c16a2b112f4c9024292a5c8a89b44a943335885ca133349816e663dd6d6b22cab21cadad645d4d1b3fc5493a128b899aa75b8f9332d6465063701))) (br 88 (br 87 (br 85 (k 5 11 0x1fc6709c1cd32770ec2b1243f1123392a4e90e5312a5d1333b8767b) (br 61 (k 5 8 0x5ec4e86d38912279ac358ec4e92e7725eadad683) (k 6 15 0x8ba966b06f4c9dc9320c5d0d6530d66708324e979b29649e2c498ba2b10e198df7b1263b09914d231dc674387f5b))) (k 6 11 0x56c1ad324491a4993aab20c2e46917d568b2163390142d1549d3f55a1c8fa4e9fa3647d1d494a14368a49d250f75344d1b368299ecab46cfe0ee7b22db297)) (k 5 9 0x2b4fe2b53a80a16ab0449271542d56b910e85a268d91655ad48d)))
(br 108
(br 91
(br 141 (k 6 12 0xb0902bd1714fd17a0ac2a4c152d2d450b025895b50e824e52db487da4c749e8f22749982c0491a3e93a6709) (br 133 (k 6 13 0x266a4a6f152825e9654ccb588a932708728cb188cb51f51523111588f251aea53d4122eb31d16b0d146ac8f301) (br 165 (br 69 (k 5 9 0x8f94c2f0ec4e9ac7723a2c45d28e5a3ba0c8f93a8f222ad) (br 37 (k 5 13 0x24c508f2c0ad71709c3b13d5507623d4d7b1dc2b9273f) (br 29 (k 4 5 0xa92b4b52c484a822b62e6b) (k 7 15 0x14cb58613189fa32668496b7b59d532e647c4329c5c505324091a5497a4e91d1378baf6b3c250d508a3234a927484a84ee45d674fd0623a994cd0d2cf09479114e53d4b4a0c555a6b1330c3a33192347ece30e9b9ac270d6d1a874514e2e45e7e1b1274cd069786945d73c5ab65049ea6eb3c253345cd62b)))) (k 7 14 0x12d48c34ccc998d35314591a3e96abe2d65ea7a6ea98518ee35dbd872bc8f99ded3f22e4551749e6607d8ea02869ac99a0ea616745d42569ac539192d48d3345dacaeb0e266d6a0a9e5064620a9ea3caf2469320e665a84796241ccd230d9332d456574531f54f2d47650533202b53d92347d175b))))
(br 103 (k 7 13 0x8f0f69685a362453641a8c44d33ad89651849a64a3a58954145328d3610e9921a9d3dabc9ea5a8aa3a1ec9b57a1aa91095ea5a8aa22ad113a8a824cd278892a264752f5118094b1cd2784a1ab505322a91a3a994d92d45886a6ca12b546b1) (k 7 15 0x22d174cc8bc34a0c142bc86a869b5063a21e22b505aac536136a92d4b14389b46d0b1114bcfa2ca1d46414871364263685a8c8ea4d1e0bf4b1d55b26c8b42d2e2025888f248eab38b1c59ac59cd77b0ec80a3b5b0b5266b65196c248eab3a6d5ebd13623c8751a1212f96a9a8ec457a548bd5795a5889794709283392832d0971fc41a096240c1572a5)))
(br 92
(k 6 14 0xb39475453392ac51f162a0cb50d17b28d51283434351f58c7413655a374f2a717495413f925504b654d2f5057949546595594154199c54978bd8f99a4490e204992242654240af62a24abd62c250b)
(br 132
(br 98 (k 5 11 0x88912af0698ea82a913d5954226491b0b02b88c280a22bd2220ef7b4351750a022655244512ab) (br 103 (k 7 15 0x51a848d916990a5a7a43a3d4228536236a15b8a14048124546bd0794cd3d28d7aa914b5b9264da7a51ab4ab127a5a46998ab518a5c8d0eaf2228e91d9ea8246d0e2a546b50a547511578a1205014455acd) (k 6 13 0x52d1b8faf4ab04ce9655a84995453d49adc873342ad4b46d424449ca4a9ea84815e9522dca92b48966c54508f24c851a648d548a34f57a5a99b01)))
(br 128
(br 94 (k 7 14 0x137a4b52c0a4eacc548ba965aa3e85a46ab8b59382f2c50b99cd54d2d248ada2a927accf42a499859622f3132c4d2b2cb4594575b4fa2a858db4d21f452eaeb49a7522d269c08509633353d5d49eb339) (k 7 13 0x2c41fc87559a5691e458aa454abc4ca22284af1fd62b55248291722e8fa5a93a5c8babd62cd0874153d28cad2d53223687254a34f5425048d4d449d238f92657c15524141d896b58731a6369915a4a90e8b2d68dc5c5092ab558adc37854d36b12acad2dc58a82b5abd325056b53cab2a4cd314fa29641945559265bce49ba6b1546e2e1368f96e51ac51614b96a2e93a73355949cd049cc456acf))
(br 72
(k 5 8 0x184853345e98a5ac9c4cd7a6698b3f0cd2c4c54cb12ac9132d)
(br 88
(k 7 11 0xaaa7f2d47d2713f96a5e93dac8592d49d9ea998b4125aaba4e9fa2725296ab94755e728fa4a52d6996c5c96ad24b5323c89993a72b5216a58ee28c8a9fd3609d66ade9ca167f559265ad134fca5578832856f33)
(br 68
(k 5 7 0x11e2352f42d32bd17a4cad48b96a5e851aac872f532c5)
(br 64 (k 5 12 0x15614a43ded911cd6e5e8ab628a55aa645e96a7918a5a94a69) (br 60 (k 5 10 0x1f46117a8e99ea110b3e91750a744ea949b039a656ead2d419e85adca14c94acd) (br 56 (k 5 10 0x4cca35b8cf2756a6297a2dcad2d4c52f6d299624679262656e5e96b39) (br 52 (k 5 12 0x43a655e4591ecf22a67aad0b24c2ae5e4549d33d0b6690eb72d411e995595ec5) (br 48 (k 5 13 0x266bcdec3165a93a66d4e4431174629ccb520a6695a4157b496245b96b39) (br 44 (k 5 8 0xad234a524c92a7252a2e2751f33c39b230b4cadcbd0ab4c95ec5) (br 156 (k 5 9 0xcf2f51d334b516e679565696a5ea64455325116e5e96a49) (k 5 15 0x19e0ea3191e328ee50dec478ee41942730a13a8a232e456e2755a0bb155e98a49d6a99))))))))))))))))
(br 137
(br 136
(br 104
(k 7 12 0x13149494a3e19b294049dc7ed215e4c95661da70e4a50151d1f9bce41257b3645593e8f95ab59cd2c1fc8e2be2e2ccae4bcbe574852bcce2bcee42c4c8f29d1392659ab12253f3323aa6a4b030972acb32d4ff1b)
(br 86
(k 7 14 0x2b269177679594fe1627645a4b331b4b54e869566029906d1331b4d2acc05865a97a52a24448b5265256795985834a4acf2053aa113651859ce41a532610a39ca4a96a7ecd1cd033f88fb34b34f88d9b4a34bac42cd624ea025a9692751240532aca4499a2e4ec9b4cd5e2656ad9)
(br 176
(br 108 (k 5 11 0x11725d4ac31365795617546bd1174dd0361b1228eeeb286697ad426d325189b38883414eeb1) (k 6 15 0x99ac4a8ab6a38c32c666992969fc2c5e533012b699a1680ea424aa5a7f5156d474c8b1998b330e1680da485e2485a035913746d2567a8e99a022f616890cd4c861a95591551219b334b56329))
(br 185
(k 7 12 0x10323a4fa16bd29442ca35ab3c5293a4c94267aac4f9254cd565189f5ab14cd14b4bd326787745e66818cf315899f87745c976c93380b0c378ee418994387b4bd3e61850912994b89f0dc972e84ca5f2d46d33338870fe6ca5c9f3889733546b1)
(br 194
(br 68 (k 6 9 0x122c32ac872064cd0367ac45292e5792255b6447d3242cc347946b52b23e94a488e22bd1ebd29a94a66c5) (k 7 15 0x99364912cc42d064cd66b1099132710a56262a024092d4a51d4cdb240471365229b051b14b533532528c52d4a56c84c90e9b1367128d621d0b54e49b4c8b5295b22729fa069b314b3588bc358b5418fa5984c946b1252c5404812ba5aa66d924536410ab2d5b2489622f4cf29435aaa86ac4b5266c54d94c4f99e5792259834a64915a99a4b5334fc868d651a6c4c8f651acd6277))
(br 203 (br 68 (k 6 13 0x27c9709f42eae1f4a5a186b978c38da6440d32491364b882a5b595b469186629f4a54c94c2c4a54c9745a91a529624cd8a46d036193e7b12f42d7a618ab2f58a850b59c89e4292ea3) (br 50 (k 5 11 0x1651f1f4b308d2f4b338946428f2409223148db3d329b) (br 41 (k 5 9 0x30cab2d45e96aa122e830c327cae6793b5ae6e4dd0e40d3f8b92e9b) (br 32 (k 6 10 0x28d1f17a5a9f44c962b31325190aa1080d5c8bd0d1b4c8b12e894ac499244d938899b14a52cc52b0cf65c5469b) (k 7 15 0x28c5e9565a9f45a97aa107d4753248962b32663cab22c50133e7225a14ac65230d336c85a8f26cce47340c922c4912e94727ccf202774dc96a069fc5c874c8a1244d94288725c61dc5469b15e51956266991bcb5599864dc40e87171dcb78f36b13f5746c8711d29532489742cd6267a023c942489ec8528d361d146364fa2c566151b4abf4727e81cdc8745d362f))))) (br 212 (br 59 (k 4 7 0x589032933c9d16ab5a66d90916197a89) (k 7 15 0x2c45a9a45e9625aa443392d19e6e43a2ea513f4dd86379161fd774dd6a46ed692937998c54a499a662e9b10e33d339b8918b8b5a665acdc30cf633c5d122f0cf20c976198a5e96a2f4b52f8c323a8ddad174cd254d90411c81a2487ab8894b8cf4cc5aad699a266e1328919c7b8b94c589022033745d324885896a692451265)) (k 5 8 0x4789d3b93323d5c92a1c1fccf61a4a9716a99cdc8093999a5317))))))))
(br 128
(br 141 (k 6 10 0xb523e969b2c31865aa650514630d1e23cc32ceae4f529a38599dca3678992d50e4baf41ccfe344c34b90eb1) (br 86 (br 166 (k 6 11 0x29e8b9394a50b99af4d114b56d0b8f97a878919684c9ac4f0ac3b57b0c43d32999a2b318655a0a50a7acd) (br 171 (k 5 6 0x2648d414594c39ca16bd19a4f8564c52d42d2eb1) (k 7 15 0xb313e4be9cbd1294c97a82a3c5aa8c33894cccd19b95d58d4b4cd3f8b91753cd14bd0c619a25a9318b82bd865a9a33751d1722e68a5e8793038d9d0b338ee3452e16b398be24b3a2e2b258a64bd416737f2729e9395e90282dd44e66e414ce4c4ee4c5458bdac58c35cde86c593758d1e8596761))) (br 156 (br 71 (k 3 7 0x30c9f5e99e5996a99) (k 7 15 0x515330fcbb9864fd5c1fc9f2be2e2ce8e9b92f4309f45a662f5323e8b15a8589dc9b15c9761a8c5892e2b9864f83489f3eaf4ab12ec313eb54c94c5496a6c97a2f4a92ad4530ca2ac4b54c9742659e668d13358628a4fa656a6717a82a9a9486c9a42d6f430e52a6d156d1f532711865a858b3c57b0cb32d5327b17a28566669a285)) (k 4 5 0x55d4704fb09373716697))))
(br 108
(k 7 15 0x4a5311163e986564691f4c32f5324291f39132aea666895e12e9cac572ad266689872f28e43c6c9b850d3d3d2f28f8fb851363e9422bc8768a640fac32d5327b214388c250a628f9c8ab53c81dad5b9787721d574c6371d0b1162999c8bd28c5f23e5e2f4cf21e37050acac48d475059cac2aba5f0d)
(br 104 (k 6 15 0x1428ea6ab14cd1f42e4a11f2ce8a87c96524d62a47e0a51d5b5453347c9dca535162c491b872af232531504916c7f58af69991f94a2b1d9ca642c49d9c9398a9152151f9495e52a0aad13b94a631b) (br 148 (br 88 (br 86 (k 5 8 0xbd31f255cd6512e67cec55d174c51b92c7d2d061a6739494ef15) (k 7 14 0x51c97097a184bd0e0a8a83f9dc5aa1c975187763c4ba2c4ca7d172993328f1d434ba2bd1f25a9da3e993394517aa8c75150af828c386a2a4ba8ce22d42be3a4ecaf82a64f7390994f9672f1239ca668789b0ee4da655e51d330ee4dabcd225d4719e4b95ed8d15154ce760ff571164fac659d1cab94654a1c971c5175e89751d1755dc1644a35463f251a34d57b3bb1e12e8fa656621ecf1b)) (k 7 11 0xa919eb093e528bd21ca55c9c45690e5594a4e85aa2ecf31553310a9928a52a547510b997a362e49f2755a81052ae4e22b502a8a246798a5293a5ca2a18628a250b2a6c217a8fc951d416a2173154150299)) (br 92 (br 133 (k 0 0 0x0) (br 168 (k 4 8 0x14f30d3358a2b392732514b0d) (k 7 15 0x11f17a998ea6a96a2a86899dc5894d51d6c64a21c975ed338d92d4555ab10994b562869355962a4ea84494c38a94a4f4ad5885ea6b252c58a2953b31038a66721339ca8c328ba992b56224ab144d84267254d52d1431d2b50d588ad15ab12766359))) (k 5 8 0x11d12e1dd3d0e4599c87754a8c4d64a167394be0aad)))))))
(br 143
(br 141
(br 91 (br 59 (k 7 13 0x1a4f6e5b365a4b5c187d25d5c94a629ca2a88d2c3d92585ba641d6c1a49556ede2c4a34f4ce3f935174472d5652ceaf33216cd84bc7af65999b4ec84a030bb3b2ee783d2c4690b695db89d8c63b42ede2f69312d0b66eaf4f0b11fd324991e4a946c3) (br 89 (k 5 7 0x4d614cf132ad2133d25282a226514a54942479321fd2ed1) (br 49 (k 5 13 0xa349c97db8fe6b04c358bc258d14f4d63b11c8f19ca78d92ea5a83) (br 29 (k 6 10 0xcf6723c92aa73d167a78d6410994192a3e8d6650ba3351e23847174d6d10b51cc7f25c4712e39e8da24ed2f5c52929505a791f7b) (br 189 (k 3 6 0xb91b91e99a9e27) (k 7 15 0xd153c1cd65a990b4954f1794c9525292b674184aa0c7b2745e238852a495274be0b29aea6618f79b0d956a9e32a0c2f4782d55a9ea0c8fe584aa0c671ac418d6689cc358e68f25f6e405110d63988e495061fd2747d9f1e27)))))) (br 103 (k 6 11 0x24c9ea0abd1524eb14b51ec40d57478eec32c4a28b1369112c5222a4b135a5cbda8ec789ea995314eae2fa8c3353d93a8ea799f55ceeb3) (k 7 15 0x81d5d451fc9120c5f58884a5280d35112157a9707b1ac3b5ec634b8a62fa8c2e456946b12652eb32061075340d2e09d03b3a4ea3b0c0ed26598a30671fd034c8f651ac52e0b68328c1ed4697619dc2a681d1c7749d5a4b8b94e92f2556a1671d9dc975184bcbc6b1b298cf42b8a14ba8d052cd7a515414cc93ce45a966b297b3d19b354c46697b84967291865e967054b54a8f)))
(br 133
(br 136 (k 5 12 0x3342b4a63fa8ca8a82b6acb2f0d62525e8be41a7ccf30c3456ab72cd622b7572459b27) (br 128 (k 5 8 0xa5946c32f494b34a6927a29465152d588a28f268ca4b1669092f6eab7) (br 146 (k 5 8 0x12723a1234d4cae264571147515ec24a08518f69715ab7588d184ca52d) (br 151 (k 5 10 0x14952932b886cab53da089ed45715ec245954d505914f436b4613294b535) (k 5 15 0x3649e81ae9b3d5c4bd568f2344b8ab52a29aad6689eadd47094d44f4a09a2a8d3613294b50d)))))
(br 157
(br 59 (k 6 13 0x4ea02b733cbd264a30b149d6728acd52d6e3d90a4cc7b2d55a15eb751c9751ce4282d14c4a2ca5629e9472520a2dd9a4e45b2d49149d336cd624e50941533ad85322d4628ccf60ee311) (br 89 (k 6 9 0xa293e57cdc4f99f2726621237cf87b2028bb7868a7b335164eb725e84aa293a8a51922495091325ed151697) (k 7 14 0x2d55a42a7c2ba8c1ec5b51527b98931cc4653d17a1adc1f54645a5c4f9161ec8b4b897518b1096d788645ab484a668bdcc1b8c6258b74f24b3d5ba0c5199e4f5172a29ca974f5b8a1c452f28c1b9168ba7a52e9eb7418ec2dc7624ccf2de8625e9733caf15a9eadd064715a3d8c549c6f19d17418cd2d5164dd461cc9728c1e4a36c83b45d6228d9f80886835b8a35ed9e24b175794d47)))
(br 165
(br 53
(br 91 (k 7 12 0x24cd984a5a8a933365af10e22ad111b999498a522b6229c9dc2ae7750c652b5b21dcad84e1447666aaa529893349d17a18aab654522f339c894de46c92671ab95797933127d3ae6c6b669ad108bc75099c905aba873d) (k 6 13 0x6199a5ec0444c245ec4cd5d333655e4b840533575ec6197b453653347ce41dccf25e72a31266199e1172747947430af126578bec31b251b3d5a23ee630da31109b95f091f5335e9a2589872f))
(br 37 (br 59 (k 5 7 0x2f505109abadcab933338f64296f390b7ceae311) (k 7 15 0x8b24c671ed2f28ccf12f49ee6a1adcaba7215767902ad5ce2297946162ad2af4f12b3d5ba0c4b932979462b4a3338a36795e230be5182c6ae93a0cd15b95e2f25e5793d1956e889a23b049af4c35696e6793933caf4bcb744506471866285f5e94628cce0ad28506d92c49d5b95e53)) (br 29 (k 6 13 0xd13d90a2e4cd2bd1f3910943499bcb4a9b94119ad11274f9c939ba845a0c5fa18b528cd933e9ab70b168c44344831956f2f) (br 21 (k 6 13 0x335050b9a685e23ab64191e20c5323d16b70f22dd626685351ce43b8adad851ab5062995b14da223ee7110c333caf568a64788b45cd15ce2222c9751d0d2f) (br 13 (k 6 12 0x2dcab96f4316e51a2283093569a244911b984fa185896e51942ad2733d225067b0b7478893453d20cf64716e53097dcd4314d6e13e3d98647ab5165f) (br 61 (k 7 14 0x56d7350c56c9ca1b0a97a7a571a2b70b72855a4e67a44a0c9396e1e53d2b850ab53d28c89418bc49e8612667ab489ad8ad225064712e628d92549d5b9625313e618575185749d1e212a29b25aab5a914d852d33d2e629b44a35b97c4144ea556e589325184490656ac4a39c8b9912b128e2277) (k 6 12 0x55eb629906b705c97a994783bd6cbd5b94623ca62f88928c6341ce491986518ad2dca348d1e2dca341d0c14633a3c7725cb7569a311)))))))
(br 173
(br 61 (k 6 9 0xa193354e224464a56ac42dd6288d9c4cd274556e4c8ada185bccd5388c1425e12a8aae9c95769e672f) (br 69 (br 130 (k 5 8 0x1555799a4e8aadc2cd27688a2adc9751d2756d0c2dd5761d2799aa711) (br 74 (k 4 5 0x11568a9eb709384a2aad) (k 6 15 0x55d434442952e499864fab424f8314c776890624f8356a9eb767c5b8b72268688e445c9660e2d11f44723c8314c651dc80e156e252b12955a166d11dccfb06ad54e22cd0b72cd6284a2a81aa767))) (k 7 14 0x2dd4f0b553cb95299e4152727d6e8f29e4714c0feb16892fb9a9eb306366d9a8296205d8691a06770a6a18ce5698354d6e2df2223d4319c2033331aa624ceeb7668b754ece2128aab450da24a55ab9add2a4455750c49e66b3aaea1ade0a58d5155d394ce5e6b16e82a5e2a649add6226659acea9adc84a0acf358ac25e5e4be862c48592897ccd43889394554f54c2c66b54d2714c9f25eb368d0d6e3b)))
(br 69 (br 205 (k 7 13 0x11511f7b2c6bd89aa4ed11e468a5468a9e41ac53da1adc506666457559ef650ec6306c8aeab3dee4681ce458aaa4781acb34c95ab1688b13ca622c56794a12282d1425299ec943448f1e4cd998ad1a256b368711) (br 129 (k 4 6 0x1314d52d45539212a0a626896325) (br 145 (k 6 9 0x5152d19a518b128f222cda3b3ce5751055691216647adc9f68d0c15ab727d6266c94a092599aa296a2a22f632f6b1b0f675bc6cd7e721a2b7b3eb723c5f45e878b) (br 169 (k 5 10 0xb128d051a284c9434ae31125a23ccf2dd9f25ee234933454fe106b728d2b8b) (br 177 (k 5 10 0x45d2504fadf0624e82a5ab765f1e8be2c23cb33d86645c9761817adca30fc4f1bccf17d2743) (k 7 14 0x33583444bb99e3d986e5b068bd5c645414b56e4fdbc4b56e9ca4b4f15a8894649c5b92ec31ed1e2dc6f33c9ba2ebfa8eb7b0c4b99e93358b7a4f8316e8b92ec341d0caf866ce49f5fedea7a4a0d15b9463799e25d664f8ad4447f33ca32f91f8310517c6f33d66479ec6792e12a17adc65224a31bccf35a4e877b)))))) (k 7 15 0x166344652e4b31dd6e49501569464cd53888b31dd11cfac428e72950ad5884fa0659b4585224ead38b7234c62cd3294cbc16e6b264a32ce8609fa1a66b72ce5e4cd5388c1428e72828b192a5e81a2367)))))))
(br 89
(br 128
(br 141 (k 7 14 0x14749cb727a68936970b766a7a829334157a16e4ba653358d6c4c97a588bf8b17a5885ea5ccfa1dfc688b73b93d1deae2de4e1323b96e731750e2652e5adcc68a125a851adcb54c805ac2cc2359dd3d438de47a64a15e843a656367) (br 136 (k 6 10 0x22cb54cd2d139829054de665190528e5296a644394666a8426cad458aeca52d25a914c87f2de66b10b2d25414e64ea69059a84eb3652d1) (br 156 (k 5 9 0x133234ccbd4c43fad299c552726698a5293c150d) (br 166 (k 4 10 0x2dd4391c2484a7a94a6a4a666a2c2d0f4352d) (br 91 (br 176 (k 3 4 0x1dcbd4552d) (k 6 15 0x13d344921bc9d3f43d534cc85aa699cb5312b687c8c5eae7091a30d109569094cccd9e869215a343)) (k 4 8 0x9713725d278aa5284a1ead))))))
(br 104
(br 78 (k 4 6 0x4448d22256ac4991623a91a4caaca5) (br 88 (br 134 (k 3 7 0x4694a4f92e88942b7) (br 136 (k 5 7 0xaa82556e938513392aaaa4d649b96e3793e4bd0c2dc6f27c97a1ab331) (k 6 15 0x4cc3e929da822862a25e072524aacab48aa6a93ce42356e4bc6c284a98aa4681a37312169d8774c62b290b90ca50a728727d321dc4c90ea15bc743ba6305))) (k 6 14 0x2224d942ab414d2ad2643a99a56a7ca925e9285b9327515eb22e8993c85c9227566894a94999e8ab19a88a961a2dd3d21aa53089eadc7f2950d35c2d45)))
(br 136 (br 76 (br 130 (k 0 0 0x0) (k 7 15 0x23c51cad85ac681aa76710349d3fb3e2c58a5e99dfc439594b562455392169da5d462c256c2d832ad635ad5322b3b97cdc439252b65e252acc95635b0ee56936ad8cf2b2b1ab6819dc9b2b66f550f2438add643b589462b6ce28c94ac52f5666f490970d28ec949126d625ac56c965e25d4743)) (k 7 12 0x2749124a4589d315225910e6108b2859a2d4a197a0a694e44dd9e334a38598b0919a5ba5e829154c543316129c9c44dd434359e4950d85a2a794a42866198a724c51628f43998ad33ebaab296ccd419b98509b94c6f3d96e51d64564794a55a4eee625d37434b64ab1)) (br 132 (k 7 13 0x2b57aa1142992a451a0a334a3508b72b51b3c92207353e365ba733d27a2789151c9532cf0b9a765ecdd5527b4f5256e2533d5254f9799b614a98d81d6b29927aa4a071d25e9e946bd4a64b0b0a35e89ecbca0c6c488c2948e3254c8bd2657226552c5) (br 148 (k 7 13 0x62a14b72945ba7443505678cf2ae2a2953a62aa41c4a5549e43892f254c2a0a0a4167a990991cd6e2f8de4f88aa3612e990cab72b693254c50d3495b59c9751d371271856e4c95b574e42a64a4f6631b3b90d46d3d969052ae97a869921e5d1c51b22a9ba724ba8d7ab1) (k 6 11 0x75097518a3284975b8974cac48694a9d26a8298a5293a13b46e4aa0a6650d16a3093a1e9ed5d16309512b315277a95864ab71334e46122e2a49d2f82ab56331))))))
(br 155
(br 77
(br 136
(br 81 (k 6 10 0x21d3925ca5ad62be66a9a777105a8f696a9852a3ccf99ecc5e96a6194c0ec874289e5ec878a8ce3b92e456667f) (br 60 (k 5 9 0x99932389862647b67ac4132949fd624f94a30d9ead13e5894a2c6beb5) (br 67 (k 5 10 0x112b5344a1274a52acc533c8b929224f6338b51fd32b1) (br 88 (br 86 (k 4 9 0x22a3995b9ca0699ab27f1b248a5c9f) (br 56 (k 5 10 0x33a2e7f1dccf25c4bd2c4ba979f0fe3d8be3b93e67d9c2f6724c9b375) (br 51 (k 4 7 0x732448d1dc8b1835d62a819fc97) (k 6 15 0x159a18a6ab8f6ada069987b8b9fc5f1b21fc2e2d4d145cf69f0a12b8d63da4e23abc40c9f3d9dc97)))) (k 3 4 0x2a6bd314c3)))))
(br 146 (k 5 9 0x1592354d27b1d4552918a8a93ab93449ca522a2d113b8aa2e87ca53228657ca53b51546b1) (br 86 (k 6 15 0x52e86b0a731749c679b3094b427f655052908bd9595505293f99e4bd0d62276819b294a72b12e4f24a8c351a7b15) (k 6 15 0x8d29417b594aebd30e2a194a1429fc8aafe87b3caf25c5654b4cd3d33e3a4754194a02848b130e2a4252940515918504d16c9731d0d93463b2349d0345d2d23a8ba472940430e028ac253339))))
(br 53
(br 59 (br 136 (k 6 11 0x42496d5d2705e259873f16262c3c9ca4e49eb22acaf2c4b766ccc2c4c32dee62445196ec322d334245bc5d5a30cb722ea3a66ab2ca8edc43d27f5bb0d2c6298703) (k 7 15 0x1031730b4d53143d2721f294b428549505318ea4e91a1e48e12868a0a631d217092468ba5b01a690924e8bc0515b0adc8ea1a2de2e2dc5195ac3458a32c4cdbd90916298c750da5899c7527436b62ce9ec553119f094764681ce498a828585eccd0b9490b40e1325)) (k 7 13 0x635eca5cfd030c2988f24095248a02364a92472e6516e57952188e69c90b21692cfc4f22d0329d8415f11a58f233d469284a61288932bd29433b0e5e66a24264a12e62a54894ab30929697ab25bc4616146a5c4509678994e884adccf2e5b2222acaf4af2dccd80ab456481534a54754184a5a9490f40d154b5296ca033d))
(br 47
(k 7 14 0x214ad5357f5d616534cfa5a76405574eec2b70b121ca385ac642c5713e45ccccfa5a0633e77111562e5414a4d185916b1a4681894c2c5733e772518b28cb714d56bd8cfa585b946ab1ee4681ce41865bb36662f47f33d162867f33c2dd9a4a86751af7330ff0355903033aad465696f331ec14aa34595ccfa5884a526c94254a02bd344c533cb92de168f)
(br 41
(br 71 (k 7 13 0xcd1e52f21c58c9fc18f631a2c1e6662f51d27d1697dac4be8e4044ab64899999eab0ab4059a4a9259e86195667b349521f2fa1d6c33d56475164cc7f3dc8c45c0c09f2185ed94cd47558a3a66ab448ab80915404f622aa39ed3b4b0808fa79254bda1d6e519294b50d9785ec25414a64a1566797a8716a5bcbc679425aa8e230b) (k 7 14 0x284919294c52d879273363a868a14744ac369a40515b0adc5b923ad93351d563d90a569464250d4769681ce44a4b9668f24e5294c56242d0951939505094a67b2512d49d154e5034cd9f58885ac6ea216ad8862ba2e99ac69629645adcc33c8c3518d12445195e489f50d2859b11))
(br 35
(br 71 (k 7 15 0x19eab18c998fe8b1cc22c4f1e5bb5653d99a06a9897d1ccfa5879256163b08aa3a81a66724556e2ac7b42e5e425414c52992885a06a5a1d2f336235b12343d6e8a92748d03476721e4873364a1a2a5a1c568ca68a06cd88e2cb09a22d90116c5097232a023aaaccf668ab33e964a8558b6a5c549d3665f43) (k 7 11 0x1ed390cf112c655c79bdc9467adc2726755c7b4c8a6a72671ec84a1f57568671ee224cd0b33d6f8b0ce1f867888c5b470b4cd6e23081a66721e4cd2c64a1623c99c3f19e439ee2213eb11f44cae4a12556f5b))
(br 29
(k 7 13 0x1423e98a990670fc489164f92e7b588f3111ab55a9645a469da8c2c5394aa7a66946b70cd1e4a35089528e62ad0b733d9a3cace978a34f495334b74589296e27cf46299ecd2552fad84aa5f5b2d856b353d254689134312f84a0268c8d035585b9dc6733c9796e7b16e8ba58629872f19e7907f5b98a97a56168f)
(br 23
(k 7 13 0x92a22218c697c2d7b52c5196eab12c1e4b19291d58539455255b8b7112b1174cd1e62215e594c4a15684050d9caaeb722aad10e3c99b2516e5e90e2ac5b66c443f8ceaba1f2f47d6cab8b12f4cf30cb7889461655a2133b13f0b40e4a27b5b5ed5340c5ba5f4b2a68196c9795a42541928872b47988c2d1f7303719cb76692a97ad633e964bc56518b72f4b619c272dd5743)
(br 17
(br 59 (br 156 (k 4 8 0xa3c5af73340c51d2cab24681856a59575b) (k 6 15 0xa6923456b65b0ac7318c4b2b685a2cab4ed6109f22caf2acb7438c5284af668672dd63110c2e2cab1fe22b9a8c2dccf438b94459a425414a67a19c50add622230b58d734ed4725)) (k 6 9 0x12a631cc3456e6796ca319e51d2c30cf26692a51a2ca387e21851c452f2de166792f334a33f8c6ab))
(br 161 (k 6 11 0x67a2d8b19e61b34954bc2b8863999f4b0e6c5857a589e978ac44a8c4599e3f8f6364cf568669fda244aac4aa5e519125b) (br 185 (k 7 14 0x33c668633dccca3ab7030ce3d91da3a6667d2ca9a065b25e3449e3464a5ba7a33cc31ecf25692b0b0ab5ec5eeaf0b58c93d6c86d2d3b5b839a64a113ead1564f922c32dc1ed2e3f93e5bac4216a3ad4cd4f9625b90b55a1c258c69d85640d3b2d9e4a58869d8fea388827d9a58a7aab19b7b1569ed6c66a7a58972a09572f652435a30b2828599f3b13d55c0e4a77) (br 209 (k 7 14 0x28eaba4f335ed6354d032234b5ac4951155c21dee66b5ac681aac5b92c928a323e230b13e218c691a061ed572de960ee399e43c93ccd2545b93e7b4793d3348ed2d2f158ab8865bb34b115a5ba5f4b16f2355847c44b7222a0a53254be175b) (br 173 (br 11 (k 6 12 0x206979cc1306c3325e630589dd3e48d0bb3aa62c6067b12e5ba5eab95340cf62b0cf2dcf639cec54d675b9865b14b06639a7cb73b8c62788a9deceab) (k 7 13 0x4551d10e668f258c94949318eac28a90d9c8c34c64ab70672dd62a58284f6398b6af0acb76688b3cc44454565623cc44b298942ad2ca9890ba5986218f62d8b745494c967a17a67c945e99e55a97112dd0e4942b666a9c4503668b74a87b2ae87c2d2354e5e8f)) (k 6 13 0x1f4c55349ca8c9294b9ca9ab732ec29a3110cd2c47928cb228e62ad0a333553458b616ec6bd92513d9cc551155a46818b728d254461647557446968f)))))))))))))
(br 161
(br 77
(br 81 (k 6 11 0x116cf14c4959f4519e6f28aaf1fc478fe6714a19cfe5799f472544247654e76c78a14eda751c9e30c7d4967e97) (br 146 (k 6 11 0x4a4d11e43ca528e87f25c25cd14e8e3113d94755c9733c9f5685715f1749c346cebf93ea799c389bc948cea3aae7f2529cb3d32b1) (br 136 (k 7 13 0x30d0d07f245324e89d3d8e20fe6792ead122458fe4b95e9d16c3493b6ca52719889d22e4b9c61ab104b93e7119c995888f25c9892ecf5687f23d6a790cf2f562849a20914f92ebd2b49d2bcb1162d133e022c61b05) (k 7 14 0x529628293d2550a7f12d40cfe6f162cf09758a524e99e2627125c15d2725d62829029d8a89325cd98483f92ebd22ea0b3c3f93ec32bcb580ab446c4f9e915b3ab213aad828f28f11780a5284a5a8a91d45ccf4a52d455090cbabe2e84a5a8ac067219c4715c13e7a828f28f08ecf8da650d))))
(br 53
(br 71 (k 7 14 0x15b46d4b40caba3699a06bfa1e9799c22d3333ddc818c32bd1c22242a5aad15abd295862443b40c4890adbcfd5615d5f271566788b5ea5c84843e026c99f4d58c679144ca755a19b014953d1786ca2280956a5cfd7b22ca644466a7b0132897b1eb389e8a93f04d7b99a4c7f1151cd399ea62d90af4a9524cc05a2b7) (k 7 14 0x4bd272c693c5c4f5b3672cf3f5b86caceb71bc45b3caf4fd865183f91c8bdfd2f6b10f49d5359cb38ad23cfd6e2dd5e13fb3adc473f822d0956912475fd2f5b15a979462f57f17d2e22b3d0cb0d5b90167d2c17c915897a26296a5284a2b3d117b39091f4bf0122b255b9462a60dadc973f8df1b))
(br 47
(k 7 12 0xa32dc9333c4f99e4b9468b09f24d6e519163f96c4f9ec519174fd6e4b9174b0284fe99a4b1729a24cb73f54d6e29ab728c2b4b8df1b2363d8ab13e8b46d77338559173315d1b33e4e105568cb1b0cf3dd2c6c97250952ab5b8115567f15d4b22d2e8f)
(br 41
(br 71 (k 6 12 0x2accf1fc7b13d0322c458f65713e8199c218c346c5e2b8ab27c8b9999f270b6278bd45a3681d1c9faf64f8f61d8d945a9620ad95599eb7) (k 6 15 0x575a98b2745c1ec86314ae9730c672766f0978d9167f116cf04719e4e4b93b52e2eaf12e33a8cadb360d917ab667a2e766183622c9622e963d845b463da962f53c7611167ced4b8b99752e7eb7))
(br 35
(br 71 (k 7 13 0x16e932ced1aa6bd866c302c731865b94725cb72784eadd3e8199e7b1122f6b3d34451c6361274ce9a22ac6ad0f689ad87ba58ec8aa02454d924e5e08ab90bccf2f4b78284baae7f16e9333d9a24ccf4aaac414955599a5793e23655a4d5b15c828f2d92756e414795e96c4493a6c90f40e8e51c4eade662dc5d1b2792b8fe8b) (k 6 14 0x9730c22e971bc674984faa68ba4d6e578b72bede4459f3b06e5b89f2dd61224f621e20adcb75b1863399e579674fc3b5bd2c939452555b4cd6e338de15d2e3fa2c20a66c04d95b8de4f49525cff1b))
(br 29
(br 71 (br 104 (k 4 7 0x22452d1b9ea1ad916a57c0446cab5ba8e93) (k 6 15 0x2dd4705bc752f49d0f6ca5a8aa4a948c54a5158487b22d4b2ac5f3d2369292f296a32b85b3392e89236558d9224cf4149faeea392f014969a2dd7b52c8b2ac5e4152f126cd28c8a364b725ec6ad)) (k 7 14 0x29661aa64fadd170b740c92c5e762dc9f1fcb61259f85ed193d175058badd270fe81a5c6f8d917970ce58c3745d6e28d9e27ab7ad95b2d95b19c6f33c7f4591722e961159ea4ab71be376703713c671bc9733e7616e3f28cc313c6f19c974ce3646e974f))
(br 23
(br 71 (k 6 13 0x8793c9fadad63357b4584f53caf55d234be960b64f09e3614a5793d7b22d56b7237470a3254cd45856a5855d9d038d8b640eae6716e678953351622e962d8b716e3727) (br 141 (k 3 5 0x5c6755ca322eb7) (k 6 15 0x45d6e27a4ca319c6f2bd6f33c2b0575ba2e998ce378b730d9e3fa2c5b9174f9ec0f69f0fc1719caf938ae1272d8ae9f54ccaac28b5bd6c579175b9174b)))
(br 17 (k 7 12 0x4b5b8ce3792e15c6c284955b8ce27c6727e9eadcafada665b167678fe99a2c45a377f0e641827add534985633c3f99e672dc974591b2b64591b99adcb61153649e13916b710d271bc27e459fc435b96d568f) (br 71 (br 45 (k 6 12 0x2d44f916671324f8ca6895c6ca125083ca0a45b64ca22a7f10c5727e3da3646ece09af6a993e9325e45a0a3cb65a2b7) (br 85 (k 6 8 0x9982e4f10c219bc1be7ebda0645a5c3448a1957725d271369a67066678194664f02d261b47f2184f33cf6b7) (k 7 14 0x10327c9392e5b8f6414a32b8b725d471fd032788199d7749c39adc97b5a2c2b85745dec2dd4725c9e338ad1f9052b85b92e2b9062cab4650455356e4ea8e4bb44893dd6c334a333d5719c97458cd25c67ad8acb3af62dd3e8199e404d940c5b8cf3333d174b0c7adc6749d472784e19cbd0f72709eb7b3af61729759c8e9862badd279fa06334571b))) (br 167 (k 6 10 0x1033fa668b00fd26b74cc96678cf4b2765b12e2b58625cce518de54c19f76a5acea9a4d6f5ba671b) (br 191 (k 6 11 0xcf27cb745c5ba6667a2c45e2c4f96e2dd1667cec4589eb3a074b0ce8b8ac2b9464ccd924d6e3395e5b22f1b) (br 179 (k 6 15 0x2de2deb715c4f49946338de60d6f5799f3b19e3fa2c3395e6791114d68c356e15893add175b1465b9174b1860b86e339461251a89c5aa4a61cfc254ff175b8df1b) (k 5 9 0x27c5ba4e8bcec2b56c1b33f5ad3b45d6e27eb75dcfe5b092a7b3f0ff175b8df1b)))))))))))))
(br 167 (br 65 (k 7 13 0x4cc8ba3a992b48b8ce4b90e4294725099588ce5187928d0e4bc6c18d535b8934385b8861b4b9294545ba52a09a325435018586ca16b719c7625e4be16b71014cd1542c829fcd95b9471b19cb621eb725d168f) (br 59 (k 7 14 0x58a0a10e67a667a2e84c9fccf1b1c53143418b29345632522a80aaa163319286a202b150ab4264fe3790ea314b42d6eb09464cd2d23b2923a99c244a4bd9e946a5acf318d88da0b31345094a67243d2d454414cdbb90eaba8e5b83bb3c6c4a5418da7f3980899a9685a72b78688da1c6892984cf43455645b3454a8e4a8f) (br 71 (br 128 (k 6 10 0x10b22cab5bc8d2d28d151055b8ce2dd0ea393fab98b16e338eecf1b105506369aa66aba5a94a1b39) (k 7 15 0x1334b43463a91a5a3454194c6c3463a9aa4694d344a636cd91bb5ab685cbc4cccf8ea5a94ce48da5e62a1e23697b646cb463a968ad4be522cf1b2b246ce62a274cf82cc419e4f96f1d2349ed3421ca3508cf4cd22bd84a6aa0a622a499186b92634912f38a12bd9489355c24d151856e5a96c852850368c94a5a16266ab2674b42e5e518a4cce724a64b0d)) (br 86 (k 4 7 0x1394052524b57125404ff1733c97) (k 6 15 0x94c0415701439094062e2f901338de21d9e4bc6c712ce4acc50d0c533d1b43a7a22f29345632513b51c98a031b12958c950e1431b28f3b52d2ea3))))) (br 134 (k 4 6 0x296a98b11e5059da6711) (k 7 15 0x8ace493a5249e671120a58c6c82882cec9fd2c93cce22415334252748d1d9c85892434562a143c43d9e373112988850ac6360c322d631121f1b98d2411e2f5431d9c82ba52a693a80d1d27206671322b8f64996761962770992d57a58a1ca390e93b3c48a5e373d0c52752933d0e22268923c1947ac86755ece99133889ecb3c6c33a4e4f92ead5890916261b448e97a8f0b168a12a13167b25)))))))))
  · exact (br 107
(br 130
(br 136 (k 6 13 0x16f4fc44e4e4351369a332953c535451f4a6a8b6d5f5299b93f5152986a268cb6489a32cf2f6c492326f3b4b6da989a715) (br 106 (k 6 13 0x952644a49bd457b5b51a4da32a32fc26d762ec5f468e60dabb3c86f24cfe48c9351916ad1325f946b91364c95ab3093489166097611abb244935688fa4cbb51966b7) (br 141 (k 7 13 0x11d5150b0bf1bd599b8a58f93f86d049194f85a3e95a2749091d25595166e2173754e7a89a4e8ea57090b72963e89a472916d4f42eae48d2b69221486abac1208ad25c46a52a5ba93d1f4c12b90b4a53319) (k 7 12 0x119246b2ca53d05d5192b42cf22957e45ae4b28ba246468f11ea28e63295986847c25695250d56847a34d32a2ac994974c90d0ca86add474d1374ad31478ca5c85666e86d045bab3295448ecc6c223cb92628e97361ba9295453d435134c45cd5ed64348f4dd61564accc69ac1))))
(br 105
(br 136 (br 95 (k 4 5 0x25c932dc8f10a47a52a5) (br 137 (k 3 4 0x5392e7f28f3f) (br 88 (k 6 15 0x8acdd5b5251d4c5254344ca2e4a55b595151f9371fc1f3f0b72b495e7d599f87c2f1254ae7e4f21a21b4d4fd3145489294ff6f28e91a4e6f1370f) (k 3 6 0x43ca92dcc52b4a5)))) (br 142 (k 6 10 0x4a926a72fc98a464bae49b23e8994d1742791f2392a642fd1e51cf71b07b3886d4a895468952c48d539164550f22d520f31f4f523465321627f2a54ab7) (k 7 13 0x4350126458c5486a32a52242dcad4691f43cb755d3946c9dab5625285064a8f4fd1f43c92a369ccb4a789e8fc65332322a4488fa1e5fadc9f8de87a3e5fc948f97f3946e4689ca45352314a94a63154655a4c515405195b92927e991325ca5239ade4a282aadbd4754d3f1318aa034f2fe3717)))
(br 95
(br 136 (k 6 14 0x2dd270ba3790e4a8d92249bc550a5b8d94051aa90b707f8aa6d464b91542a94254890e44529a86a3a5d24c989128d5192e4d91526c8b5b902c514a3c93622495234b721c9b5489b23c672152eb1) (br 106 (k 7 14 0x23238a4e59b3d331375f09ea5a86c654a13d8ca75665c96f2915157c471c64693894a75665bd345451949d9e5152794d04ac96e1ac7724c9791cec378ba499461c459529024492a5b9731d0814e9221123f90a9b23d1b529724396f17) (br 66 (k 4 6 0x1b262a3491ac48da1aa514652916cf) (br 91 (k 5 5 0x2c4a514b1d1665291b26e2f290939589128d3656e3723) (br 141 (k 4 5 0x96c744897256ca7b3d47230c5518e317) (k 6 15 0x2464bac48b21a294819c95f4b541464464792a51a31903258e895a535717294c7d370949ad2b4ed5926d1a2e902a088d2063b25918529022d9374b4ec20696cd8b6bda764dc962ea3))))))
(br 75
(k 7 14 0x464479138d982172abb05258cc741371d92a7642c3d3703716ca38ca1e4b49ba8c49a1e52d517223ccf43c6293687d65462363da564da8e961524493662a8c4f9e8389b26299ea3274a92e46ca952a4956b53440ce50e04f8f99e87a8c8f49c6295293a64379522a52767c6d632321e1b549476da4757526552c48549772327f3743c479029562887ac48d91e959388799ea321e324de2711)
(br 135
(br 60 (k 6 10 0x23a8099e91d5cad2a622a91c2e825055942e2e4fcc14c63b2512d85a46b4ac2ac91280b542a6b2454cf519454dd6311) (br 50 (k 5 9 0x2544e966872c513088ab49d4391d44546495114752a153252b51158a268d) (br 45 (k 5 11 0x94962aca364685a2e2363b2525291a164dd0b48cded512a5894711) (br 40 (k 5 9 0x11ac1129236162b28d91860a363a8bc944aaea899295051d48cded52ceac94711) (br 35 (k 5 10 0x2b44a91751962ba98289a3491d5c2de96baa262dcded511b11) (k 7 15 0x609aa88d0488a4b2d11d6aa2289c645b91e4d95a5393a2b4b73569615991a2f25304d518b11518569cd2a153254456289a34ab92342c85c5d1d9286b2551328daa474ad2c462a8e22292164b5416a8c12dd2d8e896a1cb3918b188a7611e4ea1c5d25445a8cb144d1a3309492a89a364a25513235aa28e223d))))))
(br 145 (br 70 (br 172 (k 5 9 0xa316e6f28a518a3af8a357f3e8f0a52c51e37d3c26286d349d5190e59b3c86a6f3f) (br 179 (k 6 13 0x22ea34cd1f4f1bc5f12951dfc33b6ec3a9e37a4f5f099a77255251994b166a96d35499c961a8da6f3f125305399488ca8c956aa1a2ae5dab6939aea6cf) (br 165 (k 6 15 0x14d49428c913063e378a324cb3679199fca428e528123c4fd1f35b164dd4c9d89b2cca992a748f91e9fad6a7c345496e2dd464052ad522ea3a7f1b) (k 4 6 0x11b13a5490b2511d9295b5105e3791eb7)))) (k 5 8 0xaca6475594b68a9264b99e8a356b546a9821333d9c90b92c7511)) (k 7 14 0xa5a8e8fc2c3f885cdc6f47a4e4ee9e9fa2711226544c592a531722694a3f1d11747511518a3c1ace45cd54dc6aa1e961226cd2ca33591d44626355255646aa8267a2b0b0d5608f6598d53059e98c744fe6f113c91722e2763a88a8c872229fc4c8b9313063a889e4b613a871aa8ea22a31aa88a531313133e3a889e4ca1668744c6a8d523cc14c63a889e4df19)))))))
(br 103
(br 140
(br 136
(k 7 12 0xcb90dc7933bfa9cb9a9ebf92f87266858d55150d2171ba7ddc94b064ee66ada164cdbb64c53a8c8fa7d9c8db2291a72514ad236a2d2da3236dda7d5c8294fc986b2ad2bb38cb53d1692a766ec9c4e96622d2e2ee37a3b4546cf246d4b44dbb4724a516fa07d23d3abfc6a0a2623e91e9db687996905569254b5bb17096ca5455385192e528d6d55f93162d961e4bf21d670f)
(br 156 (k 7 14 0xa5c5d1f51d3b1baa394549e474146d0d0af408bf25d4aa38bf4f64686b548f8f659996608a5314c1264a72ecb34789932d534ed3a5f49392c6f51d235593d2fe1a2ccab25c52aa2bf6ac748da1a55a2f0b) (br 141 (k 5 10 0x4f4a0ab29ec9cafaeeaca2693ca5474ec65b16ada4e599275fc8c53a3f0b) (br 146 (k 6 10 0x2af4117e4bb5423ccb2fe826ac5c3767aae86a9744bac8d5498aba4f3d378a9d9d5791c748b93b506fa45dab0b096aca3a247454767e44e2f29) (br 106 (br 181 (k 5 8 0x9ec9c93a3f2912791d0489d1d3b11a53d1f49d5a60c14a7a1f0b) (br 150 (k 0 0 0x0) (br 191 (k 5 7 0x971dc529031706b65ace51ccb25e564263e2748d2557f57) (k 7 12 0x82a2ecb117998fe8f12e2062ea329642e3e10e6b29e8f958591ad1f23d960fea55f8569e47f2fc3c97e9d59d5c59d2725e3a234c1828a51762e525298596747c8fb2c7713abf13ab3abe9c2955994a3a859298ba762022fcac772031f15acb2cc4eafeaf9d1338ea0a85a529d8cb56d672171f156bf23a9497eb34eeaf930ee56d595163a94a0a8b92b1dccb47cbf0794eaceaf89)))) (k 7 13 0x2472954c938bf4f5599492757d1f82a164744acc1aca0b7d0998ea0b4524e989058fb2e45f175323abba6293a0a5fab329ab88fca50b4142ac9d5163aaca4656616566524a60b57bf84ea94859bca997456652a0a168112747e5285daeeacb))))))
(br 133
(br 130 (k 5 11 0x5851b1274b54137b1e46cba49d1752a471f25e6092f9496711c8749dab2b2a2a0ab30d) (br 135 (k 5 10 0x24b674f49394997a66494851be7a9fb2cdd16711eb24389d2ad2953aee9da4f2b24f1f) (br 110 (k 6 15 0x4752d1962c44721c775dccb29e9e53d5b1accb29d1b93a2f2522e4f51b93a7696c04599466594f0d12729d564553a86cac84a3b1f) (k 6 10 0x12f4fd1f45c94a3649e4a49ca795a1a14e95c9d3f9685394b418baac29e9eacd569fa3f4b27eab92b1dccb33b0e4ad2f4fd575590156ccb4f64f23))))
(br 98
(br 135 (k 4 6 0x91ca494cbd174745f94e4b65711) (br 95 (k 6 10 0x89a022750d42c445147f4b9665593a48a3c1bc8bd65234b63a2889348c6f9497d5a5554b62245c67234d2a3) (br 145 (k 4 7 0x11ab31e55b47d2b11e97) (k 6 15 0x11d0ca46a5a8d95a0952347d19e97135191e12da3a7f2955c571dca7b4abeaaaac2b48f475566f23a7922644c4954f5b53d2b47c771468f96855a3d13af92b47eaa97))))
(br 147
(br 145 (k 5 8 0x32ead91e2c4a95fa9f011965f91f311af65a9e5f91f0d) (br 130 (k 6 10 0xaf2ccb12b44a636609bc4be62b09b2849745495e539824785dd455a931575d596a695a4365e8da942aea929aa5659828dd64375131ab2bb392b45894c4cddc9a1f11) (br 110 (k 6 10 0xa52c54d10daaa3696a1f1116146e228fd0495cec5651180a6296a124464a89c5c5397e65a36889594464a95a3f1d) (k 7 15 0x405251e4ac94b1d4ec94a4a9da2e526235517e3791a4b87d2b55d809294767a15b114a6621164bc45394c5254053b95a3f410a9aa29fca5476354586a769289525ca29e4bf889258b91b47d2f8ecb459a762828bc951d24a8ecf531435965055555d4995a3e25252b2cad304d5496270f))))
(br 84
(br 95 (k 6 14 0x25ca71c65e11746c764aa314653a2f1b22e46cab4360a25aaf9744b1bc1c52f238e95920b231be5213147ce7171dc3e8ee9752b2c55a528789d1f52d476624c69289a0292b2e86a7e2629d4371311) (br 85 (k 7 13 0x51c9524a80882aa3312a2afadf13434fa0af3144d2acb089d1d4f2384e11c6e2b8468fecb264ce15eae6b12a2548d98a028692d2f305899dc12e7d2259619cd72b07f22c913384e1b88922cee2b92b496aeb3) (k 7 14 0x10d4951d45c658ee4454e9723a889bc792ae438ce8b88d93a225463cb2d2f23073438ce538ad304d510ea3c8d3b444de19ca723e872d8670baa70ce539bcca8b911404f20f2cb4ac65c7c92c4d2f0f25e8da5227e96a82d518297ca51b8f86a8e68dc7e7a111ab92ed523a46ca51b9594525e88ca6624fc3b9976721c37a1ea719653a5e1b05)))
(br 168
(br 56
(k 6 9 0x49501434435969724a86a024bc3c8e9aa47652898a3214d5928d580afc84a1a1cc92c363add14532cad304d58fa1a4be2705)
(br 49
(k 5 9 0x257575dd4745c43d2d949aaa0a2e23d6f494c18e886a95591be0a8d)
(br 42
(k 6 12 0x22f2d1670f162bf23aa0b750516d8e9ba166d51329cd05294748ec5e4a1571d42529206262829db551780923868d54360a8d)
(br 35 (k 6 14 0x4392f2f1964bc3c6ea1f4745c24e4a9ca6284892c3cab4b652a0a7656496a8287d1c6f13a938e91f53d0f61c65a9e9cd1e461772547d0944d018b92f3560a275668d) (br 28 (k 6 10 0x25cbf474dd4151711d4050d9c891254b192891ab3254050d4c95a4051347d0d6096316c9d2cdaa8d) (br 21 (k 6 10 0x6aa528299c3717e8751d171962af235646f438cb44c2ea1ece21e8e13b1d4154e53d011771f44e2e8d) (br 14 (k 6 14 0x12b41482b2cbf44d7717e659662ccad378ba87196899235646f65d0eab89c438dc86a0265a2643d1c4797e970918ea0aa724a89a0317282969258e9aa9d9131269751c3721e5e82a2e7f) (br 7 (k 6 10 0x43d0515cbf21c5f996972829da5282d5d1751cb193a5984ea046115a91848cb2b4b2305b2175328d) (br 63 (k 5 12 0x96a1f254550912f6e8bf55efaa08b387a5b1d3553b2aa32cb387a8296ca46ac145fa2717) (br 175 (k 5 9 0x4fc5f85347a5c3bddc3bd5d4708f4baaea38dc2fe1aaa8ab32d1e3e99c55e46aca8e274ba87) (k 7 13 0x4a4868870dc7792c8ca3a1eab94e4bc7460a5e6ac14898a72b49d6590155977171aa3554112729127179292545e0248e1a32c91a64c18e913434d582e5c94a464be0a18292e256f8e84eb2cbb8b887ca5414ec439672324687c5d052129c90465a7660c742ce462ea672fcf23a8491d43d056ea2645e0253e1b7b)))))))))))
(br 175 (br 56 (k 5 10 0x2fc8ea8ea0b750521292a768e9254050d91a82475236e8b3878b3375134360a8d) (br 49 (k 4 7 0x11a970ee4ba8282ddc32e5e8fd5c6ea1f47) (br 42 (k 5 8 0x2cc872131d21f294148290555f1e44cb6b18b1439668d) (br 35 (k 6 12 0x12f4ec21a89a12829fe5f6712f1f10f0f2268fa1f870dd2fe5e8fa1e566829da0b772826ea1e9d93946e4747) (br 28 (k 5 9 0x1665f8af6717e770ee971675751c6597e16c873b9668d) (br 21 (k 5 12 0x17e59a2620a7fa7a1e8fd9c4785c8fd5c46d1ca38dc8790e57) (k 7 15 0x475294ec19cb35fa0b2f0ee899969717e871670f09797a1e4be829da0b771ba82a1f5722687d1ca7a3e1dcbf2ce8f11e3ee9c2de5d0f4b85fa829d9dd05bb877ab9131de8e5dcb30b33bd5d0f51c6e2fc7755440576559968f1f4ce2ecbf2c4b31bd4713a5d43a342fccb47eae21eee1bc5d17e4799c6ea0a4169e879fc17b38b34a48748e8e14d1f44cbf4b95743cae1d))))))) (k 6 11 0x48c91c34a0c3d134b5310d244a73250bf56d2b91c24479963890d9c8a560a4b1d24a49603171414251b9592f98a1b05))))))))
(br 95
(br 106
(br 128 (k 7 13 0x26f5f47d0f21eab16e8c89d5753d4364e2dd198f8b74661f2926e4de46a0a9eb6d348ca824cd5791ab695a6ea7a9687cec3b90eaf88d25d37bd8e25353d1c6a225d15294b35b8a0a94b348e4f2f11a5455fa6852c9d19d089e93aa5456fa28caf9189d234ba25ca35bc5c2b32325c890b244a95154e92b11) (br 138 (k 6 14 0x10d45c82a3aa7a3e46e5e8b88e1fc611d4aa31d7c88a5e8ba1f6d04da8d4b43e3e95a1b5120b19192499465994ab7) (br 143 (br 68 (k 4 9 0x1fc64852968f28290543529c4a6c8d20b27) (k 6 15 0x12a9712b1b24c9b1364a9469107f26d2e28ae4af25e46cfea548cb310946ca53f95e5998452a46599ac0feb74ba464d972599d44265245c878e88ba95232ce322ce4e9d)) (k 7 13 0x91927529671910e97d2492aab3716713222a6cac22ea52cc43a2f3f48e329589cacc8992cf447633511133f836a5b3745d36192a346a4e45d494dd3d49c48e8a9e882d4ab245d3d52a3b1944d3b29047c9c59adc5bcbe6624b3f4f51909b5ca4b0d44c4b966ada1a89c9e5293))))
(br 136
(br 138
(br 128 (k 2 3 0x62d3d3b) (br 110 (k 2 3 0x1174fcd3) (k 6 15 0x14b4e51b54d334ed2b13953656bfd5ccb9a73f0b723efe65c5c9fd6d4f2764a6ee91aa7490c5a7a1225b6d526763144a9b2629f4698f45d18acd18a69a76633716d2a4d34e93f4269a9699b25)))
(br 128
(k 7 13 0x17b2dcc518a5193b5b8d35151f37226466765b45d334dd97d5c4666f4f06f5dd2f9d8c643a5248d1e224a929596294cd5750d4b56f2712e1648f5289ddbd974ce4623cb7599bb0f0b114647a953a534ba3151a669bb17)
(br 108
(br 88 (k 3 4 0x8ea5cb311edd) (br 74 (k 4 6 0x8d2a49d2ac3e92e6ea8c8f) (k 7 15 0x6986a1442974712047d4743891926d46599561c4a31c8a32cc8a0cac516698c64d32ea74baa668e98a3888c89762cdd3f45d461cc7f474a323d5625c9b29d6e8d0869754d98a8a2aa3a0aa85168724748a3ea0a1470d5b54d25cd22533110c154cd1d56c4de6293d35231468925d1aa9)))
(br 148 (k 7 14 0x62cc50d4ac29eb241662a2c64a2b4c52cab4ac55a77976293148d534ed7fbd92b14a98a9c9d8c9a7372628c931425132b3234ee6f5714e21b4b4dd554b58a24ca75b957515a72f27e536629b8a2a748d335319294b2accb89c5c295254e87abe919ae89a3e8a73159a4dd199d8d34668a96c3c919660face99b494fd4d98865d353b4b66e4ce1a3362727) (br 173 (k 6 13 0x4fc9390e9da2e9fa7454d772dcc69192b34e9a9d94d4ee4e16f312633726f1944e2e16f3b2af179fb148ba6ec5ace1a8d64fd275349762a9c9fa2e4dd3b18d3f45d8ab1) (br 88 (k 4 8 0x45c9b8b3435273150a315174796f33) (br 83 (k 5 11 0x972ac28e6e4c5138ba5e3886ea74c9254aba963221d2f19c719388d21d525b98b33) (br 98 (br 183 (k 4 7 0x5353b26e9da9ea6a1e6308d22546ab) (k 6 15 0x65c9327e289374bcc69d9564dd198b94d95ccc2de6245d272df5ec9b42c293bbb93fb493f49e9a22ea324c952749b2a4ab4489ba4f4d4ecab5992f830c68b93711c7749d172de6779)) (k 5 10 0x294ab85298c4d9534d2deab9b86711ccb4bc8f9393744e2e43a740859ba5e8bdb5272a53a89)))))))))
(br 130
(br 101 (k 6 14 0x1314ac4b8da6e843d7c5794b5149d131f05ba3238a149b15e892354a2152a6488925d52a706b29d52b68a9a88c93f87f29d6e25633151563a94d25c894555225c8945572d9) (br 141 (k 7 14 0x584469a74d0d993aae2c52e3b8b12a4ae4ed2f5ad5921a6f53a14525195063e6c88f29e2a5d08f6c94e8aa52671414663e46513949b2539c40bb3f95a5e4666e50494a82b59cc5d11e3e86adc29cb76c8a72de2a97a5225ca722a539b2b78fa8d17) (k 7 15 0x1a72b2ac4747d5c91f2b8cab792319531a291f4c5239b88b478655bc8f24e8fc369a116b7a8a47d5ed649d174dd1f5350db08b94dd0d10d2e63e4994f2b16d3b97adc12246a9c931feae4a53716eb94348f2ae5ea3)))
(br 142
(br 101 (br 138 (k 3 4 0x2a5511fcb7) (br 108 (k 6 14 0x1d54d6e91a36912ab12355a749b25c4091949cba37912a72dc91a62288388ae3eadd2e44aa43692e44a62b9) (k 7 15 0x57d1743d2d49c2e4c94b8da6e89745c8749d131f25e2ba1e93a2e22f1949e3e4c54dc196d49d19bc919b288ca4f1fad90f15d274bd1724e43c7c318ea52ae5a3a889fd7d1949e5250438a7292c667a9d2329891949e52ad90d68ea24367a2a68bd44b72731949e3ea7))) (br 91 (k 7 15 0x54d2313b48e4a1fca39ca373f13f8dac24fe4a9e93f868b34e4a58cd7c8ca635709ca4b5bafa461721796d63b58561d8a29b2aba5d1521a91acd165350d2bf254e49ce3c5cc8d362be86d352395c7c4aebe2da768d8c3b655751533a592b52d1b91a5b2f24a4955b4f519a589728d369da371724a48e3f0f) (k 7 14 0x512ad290ee26d2e53c7ccda6255a7717156a589759e562567f1dc972562da9d175191f4ed2b44ce32f2b64da968f90e9594b4ae5e21e1e26d2b4b835dac9326d2b56e4e2ae2e4bd0f47c37a5e8f9dc9721e8ca9c62a7e1ac9b8fa631751c9448eae3ba5e4bc62a8d2e5395b4a64e4c62f1b)))
(br 139
(br 140 (k 5 12 0x26c5b0a52357d2dd2394ab243e8264b2c9f9ba2028fa8cb7528c564ce494a7e649bb25) (br 128 (k 6 11 0xdd33539274b911f4dcc5518e228d1e25d6e8d196388a951846a7a975bca4174a2a534d12e57953396588f8d89cd448d2a49cdb5461648f47d6ea516eb1) (br 132 (k 5 12 0xcb4bc4a4adaca8fd36aa69a473125e4a66337262accf4dd19713) (br 146 (br 88 (k 4 6 0x1ad1f2364d9568f1c48d936b7) (k 6 15 0x11f0b7144c52a69ad6b3a1371abea7a4e84e9b53d3aca49c8bedd55f9481cca4891e53962a345ba724c62a26d9b32cb78f8628b942a7652c9)) (k 3 5 0x5892d64a5331196dd)))))
(br 151
(br 145 (br 85 (k 2 3 0x3ba6ea3) (br 67 (k 3 5 0x12b52c6b23ccb) (br 58 (k 3 5 0x1254c53923665c0515) (k 6 15 0x5890264a2d7b52ccb46c8daae4b91bb391f4ae6e93d345351a6491b5886c46d6264ee4b79268fe9c47d1a52e5446d261de3e99d7c49e9aa09923f)))) (k 5 8 0x535134c53711a4ec9498c552d1094ed6e938b749d970d))
(br 157 (k 5 7 0x8793792c8d3924e64a9e9bc6c8d92b29aadcde46a7a1ea3) (br 160 (k 6 11 0x13143d1b47d4549c6ca2a9994d4fc92aaea6dbd339b856e4aa6cde9e4942be4a8cd154f8f8cb28cb755e1e46d395364f23) (br 145 (br 141 (k 4 5 0x1296ad6f23286a0327162529925c72f37) (k 7 14 0x4cc84a631f4fc23e9fa4f4d4d93743ef64deb6a58a6c7d3743e56b592b2b6b5a9695c7d3f49e72b710d214849c6524052923672ac85bc7d4f4dd27a690d4548964b2c9b8b755cabd14cd16e43aaeb3c3cadcdc5ba8b7708d2067e1128d2066f0909d8f99a9bcc65234c5bd5b4ce533753eb212ea310e5d14c671c48fa2a8cb2cb76482b14c9ba3e87a3c47d2b4dd164dadd6325)) (k 6 14 0x2f70d44d4526e868e3251519b89d4b50d1c53749632226becb1594c61ab709d92a1a8cc7c28c712dd0d9288fa1b255856b65c3c86a332724a989198fa4f1b))))))))))
(br 91
(br 143
(br 130
(br 152 (k 5 9 0xb5aee8b89eae5372e91d91d5c8489554ac264a929bd342e6ca91cbc2e48f3f94ecb) (br 132 (k 6 11 0x4f572a2a529bd5d6105d32d23478ad5ccbc4fe5297abf1b23a3691a56b54144b1478b29968f326c2584e61747332e366aa8b4d) (br 147 (k 5 8 0x1896657928ad932446e7ea2ca45949532cf249d048daaf19) (br 142 (k 6 9 0x86d34d555ca29aa2e65ea6d24a4a5f611494794d398994bcc9b0961868c96ad44ababe97ca451529ab895305ab19) (br 187 (k 5 12 0x4b5514dd1b4bd4d0cb2ee523a962539b2366c255cd5a4899d35574bcd5a8a3345) (k 7 14 0x1374fcaba9b49253695843e94a48c6551236aba2e2a369978aed5e465e5611e4c93669b452929fa9a2375b48d3f2d23c9926cd368ba926e8ca3648d4da2b349fa5e9ba9a8aa5a26f573551b8c9893134965d19a2e7c94a9296a3255d6157d17151b4cbcab9b323a2e54a4abab0a2a9693d5255d8caa2a695b2954d21b3f48e8a4654566e2c5ae9246e325557925f515a561247494668b81))))))
(br 142 (k 7 15 0x14d5accb4bd392a2938b15ca5c23f7a869aac497215132d148f2050d46c8c1fcc54a9462e545354f210357434a2ce51b1913f614a99285d59523ab8cd659ab0f12a238933152eafa461987f15c6142ca7314822e8f229cafa589726ca721662d2d464549b10b51a9cb3588a4d3531264a6a632945e5ec91254e54b4a84c9e5199e92951557145a6d8491c959a126539b47b2949758a5ed3) (br 147 (k 4 6 0x27ed343cc90c943d3d94b5533) (br 133 (k 5 9 0x2de6ac8cc1464879a7010af1cc8b23d4a1aa8d1e6468c99309) (br 139 (k 5 10 0x405094c484ac698a5c79504a2a5298cb43353da0945425aa3cc6425e4a8aa6284996c9176d3) (k 7 15 0x1251464ac24a5963634c4203574e6525893d0a3334b14692e4f4cd69ca49992951405155bc69c248499b452a26999a9ecc69a434a28ca5ca1b4b29a96a1ab1d9d9323096c9492996aba728cd16469ed044b966989015142e593094c6472f1469e9674254b4f41dd262b8fea394891c2491d8e5ed5))))))
(br 135
(br 101 (k 6 12 0x7fb1cad1943411e7f4ce0a8ba23314744c91a4895242a9c8ca4b0b0f25753d5b5274360ad91593c8ba9e99b01) (br 149 (k 7 12 0x2a4912949925c60c73889aa919595b52785a3c34cae46a163b1154c6662b91c8583623c171bcfe1bcae5302bc44c91e6de1e505234c985a669b08a9b32f828a0da5314fcb2cbd3b888b32951530616a7) (k 7 11 0x2c6e629d2d7b1ed0b0c5a5a1607f9dc44d541492ada8cc2e6e22cb78f617d2d3b24b0bbfacc5ca1a1626cc4525216a9d5d054366e9b2162028ca233b2238b24b4b0b33053faca7693c2c9898a9b4366ea7)))
(br 139 (k 6 14 0x14c235cd5f3f8d34165e9f8c957cdc5793f5bd4f5b25c0da6c8e63fb0e8d2361fd76a5a5e6e8f13113e7eb388cc8d0520b3725d1e9b11953a02cb) (br 151 (k 7 13 0x137525253551d094cc66e494d546d3743566244991763d8fe49a9e5629d96c910b2ee6e4788f95997231239b88dd1c95a4c7f598d965a5c599964466e22a3fa4d0b1765bcfe49a168f0765c91e49a9c53b2e564a4772cd375449bc54cb98c14b988da73311268ec35671765bd592154e3f87f199163185797c871fc4749a3e5642cc948e6ed3) (br 159 (k 7 13 0xc92b614b5b6989b496e6a724a98afeb9acc829223f9196c8d5a2caccb29658931518971e59732462a526cc648a9b258b4cadb164da9665d4e224a5aa49d1912988a9a8dc34a5ac33115186a3298e3c86d7e0a336514d928e56bb32c65cce462823261a88d6434cc986c9d090b4946a5c6d7f24665d5d11aca129cc661737) (br 163 (k 6 12 0x4b9a68f2566f2bc16297889aa25c334b188a766aa167fbf888a16c91932334ede1224cb252b1bc5f25ccb57abf37) (br 87 (k 4 8 0x21688b4c6f1224cb2458a5c4dda64bcaccb) (br 175 (k 5 9 0x20a47afeb9acc6f4accb1624a4a52c4c91766f919296a86f1fc479578caecb14360b37) (k 7 12 0x6f25c2c622a9a766a87732e0a2ce173725699aa625cd32b6a5c14d524f0b9b90b34d234cc25cd388a0a4ce4685cdefe4450542d2321691899c14d54750bc7c9ece5fc94a16446a642d3391cdc2471934d8f9b869dfe039faba3c828cb9199229c7748da642c82b1e85a8a399b28d246d30d928e464a491cad31828d522b1142d926f9b842d92146c994859cac9dcc60b3734cff6f)))))))))
(br 87
(br 135
(br 136 (k 6 10 0x2036b62c7b2163751f4f11edbace9392e2748f15a66ca54f2b076414dd34ca7c587b23e5629ca73719a6e92e82acc9ba4a80947939018ca16cb) (k 7 15 0x47ca94551742d011292ad275163a80893ca54582a46858af92e93c751742c85c16c2cb2b4314d3869292c5154ce0a44d0d4c63a80a468b832c06172f13a32c9721ca5864aa51965a9d278e97749e16156813262e59c9745e472506721d27378cb2548f5589d6492ed5))
(br 139
(br 105 (k 5 10 0x1ec3d83bcef265317c6b0d72f53c5d8bb978769da16a70f697a171f) (k 7 15 0x11f4c51944442d3b2ee6e32d1346696af8cb91b244a8b9a26a318a7b19cee17876a787b3588c98b8b21662e8c8ca626b13748e4a8cdcc62d9d1e1324a922a91551924b0b65aac6a9961347d48ad223ccb1b892a4e7118cc536a5c32480c45258c8a74ee4edd))
(br 143 (k 7 14 0x21d5f65c538915488e2a8c63fd44bb94e9bc2d190df2714642a46858a93150b2165e42d27928829fca942d1949d9620a7f2a51942d276ab245d6a231abe8c98a3544a32d22464c5b4892d158d5a527314da972723fa4e8c94d8287f4dd0d2765e5e5093253946646dd24a29c971ed4b4dc53a8f0b9783dc747f42e72d3) (br 155 (k 6 12 0x2b695a168f2cd132169da9c2b11e33a263f0a723d7625a569194c85b2c88884a3c84caccb85889d44c51630b648958de659670b2ee4622a91d450b8284894ea94b9ba14588a168f44da72f) (br 159 (k 6 10 0x11314e2492299aa4af9fc64a4655b14122a2a9c9795a26d32570b1aa929964bcd549522444d5494cb244921bc89aacfe53cb344d2b32e8b27) (br 163 (k 6 12 0x5448b1746b65d64a28fe45a773d14d3052b558de69b34b144c48d674c491cad4b558ab968548fe62a172b52531649ba2232b53da634e272f) (br 167 (k 6 9 0x1132cc69a1cb391c65ddc6eaee7720a6ea9c3168a48a5c85a0a315222acfe414d5444cb4068a53485a62a9c971a4151948e6727) (br 175 (k 5 7 0x2cccb1dd7725c42d6765ab6504d54ed0595a2727) (k 7 14 0x1053741a79714e56899963b91e8712b5cd136488aaef2b699baa7196538c534d2623d135da5c2e733045dfdaf99c8c48a476354c9765848b4eb629c6714cb312ecb1a64ba3e56444d54144b9926e9a72f89c9c82a461bd232ac97548ab3f92362862c4c4717c9723c88a9da6494cb166959974524a658ab32e8a4912e9195656c937b14e8098a911567f2326ea4624682b2d1355cce4f67)))))))))
(br 83
(br 139
(br 143 (k 5 12 0xb14b4a524d2e828a5c952f26ecb64d4482a6f0b192c5273192ae42f2692a5ed3) (br 137 (k 5 11 0x28d2523a4153734e621a8d6c593928d5762cfc8e9274b6ce358a362d3c9d973988d6c598b2f) (br 140 (k 6 12 0x10f56d3f53c56d734defecfa1e175055567e56d3b52e9f1121e5151eada9e23d5588b2c60ab6a78815652944493478ceb753f3593faa93f62c94474c5a794b4dd4f47a7f39) (br 128 (k 6 12 0x4bc528f64ba2b4111e5452f3714a8a9830f05592f6753d0f27b7393a6e4d8b15050985b745691b49d252b45fa7a1ed3) (k 7 15 0x1414e5154b426d970915a518d397b5ec7ade47a1e4750543cd3a78ab1eee62f69b5444ce2282c9c82aa596182970fe5badcc44d9a68590b479154145fd0f21e8f4bedb1134e63372728ea164698a26442dba5d1d469c748d56d29ac83d91e26d8265aac65155a898a93a5c9ca528d1558591a939b298b75023751560d5b4a622375152528aa1662a8c51c6d111c485b2d9234d2725)))))
(br 143 (k 7 14 0x24b5149cd34644fd318c9ba969a62ed1e24edd11ed3928c90974cb12baa73192a75149d9612e9c8f319232dd60c746986ed44c5296d38ecbc4251d2830d6ea6e46d298c88f2651d4e484cbc44c95a647494c961e23abba12a364c2c47a8a9b8ca8697d5ac4ba94c96588cae50d131466d66f0de6e92e932958228a89ca52725aa7a6f7742c85a4f4d24f415ae362e495976a5b4c69e950b2965dd465f05) (br 151 (k 7 15 0x4152d1baaaa82969554b4c934e172522282cc4a7a5b0d10d267116ec0417637aacb982c4c659460c99bb0151d3346db49db14456569db4c9dc9e222a498a1a89b4d512772782865cc465c950d1964c983138e8809ba968dd3049ba9627ace4b5924a4051595d8c55656629673b49e170f) (br 155 (k 7 13 0x2174d4ec8dc152917788a824467694dbc196a9b655b8895b2eccb9491b56d2b246173f15b4fe16a9d3c8d86f21cb18586f21e0a94aa68f14a2aebad657d2960a658aacac5b1ed4b252cb296dda32629a74754c629a68ca4f3b2324ee5a8ac2e22364c515510eb3306b30b0b3456169fa634154c85ca64b0f) (br 135 (br 146 (k 6 10 0x20299a8b6b2a29ec74a2a7a4cd0188993592ce89d4c4f63a95d049988cb2d9288aa7290b3a0a5663da799941a5a522c2b33764f0b) (k 7 14 0x2a65591e86c7482a57292568ca030b15726249ec34763c4c50d8ca4f6b8e96b5845766d8f49e0a2530146616cb0cb2960aad2a6a294549d7f32d3b948999333d936a5d9c93b2c6ca2b4f129b3996a7d1d3b989196e899a9f2d4a53b808c1e9dbf20a6f12799a2a8727ea5e3c55c2d3b306aca16554899dca65711)) (k 7 13 0x1254ad1114588cb425a8f88b4c929826594f5fd3f88855d9a89c468f1916f56cc5b3d548c93d2ce4a4951940495d1cb7cce2341222658dec92b73b17b55d33608d911f338887f23d960aecda773d8dc143248cdfcfe5fd1e4650d9fca482ae663c874790d4acde19269d05055ce9e435494ae7f0b))))))
(br 135
(br 67
(br 71 (br 105 (k 0 0 0x0) (k 6 15 0x6c88d44aac8523291254992e442ac442962ad09b589729d0aba6c7b9b8ad95a3e37085589725690b2349b4ad564f15a6a9cc476161d95626cae26d3aa3)) (k 4 6 0x1051563facc1671155e8e9b1ab1f))
(br 63 (k 6 11 0x8aa8c958e95982b2c26cb38ec95170a3659671110165a3ed523a4ca529795a24e59c7529929294bdaa3560a4dc65ad685aa7a726e6592e93cbc559625717b32d0b9bd1e221ac7b222aba6e2e8f) (br 55 (k 7 11 0x4361c6592ba78a3b69198ec2c699464d93a32d565895c658ae48e9e8fd1c85956166ab26d7b42e9e8fa5727111c1a8e4465e8f94716251d656d49e164be0b3713628d96898b3274a52c48632c9b44cae2c2cb247250c69394a51b563e97) (br 51 (br 71 (k 7 15 0x494d52cccb222519826a8ab6595cebe1c959965992b85882a1691d3d2b2bd5c1625788911a09aa82a52a9cdc8285ea9a46971669592b2ba1630669c450542e6e4befcb095a42c8590327929056ab0e4b92babd7c42d676590b48e9e4a66f4714f809118c87142e4a98951464c542e6f17125858d342d8725e562ac8b51ca5c2e6f2f) (k 4 5 0x4d99632d2f89d1c4d905898a657)) (br 47 (k 6 11 0x34cab2ae88d1d2f09293695d6616a99114a5933568e42e5f3708d11aa5264b92ad9628d3628c739bc5c628cb44cae26d4f146cb25f13a390548c8e903253563e97) (br 43 (br 71 (k 5 15 0x1375871611b4662cd3316ce35a5665aac9b27485a324d98a4ea8c4b9a6609aaa522e9ba22b1) (k 5 7 0x444a347cc111547d2a306d92260a51b2c65a7682a4b13)) (k 7 13 0x29e8f996274ac8fd1d5f1672f123af87e2ce5e32d1f53cd3a391c51c47306b788e178fe2297897a8f5985a0a93cdc4c51a5c95642c8951889274b118c531cca39b825c2c559aca32167311e9f171054bd17478a68999653c88aae9b12a51b2d13a3865c750548c9188109d8f8ec9482b563e97)))))))
(br 101 (k 5 8 0x12f2a45295251d6c8a9b24795c9891e9fd1c5193a52880a8c752751a4b4c9548d9406331f) (br 143 (k 5 8 0x47c9426c8fa59371cd23ada8c5289b16c7b518874f50546576d50f65d901294914db045d8f72f) (br 137 (k 5 9 0x4fc3d9569fc449fc94c105fb398b4f24b5f0c511cf65d9572f) (br 73 (k 0 0 0x0) (k 7 15 0xbb60d1ba7a3c9788d14658b152729e7f47e8ca391e5f11e2fdfc5da8e2ed1b52d1e5307f2ed1f8b18b1ed1e2f8465768da968f29d9c0fe8f55b06a5dcc3fa7e1464ca4613a22bb2945292d4b1ed1f5b105478eed7abe237551f451983313145196282a3e9e1833140488c64519629ec96fe354c1c587f63d5f53c8fb99196bd5f23292d3ece1311f4c5519fc629465f0bb234c551a0a58a3e6e9b))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3.main
