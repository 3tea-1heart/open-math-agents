import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
    ClosedState 115 238 (0x80040300000000000000000000000000, 0x7ffbe808800000000000000000000000) ∧
    ClosedState 115 238 (0x200040802000000000000000000000000, 0x1fffb0100000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 91
(br 133
(br 85 (k 6 10 0x405252971d1763f23a4d16c1d916b9a4c9794b3590e2659b110ee9799b134bb255379f966a10809ac7f11cbb6de7e1ac4d1fceeaf) (br 76 (k 6 12 0x295b2d0aa34d32459921a0a7e52ccd9bc7466a43352423a937c6b424cd374bdb22731d5556311139486a32515556aba555413e8ba8e99b1507d1e6b24a9359096301) (br 166 (k 5 10 0x90a729aa0292a34812b29099b1d2b29099b1121a8e8d94e4b94d642a5) (k 7 15 0xb1444c90af29642978a55899a4a92f254b1336e226b4b4dd7322a86a0288dc7960d7214bc509165c94ab13349512a2556266dc772484b1254cd19b71d39d45092a0faa123c9125486a22a53ae0d55142444bdacf655ceb6d996bce891404a659d373f92a475234944567ebd91659cbc530d659a9ea9a6e7f2572a1431d434a4c950114311b88a1244b125488a970687))))
(br 108
(br 141 (k 5 12 0x475010991d69aa09725a94252a3b210712663ab11225c96a5296305) (br 165 (br 53 (k 6 9 0x1525355a7111dc8a0c98a66264a92b4e20faa9294ad2f89b6d03b22c77bda8249ca0cbe7e48d4db3d6c2b6429ca628aa12264714e63b49) (br 93 (k 5 8 0x1730479f916830ec20c7b9faf6b3a3c579425a94c5895a4b9425f) (k 7 15 0x2f68baa73310c34a8a97a4cb3a7eb4d6c138eea9a2f1f031a0d2620c733b841a4cbe0385e132770bc5f218a68f92ca19062986359d17121adcfcf61b29259d3fad90605eb7a668362c53258ac4bd268f89310c58c7c9fd6cf63b05e9999f5bc978f9268b))) (k 7 14 0x414b98a645899c1583a188b45c7717c3b16e460ed8b5cea622d4348d0135dec404d6908a4a026b2668fa986b919234cd176b24e18c775ed3f99817dee460bd9b20c35cfea618d672cf230d89fccc9fd4c564fc58d4c764cd7b59d23107532d92354c2aab33320d175b0d6d18762392f11ab141666bb)))
(br 128 (k 6 11 0x12745d1f2428b941334b157a92534b145d418f8474e4b588ccc48477a4921525262c55ec0933424978fc8c1631f446f60ec358bc5f242835feb6b5d4c909274e692c0858d063f1b) (br 93 (k 7 15 0x1212d41ad164c6f6b3a2f1f262b4af652498c7e4315296dd9612ac5d9f85d47f1e26a86a4a8acfd1fbd82ae233f1388547c934589f9176103c499749e284931071147e2f3312f47ef610dd1af2dfabea7c8453e4369142b59f92747ece21a5b62a92cfc2eac26322c45a7f7b99d6c1168bacf1f3591f24da31d8486f61d98c2713c8b59eb723031a4ab3a86b6267498a9a359e3f1b) (br 138 (br 88 (k 5 6 0x16b28699d6c43666b5a2cb49179090d99d2c66a3f1b) (br 73 (k 5 7 0x416675b133adaac1b52fb48a190882a638d99d2d1b) (br 53 (k 5 6 0x2674b297211930506d4c943692d622d67ad941a9a367f) (br 48 (k 4 7 0x1334843d8762591655a367f) (k 7 15 0x2ba40a3733111286676f0f6ad91d458b68dc7ca985f2ccf61d89647c774451655a367f08b46cfe46e3e2520aaea361ed8b5ac4b0d23ba228b2ad1b3f8bc444a1999539087b22cab46cfe391568d90c10cdab4a661ec3b12c8b2ad1b3f934284973db16b587625916a1a3657))))) (k 7 14 0x292b9d6d8b14991927a1dac36a425ad2ca592c8b0f61ec6b45d53a593f45c77559111ad168d8a14458b0ac9320b5b1378baf6a9d2c1dd53a592ca492688a2c499431b5887b56c8b46c45a4cff330952e549a588b1deb64163628ab1a869ca4299dec8e88bbf91d2b52a476925cd2c24d16a98763dd6d1b58899dec4e6f7431a399acea9d6c90a0a58c6cff1f))))))
(br 100
(br 75 (k 6 11 0x1475451f11f4c62a93a36849b422e67a5aa691a360c6bb20b1f3d8c547d332115647d058d8b12e4b3a99fc2cd8a4495691) (br 87 (k 7 14 0x54d174fc3a95ba691d4c9564cda326685acc4ead49f2f25f6712f2461359052aac634794248831a9a754e94d2ac913d85d1f51d4cc84978674dc8f1c58a2ac90a674b8a84e933331074b5da1c8e956548559ed3ab114d266429889d244712663a2751d4e5239291d8ac4c5751d8a8995d96305) (k 7 12 0x47cf68da16a50b13da8458a2a8712214288ac4c545467438ba4caac2a6162da36444a1315564ea3c19c8550932558a5a848510a5c8d227142348ae4f111558ecb347882a128511e495714c8fe55c450ebb)))
(br 88
(br 87
(br 134 (k 5 9 0x12e5090f9510f8314a49dc42e537a5a8248d77171765cc14ab) (br 142 (k 6 15 0x9e6b0ec831dc8b89721c9d3b98a5c85e1d92645d05419ec508ab4e94a4aa465317445e3e24d5ba198a710ab1ee861ec3b9fc872554224e3e99) (k 7 14 0x2ec35a1638a54ab22a1ae0a990991ecab42cd6932944285cc1429145325581ee4a1744c2920d422655242d4acd26280a128a8a11c499668f480a12929354159a4d1114c90a4194a409743b8a14395612e438f6774c8cd60d6545ce2445151fd0a9d)))
(br 75 (br 108 (k 6 12 0x22ec794344e7e278ee6b27e1aea77b0963b13f43d6c4392f4c539a88a51ccea1cc77509ec20ebe3a8714387521c694ca0a8b0ad4748da58d1af74bada46bb) (br 66 (k 4 5 0xecad9acbb46c5c9324491a6d) (br 51 (k 7 15 0xa1bc8e243a6f4508b21d1763e8b9f11b8f942203455d54b5451b36dec5b4da46892d159b69137459768d88dcc5274958f1c4874dcdb571561dd174344748c8fdecda130d622c451dc4f54d17a5a268da4624d1a24d4918a89c4486a8445ab65da3686c7c4a5f51d43452a340223e9ca1b4b5aca9d6d1348c2721) (br 56 (k 6 10 0x15b459763f15c7b10e20cf6414d65dc448fa42128fe56a1a690d68d9761d8bb8b89197c4745a4c1f8861a5263d8fe77) (br 86 (k 7 14 0x334a52a692a268d8b32124d213854de8ad894b56d13cf9650a13ca1345c691b22280a1a82d16f614284d16d23720a17c83348b24c972849b41ec792c849d1d154051f094e607647c8e41d2c3bc4c7e2951b2123e2847789aa65ae367f) (k 7 15 0x3491a952e43b1dc835a5210ee1d9063349d9084c3b8d6419b44a89e35876499fc4746921cb93687a228aa0ee8f8ab1d3a98a0da22a84892e43b1dc83668932e4874e8a4a3e47ce67746a64348ee8fad21a51f446421a4b9368fe24a80c7c329a436a853253)))))) (br 93 (k 6 14 0x6ca3e9910b398461b8aa258ad34a8450a5450aac93099435b2264ab27622498952350a41842a6566870ea558932150e5f266116cd8584e8d91bb3a2e20d0e67) (k 7 14 0x11a3993a449491cd152e532771165c8fc1dc6b4c902449a4468d217c6b3d88d3385691c6b4ca8417c6b1166750833902a1226221b49d0bc6b3ba1c3997221645d7d45414ab45cbe26517414ab238a159d3f12c3b42d5b418459c41d0e24d0d6459570d18a3f8da85264429569d43a4c22d0bafb06284ea172a58289d1755611a1a8ea26a85012a4a52145294c710da444a18ea650eb3))))
(br 85 (br 87 (br 76 (k 5 13 0x174410899f4d62092a1eabaa68ba455178e87d1753abb2ee8ea5e3a8758593acd) (br 71 (k 5 15 0x474a512a358bb315014569645666a1a4b3f2162763d232228ea0a7719a6298c91a4b67) (k 5 9 0x224972949119c25cf6771421d8eeb391c2249788a0a5294c274b52e4a5244f65d))) (br 75 (k 5 8 0x1169faec17d8a809dc52d13628319219fa2f4b5d9671115a93) (br 67 (k 6 11 0x1846b2249d4145997749176459665290117d1f111138587923d8aa116a3b8f2548da315238ea4c4ea0a314bb2cc2fa3e2226685cfd265d226358a61391667) (br 59 (k 5 8 0x20a46ab4991111a45562966455015c87f4059a8f) (k 7 15 0x1751a4593b1118a5ca644497222d8f59d3f42576314cd525254045dada23a92809f4a588a3c569326283dc2d1559866aec893151ea103f8d252cfc63478d69309d0d50b126222ecada3624b15424983124cba02722d7685c444fd762ec89458c6a127e31a4c52e7eb38c64584e09e37b74797c23c635d97222c3c8d62d90150c5b6696ab3b1e458c68f888479fd2622e31aecc55099c23e2227e31a3d266f))))) (k 7 15 0x35ab6a5c551f05190a230b07b6ca3e21e16b5050c3b3d9167f0cda4c6e2a10a7f8591b1ac8b42e3e42c46cff1f37820b334862b6b47c2a4c63d9330b578a90a12165e3fc2d0eb308da3d6aa5847ad48b828859fd2a5494b22d0e5695e35a4c1b249a2d1b5c9223a95e97)))))
(br 137
(br 86
(br 87 (k 5 12 0x2224da162e8fe4e89b40a0a9f0275013da0a8a8fe6b619b24da64a5) (br 79 (k 7 12 0x185665a987010c33fc543fc2c90a225148287241446920373b2ad17ac9172ac918e6721943d0ce4bc1429949112844bacc8b4cac45991b42cae1ec4297c533387b4c5238b8a12152ec50729488a5487745c7358877409329d) (br 59 (k 6 15 0xa5c453946e3ead86d3590641486b10458ca4a975628584baacb320c58a8491348ae319fc316b14ba3481047d9a5cac52e4092a9927e4162ac3) (br 75 (br 82 (k 4 7 0x22282a42b12431524490a22d9) (br 76 (k 5 10 0x50a7e8186b2e5160b8462e476b106d588d23e922b30f683) (k 6 15 0xd3114143d8a7a6f3f09c37a2d032cc7e04592a03451b4d9484a24849aa73114962e2cd032547b22d562cc348536910b91949494a4b982ac4444311cd032144db65628d))) (k 6 11 0xb18b9029b22c4aaec618868d1868a9069914261a2ea52061d88199cbe17ca58b936ab0f631929252b1414aeb3)))))
(br 141
(br 75 (k 7 12 0x27cc92941d976558d61fc914188fac4b3284ee9913e528a147c774c94c17699908da4899c64606db85895255c0ce69c91f11c9c9ac63bd8734e4479f8834f86d2a4913b9ec335626194a2e4b33f92285) (k 7 12 0xf697a0aab30c444a1598854da7c619761ed662148aa650f4f95c40d365d90355af61d8c61768aa647b0ec47176b7b46998bb428e25f05f29531abddc588f62894a8ad1d3e6713110a4c8f6b32a4b54f9861fd5677))
(br 136
(br 66
(br 129 (k 4 7 0x9d314529fc619364c94a6d16cd9) (br 156 (k 6 11 0x4dd171dc872e2ada5e56d0f330c34f9765996c5d966589fc86abb8725299df4d90589dc87249b34b) (k 6 15 0x1b2aecc497a6f495352528e9b9362ecb33f8ee2950e143b4b235719cb4b22872d2c8d1ca3e6c9dc5d7d2aea3a2f7313abeada6692958e1b374fccc286338a6ada7c77262adabe674b)))
(br 56
(k 7 14 0xf232a0a9712e44abc579175887b5a89759a0a9f09f2256a8116a599362d51d1b562870871163597c41474cd4b9174e93e8d10559952628359391ae3e62a5cb3225629915e2253e4747d15e6d4bb245884a5175da5d3a5493e264831129d27c9757b0c2249d579864dd664d8b32c4b5414fe2c446c2d0e1fd2ea5)
(br 51
(k 6 11 0x908266c8da9715d58a24a517b56d365d97d4148326d5e378893b89b3f889162809123fa6c774f8bb52c8f977213652e7b)
(br 46
(k 6 13 0xa526c0dc694fd212efb34be6e2249d3b899a8eab5c4bb8ba7c8b8ae7f252579b254936629124e91a1f59252a1ca69663694a99)
(br 41 (k 7 14 0x30cab09d4bac42852e2c4fe6d2945293e4dcc31b9371f9172788b2389b2b8be45c9f11cde106af30c8b3b8c32acbb18b210a5868e66d3652e22e9b30cb522cbb2949f1625da5cfe1f49f284a5262b4a2e80ac4c53250e7b) (br 36 (k 6 11 0x224a52cc4d88e2f84722e5f9b8829ac9b2b8a122499324589525aa7cc322cee1032ee6e8291c5dc5c4d9765995cfe2ecb114a58c2cd94048e965291cd0e7b) (br 31 (k 5 12 0x156b3294295661929b22c80accbb438b32ecbe2cc9b578de2ccee19261a6c559dd2e7b) (br 26 (k 6 15 0x474cd06b4b8fe4fd0c618ad2f13618a9b438ae619165d850a1d6645c6494a872f85745cde3b84c9867713264a6cb3578872cd1726c669525a9dd3e105589525298664a6c7d194a12426c9dd2e7b) (br 21 (k 6 12 0x11709c4704eac5364c94a55a1c5794a6195c5596262992599765f106439bc589666493256c58cfd4d2ad312cd5e7715ba2ad2a5a7e1cd4b369b230e4220c6322c56d62559dcf697) (br 16 (k 6 14 0x874d8870dd172faac598be4da34a5324c322e6f1122a5625999277142528762c4c94d966af10e59a2e1f5362c4ee9f0b1324c34d8ee97) (br 151 (k 5 10 0x85d9ed22ba86da70e40d05bea1c8f8f69719a82d1c5d92ea3dcc2fa0737) (k 7 15 0xb32944b8c3368972bd6652d0c4b94a27e877f12e47525a1dac4da6e20a6b26e2e1325094ab3176599ac278d62a5624c94a64a6d0e156c5324b32ecbe152b12cc58abc9909d57b24c33b87745cde27e599454193737156948ca4e8e6871065dc5c4e8aa5496a774f8bb26e2762e2b90e9b0a14393e52acc8b90e6b3f8c510345d625595e649869b2fe9b8c68b93e831628fa026c9dd2e7b))))))))))))
(br 151
(k 7 13 0xb6e55ad1d57d5654d4d48d13ea392ec930c53559b494591a1e2bd1f43d734de3a9a9b24de722cea8aaf694cd3916652c3d379493348c8fa77513649d9b3298a9332671f23e9dc54d90da9e91a66ca60a99)
(br 76 (br 130 (k 0 0 0x0) (br 161 (k 6 10 0x1354dd292b652a7e8a9152cd3f9b915366471d2ae55d17a2a7e8a85652f9745d57b49154fd594cebe51e1f2525301) (br 166 (k 6 14 0x12151450d2c94a2abbdf48acdc1762b6931264b52ccae2b0ab24ce92949214fc972cf2230c9fbe88fb0d0bb4a4725) (br 171 (k 5 10 0x11f3664629523a5c75292b64a44492ec342ed23255923f394a53b43e469fc9501) (br 146 (br 139 (k 2 3 0x13b48d3f) (k 5 15 0xa147c4b840d3f4bac4b929ad63795e3f8ce55e1c4f99ac9afeb58cf6727299a2a9fa1f47)) (k 6 11 0x7f4cd9a4e86726e433522ac95648aca452e2a2854a61d77ada7e598972bd1f514d991c7448e6aaea7a9ba5301)))))) (k 6 13 0x1290952855e4583a9dc6721d4745d3e21d661b52eb1234b48ca3c8a22e96246b0c4cc9143d3e28f3343c915792ec9))))))
(br 143
(br 91
(br 89
(br 88 (br 76 (k 4 9 0x15a36a37451a4a28d35d4f485c74b9) (k 6 15 0x7300d53da48ec59051a4a164d4dcb94585f0fc4d1ac7322d0aa51330dd9a398734694a42aa43990d42a84998bda3a5b1ed0b46cfe9f14548516258508963494c3753ca2a428b9d9534ee3697)) (br 128 (k 4 7 0xb92643aa5288b34489324f92e358ff05) (br 133 (k 4 5 0x4bc9ca4f2133452952509326b) (k 6 15 0x8b23c970b616eb61492e60a50d0c794f451484f646c8da77051d82735b529725b6689b972a5459fc4592e22cfe6b))))
(br 59
(br 145 (k 6 12 0x1152768589dc2515b3b228e8ad476724ee86b122a94a8a8baae9c879a6a174b27250e969da173d2e2ada8aa594540d4bab8a4a4cd94069b05) (br 152 (k 5 8 0x4153d23a82a55210adaea7a8eac40f693ada366b03b9da0648636359167f0d6949629ea42d9) (br 138 (k 7 15 0x17709c7b07e663fa4eb1a2c9286330c930ac8b1ee6650c7b9ba4eb3d6c45c0c14c9bd6d8ba689f8887f2d36f67d2733f7ba1a733b1261ac9399b3e1ad115271a4cd374e6f645d5f4454d36a4223c9922db34b1331b4d9b7933338953fa4f1b) (k 6 10 0x252af8ea9dac48ea54a0ac288a365166a9dc149cc8445866e14675be16264b5285266c9051ad2112635a54f60ad82a424a9ecbf4d))))
(br 53
(br 139 (k 4 6 0x10559d21131a9ac699aec4c94a5352a1a5734b) (br 179 (k 5 8 0x11e578ff4d60c579d44a9421b485478512a5013984cc6d6342cfe272c6496a6859154e6468b) (br 169 (k 7 13 0x2552152d2f1695557397a969e94b4f45b7113db88fc4f4b1cbee2630c93196952ceb8331a92ae61cd918d916c5ab62438d49e9685d3490a7a9a89788a3a80890d0492df56952e2a475115295142d254064699) (br 69 (k 6 11 0x25d151928a94b7b22a536622c4d9528c6d5d274bd2c5dc6d1325489e2a53662134956354b330ce3644c8fc5723c38a9a6499ca2264ad369574bd635354a1b3952f264ded2f231555a54152a470b) (k 7 12 0x5dcccaba4f4b12e47c6c4bcf65f55d336362728ad6c829ee4648e1667d6f24698d5e96414c1a0b3346d4b31dec45531a5976b1a4685a3612e47897499774b46cc7b709c2ee6693a9eb187f1ec9325eb649e978f)))))
(br 41
(k 6 12 0x912ec3091a3c9227b13e489cc2d876ad87b8197640e167f04a8ec2b9da4681ab640c9f5da5c4f8630cc7b48d1636736404d9bd87f364b63669607d8193ec366c7b405335d87b12aa548e168f)
(br 35
(k 6 10 0x5b2468aa4c371764999c2ecb124c42a96e615cb1126950cc767b1cc48d035da7640636971161b5234c4a5ab93148cbb4040e46cbb4b95e8f)
(br 29
(k 7 15 0x49867051268b93eb13345d0a92146d2d526338fe234f64ba54589525a9224b931454671b47b1fc974a9941ec934a8ba669f424d523694a4892eb911a204a52352a1b30d4753d58a848d9762ecaf97a968088d4353d53457974339082d9167f15e25cbe3f916bb4052a52c0cdb2498fe5dc0c630bbaba4e9f8288aa46a5a4c7f0998a91a918be4baed9a8f)
(br 23
(k 6 12 0x17d0b22d1b13e1fcf6117154c485a95231ed1f8b2ce819865d88631927414632c526126bb16c430dd274f88b75c33463499b25dd5c4570a3d8633e926809fcaf0b62bc9d1f5b116a5a3743)
(br 17
(k 6 15 0x12e3e9334ed3e3f88639ace13a06bb0ac4b93e9d92c56d7354d3b4f96d0b09f2d89f5d87f45a168f)
(br 161
(k 4 5 0x15b0fe3aa2c66c6c24c333d9174b)
(br 197 (k 6 13 0x495151762fb35750bb2f8f645d2c0cd4b4fb1ebdace13a0645c144fac40ba5f9e8bb1768f6688f24e0a27c975882c255053d92e2ea58c966246d4b73) (br 209 (k 6 15 0xf63a9634b66c0c6399fc9f2c4bf1b04998d672629f11e21c0c972faed0b02de5f4f9ee6613e5f05faba6e7b0ac17a593313e33d2ef652ecea984aa0a589ee060b12fa7c6740e368589f2ed175b) (br 173 (br 11 (k 5 7 0xf68f21692a728dc0c4797f23ea66312e1b91e9f) (br 47 (br 129 (k 4 6 0x24a8ea969529aa0a4e8dc14cd) (br 49 (k 4 9 0x7b27c0b06d8f0ad534ec24d3f1b) (k 6 15 0x7f5bcf76730cbb0fe7323c399763d84306c2bed85b618bb0cc9310e664cd670f68584a9ec335d9862d887571b84a4f75771f9e9da4e24c43b78bb4ed2e9f))) (k 5 8 0x570fe5da2c49d1b8299aa5c0c19856bfa963da366314a18eae9f))) (k 6 10 0x18c7b24ca914b46d3b42cf65f0a6aed0346cbe9726681b3685ddc4dd76cda664ce764dcb9a5a3731276a582f9ec7385a36a5)))))))))))))
(br 71
(br 97 (k 7 13 0x4bd1b0da3e93a48a649713282a6c64a428a92e15c66a732725e36414cd8893725e5ea512a9ba5e9f116859052b89b15d1b24cc542c8a9fcee13b4b42e6e4c5152964ead06ba5a16af2426687680881c55314dc8e828448a249d353124a8dc564e20642a749b2bd2ebb) (br 100 (k 6 11 0x4742d4b990a2a4a60b1b17d17c4ed25379094b3c87f2ec5f5260b111095151d9e98511a6714643250a5244a92bc9f217372b81f5765aa7cb9294af3388e22c8dacd2f2f) (k 7 15 0x82a9ac3aee41662496468a871495154c47ba3897aaf5325f2342e6e495314564ebb19aad0c694a0a12a773d9371de46b510b9390b26cae334eeb311b828e29ea5e9b88595c6749c2747f97a5c9b0ce9392f1b5c8511f50b24d5a5799a0be5c97521414cd19a4da173713685c9d66a5)))
(br 87
(k 7 15 0x36a66b10919eb2419cd61ac272ab9dd3ab1414f61633b52c404c952f264b162829ec80a4a6b298b11b536598b14eccd4f480d2c9b2cd05a1a6440c4f18d5355d674c84ba6e9959cbc53531a584cac6b656cb65fc7b50e762c54d336160b15099a3b22eb39c499a1725404d64144ea1a8e932b14d84bcbd0533567111368586b1ecbb42d8612a6b3654aad)
(br 79
(br 76 (k 6 13 0x8a92e448f622536b115ac5324c316266aa4224ce91aed2f0974cd5746c1b9ee424749b588ad82a5eb3) (br 86 (br 89 (k 3 4 0x1dc4d95d2723697) (br 77 (k 3 5 0x22e94ac43fb0cc5) (k 7 15 0x7b1fc9392e3b86745a169d9371dcf75b0978d8773da17730f743236858971dc3b9ed3b30c52c2eb6172ae97a86230f697846a18bc258569d8d91fcb53da164590b4ec46a191c25e3645a163d87f19c4bc6d0b1ecee53))) (br 136 (k 6 12 0x3da37210a526a1a46c142961a8eac49ba8e4b88f2f0a51ee4282962533345991726cb31dcf65d2e294a0a8b87b3b8a618a589ed366731abd99a998cd2d9b23b89759859c153685) (br 151 (k 4 9 0x4cc29a3ea7a1d9ecce4b9671b) (br 141 (k 6 15 0xc331479334b149c1711d471627713693acc9704eac4ee4b9ec2a4a12148d5d99a484cd6294a1f44aa6d6a588a62c48d334ee6709d3b92e2c50a71) (k 3 4 0x952ae3fa66b1))))))
(br 59
(br 100 (k 2 3 0x54c44b5) (br 90 (k 0 0 0x0) (br 88 (k 7 15 0x2b4892cc24c9b8aa6485086a13451fcd91b23fce55a06d11d3290a2c4b26c938990ac331bc3b298e21391f85649a66ff3b2427b2164a2ae98d2c9b1fc61926358f75b0a63f87fa184b1a532428f73b8888920aad264851ee3697) (k 3 4 0x26d3122497))))
(br 89 (k 6 11 0x4d93b1123426e7b88a942b8368293752ab48505f1cc695888d896b12450a13ba184a3f0b48090a34ca436a42514155a56c1d8973b1399dc851b1a4b90fac92453297) (br 47 (k 7 14 0x15a4d926671373727664987170ad8fd2f14b3b888a916248a163603b8889e8ba468dac4a1294a62c4a91b285294ce09da4725155168d89e8bac55a972426c90a29822cbb5cd3b978a68bac51b40d5a6f) (br 41 (k 6 13 0x1152253145c4486a9899d629b045e2233ac4854d98a5088b9169b1a4cd56932970568ce8da6c8b5896aa5136c3) (br 55 (k 6 14 0x15740d1b2bace54cabd0d0333a2e9b12f05c7b50d1b5899207f1a5626194a548cf110908da6ca2c2713d0345d622c51a62ab53697) (k 7 13 0x8baec3d8589867b8b892c5d574de868da6c1cc45d62549867b8890a0fe8189e25ac48b2355a132429453647f4849d3d92f1ec8525ac45c93242b24d6970f69ea0a13256ac53da1a3616261a0a54c448508b58ab52e284a5214cd2e44bd2346d6266ab4d6571365496a06d5694a449324451b484f69b24c2e4da099b22b51b4da5d622a44ca6d9267))))))))))
(br 128
(br 89
(br 85 (k 6 11 0x24f1b0fe308eab74e44155a4c8615bcec1a55a5b934244995b91e5b2865b91e9cd9411cfe4c91ec39292648f9ba4e1b47f4148f0fa994b93323d0e1254689a3eb35050cd25c8b3ca0aad2656f11) (br 91 (k 7 15 0x4a50a3fa7c97588854c8cd2c52134d5c8286b244854c9620a8464a4b11895b42d1b1f905268b1264b6484b134d24178a9244858595b998690968d9dc2648d4f9225b2182153eb125c9a2649f2446913e4896cae2b4b921c8b244973f92930cec2c4855490e4781e4eab14f93b56c6b46c7f4b88d4147d21d3311) (k 7 14 0x4ec443b90645ab48508294e228d90a9719a3a89d82f8e6778d92e850fe4e90a94ab5622d475282568514a53acd2c622162ad82a7c2152e414cd4853e8d0a925e22a6a7247a1c3b9722a8d2429394f50e2d88dced392734908c5b2728520a5890f112bd3e99)))
(br 77
(br 167 (k 5 7 0x22a3692ead12e47c944f8fe438b121cda44a6485) (br 155 (k 4 7 0x2426194358ab4869324790a57c944356311) (k 7 14 0x4547b25c5c87b569561ed3e8f24ec38b52c6ae2f13e2b47b589865f0773da4630cda4486291aad2152e2ac9f47d0c12f4356a3651c9749c4bc5c8788ebc1ec5690a973b84bab52546c992148e1ec8925cbb2ac9f47e8c56a4a2c6222c6361dc44a7caf23c58a5e879728e2be4e4392e2bc9f25c8fa1e2c939625583d9f4c54f89f2bc97a1dfc888c508c6b4364a8d9154fc6d224af25e8773)))
(br 155 (br 71 (k 5 9 0x4a52748c9724686a8a8ad344cd0c8aa42266533949443a2aa589f11a4eb0d9b11) (br 47 (k 5 8 0xee4bab4710bb2ac972b623250975895a5c9768521a2c8bb4ed154192eb7) (br 41 (k 5 10 0x56ac475204872349930c4badc6196a2e5322c48d264b942897568431ed6e77) (br 35 (k 5 8 0xed4b09788a4a5bdcc458569fd569da97431763d902439326196e83) (k 7 15 0x3d93311222aaa1b2509758a146198a3eab414515adadc1ec7316c8b2ad62116ad1c4852dd9a264c51f52a22a45cce974304b986ad58897889024391a4c862a167b1f53e286971f5155ba0ca4a2215e999290a116559071525d6e230ad0ad30cf6b7ad87b234990ac5b1fcc32ac8b2de8627c8b21c8d264bb30c3dadd062f05598657d0d4d5689915e5da164a22ab113e46956cd8887b42c21a163d9dd6e3b))))) (br 161 (k 7 11 0x11749c6708ea7a5c56abcada364584aa76b591cf64badc27e45c9c6ca5d5630cb54f9114d50f4949aa23150b54990a57c8c2b8fe6ca5d6e8f0475787b5b92e25c4462a2bcf63652eb716ec3479ac1ed5a4b9230ed5e524d92bc93c4525558c32253e46c8299a9ea13150d649c8d6e1865aa7c8b1863fa5c8898656abc868593dadd0677) (k 5 10 0x27c8709991adc9718a619762af23454975ba73490a4c8c5125d155ba148db64a6a1f65)))))
(br 134
(br 77
(k 7 13 0x3252130cb111a52a0a2c46b11a794168622a989664bac48d296722c5335352992ab4abaee14245a4a8f0c4855564e0fb215646c9e4389333dac66e4a49da4f5bb38adced334dd662526ca66388d956ac4999e46cc168711)
(br 89
(br 91 (k 7 12 0x435849ea1449d21b9855cf87e1fc91ae9d488a5e9e934574ea5714288ae66b2125ca7282881a22a521ea92429727e52222a514a8d2b49d8fe9f2866640c772867a2848b0d25ca9442a7ca985ac4529922949740ca158858a84d715) (k 7 11 0x9390e4593a5492eb12343b8ab8190b2ed5e8f12e4e9054f89da1d375289bc2cbb478168a958a1c5885b373d821e669ca4e9f2950b110d246a0a252970e67f03f1ecee8897c4292e695889b8de93ac54aad))
(br 155
(br 59
(k 6 14 0x19a61ccc5742cf63349f30d1f1109f21c9d589525c9164b91a47986851024683da7c8d22c3fa5d6261ab410e669d61623a871e521445b21ec8107b428fe9f0f6ad21ca2aa45495a8d15236a2d62b7)
(br 47 (k 6 13 0x8b9ec3690b58a2a6cadc8b30c8ba06672ec7f142489764fa1c9711d234c929542536ca52d2919b3342e222dc5da16c6a12a5aacc3819111a4752048715685a349f30db28f) (br 41 (k 6 11 0x509222c54a4b976b7176859ec4b93e5798652ab430d3e339765792e852424bc91c84873370a484cd1e47642cce5450b40d23ac885444fa1e6868f) (br 35 (k 5 9 0xab25e3f99a3c8eca5a177350c3d9161622b9b2b730e162b46714a8523cfe21cc930d7683) (br 29 (k 6 11 0x2bc97174672167b12e338fe4694a5797661ab417685ebc579879512e4690d622ecba2c53f454529fc972ec9166adc30cc915cb72ec4f97911496423c875314bb2259a8f) (br 23 (k 5 8 0x22cab1425790b88a0630db35b50c366222955a4547b2169090e58a956e83) (br 17 (k 5 8 0x4392e33c44619564be9a30cab9ca864248592a3c5d91525c21cb185a9506b7) (br 65 (k 6 12 0x12eb1234c315e618859ed3e3f92e2e8ce25d0b111864f94a8f0974f91a6187f52ab42c6b61635b2b88b4566614a8aac4578588b0b152c2c973f88aaa4af25ca15d8509b497455b2b7) (k 7 13 0x13358c5ed8354cc35dc0c5d8f699d2c4bd255462b0b0c32947188a9a19b119c8812349f2955a425032164a14254aed0f5bd6c2165e9c96e266595dc852674b0fa7188eec998fe1cd7685864aec5ca4a91aad0bade8c3152997a962ad9b43)))))))))
(br 161 (br 59 (k 5 8 0xc31871112e5798645ab49dab62d848b34f645adc8292948d155ba2238888b364a8f) (k 7 11 0x15e4bac4c32344bc445788b2952ead2de454ae22ab14a6b653e662ceb4d6d834cdb222cfe27f6722aa6cec38a9a534774b49adc22a9320ad95b9054b91656c8b1b249b3645adc5baae66decb625cb70ad6c92644ae49799b2555a3c4cd29454935b8de2dc9756cfe59c475789292eab3242ae4e2bb0c5345b1c5b224cd98aadd1e6b)) (k 6 12 0x2072f16e5d1c497a1497a2b755ac4c51525ca13650397d842de6685a0691a7f4d1b281ce4284d95bace3b92ead2ae50992c0a0725)))))
(br 155
(br 146
(br 71
(k 7 14 0x43c4ac2c5d96a5b89d64a8484a168ae3c10ea185a8781064c2c85a870fabb02850ab8e90e112ab4c96e27a5d21d2164abc8a8ea549124eab262a8e3352199a520ab6293acd4be864be171107b5793656972252c52ec5d8ff154f4a0a5288c2d562223174d2cd23ac9530b2225653254aed6f03)
(br 77
(k 6 12 0x13a8eac499d65210ba2c4c321cda8e91a9913b4a51758932618c54f91a13a4a8da12a42b12352e57ab4276c94a67a4a9324698685)
(br 89
(br 91 (k 5 12 0x1af6856910c4d1861e48c2caba23331165643b14456c46167f142a195315) (br 85 (k 4 7 0x8717c771129f069234773f92ead12e99) (br 100 (k 4 8 0x11a26b1ab6a9a9ea149ea3a99) (br 76 (k 4 6 0x2ecaea7a8e9528710fac87b1d90b28a869f) (k 5 15 0xcd3da7c55d112ed3b50d274f83aa7cee13d5e4b91a43952850971449f5891aad)))))
(br 47
(k 5 12 0x7b19d8a6196a9f2ec972ac711763d9862753ead27655a163a976b7)
(br 41 (k 6 11 0x8aa2f3b306adaa343177331430b1622ba8e2c66613f1516c8b3f89525c8d22c9f30cab4493d51c7b0ac5796c8b2ad3a27cc35561677) (br 35 (k 6 10 0xab9865591733067559fc579174702be2b4327cfea3cec448676162a91c2c30e66458fe54d335d8c92bcb72ed299d84c8e28919c7b61433c561683) (br 29 (k 6 9 0x15340c81a2c648fe5796f3b2ec2dd4227d8b0b133456862c4894866212eb11d489508972ac1ed3e5595e8bced8a16ea13161677) (br 23 (k 5 7 0x2dc2314298959276ab5b0f6559864596f4310b4f9165d8235b98683) (br 17 (k 5 8 0x19c55d0cee99116439725792e5da148aa465d92eb7) (br 65 (k 6 10 0x13f26681a7731133536b28bd54a9ad6258f69dd0ca8a668593a2dd76a10ad9ed3e6192e25a7627cc385976c5) (br 161 (k 5 9 0x2d4f655b22b116221a8f6728e99d6479115589423098a4e912cd) (k 6 15 0x1ecb70f63895a1f87b0ab25d8a2b4c4a10fd521284b9ec3fac83fc28c31fcab22c97338a14c56f5b16e2769f1fcc32bc9762947b39334ee6373))))))))))))
(br 91 (k 7 14 0x8ecbc87484a5a5e9095952d213bb6420c7b12c8b5691142515b6aba22d4b8e8948a2aca66ad5751d59ac4486b6b9b164a91145d21475151b44325d0656d0348c764448e25c81a3ca6474a921c9720688a3cbebb) (k 7 15 0xbb438cea1d2c2d4af2ecb319c834398759097468ba4ea3ab10629771d2349d4a48ea735d5351e4453b59cbc5652f13a2e91ab15362285272a6859972418c1da45127ecaa0a52b152c58cbc6b59558ce62a13b45d674d9835988b9fceea5ab24fac4529632f88859563394d642ad)))
(br 89
(br 158 (k 7 14 0x57a3c20d6252ab4284771756294adc4a48f4fa3a122244f243a7d3225275454995b8a4a761f8b681df481e9442a8681e448190e4bb0e2ff594d6af6924e8aa7653e0690d0427d5a4c96121d6ea1588851225d1351d2d59325) (br 161 (br 146 (k 6 15 0x3149f28e08b2349f5690a773f8ae2e6ae938ad264854bac44f8ae57a4e4bcbc4f91e3d91a0fe7749c9723d56cd129253514cccd2e562b7) (k 5 11 0x7f1dc5749caf25c82a3d3905725c4d589061fc8349d4aad46c20b15544ada3b292e562b7)) (br 146 (br 91 (k 7 13 0x40c4d69e5250391a4e21f415355153e5e2c4a91d6769cc2c3f8992a44f9338b1537f11c4c9525cd3d633304690e3890aa915a9905b429328ea7c975884693e4b8da8eac4ea2b4b13fca45685d2a5629099b15) (br 100 (k 6 13 0x21c9710b2225d97ab258d742c51a2d2438d2423d10a47a221d9536d24297a8ea8a6694a2b4d14d42a363d934859631d) (k 7 12 0x42a34ad4a4c2897cd89d2172962d7facacf1111e38c743f81eca23aa7cee1fcae938a92528aab4854b87b11a4b8da54a150eb12fe238b6a355d0daa7c750e4844ea2a79097568978e93a4dac444962874fa6456a224c91e1fc7b26466a3cee23e4e1a5152651140c8f4b899d64a90ea1fa2281a3d0eab))) (k 6 12 0x7b4152f156528fc492b68194c41974a3aa76720a454a540d2397a728f25e58a423dc6c242971fd6217c3b5594aad2ce5748aa52ad17482c7562b7))))
(br 161
(br 77
(k 6 10 0x4749725225c7f82a2aa693aad23c58a968290a47c44214ad4a91d2644ba4644a2ac930e7a2b445c673d9127f23a4cabc3da5d6325)
(br 59 (k 6 10 0xad08d324455e562535266cadc6196e56a0a88a3c2dc4bb0e3656cf625ed64a53d2ce8b8b725d17b48db159d91622a4ea548e9933d1118a93a44b351f25) (br 53 (k 6 9 0x1fc97093828c994a2ea6adc5356e4bc6c949298a88388a0a8f0934b986378a1444ada4d6e2dd175784baac2452ec91118aadd1f25) (br 41 (k 6 8 0x13b16c8b1ec4f8f63392f1b13b52c8b589b2b715e2447f4b845a66b11fd6f251b28aa3a5ba22828ab2de4a8f) (br 35 (k 5 8 0x1e50513a951331fd162de764ce965a50f52e3683126588459fd0f8aaa29983fc54932751f25) (br 146 (k 6 11 0x1871749c672bca28da488fea7a5c9ea6611b22cfe99a1e232862ab7186819562d916ab941938ae4b91b2ad3148c66c556e8f) (br 29 (k 5 8 0x276cdadc5b92f1b0d95baae8b8bc5bdfc52d6e9795b4f12f948c94a62a88a0a8f) (br 23 (k 5 9 0x16e4ea5493a2e022d3942b120aafa9693065588f2d91556e83) (k 6 15 0xa996cc95356eab85693d6d3b16e3792f1b22e338f6579153656f6715e22d6f7f16e9795b4f23a4bd49948ab4a62a88a0a8f)))))))))
(br 158 (k 7 14 0x9ca5f1d485094a4c94145051d42535a48b66490a2644eb25424d7024fc97ab89981c942b48f1575b8da722644fa14ad18aa7f0442e744c90a2c55aa11869493228491abd928f1329489dd6d92264ad58d9e4a9b) (br 167 (k 7 14 0x8aa0aad21c5891a4c8e24392e21d0b2523a97a7e9c95a2dcd94ce3694a1e4bd392b50f2b699b2b1b9088ecbd398aa0a21c7725cb716e3f1923b96e5b10b4556e3390e4c68e930ea64a144568e4556e4ba842cf298d93985d5c8da1648eb29ae048ac0e4a8f) (k 6 11 0xa595920d0e8294b4ccad58c4488a1293a468ea433909f3b88aaad29b38ae9392f1b2662b2c9284b52e4ab43899214ad4a85dc6d2743d3b4553390899a367b23a9912e4fab56325)))))))))))
  · exact (br 136
(br 137
(br 155 (br 108 (k 5 6 0x45d4716654dfc1e57d47dbcc5a3695cfc47946b7a66bf) (k 7 15 0x1536f0a8aae93a26de308ae37c9f35ca48ba12bcade15345d138b66d2b4ee527f11b4ed2b62d1c264a962ccc4ed2b36ea294a66a3ac48c9a68292ea711b434573545aaa4fe1eca329c97cf8b12a51b28c5e264be6084ba64c147847d1f1e4ce7ebb)) (br 163 (k 6 12 0xd55b4478cdcc6284fe6e32c396c6288f27e326f18a4fe328d11d23e3286a5cb10bb2c6c2a995149d55869198db74b7a7e4f91e1fc6f23c9f8d856ae76f46652d3) (br 139 (k 5 12 0x232828b16edcc375026aa525b0a3a2aa6949aa15896479334ed166dafcd3) (br 147 (k 6 12 0x133151514b3536b633eceab91999dac1330d5851b6e85fd6d6f59d574fe0a5454955cbf4fe338314d414dd3793e4b8b13657e9fd4c54db24fd9f8f) (k 7 15 0x3f9265891b67db299afca29aa8d91e4fa677f2cb8f306bb8dd4b505465af1ab732d953434d512c8f4acdb46d7e5150d46c8f4b8adc6d3b5dda73f2a22a5515f9a634d053746cafd734ceaf6f31eb9ade544bbdcc8da5cd39fd9c4fd8a9995d4ad3354e52df)))))
(br 134
(br 163 (k 7 15 0x2d44cb74a0a6e91a3221d2e295ba19eb52b4a5208d927d9cb397446452b76ce6b0b3294b59ba828ce0c37d525052d244973752a244d92089e2e8b529cd5294a935d6423646aaa82968a526f678c8c5294c16e8dd5a8993072226c8d554b558460b76ea0b6dd1bf37c1a8c53c8f1bccf918952365a23e6e59d414dc852eb5125a9bced2e33c23d6b4fd3267d9c33eb3514edbab1) (br 147 (k 7 13 0x4b44dac2b5182dd0a52ccbb6ee0c5a9bb7508d918ac952b7a77375a894a76972365a4dcb7a474d11e9912ecf4edbab10b79fb4ca89221338d2d59f9485a95c4a91a5896a6d29e4793e996c89ca52b13659f0506fb7893224a74f8b13fb6c5353b6296b9499e4cd292dd522ddb2bf) (br 159 (k 7 14 0x48c6ca52bf25c91983605774ed75565ba4ed7e5255b565234e53782d4446cb691a6e968b13656a2c4d95fadcb9a4648cb14b9235a867c8d7e5466e96b14519ba4bab233cd95f92933cd982c644ed4d16f29588d94a57e15b292ec58b660ad3) (br 111 (k 3 4 0xc542d050a32fd8b37) (br 179 (k 5 9 0x10b30a8c92f7f10b5a8872653b6ea0a69dbc62a5299afcb2adea893b5161617ea364c91a3e674f) (k 7 15 0x42d7b54c42d33b9ac69f1536ca5299afc4ed1b2b28f4a9655446caa28d4ccb5519232d5734dc4ed0b6e96b595895142d336d86f4cc6edcc6ecdc9bad70636447ccd7e2a2d933e0b4f1732b562829b64f97e25cb160c4bb6c679b2bf4169f7f0974f9834cd7e16233cd95fd7e8299d6b20a6dc6e9f77282b4aaa96a0a4cd7eb985d96252b742c4db85af6b51624f91ed31ba52afca8c166f6f))))))
(br 140
(br 130 (k 5 9 0x3549b94e23c9f37d322b5832953c48b3c4dd4546d295292926ea9de58b5e96ad9) (br 95 (k 6 11 0x245494dd13295e42b4d567d44488b34ad9f3309733d49375224085f37512c51295694a930dd2351d5a9222351d548811524b99d1b13e4ba3d7ad9) (br 109 (k 5 8 0x2ca54b1454e629188f4dcbb6e983332faae95a96ca4bfaee3069e3761f0b) (br 81 (k 6 11 0xd94dc6c94e6293c988f68b97c4fd52295b27f1229192e8f1176cab249a529f26a9195d1356d4752d4b897165613c9bacf14e5159e264a962c3c0af374a48f2a58adf) (br 186 (k 4 6 0x265290d54a5822d4dd4c96d4755287) (br 67 (k 7 13 0xa791e6fc2c6fca4949aa47b3c5b96a54b642eca7375822f5221348954d648791ec799e6f8dd2d4d524492aa6b3bb0fa268ca6e88d34c6ca53252662ba3b6d3743661e9fcdecfad13785a669499e29c976c8c1374d525299af491112a9ace7c568bdd152d5b525565524cc932eccf225822a5b3910a76092e5996e6a96a48835134895492b11f3354c94a673f53d8f37c47b3ecf83) (k 5 8 0x33d0b5e467a2e4cd9449537c598b20a66a48bd2353329)))))))
(br 146
(br 106
(k 3 5 0x6dc2ccf2ec6796ac1)
(br 148
(k 7 13 0x16b3b45c5457e9f8abe5d8942efe4fc9f2fd59bbace6f94d5462f230db2fe6aa897f5bc9785cdc2c75216b67488b39b65fd372a26f4d547025450ba29354de6211a3eabb0b2f551acc3c2469b29d62ac97e6295ad3)
(br 71
(k 7 11 0x2c44dd63091625e9c4588e284964678dd2fc97589a42c4d25aa12810971ed1521cbd45d62790cb8796a2a3599b8bcccd51a9b0448d623161ea88d1ac4794b9a699051b766e147374b84da56b1162958788b12e8aa6d2b5f9a6d9)
(br 155 (br 50 (k 6 8 0x6e914ada8ac4a890f5bd4f1bd630b0a7549ba5a53f4256260c542fca36e8dab68b11e4bf5e92ad9) (br 43 (k 5 10 0x9930546589b6dd1e4628bd6ca6685ad4d313b6c962bf) (br 36 (k 5 9 0x2045f8bf3998c5890b5b502790df958a6a79365fd5499a2a6ccfc2f96abb) (br 29 (k 5 10 0x56c6b18b33454adade99b64879a6a715714cb787afe1f8be2c43fa7c2cbb) (br 22 (k 4 7 0x16279664c11625eb645fc246d9623c97699) (br 15 (k 5 8 0x104b112b2b14cad36cbf14e4d98a3e92a5697e81) (k 7 15 0x6d96242c79454d92c6c24114c6ca1691cac58ab425a56459b6bf1623747948c97235cd4d89bd484db64bb42d151f4a654515a7879256562d55a36d7e810d9304b16a482c28712cc7d614a628cb1958b15697e11))))))) (k 7 12 0x352dd3f548f24c9b30f0c56c93284b745052da889197e816c9762fc4dc3d2d998a7c3d2334c6c962bf248bf34cae09b4ed633329c9197e39b64cb530f21dd2e42da65f8a7923998f667ac4b397eba8b2aca13513285fab323555b22d47934cbf2b8a79be8ba7f2310b549323cc3d0345)))))
(br 152
(br 148 (k 7 13 0x52b136481182891646522e879359ba465a9a6684db5260a2c4db4177a36d05ceab45164e43d5511aad9a8829c4ad4dda62fcb162af4519624b91a5f859eff2325cbf2dea9cdc525b6b59969bc3e4e24f4929d5b4dda6554db9ad3443d5593a6a525a75d) (br 141 (k 6 11 0x1590bf34cdd8b93917ec1adea9a697a9db145e9a65fa3a17ea7cdd916e8d32fc36d96aaa095b27d4f5e646d917ea08c56ea5a45d5969c54968dd4b5169d8becf) (br 155 (k 7 13 0x1672def6ada76b1087decb749c93d6cdb58ccc43d62538fe2b5522b4bd3766a2b56e4eda71509dda49144b32ac93ba4a726052d1b6bd146ad548bd2a4952c612c513f23d62609522baec254c51ce9a11ac515c6db68bf23c73195ba26a653048f1cd7ad9) (br 162 (k 5 9 0x96a9ab7b1491a1ecf0a9524b187a825b65b331a6a0a4696d1ca0a46d9) (br 89 (k 0 0 0x0) (br 169 (k 5 12 0x45d474cc8b64c69adc5f4ec6c9764b666a392469a0a5f95c6ca8e23e666528e1bf235066681) (k 7 15 0x6eac49518aa91645b61eaaa2509059ee6568cdba9686f8296b63d7e5ad9b36d17879a61e4c52250916a5e962d9b085eb648297e5261e69dbf6a53d4729e8ba8e69dbf4e31443edeb121ea09a6d9307328f)))))))
(br 110
(br 155 (br 88 (br 172 (k 5 12 0xbca5a451e495a4f63585496149cdf57508f52db45453243a2f65) (k 6 15 0x59d75bcd34ccdb48ba6ac2da45f702d48795e72abaadb615950545458db24cd44584416c9614cd0464cb6df551c1ace59cbf439329d95182d24c0905528bf34edb3916744932296732d)) (k 7 10 0x95314b5159858bf36d058a8b52f4a7212a362a449aa4e5661628d3f17d76c1095564db8594636ca39989f13995a468da8cbd62a0a9922a8b96d54535518f223d3b21ca3b38bfc8c3c9469190f6545eb20a5a6a83274d465a47518289f2f4a6ab249eaaa09469aad57ed9)) (k 4 9 0x51b648942499092cdaeec19162face2c68f1b))
(br 164
(k 7 13 0x1051a682dbc8598291df4aea9a569be315632b6aea3ca4b5a8f1b17e82b5445529253272fe9a244b12648d1b58a38b1a2fcc51b6da132c53e82650547a524556d3992942daa8d084a34c51746d24ac21b48d94d35120a73c8bfaaa7e829cca8a4eb1ca45a97e69a3c54b555b37)
(br 98
(br 167 (k 5 11 0x5fc6d2304ad45934ec8b4b897918d98789748d6a2668910c44944ada672325d7f37) (br 170 (k 6 9 0x11b2fc4da56448b54552343c47a1e4fa5d462d4971328d6d81c5526ca135b0ad44a2a4be0c8adbd7f37) (br 155 (br 182 (k 4 7 0x1095657921e6997e632726c95284e0458a3cbb) (br 188 (k 5 7 0x2c42fafc3ea5cd30f424559a68fab512225d332d) (k 7 15 0x53575515154b44b702baa9a2fe8a849c412446965222453254a8a25a974573228abf28db225a9fa665bd357559545aca136111551535be9292a539a697a96f042f68a5f569b2a6a6f5455665bb5302aca8abaaca8aa5a2cb591b4acb2b711b6bb426c39d17d586b242cb8c9e8ab2a2a605451535996a6b91))) (k 3 3 0x58469ca51b))))
(br 170 (br 68 (k 5 14 0x8d248e632902c5adeb0aa694d345fcb55d067afd05c58d3369296d932ad) (k 7 15 0x1b29b25ba961579584bf129a68baaea5abcac32b17948902549326dab42e93756ac235132848cf609b24126eaca528488d575b2052bacacad54934569aa5e9526087f4566e6c9944de522b53235612408ad549b27120a5f84a656c10ae6daa482a652a7d)) (k 5 10 0xd546c42e1e829a65fcdc99d6ca89519faaea38549330f133052d4d32fe6f612d2549321b6db4f))))))))))
(br 132
(br 88
(br 146 (br 155 (k 5 8 0x1152cc2b4bfb892b2b4bf948ad2fe6aa68bf37eb323) (br 105 (k 4 7 0xabacf2315759e47294d49192e8ac2d27) (br 145 (k 6 15 0xbf1365690b68d515fd5ba2885dfd794ad5b94a36a9973572af77172a9a376715145533328b6545154cca23c929525154cd1a2e3294cd6b3f1362dc9b5f95b1f) (k 4 8 0x972cccf5fc74db05fb3cdba5cd50b)))) (k 7 12 0x14926a91c149bb4c35a96bf0bf91c3498a7a568d35c98a5244d97e56cc498cf434cbf91a3b0da6adc4749da497234e7a86898c14bf2be8f97ed356889ad49ac15464f4b931491a0b314356f3920a0df058fa265dc6295b0b17f179b8db988bf33d3f9189f97f2333cdb47e1b1b26e89a62a091a28e8fae54911b62972a4cdcb5a568da9731919494f63a12f2b5053d2361644d294f49a8c66996e4dcc60adf))
(br 72
(br 130 (br 106 (k 4 6 0xa49299ba26ad25285a542e97ab9) (br 111 (k 4 8 0x8fa16948b32291aad26424d5a4b9324f93abd) (br 141 (k 6 15 0x22c494fcb759d272531f4dc95a5293a6f612b2b0f049eace4a63e93a6e56529b0ec4569bba126aac9b62b4d92d56f4115a5c8bd2b6326edc517) (k 4 9 0x34c36ab4d92d447d274d5234c55a6cd34bd)))) (br 139 (k 6 8 0xb517add23e949314a6c2df16a919a646856a648d37dbb4d16a5ca26d50d929cd342cc59b92336e631b) (br 133 (k 6 11 0x494afcdc8fa8e1bc9f9ba334b2326e98b5926a5ba52214ad2dcdf536822b2ddb0897a8cf46aa54db) (k 7 14 0x13549d5f15a47a36bf50424e93564b724a9bcd5415f8aca6a5bca56ad5129314f64497e4b91adb464dd34c65a366146724ca9354929be659aa6ba5862a5c629368d37546204d54a9254ac5ec64951464392b5121b41ac8d537c494d537d1f49cd76b1aa5664b5b0df354d74b17a9b2628ca1a9bc6d7e46db723))))
(br 152
(br 130 (k 4 6 0x9491e4eab465a72b509765a72b9) (br 148 (k 5 15 0xb745c4692e679bf2350417281aab22c3ae6a5ad228a824951a5eafc91cdc37e46d3) (k 5 9 0x2368d549b25c8bf52cdb5e8a8d5d379ac8c5c82255b4d4e51a5357a27a69c6ccb37e6b17)))
(br 160
(br 108 (k 5 7 0x2e495172cb28c3767ab0851b7692992934d13a4696aa6932b7) (br 92 (br 134 (k 2 2 0x37d39) (k 6 15 0xbf2db732db911514ce7e8597359e46415668ac6469aa35b15a4ed546fb74569bb4920a4a646416172b2ce8592a5fa0b371ba4ba2a5996e454976590b4d52945dbf3d)) (k 7 15 0xd54a61a8d1d45f9946aa544351a5eab441596538b58692a2749eaf5ba2d4d3568dd434ad1090d374ad18a645496a4a9494f55a6ea1a690bf34d522b5052fdaa275ba5e984255295a9aa34cb54a49d568ad34cbf549c48ea7a27491862995688ca64ca26529388a9132ad4ad3d4a9e45692a374954667a8691515a8ac653d2468ec355281)))
(br 64
(br 176 (k 6 10 0x11b5648d5c46ed34d517e699ba8cc744f53f5cd695f8b7a5a6e69ca42b5a64952b5651d6e95936e330b) (br 184 (k 6 10 0x11d4d6dab913556d551322a919b636e168b9334d5698ec64dd1152b5522fd732511f59d278e9ab0d) (br 208 (k 5 9 0x13d494b6a4a2697256c646d9aa8ca3b0d3745f969919a62fc6f2b4d38c91a534db475bb51) (br 216 (k 5 9 0x22e8eafc85cdc1c5524c9125c8bf56c8c8fa269ea1ad31518ea2edd) (br 224 (k 6 8 0x91d34a3b549ec5c92a7b3521b1d1394dc8d92a1a9eca41b28d9197d2346ad557e2d31d8c94d4e5a6475bb51) (k 7 12 0x1c4ad2544e8e2dd0df5e92a12acb28d6a23b19435aa4a55a8917e1c6329e91d4f5124a55a86aa46a90b9a93d43652b913a9a9129491a4a9725e8894cb6452d59254db1b28d9184bc75178c89733c4a55a89252b93657e22adf4e5a65354736c5c92b1d6ed445e92336e9a17b23535aa2a2d5a38dd4f4236a3251519f8f64e512919bb198e93d375198b9254f48ec666bd1))))))
(br 56 (br 176 (k 6 9 0x35434d523752b4488d25cdd29ad34cc741b65bd2d375a9a65fca40fe995696a6e9374e49bca5724a5b305) (br 192 (k 5 9 0x4a49928cdd3146997ea92e4d9292aa929899ba4746cc16324d4a8ca4b992a1b71) (br 200 (k 6 12 0x13547456a3b292468c95a36d6a69a0a6ea64949e432d1b8ea522fdaa4a60ab9129ab9298da4ad921aa9) (br 216 (k 6 9 0x48d132fcd3464dd23ebeadaa4a326e9b30523a8c9ba4a4d5b390d464dd6d97e37626252ad374b5252b91ba5cb660b71) (k 7 15 0xb923546b39b7231aabf09560d4b9497e8ba3a89b4c8ec642e63add2aaa4a326e9b30511d4656a4ca2692a1a232d5434995691d415ba4351d4953562889265291d53517ed5253055c8d54a4698d58cc7552252cb26a4ca3a94c6c86d35b3710db236465f9a66e8d98295523f4920aad314dd20a6ec4c5f95325436e3c1))))) (k 7 15 0xc51aaad4a46e9a6990ad82a3a9487f4cd32791ba6997e6d8b7829aa3763a2fc6d4ce52b92326997ea917a9496ed913949e0a3a93337ccb375255e96e25245d296f9965ba658a1054e9324ad2aaaa1a896a82663292af4c53485e932ad32cb715a95a3286b5434c995697a629a4c212a6d886a24ad46c8c919b685a2f190a2bf34d5248d190a2d32fc1463a6da16dd5c94d495b351)))))))
(br 108
(br 130
(br 101
(br 96 (k 4 6 0x52c648ba545393e59b748eae50d) (k 6 15 0x4a8a489a8e9053d5c9ba6146745e3218d04265754e54da0e0452dc45c9ba8c944949192147d224dd16e9aae6e2711465396e464b746a824a8892554b51))
(br 141 (k 7 14 0xa4c65291322e4994a4e220d845347126702b4ae2254b92f6c2948b8ac29d2f4a58ca44685898ca5228ade4f4b9acb0437471a4a7a4fd1f4dd395861a4a93d94ac42f53d4757214a489736d304bd4f63227e4ee9e18af69ca95356e92b4dd8f2fd594ad0517) (br 91 (k 6 11 0x13d564b90b5294c18c93f3053786a2f39232328e243d230cc3d11c5134cbf5cd5c388c1266a2b8ad2b0a569cab34d) (br 96 (br 166 (k 4 4 0x4dd1f0e73d26e9cac30d) (br 171 (k 4 5 0x8c92a8f4a46eada9ea3ab9) (br 181 (k 4 7 0x95c34b94a447f2a4f519c0adaac97361) (k 6 15 0x47caca73a717237ab24e52642c9652b6224ca5ce8a5d3a3c566c2ce8ae4ca3aa323294a3e44d0d9ce4c5cab24ad0d4a673892b244d294dd0d9cdfcaca2e2e6c375)))) (k 4 7 0x5c92aa89c5412c4436a24dd0d58a8299)))))
(br 142
(br 141 (k 7 13 0xc15c4a7cc453ca5989021c4b943562d324a8698b7d0d39898a8d0b5cc4b12056753d17a5afabf1492e56260ae29ca632305fd252358af2b88b15c6d23894f45d2398902dd1369aa4e1ba3cd2c6f48c3d9ba58b4c5c91e6eafe4a3765645d2b53e6341) (br 101 (k 7 11 0x44c87171465026094b98ad49884ea8c8744e328d24a9ea569893d8c8de0cb1946d045ca1a8c84cd0471544ca3790d2051b230de44d2553502328e620471a284c67e8fa8c871671386b7447a7a4cd3f55e270f) (br 146 (br 96 (k 4 6 0x23239d4d291024cc344fa46878a35a92eb9) (br 152 (k 5 9 0xb55050f5c9915053b6f14b505235f936a7d4ca7a7f0d10f5b94729) (br 88 (k 6 12 0x2cca8a522913a4091ea2de4919a68790f94891996a27111eb7a52410d3329345aa1e699645f9235ac345f90f4b94e47946b903c99435a2a1a194991e4714e51e54546dd) (br 56 (k 4 7 0x215724e8b75497a28d3351) (k 6 15 0x1294641d5723c8fa16eb9408811ecb75a8415487b5e933410dd1f4812d4bda0e844e46ea46a6d05039109d408b25e9524c8c48c89d28c852668251172548a3214a9288514c8bf3750351))))) (k 7 13 0xb885fae4a7a0aa3192533125228cb52fe1aa4a7a62a834d2269e91e21d3b144631d4a55c889c65314f65216a98c3529a6b045f91a5296210d2e9c4a51048ca4681246b108d2d4a58c97e6ea47310a78c9bb4151913204a0a466eae44688d2c5ba5ac3529608dd183714a76ec353339))))
(br 134 (k 6 11 0x19660c3cbf4649389b314b32fc995b84a90e9e94729182996597d12e5a9a65fca45aa664a19e5fac531466372312794923182dd34d630b) (br 140 (k 7 13 0x294bd4f489a7ac1226a5a7acb16a87c944eaba9e8bf52d3d9a8bf59d1a32c3aa6b255f4609975d19660a353d948cb3053946d672369ccf54a296c15ec8c529825b89aa5361659514d42de965d9972992c5c8d96e495390f2b7a58a5b0539359970b) (br 148 (k 6 14 0xc54c5130775a9a646d7e26cc8a833d2624b9952b1bc790cb4da563167b0f16ed327a4089b5ba365eafe4647c8f1624aab30f182b534e1643c85a6ab52fd9f25) (br 133 (k 6 12 0xa5cdc3e9ba2755d11e38b75621bab1a685890260ac359545391ba3e92b414c82d4d3bf88e8bac44de9e4dd2e6a1722e56126e97414e57b25) (k 7 15 0x4c51f5345ba9a65937566372303ca14c104f43d22a8982991ba6997f17ac88797e3b9724a8bf43c953762f5958923315510b191cc48dd269a34cbf3745451734dba9ea9a2a57b23a08dd2fcac982a6a9298a83239d94b4dd0f34c2c51e5b946bf13a9e9625e941526fa4f55953d31a98add666e4fe37239ac942fd0f37432e8a8dc8e4acf)))))))
(br 140
(br 96
(br 103
(k 7 12 0xa9296968d13eb525c29265ca51b35696790d546cb68585e29d0f5916a21d2e2371f1ab4b3ccf494a3a23daa8b8d5878ca4a523474713c8cb4942048f46e96710e31f1aa91a3e8746a8c32d472c32794a3a234b58bc4c4348d245464354a5395b05)
(br 93
(k 7 11 0x23e0cebf0544c41513469ba48d9153c893c88fbd9242f89e51cde1e497414db8fa9ebd96c4688eb750525c8d4788d3750523c9e25c591e4dd23cbe2be4cc75354a50545e3ea304b1dc79478be4f63e4f4db3789b28dbb33)
(br 83 (k 6 13 0xe28127a8f08e52c87ceca52d92eb9434ab86e278be47a3e19c5b8791d294de4bc2c1f4a53c92e10f0f27d1f25e172909f0975c8ca5bab85bbd8ad5189948c142668fd84f29ca0b17) (br 73 (br 148 (k 5 12 0x8f2ccf2752644b4f2d50f2bd29452c14ad125a5a26829468d105389b6a4a4a6f) (br 133 (k 4 8 0x16b5996e52b548f08f3ca0a4bae50d) (k 7 15 0x87a245cac26f9aa75105ab98411b1328c878e8879187121db68bccc6ea67791464391d2f5414d63e6a9b68ba0b650db44c878e8de6aa468b92e82d448f923ab9be47cdf23d0d6e8de4bd1c2e5173ca0a2e48f26dba4bcf48293517b23415aab0a1b15))) (br 133 (br 53 (k 5 11 0xdf19c56952528ae33a6c73040a656a5295a8f13654a1c87acc2c337ac93747f0a969529f) (br 48 (k 4 7 0x2eae471164dd1f4439b63ca0a89) (k 7 15 0xa52a4479bab913eb308b6d90e7d12918c8f439b65648fca4f219d1782a24318750586e36e525286c478b31b62f90ea92b49944894225b62790e2960a2f0a55c89917cb927cad448e44b88f17cb34f9525286f2523191e871e45a9230536d12430a55c8fa17a7936d054493417c894f9664d8795494a57))) (k 7 12 0x26a379026d86f4d48136cd7831be878df5dd6749d0f35e5c5a8db48cf23795c2f4b92b51e23e7e2353e379674f4876fd1c21c7913240a8e3a4a4996d8d59a8d52a64628c918ba0b1f0a926c998ea2e9a8b50ad5e9e4c3aa68d94ccc0ea6acd4bd295b62349794a8214a75374979185195d1f1ae0b15))))))
(br 92
(br 152
(k 6 10 0x4a4f28797f1d23eb6a3a8aa7b05246ab93d4560a4bb2c2fc28902a332e3a5ea0b3904ba7a51a8f1f8e85ba8f1d94a2edf2471b)
(br 72
(k 7 15 0x1231ba4b89723e8728e469908f374892cd159e926a5885264ad46ccb91af462a2a8f94b2468acf6173509d4f4bd2b47126647290dd48c896f862b764b170b52fe365bb6c62e2a3d853c546dc7c8fc2e3705)
(br 168
(k 6 11 0x2ec85134bd2744f44d4364648cc52963aa344c49a7a1be89294978f91d2953a2af234a62abf091c754627a266513d52d136f915929579cb4c2c2c58ea1650428d02288e31d9291d2f672dd)
(br 160
(br 64 (k 5 8 0x27a85939499772331a5865299cfc3c8ca4b9a71524add) (br 56 (k 5 10 0x3ac7c8fe3445e3f6523a82a75471664153a294ea49ca46992ea72eca58f2829b70b) (br 48 (k 5 10 0xd32feaeb0adc9cab48aa1694a466dc6c4bb2c2cc758fa668a976d509785a2adf) (k 7 15 0x37c9e99651a366fdd42ed845e8bb250bdc0a648697ad515a929aa1756114aad494d53c8cb37d25584d50c9252b4d5195521ba46e3e9d24ca72ed3351d8d20b152494451d352f51d42d054e8829aa329462b391aa568fa15a92944f224a6a944326346ac546a9048ac949220a9d456721117699a162fa869ba518a87923e513767a2b4992a65221))))
(br 176 (k 7 13 0x3565282cfc8f87926616b320add1ab151aa3da164ba2a6e8dd8ea048292e8e9666ea2a5a53f37515408849f9666ea2a11262da53f37515408c44153a6aa5a8e9ba47502411059fa2a599ba8e9291bb1d409444b45e95a2ea247b1d6d252d13415664a5059f9ba71) (br 64 (br 200 (k 5 9 0x2b30b36c5ec8d2945c34d123d83cc2d2e52aee34cbf919bb71) (br 208 (k 6 9 0x8ea5c8ba3aa523a6aa2f3f17a4f525696532324add1b62b50dbb917c68974fd23a59174a63e1f4ad2fcb59a8bd294db45dbb81) (k 7 15 0x34c9e93952c798590b47daa971ec8ea52a52666da8e9da2e45e533f14a94ab22f4c53c8a34b93d6997f2307942e4a8db744d62a8f94e6291b4965212e5ada5931ac7948ca5456162d4bf6d9258b885a2b2536d176ee0425c7bb4a72308f217edf32d1b495399194a4a67e6e88fc8ca59b70b45c5eb122695a86ca703c1))) (k 6 13 0x37c6a9be8da731f24a9ca4c8b8a344e529d1398f93a49d94a723ebb166528d545d293c9234fd8b44d7e4752536d176eccc6d9a659e468bd1c6e8d53c939829b70b)))))))
(br 72
(k 7 12 0x4b456a1a811b68ba34868d32355a10e8997e8d4f459a2aad928e32915a6588925dbebd2945993d0ff2336d0b22e85d845664685a27576588f94e94c145988f52c2c27e169498b2312e91a16cf8d93d21ca355c86d2d1b0b58fc1491c5c2b49f564b5435ba4bc2dbe0fe4999e62aa2546672319ea8c5c565ba43d5f27d664f59e4bc2e4a99)
(br 68
(br 76 (k 6 12 0xdb44ca31551d2944168ac088224d358e8b329eb23ed8414a3a8aad509465d656a328df46dba69a04102df5e8a336c61204bb6294a37ca55691d9c838ab24da35ab51) (k 7 12 0x16d1496aaea519be9cc745d53965a364e5be1b6972d48d16a46a57a1247916a8d556a041547d94a6a8e86ada4cf2533f455025c4519bf1d23b2938d84388cb596c25190a9c95a25c6514643a35ab5111713b1d6590a2f55a4767225286c75bf31))
(br 64
(k 7 15 0xa73549f294a30ee2750d4e4e245d8a56ad4604614e4bd5a9946294a2955a7911b5292e91b4c8599e6da4628a2e13aa728cb5928a5568ad28dbe1f636dd0ad314f25a91d3543f976439272311f3149391ddc6a89391da4be474d518b23289174d465c7465a369cc8e6242d2546cdb0f289b2ca33552e4951b22e9ca8c694712765291a16cb0e256b559e4a50b3562a1f54aa9)
(br 60 (k 7 14 0x569ba992525e8d55287d1b66aa946ac74c08aa3763a4168b614c9c45e8d54e54a23ad50fabd388db4153d568bd2b45e9c4ca302650bd454ca411349c8c2929f4310822119e8aab45ea3a2755a5115a5e887d2d3a7154d045e94a94a3b31) (br 56 (k 7 12 0xdb1466da264ea5c2b59e5d8db85ad4d313a39825d3adf496528d99ebf09d9c8c236c6534d5234cdd474a5a890f0c21ca1c5d1baa31badb23e4994e85c1482a26a59b63fa1e51d47022d4a934c3fa1c529baa31ab131ba3e94adbb88b51fd0f28cdd1f485a0b451662d59e6ec76c299) (br 152 (k 5 10 0x2ea1a1a98acb37c659bf61236852525eab45ea3b39) (br 176 (k 6 9 0x1392a48ba528e95a6288ea7529302168aaa28dd8ed45325125223441194b525daa8e8cf354c52b48eb753261) (br 48 (k 6 11 0x9c8ca6f99741354a08ba9a9aaad14e828a24b9a6328a5475ba1bacb37d39356a299139176826a8d5568cb37cd54e4568a7329bb414ce045698a374ad3153371) (br 52 (k 6 10 0x19556a5b29434d5294274bb33cb34694a4b9a69917a4356a605395454a5684eab4770d50d1346517a268fa869055341) (br 184 (k 5 9 0x23a4e4faa915a6294a16e92b14a52b4d309da8b753251) (k 7 14 0x651f42eccf29cca275ba9914a5e9aa34c67966b52f4d5294dd4c96494a7ab28a336d059c84eaf445dbe5bb142aab46996ea50973e90a32b56a2077468de6997e5911a4b9a66508d2768a5949d356daad31421499354b25698ba1129a898aa28822f5174a6b2b694b91548750ca8f95a8d0eaa50ca5689d469a66e83e98a970b2a5a34d313adda8a670251)))))))))))))
(br 96
(br 148
(br 130 (k 7 13 0x23e959134dd2bb0ab49ba3ec4a264dd139396e9a89112289329352955b3d2164f51d5ba6ab91aa2b689a44488ab8124f1db08b55a67224d0b2dd376fc344d4b749d1db089aaa2ad1b456959329b6bd4f4a8c76ae2ddbf31) (br 90 (k 6 10 0x58c3433cb186c9c9b13737e1b0b10d58add35065254710e28d0e30b4d56211fa5a468793b9bc2cd60e23e95b3542d9f25) (k 7 14 0xcf2249528c4894ab10cf92cc45199592a6367263592b31504dc8e4a28e1a9715f42d5992a6242d2e939e42268d36d2386cb51d29289a6244cb94f45baa3318e95f5448e91b0b0bd959311e55a58e7b231234686c468c46793653b2e4a2c5892a4b749c33ea24d8b1afa4e5ba346794e512be318b12251a4d96e5b19e539946792653a5e1b0f)))
(br 152 (k 6 13 0x123544cf4cc3c9124b4dd2a6c21c541204972d4dda98b55c8cf8dc748ea6a678dd8bc549192767897374b58ec34939363896e9c91f36d1da98bb1e5395666e0e246936b49be894e61a2dd7305) (br 164 (br 134 (k 5 8 0x4742968d91a6e4761e0e24c8d2b133d6a475bb41) (k 6 15 0x2d4ad92a6a0bb92a3f1b23cd54d4ad46d044fd394ad1f8d9254e51e1278ed0572dd0a747ccf92c3d372828ea6f2d0d52e6462468ed04b96ea1f15)) (br 168 (k 6 9 0x4146e91a9921a8e91d46aa446a0a6ed641b68ec94df6ea1eb911d968a34764628d236e90d82905368dd26e6ac16ae4366739) (br 172 (k 6 12 0x5cc14dd2731d1ba9ea2a1d46b2c46eadeada2ea72ec5a95291a1e46b3c6ec56832544c6ea725d84e616a72ed3392a5b37) (br 176 (k 6 10 0x5e46e92a8e8fa9923e9b8759290b8a88fa3a9bc156eb911a86a6ea911d9691d4d5176e886a7a4ce042d47495ad251ae60a26acf2c56b39) (br 180 (k 6 12 0x27b411629e91f33c8dc2c6a9373552e5a9babccf44f4758594e5dae683252568fa270523a21682de5654f6830d) (k 7 13 0x12d15a9ec146e89ea56dd8eaaa5361a4f64a3750d4b53521a6ec16f29911d4b5154341d5024ca3b2585835c2c972eca731925389259390548d6eb924a9aa5a4f63a8692546aa482a466e99e4353737505519374352544c6ea1a4d60aa3cf90d21705368dd27a8ea2705ab89ba1add99867c350549482a3a8bac56b39))))))))
(br 92
(br 152
(br 130 (k 5 9 0xdb5245d23f1d15aa4a3b294f6aeb716e94a2acb) (br 142 (k 7 15 0x1352a5b94390f48d535e88fdad235ed654cee2282710d55394a2e51d332a269a6a199db7c5a4dd37c8f6994f879532fd8591a832527e5f93eb7ace6f8d3a7a2f1b04eac57e13a4994eb111481295a6b716acb) (k 6 10 0x6ed64a58ba83151b6879a65a92f3516a24abf2d5b69eca4aca6aa085faf55d1dc6996aad94c8c91a8237e530d)))
(br 160 (k 7 15 0x37485aa22f4818a9ab252a25f86ea14b496b2d2f63f1d0b585c3485a2b05256b0b0aa4a7a34c2c4d55693a5ea7b2316a7b1aa91a5cb3928b0c7d555253d4de0a5845f92e69c95494762a34c5ab2cdf12e5fc961b29) (br 164 (k 7 12 0x92c750d4148ea2a4560b613544b4dd8ea76476ca9a9b68593542e0ab11a66ed4465a366f97d15b6127e95c7525434e22d45ab54992366ac152246cdf122b097e15b233cc956223a5134d7d17e69cb6a329) (br 168 (k 6 10 0x4b4bdaaf39253370e2455695564a4748e99486df48aa1b554b672bf21a1955592c3c4fd23435559290d475579cb4c264df4963a4952b4b5159a92545646dd) (br 172 (k 6 11 0x585552653d4dd0d30a5fa7a2d66a4d6e2b089eaba5ec8d0d58c9443522d526e4551d4350244c48d2e1b4975fc9418b2349d3545e4add1233764a96a271d4356339) (br 176 (k 6 13 0x47d130dd2d57d2063a9aa2e25d35859ab2511f44e3a9a9ab1510b95a6e898e30527e4b9662971f4f5371a71382849a8e9725689a258528eb38e94b51d55475134962b29) (br 156 (br 88 (k 6 15 0x171684b73158991c95654d49ab6c25d2d92a6b0b0bf34e4b2912d34cbf2de3e48d4b2fc4cce26297a36932dd928dd52cd32fe271d0629a71d6ec345e53d9590b3766e8994528e1b05) (k 5 10 0xbf2d4d34342e65fc7d4f4353d8e8c517e8192a0b71)) (k 7 12 0x12e5fc9492a769ec34aaa6e9e8df3561a6351f4f53592dc42571b828d532e1a34c511a64b97b7d1a6791a7b11a634cf3a1554b592a444ad3d455be8d8972fc5c462ae33d3cb4a514ad289814d4bd5749aab6d32392a1ab1))))))))
(br 76
(k 6 13 0x31443d374b82047fc0922ad474bd5a9412451a69c942456a4bc3495a7a4a9265b8c5091316468d12a62ad43b98a9711fa69174d67e9192ed392846d5b4915b3d2560a494ad4e61ab1)
(br 72
(br 88 (br 160 (k 4 8 0x1154350515f292afab456a564a82a1b29) (k 7 15 0x11733cb494b2375991a769ac9446cad496470d14d43692b4c146fa3689a6248c26e4685adc26e466746c7b13a5ea3ca316e40859add3a248f636a5430298a772334c46ad88dc8d175fab64a524654f5311314dd1356b7c4a95b1b828b7234532d4671ec8f11f918f656c94a34161b29)) (k 6 11 0x5b99638c8d6112e46b5417e9e95a4694646234b50ad38afd9e3552e21c932dc8d59c946a96e28c8744d1a4b97f15))
(br 68
(k 6 9 0x131262292df46d7e96c745252342dbe569ab0d20a9484b5238e91d86cc63616a87c75231134b63b2927a9b89718cd326e63056f9054550d21a9eca672b1)
(br 88
(br 156
(k 6 14 0x10234cb54e8d3374a35ed674b63686c753723a92c5c8ec8c544d349ea64566e86a8b0527a19ebf5041070257e8aacc8d370df47e469f92ed392869c962a8285aadcad20aa34ce1b29)
(br 160
(br 148 (br 134 (k 4 10 0x29ad8b26c4ad6b728cad58547) (br 86 (k 3 5 0x4697e69c9505) (br 74 (k 4 5 0x92a628f27a1fcbb2d64ab7) (k 5 15 0x16a515314686dd34410b48d655314eafa2fcd32d63a37d7b2524a2ad842364a82d253d)))) (k 5 10 0x2934d46cdd117475498fade49d9f250a98ba6a67a3b15434a4ad305))
(br 164 (k 7 12 0x2472551d354544e9654563686c742754523d37455bea6a1b050d31814c51b2392a5a8295d4f467c75156291d1615bc14712368f08d5b91f254a90511382a16df5851b53434cf246c955a4cd0f2b4a32fa584bf5ac961b29) (br 168 (k 6 12 0x2a69ba1b59091a9b313156ec2a1a24731315be2c256b729d2969ba5c0d2249953a4bafc254a75b8510a55ad31a74361e9b98115545566468d31a8eda64b2913d4356e519314f5bea9) (br 172 (k 6 12 0x9d54d1b22e91a3a679234ee672524b1524b0d03b94e4d96ab712e5d8e65aa3ca32468b90b9b9a6c59282a64ab74a92528e1b29) (br 148 (br 134 (k 4 5 0x5dd312b4a32c24de62d895325) (br 130 (k 4 8 0x6d6f97a8ecc4954f51b) (k 7 15 0x699468dcc53d0b723e629517e0f659a630f3c91a4b895c3ce621679234a928c39a5e964fd3125da69b8c085a33e8a2de3ab0a634b12e9899f0f34c98cdd6a5e4bab5a549c4a6aa685abeabe44148e2bcdc41b4bd3895a5353d1a6ad234ab8113d14952410923c94d4f49ecef02bb9a443da6605699a98a54cc64725113b089de046992a6315))) (k 5 9 0x125414266c4c8e4a29ac534c3894eb72a64ea37258e8b70daad829e46da6625b1b2763a8aa1aa9)))))))
(br 138 (k 5 7 0x26251c951b0c2a0a62cb0512072a34e62ad15ad5) (br 134 (k 6 10 0x2921c64685b7c89881518e3251a68796a9e9465fadc5f94d23446b7e4685ab4474752952a9e94633e26cb2a2604a547682d5) (k 7 15 0x6aaa2953146f9973108d1f6464b99e555595151d28a8ed058128262d2434869a88aa46a26a2ab3915c48eab361288d52f40f4bd1f49dc09a4e211b2310c234b556996cf14638a5d020752056e65a745a9a71d234bd26a34c8a4cd4d5251a5eab66325)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.main
