import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 115 238 (0x80040200000000000000000000000000, 0x7ffbe90c800000000000000000000000) := by
  exact (br 128
(br 92
(br 91
(br 131 (k 7 15 0xd52c5051233f8ae8f926a988f18c7999a2c256662b8fe15c7f4cd176b17347e66a7a82929414c8bda7f3348c364cd2314c561d8a0c7d65365175b0cd28cd250d3d6a9594f4a3a09412b66aa9f3317b17828a147d094b5622c5331b090af4755dc993495b4cc96c8e82414f6ab0d9938995ce428d8a6af4af92a3e4dd3d5465b0b) (br 89 (k 7 14 0xa12f52d2640b28535516308d53e8b12ae12274612c532245a11235f20c4294648a66e67710922c5cd3a5ea64ee410f62446110a8b1ab0917a993be144ecb62657a2a4b1162993b8cd174bd20d8445a1227299ab899c8c84d9676265422654120a9bccd25968a9a4339175235957b3d) (br 143 (k 7 14 0x25cb4a9aad88e9890b9183a17d3cad88d9ad2e1f4f76122e3186345c8b3590b0b91548c9710c46455231784b8f66b23ab454d67a78633284189c6356a2e5f11b0f68b42d5a42c2fa7a3c2c6b629f3b2f6b3c6e2a2431b20b3b9894f65e4677) (br 71 (k 7 14 0x8a8f76b0f62d917232ad0b06b68cc320e3655ad648e174f13d8aa1e29a468591b22d6b58d2354d0ba7e2ca992317d4f486177f21642e9f670d9568a642ceeb086cb02b2c54972af23a7d6c117051e55a5ac8b14e9e5344527455916539e8af364bd2088dc55232662b9267b2364c90cef43) (k 7 12 0x4350f0ba0d87723877d3877b285b116731b4ec28d673d8d76b22c455164b93b3da1621621c8c55887152b625ab199a167b3b93b1869dd6d0b2acbe2875b5ac45c2c146464ce2a254f67735cdc858be5ad3b4cc9faa245ad74342d074f)))))
(br 97
(br 75 (k 5 8 0x4844d9563da16a308f4cc9447e4a2fc6c1dcd9112bd4d932d5) (br 59 (k 7 15 0x24c872317c6d146890ada18ce929aa2993766d1f26cab51a371506d56a366a98426cda6a9154c93ca6a6e0ce0c84e3d184abd2d27918b51e49124cab28d122360c8cf4b13d27369131fd1f46c3b0fe9b1e48b65c5ea5a8fcdd278a89522c913da3ca9) (br 55 (k 4 5 0x47d1e5711e4d8d98999d27) (k 7 15 0xa345c45a6e28c7b46c938ba6c53045a2e894ca0c48c7b9c88b54e96309760c2891b5312f71505c5e89c65e3e37a388f84615d7a6c87e2f48e3da2c5ed4c2b8894c47bab87b3f98e6e364bd30a9ecc48dc552393a3ca18a3136d59b8933651f8b97c22c5e977174d8690d63a93655922519153faf451b64934785b3662667))))
(br 106
(br 87
(br 77 (k 5 13 0x3d83dcdc2f41ca7175043dc943dc24368f64b9666f1663d8da990ea48932568da27ad493) (k 7 14 0xb620c7f3d8778597645c3490b279dcd73709713d679e90b5690b3b93d16d61a1a3c5d899a84ad2448f264f62d4da2b53d91a2b1309da16ad9dee647885a767709c4f0ef7b59d175695bb0c7c4bac2264a32844c8de9525e7a2148328c8f25c7f3bacc4b87ba584c9227b0aed648cb5ad95b5ecb65ed3344d235d893c961707))
(br 75 (k 7 13 0x46c1ec8b2ed0b4190b2ecbe2847735cdc3b93750e2e2f61221d1637a6c408d2318de3d8a14ca3c408f649912276929ec935689d97b0945c6f588a31ac8f4153222e4c9dc1d5090949422a9a909bd371f1272eaa8896ae4947fc6af60de849fed24891f214bd369b2142416628f8fc4ca139190c1c8290e4257a1f4449b532b3) (br 71 (k 6 15 0x174ea4485a9342a8f45d2b4f2368fe4890a1d4991bd169b0ee3650544d1f1a484af4ae44d1f19c773187719cde4990ea315a4990e4a932bb12a4297ab3) (br 59 (k 6 8 0x42c632165706d4c8be5aa6c85a9e1d46b4da1c2d5424d91b2254622c8926cfeb3216459368390e448f693) (br 55 (k 4 6 0x26cbb24c4193707146b313626e0e2f56687) (br 51 (k 5 9 0x830ec6b17d1f07e3d90a114992d44f0be8b43a6c4d932bb1063593693) (br 47 (k 5 7 0x16657137071371705346d5b4d89b83851a14bd2856687) (br 43 (k 5 10 0x10b0ed1f1ec42a6cbb24c4dacc2d44f22d36598b3508b35192241d2687) (k 7 15 0x2ccbb0851ed36599270717616a2705c7b4dc5c41d422145b1fc6d264b516636a2d3648844a0c5a9169b16244acd46364995d89b1ad26871425e9321b49922cb51663690922e2a429fd3626cad23e995d821c1c9b08983a1c6b4991c1327b0fd3626d661368fc5d460870726d2610a44cecbd28441d1b3f96244a6c285362256641a8c4d8b66caec41a4d0e4f)))))))))
(br 88
(br 87 (k 6 10 0x8f936bd4b489a3e9d0999b84ed0d36272abac317266268fa8c106851ec96a666e20e3e265372513f9987b0ec832ec9b8b8a30fc85929355061250d1f2853307) (br 67 (k 6 14 0x2cd4f09d9ca64418be265734d842e6f395cd662648b2ce26a30851ec9959a9e89c6c4248b50939989662f4931a909baac2929672cca14c866a84ce24a4ccb4f64c4b32850b07) (br 59 (k 7 12 0x92a362995a2549d24d33150a62e8ce4cd74299333910b15d4655926cd214428369223fd0d5a265461ec6b22cab156518f69b0f642d6c59c8d0b92925425172663622e416f2208dc8493428a0a5590a7924b3f44e0e97) (br 55 (k 5 8 0x14c9b2cc2ad0a49c1c3587617aad28d3646e2623e96a6c53838852656697) (br 51 (k 6 9 0x5da2a66c845daba66de44962a26cab9c8536690a5dcdc5b0812148a45c4f2990744d322652524a56c851697) (k 7 13 0xab2cc4d96629c1c4d90629c5c83a6e12e3e8991f44cd6115365984c9b4691ec6b45a5c3f91625d3226cf60d2329fc53174858389b47c348cb075691c41e4214d460dc41a6456a2c838f61994cfe4f0b326c97518f64291347c9b1ad5a25c4ba6c6b47cb3928419023c90a8b26ca30a67b136b5ab6284933d976429fe0e571162990a114530da3fa1490a2c1ba8d2e5f))))))
(br 76 (br 85 (k 6 14 0x1f4ad2cc4d9661a4a124d1e41d5e2b4438902531341521349fc979687f508a357ddc4507d1b55e1470726cb396a774126e28e0e899670b) (k 7 14 0x11f41c448da9b2cc9728c26d5b52c979c8975683f91e50a6d4b838978dddc4a5255dcd2451364986b4b86b46c9b2cc93478b323c45c1d1b4389b2cc43a3c4224c671229722d4c8493949456a4b794269a2852de290724325dc9394b75a4e7424872a49539c49072b66a496530b)) (br 73 (k 6 11 0x4943bd0c2e89e95b41284af29b2d4085ad943322e8dd060b0720e44a6c4788f5690726c41a1c4e8fe8fa994619d4323c45aef0728cae23c51c1e16bd) (br 94 (br 133 (k 5 8 0x11f2428f08b4951f0720f1b11b999071f49792899a4b074591f84a8c4b95ead) (br 169 (k 6 9 0x12521d368f46c4953654a144d91626d1ead084a6c8b2450e4788f83acc1fe0e8b90745cde3647f4387f1ad2e42417d169d9fc9721caea3) (k 7 12 0x26ca341c1f546568ad28d2e53c3aa362d9f51e12e8b8cf1b0eea788b4d89732a8c22d2547845a74d951c1c89a0a1bc531f546adc49a4568429b3072b4d259c7d1169e53cc210a51c1cad45842c1c26cfe6c8d6a30d2558fead8ba1216b519664392e8b28642a0f17424af65))) (k 6 12 0x28e1492daec1d2528689857d0573284a0cb60e23d078d8a0cb5734ed5a810798d95a0d24bab4a39689b2ce7650d2557ca499aea5691351853cd299cb446d2796d044563d815cc348f6a0abe0f05))))))))
(br 89
(br 84
(br 88 (k 7 13 0x1070f622a124c91a5711c10b074f44aa6d16229328711145a125f24ea388e8388520e4da8c99439bc2148d4386e849324e9dc2d68b265098384ccb67a0a3668e648ae234a2c993badc4c9224243b2654697) (k 7 15 0x4d8d644c448525c235128f0a325529335135951a2b4a311acd115754f6829a8854d4ea28c47a0e56b349696b138889143ca30a3a1ac6a9ab7412228b10d2b622b582b3c2548796b1328c9696b3d67a64244505095351a94b344ca8cee444a35d495222cd8389907d424d2cd5691f444ad13b45a8211675276667713a56a660a10a96a65294c44cc167ab7))
(br 88
(br 132
(br 131 (k 5 8 0x246b29dc56a142eefa9e95a25d9aa115a66c7cc0885b58d526976bd) (k 7 14 0x4ba34bd04d8d697a1a8ca292343d2947d2724e97a184bd0eaead14644b0a9e93610aa13d92a3896d5753d2f53210a3f92e8d10a8f9e42ec791eeb29aa855b252ce336ae65e8e2464e156ad1c4852652e4f48926c429464cdcd0f1b282694516454186b1abeaba1468927d9a2655a0f57ad503fa34ee10a4f9dc8d25d9a3370a11a508b41b2763f142cf12e4592299568772867ab7))
(br 76
(br 72 (k 5 9 0x2349d1545d1d45b90e4b9642c8a4350ee0fc774b83f1dd6ead) (br 77 (k 6 11 0xe6938f65741c1cc711ecae3f0f63c91c23946368f28717a4387e2d9bc458f61b4a13c90e519dc1dc7121cf29f) (k 7 15 0x950de5b92a2346d224593b895235422dd1415b274fa6e838ee16d0f5756e2d0ee2d981879044f8d61e4951ac83569122b8ad22457378bd838284f239a7cee0d64192aad5b82246e36946908f37f1259091d2e690e6238732253e3796e0da732152e550a31557a21ebd4286b214694a82a92b3948c894685925434a24da87)))
(br 69 (br 75 (k 5 9 0x4a541569aa5b8dca2a5a8a9b48396f2101fab4b73568b5d) (k 7 13 0x9e93656957370d3670d52b4af4711c15acd1f83f8a956770378f69d349562271513cbb4d9230704cdab42e6eb3ce5461dc852847128c51a6e2211a3992a712468594c85216b2a8e0e17aa121aa3255aa8710a22443a6c956a85751c86a1691a1d4624ea1a1691a5a42dad2583b3c248850e24690acd5193a4a8399dd2d4443f16d222747941c91254d2b7)) (br 146 (br 34 (k 6 15 0x2826a8e28393620c912155a9e8ad24da46a9369e96483e246a95a42a0e23a7ad4a244f5aa41e829aa633911216a622e8b24f56e084bb56d645055a2b4894f50b29) (br 27 (k 6 10 0x10e690b6446d244772d48ad41cd528eb2892768f97a96ce443956792225ea3f290ad41cd528c954b873154fe6790e6f) (br 20 (k 5 10 0x1115042c95b59124b88cd24712dcb522eeb2890ea5585a790cd2eeae23b0ea3a6e4b96f29) (br 13 (k 6 10 0xf3072fe4492a971468726a10a48a1cd213b39244b21a459146b241c55a84512229ccb51225cab21cf225c872228fade5253) (k 7 15 0x12715c772ce2b9fca1afe4aa5c51a1c9cab23cc1c4890e428b399abad04a0b55359c82c92a56dac69136b092b552eeb224685dc5115f42a99a48e24446d3b911ba94e410aaa5dd651225c7f1d44690a8712eab3c91b435112f51f9494c505359c86933455245a94e51223e51236520d))))) (k 7 14 0x6ac9c5713e469dc2b9fc4e47f5690a519aa971469c9aa872fab38eb0707b238ae15c913f8be15c3548e8f8af2708e8f939214753360e7f37828d1b29a7cee0ee83a8c952ac429224dd466a94d0e274a32846921c9f2541fcf6858b615a456e444a33551b20e379fc48adc520ae93a0e6f1dc5f244244a6870f64393e3fadc6e122ad2151b41c2f90a41b5427c6d6aa1c43adc8b33)))))
(br 76
(br 106
(br 67 (k 6 12 0x1611dd0726c2f4aab6a8b3d0b24a9366d06d23616158964d90c3ba0e4da7a3695c7d2268aa7a1fa0e4d8d242aec399aca4a7a3e8b51cc7d1b4975e94289) (br 75 (k 4 8 0x1b4358f21d4821e613214f4aec14a3) (k 7 15 0x16b0707b4d8fa3995c9092b2717a470470fce62b81f86e7d214d6318411455c4699ba0f130ae5dc146b3d85751abc5e90a0d7070dcb38e63a8fa5711d5e6f0575186f1b4631ec853585a9ecc216b130e69ca2b21679dc4d90f2088b43e269e9815251f828773c92a8f0951e48f0de4e4147928cae2387326cee9f)))
(br 90 (k 6 10 0x47d111464aabc57a2250a1c9115910455244c22453a5da7c1645a4451b2429ad648211acf11a612a8a38485348af488922ab) (br 80 (k 5 9 0xe626d9e4cd3e4b9e44f96e679762dcaf25cd72144c2de42898711cc97438871dc9751af495) (br 94 (br 130 (k 4 6 0x1a43491aa99ac4392e83aec349229d) (k 7 15 0x2ec8942c4554c112568e3535de428597742e26518f420a262e8d654d0b25c9f518a4878891f4a6a2a419091b0b21a5123ea1eb243c184694491b41c82388fb212786d27291c84d620e4121e4f1ae2648c9f51a341f64a89921444d6484ba41c7751944c089f42d5328cf46cc3d2ec9790a2615c3d51a7a26687c4cbca53213533d28ee32d)) (br 87 (k 4 10 0x67a3499df52d44d3d504951ad05) (k 7 15 0x122259164d9e5211ad1319e4f8cf27ece1dd4355d3749e1e06bac92a695b9162dc8b11d24378bb4aa26828ee216ab4b88499e4a9a56f3b10534cb496a528992aa0a0b1f0695b9156789b4f82a8286d24505b384689c445b8ae3597647c911b5112ed9e3f))))))
(br 72 (k 7 14 0x494469847d22c298fa45a4a4954d83a7aab146cf21211c82a5c5f212cf23d562428d445055bab4348cf56a5420e2ec447b6689f828ea20eb7469569d13e5b8eaa119a08b5913e22a2529928b72b494c94c21a4894583096492a2225d0a893e8a384af42f63626d5944c792246188a0e2ad5ab5) (br 60 (k 6 13 0x9723c46a224292a51936cf1ec7521c4e87d56a7c1f48556aac4f90e5b94633c4d8b242a1c4388792a66b71129f6a8298c25ab54eaa1) (br 56 (k 6 9 0x6a97b331f48b09b299252f4fa10ebd45a82692669296ab2a9aa0ce5091115aa124599a10f33494b5425aa15e9d10e34a6cad5e8ad2548297a30a74d54253e89) (br 52 (k 7 10 0x871219288f0feab356661568d0f612ad2669286f1dc976aa744384ab551a235054fb3410e8f9282392e4e95e8f83847a74976a93324a94a67214155abd19e4f96e3a89714c7d4cd130be15c633b90e4ba8c438fa99946b75e89b2725191f6690e4ac9423a0e938be4350e5bccdaaa1) (br 68 (br 85 (k 5 14 0x82c4425c6b3ea121b882258e643af49d254a11053e896ad) (k 7 15 0x88a8c4146b46a222e946ad26c95284478fa3aa0acd24e238ae3b8cd28c9b478851dcde3a92e13628cb2a12550ed511e10ed54aa221f4af4e942445054255a9f12e21c45b364a07f4b942cd26c4b91e8741421e665a917136a88f26645c146b11e24c4e2226c9d25c1d44f4d90e57a3e0e1044b21c4b9f4ba22d33495094281ac413ec845d0fa4589713414898d6829cd5abd)) (k 7 15 0x10a4db5445d35351163096b1107f22cbb9987d3364a5a93a30af47509b6a8ea1d57a191aa518d535a26668a41851a268b722d3a235332ad9a1857a5a9642f4753566622cb20fa4692a2c916d51d683490a3568ea11aa32b57b09)))))))))
(br 77
(br 86
(br 90 (k 4 6 0x2ac91284a924650879254f69920a5595307) (br 97 (k 6 13 0x998a976309026d1023c97c30889c5c9e7b24e2783ca534344d4f55cabc7c938b86d1848109ea9244eecf1163b87f43c8b4c8673c9228f0fe458be499529f) (br 93 (k 6 11 0x17722f650ae21d4c8d1bcaf11e29aae47d138b91793889c5d7b83b3c46a0a2ea5c9ea264a916425023c87d47c8f4cb5483a2e4987e0a7174241fc83235428fa659e338de11a6f22c3fc252eb1) (br 78 (k 0 0 0x0) (br 88 (k 6 13 0x454730e68a9b443052848de45a5c90a729481de9e83de44b8f27123e86c84de0923486d3ca5317299594a64a4d436e0450dac37852794a6124543c9ad8b08d1f0daa14cb3c3f8869f) (k 7 14 0x6053f0a6950d73d22e92c8413a0ea34142b2a1245292a62e47d3313084a852d092508be25c8d458d92648a38d2c2233711697593587125a8111a968fa4563e99156468529107d4ccd2a48409361233d32a1908509b45f29ecf09cbe84c9fca9509170719e36c5c54942978981bc7d678ee8124434aa43ea1245b64425026c9fd464a445d9e4993ea912990a0491a2a83a660abd))))))
(br 93
(k 6 12 0x389027f24c9717b22e0e4bb3c9f10745cb51f4fe33cae2c4ce5793e9908da4a899a57a46932498f24fa3c85)
(br 90 (k 6 12 0x8b9fd3b1dd111d48f0f644907225aa8724c21cd59ea5a990a9424be448b136af48897a4c899444da9f) (br 87 (k 4 6 0x3691a992b2a4932d514684b64a9) (br 84 (k 3 4 0x8f44513087458faa3) (br 108 (k 0 0 0x0) (br 85 (k 2 3 0x47af485) (br 94 (br 81 (k 6 13 0x33619a467f2663fa1c4dd4f44d0e495092b9151163e9064f27241e2a7f8bb3ca583891a14cc4551ae72a48b28497c2f8ae3391e3b9b43ea1297) (k 7 15 0x1fc7724497242455255ad132251652d392262e27e661a4fad529288809cfe4ec1d2527d1b0fa30a2292b3e72710838ee6925ccf15c9f459214e6122135346e4a9ea261dd0e8f139454fe061348fa7f4482110e35a1f5523c454aa8485a3e8771e9fc3f9859e0d67f368e699)) (k 5 10 0x88a0e15c81388f66d1164d1172d4344ca4a86b544e54b455468d)))))))))
(br 74
(br 80 (k 6 10 0x33c8f46aec9f2dc2bd9e55a644cad4424b5839174950927284ad56e4292d1b48d4cac4358968583ea7b390fb495b99a45962d5) (br 131 (k 5 10 0x11e55892984996792ebb0992350b67abc2048d2c6122bd3245adccd132b5) (br 137 (k 6 15 0x4f8fecbb0caf132b51aa45b340fe7747caf61a9e30cb12ee664596b370309dca96199a5d963570af6196a66d1c6789f5a99a671764f8bb57c5c97) (br 143 (k 7 15 0x11706b8b8c24c916b719e52cd685abca993eb38b727c362bc8323c5f1ee962dd17c58af28c9f17c962dc1b8d8679dc6327e162dc8f45b0c41986498fe106499a56e5792e152b722c972f86189c4f22d1ebb11a2bd3282ad41e50940912548a325c91224969128127e52cd) (br 71 (k 7 14 0x96a04a916e33b0ea3aae9936455d471788bb197719c9751e9a4ed0cd1899364a64180c93b1b5ac6caac8ba1e5c34926429b257e2c5ba8e4b8678bd4d58c9da1dfc549326c867a0b7915e6cd356327687670c31a5322695240aca20526429b257d6c4ca5a0d239a64f2429b2354ab488022a95337) (k 7 14 0x13f27e6792e8ade4a5a7645d8c5b98666d349d21e96a2a0ce8322e96a4e91a1e2c62b43238679dc85364af24687a2b43298b13548d98838b4a812828d354b1868d52c455cee9da5a429b30d11cbe16e559464b9dc4ccb4853645b9aa4cabcd737))))))
(br 71
(br 86
(br 137
(br 75 (k 4 9 0xbd2848b1ec8d264cf2bccd) (br 131 (k 4 8 0x45af499354af2d4cd187b3b1e3b8c6cf) (br 43 (k 5 14 0xfe5193a308d2222993c87922d0248b0c22d869f0d63dabc2647961aec6193ecd0eecf) (k 7 14 0xcf334668fe27b0c5787f13caf61d9c53d33db933cfa7e57e9c4589e47d0f4fa7e6787b6ad6b2ad0b22cee2acbd264a7cd43b954a90393927f110489dc9f18d862ed334d0b8bb296cfb26c3a1ec353c88ad44f37169036edcd68d9163d9dd8627d9a5a577570912bc368f68ab0ccd0fe9fb3cef4703ba046f112691e491618358f2c3468578d288b0c6f4c8c32d4cd558859776714bb38ec6361d476793e67))))
(br 131
(k 7 15 0x176cf244732bc5b8ba5597a6acf4216b733d594c83e95e890de693645791699284915e850b645a882996ac842b2994f56e2455667911264ab5a9e4448f2214932f5524c922244992dce63495f0511b2ad0b22d7a5aa8c2de0a225096a956cd)
(br 143
(br 102 (k 4 8 0xadb3c93112c32dc94a22408ba35c6c27aec8b) (br 81 (k 4 7 0x9f85af43bb0cb517a61c6c8b) (br 130 (k 4 6 0xc32dc6196e7b16e5ec6c6196e8b09ebb) (br 60 (k 4 10 0x45d7d6915313c8b1dc896192e1dd9e30d3f4b) (k 6 15 0x57926bd17acf26e15e8e2049122cee93b0c17a4f99e892849120499a68a6af6e2b2a6a204912dc4c92240c6e5252cbb42dab21)))))
(br 155 (k 7 14 0x2164b9163dadccf142429b2bb30c5d9111dd862f4ab21a85a5a93a2ac3186cf35d2c284af4b4d910532278ba5e8d96acf44252522c7d5e95e15e89216691e49161a8c5ad4b1b28b2edaa595299ca4b211aa5585588a5222c22c8994a7d52cd) (br 173 (k 7 13 0x30d3f33c5e9ab3d161215354f56e679867913255c916199e5e57a444935ac1452c85424d22e9026ab343348bab8d9123bb90a9acf487c85053356e30ccd17b8da6687a175769cbde1cce2ac3f2dccf2eccd4b8b2c6c8b42e8f4f) (br 179 (k 6 12 0x16b55d4b1564fc6d0f19f0b15667986669dc92aae31635c8d3145636b1aa62af2385adc535158dac685a6267d1c93a7e91867c9d3fb58a3bd8a3146c32f4cd8d9ab6fc5733e9743) (br 191 (k 6 13 0x42d0f11bb8a8b5761c87a16b751c8da8e9713343d2751d7b54c9fb587717b275ec9fa591649d56115792763743) (br 197 (k 5 11 0x10b122364f266a0ab70bb8da169712e85d1c1e46b335055b855adeee33a8e4fd5393aaf43) (br 203 (k 6 10 0x5591685adc972d645976858b755e1ba312ea394c42d6e83045cd8a9c14a3336362aef6b58791026ab35053d96b5ed1743) (k 7 15 0x10b21e6b06b8da9685917570cf455318da1eb189faed6b2ac8b27ea99166b14e462ec8b2ae6648616b70763599a46d0f4cd0bab97bc399c52e46a98cd2ee3685a5c6bd798dac699a174728e93aee24ea38bcbc99a452ee4ba8f4d27636458ab22dc72629f99e99c9c9fa469399f772e2a9d1ed655c9751c55d026ab34ab92ea3bd88accd2346c9f99f2725cc192699a8a67d5e9743))))))))))
(br 91 (k 5 8 0x2657a6a96b211aa228d240a224c9e43b95b46d0b2ae9e264b54d5092160e87) (br 87 (k 3 5 0x40b34d5264b5) (br 93 (k 5 14 0x6915d334257742e0e5aaf5412349aa7a3cc941a57a5a8aa3ca6466b0b11) (br 85 (k 4 7 0x5191a8593f092164fc94859128b) (br 84 (k 4 6 0xa327d160d6698496abd) (br 102 (k 4 5 0x13d8dc2484a3f250d2169258493e8b) (k 6 15 0x1329f05334925264d68993e16a734990ebd0b5424848348e21fa2cbe43ce51525d7aa3083946a79134b47cd227a51c1d1b84a4a4c9228990e21a872456acf))))))))
(br 68
(br 86 (br 131 (k 6 15 0x509222659e5aaac8322ca333409655a64319acfe3d9264590666854b3cbe234731eca922c9333aec3647f56cab0d6559aa6922e84a4a50a457a66a5c408d28297a469261426b41532af) (br 137 (k 7 14 0x2c4a38ee46c7b3f87f8bb0c8b0bd2f8de30cbd3baac1fcce378671fe2ebb1171bca25aa16619171464eb0cd245cb530d0214c8330d0b186bb4686b4c86b2ed0b5eabc22cc28a9524159a5790b588a155c2990650dac559174315241c6d7a9f017eba7d22c99243175e95e2ac8b20c5f5d99a97) (br 143 (k 7 15 0x5da0ca324c7f14b4157a6699e97236a1946204d5669625e8f69f2bc5d926518fe2f53e578bc50ccd2c4bd4f88daf4b11e5053352e24c9746d9e5791c3352e25c991ed165198620a6a97c829aacd30c7b4f8976795e5306ab34a3858cd33c93216c32bc963d9167704eaec58c85053352e3d926618c35191622cc328cee46c9728cfe2f52d414bb6055e6b) (br 167 (k 4 6 0x25ccf29686b5e28c61c35061dcd737) (k 7 15 0xc319a9f33c4ee0a51abc67a5c33e1ad7ace48e622d542246e3e75674c7462aeb6336863346695ea11473113e61c350622cab1ec42d3e458ce3d9766792e57a0c8e28cbb19ccf17666a5caf186579465a99a772989f50c7b28c672eccf25c4b99e772fcdc6795e4b8c328c8b19c7719a5da5c8897a4cabe6e6b))))) (k 6 12 0x33cab0da8691a1344ca4b2d4342fa359eb11764faa428d62444ea439264f52d4cad42ca45ce525215624fb3445c42a2d9a4c96ad51064b92627c976a84f906359a48713e439f532bd))
(br 65
(br 86
(br 131
(br 103 (k 4 5 0x8d264899174caec933023ca16a3) (k 6 15 0x5f56c3b4951b42d2e45af4b5132469262c4cd4baec12f211e44cc14b1336361631b3d87b06c3b0866bad933459174cc8b1545f1cccd5d8508fa8fa64bd85adc5e8f63f96aa311a4997aaf))
(br 137
(k 6 11 0xc3077309623f8ae8ba7cbb09f30cb59ba2e33abc1ac7b519865d8c32b8bb28c6d5dc518ec50932519864f18cce3bb3c45a2e97)
(br 143
(k 7 13 0x20ab71fcaf10c50ca3579b4414b15b9462dca32c53e7b0d6338f65da36634552f56e51c54cb905948c61168bc85055b9211e4b1415762c4912a59a9724e35aae1175dd5d930ac4b0be509ee9630caf2de16334b79da8645d46cf)
(br 167
(k 6 11 0xff3b33d632775b0b75aea6bb1ad3326b4b42cbba2e3385f5b91b52e7e1fe2a2f48b4ec7f4b99f43)
(br 173 (k 7 15 0x25c364b15b9866792e579ec578ac4b8792c4f63b2369fd2c5bece87aae93cec5792e6b12e8b1154f8b12dccf25cc32bcf613a7b15a962dcaf30cd62dc66a5d1663c4856e3dad7534cd4b5d9392b29cc9486ca61737) (br 179 (k 6 12 0x16b2623d99e8aac6af91593ced4b28aa5a5abba4e9fc2c33c98a5a94dbd5749e7630cb73584994682a2acf27d6fa59311b45a9473f4547f8d91743) (br 185 (k 6 11 0x1ac33d0da9aed631865793f4b19e33cfe5dceca6c2c5b8b76bcd64cd6f24c9733d451ae964dd1749e760f64badc4baf451ad63743) (br 197 (k 6 11 0x1a571e38fe471179da3645e5c1ad6e678fe5f08d679464598633845af4bb3352e22c2ecf445ac4cd5b87f0fea5a5d3f1ed0b4f8cd28d5f37) (br 203 (k 5 8 0x13342c99a17791769dcc493a2e1ba5216e7bb585f4549745866adca325e3743) (br 209 (k 5 9 0x11630e364704bc6c963dad6459dc57851b3e9633cf645a6649d6b52d335d8cf355255361737) (br 155 (k 6 10 0x142b728caf19e2b8af35a674b14b54d9e27cb7999ec3f92e8b0863f95367cec45a2e2af274d6a625ccfa5a66bb27e99a9a19f0d94a4b0b) (k 6 15 0x16e4b89755d174fe9645cb71789fa2f4b2392c2faa61b04b9de36178ec5b99e7b1ac8b36e33eae93a2f3b22ebb93f33e4f6b))))))))))))
(br 131 (k 6 12 0xa90b5438d239ac4cd0b551ad6cf14b1e4b5678ee8b03fa6485a8c4cb557a54a5c4c9263191756d13678b14baec42d625a9aaaf25a165354250e1ae423c92d5891b1dd46b7) (br 158 (k 5 10 0x4e557534d7c94531325b9dc914b42bcd6244a93c85f2bd2d588bd2a59b430af6aa3713) (br 59 (k 5 10 0x2f4cf21c8b24ca319eb52a42d62251abc23562518f2b7) (br 194 (k 5 7 0x28cade552d244a690a4c8852664a2dcb56aa374f) (k 6 15 0x2ec67add1b50c2231f9d97685a9663d3fada364ed4b46e5a4889f2d4af2de8625d178988712ead916cf27cb52ecb7a784463f3b2ed0b56c5dad6b1ab699d3d1b0f266d0ca1cb49144f2e53))))))
(br 131
(br 62
(br 86 (br 47 (k 4 6 0x33ccd2ec90a0a668f2b71762de6e3395697) (br 59 (k 5 8 0x578f2cf2acb5069144cf3c87b46cc6414859fadccd) (br 29 (k 4 7 0x12113ccd1e42a48b5d8cd22e269f8f26b) (br 23 (k 4 7 0x9322ca32ac6f0da7f116498feb7) (k 7 15 0x4145b8ce3792e57c84cd1e4156975e9024c8bb6a926378bd57848abca32ac936793d26a8fa5b214156e3559a6b126398ce378fe4b95e5585195e4996f1716f7b18d530855b99b3f3585c4b8e645946499563799a5a8932ac7f25d6e355412350b5788d2ac9328d9e23))))) (k 6 14 0x25d1324243843b54993cadc5b8f643a9645a26cf0369a48d12f0b5ea8c5b9164baa45e99e42932ab132469aa54956af03fa8c971c57a1a4796ab34235135e9b23c99abb17a1e5aab5))
(br 59
(br 80 (br 90 (k 3 6 0x5ba1c8b44caf15ea3) (k 7 15 0x2b52d1b4d658a26af21c8b24c9686a9e4b15692545c614e9212c51ab725c5189e308634b926678a35b8458b24ca12972accf2dc962dc932a88b2a485a8d0e28d22bd084a14711ec875895256916a6887535465e8bd4b9aacd)) (k 6 14 0xaf0cf57916265091844b1548b2bd6e22ca3244a9668cd2dc8bce9ac1ac8b1ecab5b99e2dccf499463352e1ac7b28d5f4316e5a8b724d9e55cc433f02334a3318f31f))
(br 80
(br 47
(br 75 (k 4 7 0x66ac4a92b458aec45af45e9b2d5) (br 91 (k 4 6 0x5310e3c98455c248dad42c4bdbd92346d5717) (k 6 15 0x5eb3c12d4f46d45b3d62499520c64999e91b56cda968b42d7a5aa8c08b67c5d3f588a35eaac22d9e5592624d7abb0673557a5a85e99a6ca2d172a50946cb551840a2d3f1ed5687)))
(br 41 (k 6 14 0x6686a4c8a2871958ba4a8497a6a87f205329719a43a3685b3cb50cd3f93f45cbd2652ebb21245d765a99eaf0cea69765e99eab17aa7a3ea193350e7e6552d278ab8b8c6b7) (br 23 (k 5 9 0xcf2ac872bcb7156459464990e33cbb5787f1ec931e4b1156872bd6e6b) (br 17 (k 6 14 0x21c579fc671623ca4c9722c498f2459765587e2b890a5a58adc8b28cab3f92e24c5719c9722ce619ea3354ab25d9a25a85ab68dadcab4386ac5c4f4fd5e6b) (br 11 (k 7 15 0x54d7b48d391562f4ab1cd761cc915b8b1354852455e43c5c2acbb2dc878bd3c5dd042c4a35b922668ce5790f331765586d13d6221d7b090b7335aa24c972ed7a61031ab4ab5b9761fca32ed7a9915eb5) (br 53 (k 7 14 0x458ae33922bd0cf45ac499099214fe2b8ce3d8e6bb117185091a473244feab24c1cc4b588c63a9321d57a49a5c4b99e55a1c09956c5c87678b1494d54cc614259aaf21204ca127f25d7a6ac84a32c4d2234af2a95b4b50b46cab43899184a925ce6b7) (k 6 12 0x2dc55a1c912bccd0e6579222bcb7654ab439334259b5b15e5d9165587b46cbb2ac43a2eb7a30d5264b52f4ab438ad4b4bd588f266dcc5797a66d0c5a90e5792f13)))))))
(br 47 (k 6 9 0x2f43f8f2ab21234976b112e6ab34b50ab5e9bc99a4a46cab8b858c6cbb2ae125aadc1bcb5519562d4bd49976cf) (br 29 (k 5 9 0x2dc54aecab19c6f126cf25caf12e3999a24d9e1a4cd5b91345cbb4fd5e6b) (br 23 (k 5 8 0x499fc8b334458f24caaca316266922b71224291aaf) (br 17 (br 87 (k 3 4 0x504d542c8d) (k 6 15 0x2425888ba7e6b2139d47ca9cc543398a918c8b2a8b125adc4b9465596ebd2d4234d64995651b3c22d2e51952cd)) (br 11 (k 5 8 0x11715e4bcc45b95f6712e579575b07312c553356e1cccd4b9171237b4fd5e6b) (k 6 15 0x45926b72ecab19c6f04f5b97a66a5c49b3caf042a2c931ed6e5592e338de214a92ac9328d9e25c995e92225cb7354cf6689925cbd28c931fc852455e6b)))))))))
(br 137
(br 86 (br 47 (k 5 10 0xb513ac3102619425a97a58a7cbb0ab8b9863b976cf0d94a4692a4a15e93e5897697) (br 53 (k 6 10 0x2f422ea167b343f9324eb0c8d8febb22c0c251354bd4893a1444943c6f4c8d5264bb4cd42af0b1509172ac7d6691697) (br 29 (k 5 8 0xbb30caf15e50946cf1378ba9e97146459173352e5796a61852e2e85abcab30d9e77) (br 23 (k 4 6 0x27cbb19a5e976af15e5590a48946cf) (k 7 15 0x4fe2e33aeca304e30cae1ee2e9f14251b3c6c84e488ce15abc2ae2e458a14c90d50e9e970ab42c7b4f91622ebd4b8ab2d4c36788bad65aa664c93e5199a335867b1325e8ad5e7713e5897a5a986558a1264916783b9325aaae4f99a619ed5e2bc369fd761f4994b85c48cbb10cfe6795e334bb22c559165dc5d2e23))))) (k 6 10 0x5d96b1117d57534d508b2ac975e95e2648725d9e27c9946c8b28d6a771395ea6aa68af21cb533467af5aa8dcf42f4ab2ecb54c84ce728daf4cd2d54621ccf2d5ab4f))
(br 59
(br 161 (k 7 12 0x2f4b52dc214d52dd62519111c4bd354a366e5c6791a55986458cf30d4b25cf20be3dadcab25c8b9325bb3cc35889d15f5256254a5c9112e8b6687b22cb530d46ad15b5886e358f2a58a32a4bd668cf0f226a5305186a32b612e7645b3425d3749e523c927c0d2d5b1f) (br 167 (k 6 10 0x23e43af4cd17a43a8ca92ac9da66858b128e3eb72d451885b5539536f24e4d55361a4cd3b52e62236b725ca316e3f92e519ac8da0a9da964b22e3ead) (br 173 (k 7 11 0x15e45b3cab2a4bd2d4438f290962b705e9866b13e7a1ac4f908b752c9f33cc325cf22dc972accf30d6242d4b1573366ab42f5a9588f2668b72470b4ec5b8fe3355e3352e6b242829627b16e4ba2d5b1f) (br 179 (k 6 14 0x51c55d5acf0cf569aa92a4f0b58c534cf5694742cb760ccfb9cec1578333c93c2d3b5697b4ed0bc2c8c216b146d4b28ccd68c6b5ceaa3346e3c83592967b023c9174b42d1b0f6a6a4667ced5b1f) (br 185 (k 6 12 0x7f5696e3eac288aaca6dec28cb73fa8e43d7b67cec25cc38899eb0aae51ccf6ad2c4359e3e9430b0c996e3d946ad9d8d615725a763dab696296bd2eecf2d4b78d85796e61b3e171f) (br 191 (k 6 13 0x10b276bdad699a16a5eec85a97a30c63cea4515711a581588f266b5246f471f16e6b1aa92cf4a688e50a6212e67c347d4c77652d3342f4652d3342cd642c7b22ca5a168d9ae3ead) (br 203 (k 6 11 0x11126642ca70d6bc219637911c9dcc429a67a8f3b2aca614c239985a96e5385a8442d1b588f24ed4646d9a22d0b1471b56c7cbdac68fad607628e3ea185a37a3) (k 7 15 0x282d53472510b4ed4b29e1455e76223554fc63c28ec6797a42d6e6b14b4846b336aa31c7c9f94d33e1a2394b5094b9893b42d4b11ca14c579a494d9eac22749999f0d13352e1baf2d64cf22a4b0a2df5ea129731dd92324685a85af296b5a4731d196355c8b16e57a465ed9f6b266c1a8e60d6babaf70b0a13355e5592e45d2cd642ca5a36858f64594c91a661eccfa587f28cb78d9ae3ead))))))))
(br 86 (br 41 (k 6 14 0x22ca33544b9b28294637af47f1ecb52ecc30f6ad85685976b733c1229490aaf1fcb731ace138bb8b9166b) (br 35 (k 6 13 0x27cb12f4c32ec6f176bfa369733cadadc4588c1ed3e5d96e3f92f732974319a12e8b5b866a5c73204b730c31a4d9e378973f95e6b) (br 23 (k 5 7 0x27ca330cbb146cf13eb709322d6e378b728d9e45d5e6b) (br 17 (k 5 8 0x14b414859165dac47912e51aa4d917a5d98622c975b8c32eca36791718d5e6b) (k 7 14 0x972dc9f33c2c4f661926678fe5d92e30c7f45d6c3384e938b133ccd5b8bb4ba2f730fe30eb69d8a352cf649c9745d0c0ce58b352e3d86f17b171f54613c9356c27618990be66a5c735d9162ec8b28ccd30cfe19a5497b5320a6698c5dc5c2892e8b5b85b98d672965dc5d5e6b1454f9275b8fe2f52e1fc975d8932ec7f33c97ad8bb1fcb716e630ffb705731dec6189c4f16f672bc5d8bba5c5cd617))))) (k 6 11 0x35aa3484cd2c48b9164ca125ad55812ec6ca122f4bb358b72bc9f29dcc6696228ee7971465d8bd334a92ed2e4f88b93eb128d6f4f))))))))))))
(br 131
(br 92
(br 108
(br 94 (k 7 13 0x99dc58728e9994c690fe18d9b4791f4b92f49a2c2dc7f23c8fa5d177b09745dac3190e4856e49d6c48666a38fe498af426b6b596c21c919be9eae92199a129b11e3e9474f612b5a2e2de671b17da7a670b) (br 106 (br 75 (k 5 13 0xb7544a1418a63dd2ca38ff6b56c54e8ead87749a2c45a129b07d23e96bb25a97a9f0b) (k 7 12 0x10b0be3b89620cb685a1c4856a37a12454853fa6c15d36184fe8b21614190ad499a266f4248b4da3c459125a95a499094d88aa13311370d14a7d438ad47aec48515416666456548e822168724c9b4156a2b4b12449526e12244a92543b2ee2eaf0add0505484c2485053e9234750548516284ad2a4910ed1b22e2e236a524cad2be12b7)) (br 88 (k 7 13 0x9725a1e4759087521e2a8b0ea175398ea434106f17c512dc770b6be2150e3ac243a9092730d43ccc4a88fa5cb724c7f458530eca32bc57d2ef652cafb5886a3f4b19c8ec4d332bc875d91521c1d8eeb72ee37172868fa82283614e4719691f8e838964a4d0d1f4e92d4861b05) (br 82 (k 7 12 0x14d1f4ad5e48dcf4b28ba4e95a2851fa6c84a0ce4a6aca3e95a9e8b5286433115a4c549a6cb43c94296b12be9314f5910fa56d9539a0c5454c96a2c989be9eae8512427521d6a8485d4b68252d1b2ee2f1d14f2867f4cc3090e5bc6e822889ece5812736140896d864305) (k 6 10 0x7d175394b52108f0d4ea0ea7d14e821f6ba1e47528c9d45a1246c8b50d4b47e2f1d2d69187d1ec530f7174cc8ba5897ad83ea3ea32763705)))))
(br 132
(br 93 (k 6 12 0x1667f214b98b6c7a9223d2645e3f331262cd422c4cd8fc8d4b08b5cd262da1c3249924cab2c66645d7b09e449628bcce96af296918fe97) (br 88 (k 7 13 0x1271b5ed5b2acaf26a9e93d496d2aba42284bd1174b9671f2dc932bc6f8107b256961dd2321d36bda362bc4d9b48fa8d21c08ada1cb72bf2e4d1262f4933f82799a7f3b94756d1f302cbd7c2987a3f89355eb451e4d2e46d7b1ec8b5b9e42f4571bc775987f4d83f645434b8a15b850a627b2ad5f6b09721c9b868879e95aa5) (br 138 (br 68 (k 1 1 0x81) (br 73 (k 4 5 0x4f52f52c99a5455a5ea3) (k 7 15 0x6d23ea314238b22a0ccc5cef65ef3ec3ac6ad93150666282a32553d8d9fcbdad655ab6506362be962f2a24088728e8225662390af649326a9565e90c8e95b26ca09d5926a851c7d492854a585914c57a4d143bdad6ad8a34da965713167d8727b1b3f895bda9627b414c66661))) (k 7 13 0x28297aac97af499296d522e458fea50a507f2dd4a39b28ada4ea20fe5ea669b46d4b9e86ac6d5b17a9b22c25d4a4091d4bd7a2f5aa93268ad9367f2b86a9329ea5e9099a7f3084bcc24bede9c95b2790a669fceb1f0ee5789b354992963e89))))
(br 144
(br 91
(br 88 (k 5 10 0x2661dc934cc2c9294a3b56c999331b08741666929ec8dc5c3b9268b) (k 7 15 0xcfc6c20a15cceb647d1655a971512e9c857c9ccd4e4ea1fe2a47ccd4e515296c999a8aa7275128555cd1b2b45e5ad972953f1c8452185094a519d4ae2bca51e48b2824fd3396a3e7f30c2c26b4185a3e23f3d454974c91b929974fe6623e99d2d1b8b87745a4c2bca147cfa52d3942d51456b223645d6d7349a2e9d))
(br 75
(br 200 (k 5 9 0x14245932bb4543353245a830b0de8b8a14ca4c42cbb4c9928ba249d) (br 44 (br 88 (k 7 15 0x1174f26486d04a0a6b2523f1709aa6525af885ab649a674e1ff2ac184d4b4af24d0e19a96d1ca0d451f8b8af08134cb5561331f82de44385ac188b55a0a2bca147e2e2ec3b20cb347d33c71052ad16416822bca147e2e334ad9292d47cb328533ad0d242d5b3b95345c8b0ec7720d0d4983688a32a654245e3f93) (k 5 8 0x10b1329d0a15da948b8be41a4c968c29e95e3ba2a45526ab)) (br 31 (br 73 (k 5 10 0x771164ca4b5b1329288c458ee3b1169297c3ea0c8dc5c436b61dc761f49945d075f) (br 88 (k 7 14 0x56947a7a3e8b09cc2d1354ebe5e957252728696625b5f8fd040ee6d1543d9766550a3e99236a985da87068fc5c3546708b1dca641a654220c9945e3e23f0b44d1b59a1bc712d47d16a0896d7cbd2ae4a0da328aaa147d3254d8347e2fad11f42d164c50d47e4a2a685c7ca1a083f8ee41a851f4c8bb47e2f93) (k 5 10 0x132132a14343dae68dc7d4a55aec52d771502ea1b2553c8b6a9565ec2c2651f1f5176497a9d))) (k 5 7 0x2ed1f0769321a8f9434123e5989350a644d92d8592d8da272522a52e3f17))))
(br 87
(k 7 13 0x23e8ba747f22f150fa92a2ebb08f286e2c19470b07f8593626e2a254812b51726d76d508726d764491f1f53a0f75b476163f87f45418c8e18a46bb6aa64a5925505764d8f69313f99a2e4ca4a8983b14d175d91226631a3c478ec3f912778588f4fc3b26d6745d26ab115336664dd2d92a2ebd0655f44ea8438b1e86a4b2d29693a7341416f228eb98aa409644ea845dc7d0d3a898a3f1723e50a675ab1)
(br 67
(br 200 (k 5 8 0x1271264c97a6ac2ca0a2f150a5264ab9684ca94ab49aec9d) (k 7 14 0x9316686a63492849891e55966bd0b35d99b2d15626496a1aa32ac6a9464cacd6228d0b8a93a2cc8b45c5b5d94b45c770ee8b4987f27493a968aa4c8f2ac27af645a2ebb22a5dacc4bab0a9ab67f4d9561fc79434b32ad6243515498a12d4992449323cab8593a2cc8f4345b24d763f1324e8b1274ee2c4518ceab20a3ca95260ca22c74a51d44d14b0d3349d508519234b162cd0935894a55aee5a59))
(br 59 (k 6 8 0x42d1f15651a245e8863da4c4992a3ea742ac9b24cc224c9e17a58ccc4c9025ec4e2a23a85aad9a7f) (br 55 (k 6 9 0x10b1371f0834997a8fce48591f42e724f09b28cab5e92626e3f1514655b3447d0b2ad124e87928c952f43b18d268f) (br 51 (k 6 11 0x22422c27285566aaec31a4c5895bc091226d5b4e63e093458c624e2f3344d1b5d8a317a8fae73344e2a2eca34551f54d9a7f) (br 47 (k 6 8 0x1173923e85a8cab1365195685c54cd0f62e8a62c55a38aec5285196aa549992116692851524d564957a8f) (br 43 (k 6 10 0x47c9d42c4da4c49a8c44d3651a164e5664f1652f51f4d87b42d4626d27153341f5321c54249aec528bb4c8790fe51a94634991f4b45d946a16490b274931f56b4957a8f) (br 39 (k 6 10 0x13923eada27150b68f85285e649ed42bb20a3a9925897a31acca305d2b48e4d8b126cf621a4c968a5508a14c8611d4a16a97a3189b16a4e946a52f5268f) (br 35 (k 6 11 0x9d23e508662848b55aec4e8f23d8c6931268f90b4cd1f9c83b45c4c92b3f1623d9564996449a2cb35d859956a11169312655af51f8a8a1142ab22c8f47cbd2cd9a7f) (k 7 13 0xbd2848947cbb2749f8c6932165890b2249d2c51f9c86324c2992cab5d8a1096bd24c259271f8a85320d9a12c5b18c55a652507b4dc5c612d44e7f1662982d97a50aac2db1e9fa4d1e370ab5d87b0ec8318d2642d1f15685926302b356c9b8f984348b61c48f2ad4249a3ebb11f4d92685a27150f648d7655b34fe3f))))))))))))
(br 152
(br 138 (br 153 (k 5 13 0x2c45e90a49a3e2d9523b8ab2ecd547a2caf113b293daca82a112a255053f92658add25) (br 165 (k 3 3 0x1b4a7a82a3) (k 7 15 0x6149461cfe51a2c7b25e3dab226d8b2cc9716c7b8294f1ec5ec5e877b20a3092a58926ab0932c557732f620a8ba6f7b162416df69a1dacbb17b63569a784bdcd874b5698ba4a2c4a367d9111d3da0c6c9ba8eaea4b13))) (k 7 13 0x11744c4996e93a273324689a829388ba2d272bcb799ac411e8b2be66bb13344d4b4bd16b3a5b472962de6693c7c4e52d8ba8252d235da362a6a0ad6a5a37572a691a37659e94b5cd538fc744e646a991b54d2f8fa8e354d5ac667251275452352d62156932f293a72a5ac66620a58ccd770d))
(br 156 (br 130 (k 6 10 0x14f45ef6b4d85333028691bb0aec9d2b65a4a355e9e55d3d22aa34362e15e9ed0c5eacd0d99ac4a3a2a99a1b41) (br 134 (k 5 9 0xab1571d14ba0a9442cbbb898155d2da089d50b2447d2745d25ab89245c8b494ad51a66b1) (br 138 (br 153 (k 4 8 0x1595957d4dc2f57db2a6aacd8456ac541) (k 7 15 0x585411375a69e3e9168b961a09595064a1369914c7d22d1749541e1a8c9f8ce5796149541b496ca9a26b19418d8a9d3c7d2a71749541b49fca6a3ab099526496b2a50a94b12c2bd3257d5654da794fc38b4d0d6352d538ba4b7b)) (br 150 (k 5 8 0xb151d1f19aa096b0b10b648bb4fd1346d625ea8325) (k 7 15 0x23ea89424eb25352c2bd0bd50a3e4d4452745d2f44a56850d64b24dc7eb115b412b62f2d0a7aa8d3ca8c94b55045a986162aea596a51c2d261933d2d51f545414e917292ab21c55a64b524ca55d94b50426546a0a5c1654345d2ea0d5c8ba8210a7f23ea34bda4e1943abed4afa96a08922cc2547c49b48fc308a145a8281292b2c6d631d))))) (br 168 (k 4 5 0x49d3314192cb4a7a4ab2a8315) (k 7 15 0x12392a2a8eb22a110d9997d92ac499a3a162859770d9691b49d3f928796c45892ad88923cacb33165248f2a38ad0496a4e22e4cb1a43547418aa0b8109964542c09255892f1ab0d27f25a0da4526664cd3f5764a1624f47f2524b41968bb82dc45da1658a828e8a6a832596a0b611274cd5d929259699160492a7ac8acb418a94186a0b59)))))))
(br 80
(br 89
(br 132
(br 93 (k 5 11 0x14522c9b48c23559a68ea679235897a7f09e33cbd3fc6c296663a93267abc97) (k 7 15 0xa52f4a68ea4396e5e9fc4392aab15634e7b22c9b48c66a7a5ec6cab438831fcee46d2e46d6eb117a22a429fd56890938b690cced64cf3624333bd93324b474451d485274d97b2de9b918b749556484a3a43254f466a424d19a909c636cf1434d8bd33e371f))
(br 136
(br 137 (k 5 12 0x992d4bb33c4dd794c5253f8ee18d5e43961514af49535c38ad5e525be8bb5e4ad4c65b33) (br 161 (k 5 10 0x992e6d1afa96ccd4116e4b9344c8cd28d5999a833720cb5) (br 169 (k 5 10 0x35c2d312244cac44564a455395f666a096a7f2164d8fa459329710e46a9a529324dabc26616b7) (k 7 15 0x20c8fa5e93c9451e4b8b2d54109c9fcab11c772bc87abaf62d2a0d2525a38cd4543faed479fccc54ab20f2aac94e1b5acb94b33264b5858a3a6f0bc587f266871278599eb72655624a398fa5a9fc975ddcc51e4a4bef6c3abeab98755d159b9454de4e2d67e2c44359a429258a9fcab8fe7717b224b592a6e41889a4a1a8724aaf11549d633199dac928af22a7f16ed65af36c58874588b0fa7f2bd7763))))
(br 100
(k 7 15 0x58a5e438b715484356929e9753554d5a56186a72a8a62144b75652d28cd590ccc3493d57897669222451d0ea7b0b6852dd391234148490b54c20b71b2acbb1b8ab0fe4bc6c6319e99dad6319e8fc8c318bdaac2c5792ebb29c949c93da088510b0b25f1f12e42aee4a33cbb47e3a16f0b1ec892ee427d1559697aa6a7a2f4a54f62a0b53d2f43992e429f64a2ee3a99)
(br 84 (k 0 0 0x0) (br 144 (br 90 (k 3 4 0x4e47349cbb) (br 76 (k 6 15 0x1274549ea2a529cca317a7922448d36528f251b3c51adc23b0b46c571ad629eaa23a8b144a2a8fa5c0b52e528e63eaec1ec87529aaaf) (br 69 (k 6 15 0x4547e248e26928cad0d24dac4a51ec294796a9463350b244f62bb3cab11a5599e7714921699a26691e5aa2c51533cf651a1c6a90e97) (k 6 13 0x1593549c875a68895a4a214eb215a3895ebb9686149dab3305195b592b37d50562a6a6a5e83cc2d634cc1e6b2616a846ac54d4d4bd16cd51565b97a6aac6531bc94559774d6162f63e3a93a5d9127d)))) (br 142 (k 1 1 0x125) (br 134 (k 2 3 0x14156539) (k 5 15 0x3694689a2c5e9573306d2ac69234fe1686e3b8962a92e5b8e611b2d2f50f25))))))))
(br 108
(k 6 10 0x25a8b91746adc46d0b4b56e991328b916b111752917589414b4b14caec4c8794bd4a2651758c250d1216a946b5)
(br 132
(k 7 12 0x13644af4ab2bcb515690adc5ba2a5196a931334f51b3f92e234975e9154f56e45c8f55aec484cd28f1a44461bc8a52f4bbc45120db4b28ccd8a899294bd9eb3c5d94666845cfe3ca6c8328d9e22d56096358f642906cf3b8bd2ed2e1063bb3d172656eb1)
(br 136
(br 90 (k 3 6 0x11e51b3c932dc99) (br 69 (k 4 6 0x44af44c8e6528eeb10ee5192ecd) (br 76 (k 5 10 0x85a5e9cd2458e44163335ae937b162669cc8944cbdb223991325) (br 139 (k 4 7 0x9baa6bfd5411562b3947312aac1a8e99c4d25) (k 6 15 0x668f2bca42a6d94894e5154d52d43444962335130e479224a93095b2acbb1bc942ad6e6690d6797ac2af244e6233e4a496d67d0794bcb131ebb308fb41)))))
(br 84 (k 0 0 0x0) (br 144 (br 90 (k 1 1 0x99) (br 69 (k 5 8 0x112a5132448ee4992ebd05a2f6623b8aa528e6b10b14c8ee5191e559aacd) (br 62 (k 5 8 0x4991a7f25c274d2a48f24cadc498ee4883c984ac91b153f9124baf4cd) (k 7 14 0x524594e4790ab589aa26d7b2509b24cab122b72bc771aa8f30ccc17c772dc4dbf898a5a615ce6e46d064ce2617b392267a928ab2ec9b4f4524e417b655351f9ccc52517a14cf4499765792e895648b171121128ad566e3343999ab14548941866ac54d454e22c5158986926caf31a578b44115458b3444d0b58d164a2ec552dc52af4b11046a96255b346ad167a99)))) (k 3 5 0x610c325434929148b)))))))
(br 86
(br 108
(br 134
(k 5 11 0x88adcbb11ab5098c253342c8b45d6e48531445175d96ad508b60d33177175b8a32dd9eb1)
(br 136 (br 152 (k 5 12 0x12f14d84916a096a9bd2cb3dccb3dac4bd6e5ad4c2a74b2c56e45ccc38a6e4e96b13) (k 7 12 0x4e4b52cea19215363e5ad09aa9c4499675791f5d96a892be4b555679555e8bd4495556d13e0964a2ab2a691a51559536d296aaba92722136dd492d48509213552c893295552bc85aecb544e7450d675e9624bcb14856e5d95d50493a5eb5426ab91242ac96d2d54655627850bd908f24b6b22646f2f48b425625188b54ca6a827959c5b99e5ec841fe5ab128edb79)) (br 138 (k 6 12 0x1672124594a22c714caec6aa824854a50532b703b917172656e2429ba6cb728d9eb104de9eb5a67554f642424695882a5659b8b484e64d522f215e4bce5490d6662bd) (br 150 (k 6 11 0x14157916589172bc8b5b96b4b13646d3f58d0b44cfe4787b24c8f22d6e2dd5ebb0be163452552f45a1653e2622f4b42d6e97) (br 152 (k 5 9 0xb12948d2f46a97b4d26f412aa5557a2f51a11699d9555588b2e75ad4f5aa144792d69a536b321) (br 156 (k 5 9 0x55565133412948baf4b1165506ab791633d29f49) (br 158 (k 6 11 0x504b12f4295760fb412956e0e2bb2ddaa21252adc4d94684b3d622cb7d69429644651aab2d54b15e83eb556b21) (k 7 15 0x10bbe8cf2f29913299af4c8b4ace96b4cd7a52dc6aa2e267b0252d56ca19ed491a44897d3d335ed56b257c97a7f55a68bca137d17ad0d54a52b228aead562499d954da4c8446d27aa9590b74c99e5ed5642b114da4a44296aaae9552ab2150f2219e8bc84b226e5aa64cf57c5893252db6f22caaf8a5a6c869341))))))))
(br 84 (k 6 11 0x67de4614f45e922892821b96abb4545b849936616790d8585b96a615d857946cf204932344b95e48af5121665d936cf2049319a991165d99e85add3a56d253352f28e2b11) (br 132 (k 7 15 0x11f4945d8cd679278d22240a83152ae3ba3e5ecf433c2f4932bd7666ccc5ecf51f9083ca94468f2bd25e5ab56622352f354e222abd28cb5296bb057a59aacf88a2449912061a5a4f2127a399e4a367a442ad173f8bb26c4b9a4915e8ab668bd1ec5ea22ab598bd3783cafa3291abd1464cb34ee46c5f5251de928f94b8897a9b14a4690abb17a8890aa30ee42a22ab6788fa642ee3e9ec5c88b3d6eb1) (br 76 (br 136 (br 146 (k 5 8 0x90a6e97959525624b47947d9b0b1629799b3316313) (br 170 (k 5 9 0x11f2168ad9c4896a5591e498ee4ba2c2c505bcb2ac3aba8b96ab7) (k 7 15 0x2f6dc9c5c16a5590e2312b2731628ace4b5ace45a2422ca1a3ecd22666b58d3aaf67a0d244e91222a44ccd5da4e744e88b4494559cb358e44a49621ca2b8524e5752d389159b93969c732250649c54d9b154869379))) (k 6 11 0x1474cd3dbea8282d24a593550616336669ecb45b99e599363bc7c29269064552456e931364b922bd)) (br 144 (k 7 14 0x5649d1e4890ab2f64a99882c7c559131124c44922bd458348e652aeccd8b8ab25c4baf44bb34de25c22c894bb343faccee24a3f906559466f1110fd531dcdf410a32ad1137ccc4e52545536559761bc5c9884e91b7924b5f44429a48772c88d9c89b2948d3c9859e33c28ccd052723cc5c49a2d6eb1) (k 7 11 0x23e99a4abca2482a4a889310decf20a8ae6512b123e5552513392cc492a224512e5ba2d636919e9992545442d5392a2e2de671158d64998cd929164ccca91a5e92d6aa6b2505ecccc217b333788a9fcb745c45634916e5a892d255923e429e467a2e45c9fde4f25b525b48cfa4c45634122a414b7566668692d5a559928669765b89b22c5c6a4b7999843f92e8b13386945b6d062339))))))
(br 136
(br 134 (k 6 13 0x5b9496a8a3335930b28255e66b109b25d9258aec5059258d942833358d4499933b5abe9bb3c99a5f1f13a4888733c5493abb58d8c19ac98593a58d4c99962a8a3f43) (br 152 (k 5 7 0x58c551f0b1458b19296f3326650465425634326713) (br 146 (br 137 (k 4 8 0x14dbfb0eabccd5f4fd47) (br 169 (k 4 5 0x2649d354b717aaf912b1) (br 177 (k 3 3 0x16b22c4c962bb) (k 7 15 0x96959aaa822b37bb9d1d8f5fd6714796aaa90a9aa4a82a2d7d8728a90d5c5ce8eb3b0f2f3071f12290aae1f48964e8a5ac9cab87b292a2a9b0b08e5a912ab2eee65154d968cd2c5592f65597773a38d52c66f33)))) (k 5 10 0x18d53752be905a89173313397dac8fa4f5d14799aa709))))
(br 132 (k 7 15 0x26caba4c8c4699a5bccd6551d3d3064296e4d24699a8e9e8abb29dcbd16b26cab92a1a2ae4e8e8a495f0d494ab918894c49ec949eaf636cf0208eeb128251aa692578895ec549ca622f47b99973556865054348d364cd4329b555a547506371f14947e5ea7a6e11f491124cabc3f91f1f162bd999490fe4bc7cbdb183fa1491af636bb) (br 144 (k 7 14 0xea3c93496a93412d4468f21ac9459176859f4928b6505258f8bb3e96a9506ac7d2d9284d2671f4b4658689d4744b96ec29aa64c7c3489264cb44d4a84b5364e9c57ab127219a619296a47c28c94353e82cb233342d232988f2e8b5518691dcbd1ed5928d6289125505332d616678b728d62910552464a3e92a1a44d922bd17a9ea248fa556299) (br 84 (k 7 14 0xde4beac5b88c8d8fc51e057324a8692f571567710e519223b96e22a145da371f0679c54147c38aecb192849d9e5d96325328752ecb14aa2a82959504911f4b5868cf4cd514f4b547d1511f1dc9737ac662c9) (br 76 (k 4 8 0x20b610bb8ea0a8ad448e9849124a8a92b41) (br 72 (k 5 8 0x46c5264acf5044b59f1d4344b53349d419294186c2c08b31929313092745a82b1) (br 68 (k 6 9 0x20a5aa4ac09c492a2b5129e8f851a26cf47e4a495338aa1b312628a84297b319287f1dc9745864c953322e72b1) (k 7 14 0x1412929cc151d2b2476723c9391e49a1c4b3250691de92aca7296c340c269a49058f93942869aca540fb49504b14a96a2de624f57908ed252a5ad444696a6112b41095678b55dcc428c8d11a9b3892ab192847d625ec944c6662c64a958a9491c45dcc4b52c60a254b55a44696a4ad858156492ab2b125e4767aacd048a9625dcc61ac9)))))))))))
(br 92
(br 143
(br 134 (br 91 (k 6 12 0x1335ed5b15b358974b1673b0b39ca970b10b4788e599068e8ce1d12340d164ce76859232b71520ab3a79dd7329a488ee0f49540e9659894d0d2f9da173d1059092545e52849b2ad) (br 87 (k 5 8 0x28d2f0b39eae62d5363655ad512e9313d6a946b1) (br 71 (k 6 9 0x1872f09b22593252b49327ab9a9e4d92156a944994b2ed0ba690b2eca20de9b254a32ccea29f0b31a0ad5) (k 7 14 0x12e0d6975d89749d664985e1bcc322e92986974d93954512d5216b984dc247d30d2e26e2e1869716a6192e9b2b84dc54cd25cce1369737a8ca0a42115418d69726ca358a0a4091725d2625c4ba4ca326daa61ab43f8a358894ac54d4747592897498932cc30e72a4a4aa093b84a42976a8859fc3fb545992f251ed9277)))) (br 87 (k 6 9 0x28cb545c4c64a5aa668bb548aa42475054552164a6423ca34da16bd1aa9794648c9756d1548532b1) (k 7 14 0x8b26c30c9b479668192168d7b40cb3ab882d5ece572726ca6230e2a948d590cdc4db26a194717136418c6458cd5189b2ec334799c0b3aba3cae0db6722c8f08f1eece83338a38b9bc518a319d161b536598518f656936c326498b544e8cec9479dc40d2d9292d52e3a4bd25a8a2a46e62264b4c9458912a324b159c9391871b162859865ea6aa68b3259087d30d2f2b5b297)))
(br 146
(br 137 (br 144 (k 6 15 0x4d57d4b42b659a64a32b5624f5aa618c34e98751e168a8fca6a628a96696eac2b562649864cd3d42ca3c55aa1aaa19a9650f) (br 152 (k 6 10 0x26a850b18daa287ca49cd1c51d63331338ea5e6188528d6256a742c50a619564795a51daabb045589862857a2f59221c7751dab15) (k 7 14 0x5da2a8751c671dc8aa3c972ce8baae5a826d354e99a8e95ab123b613128598622eb13263a71b495d59d5745eaa48d3d1559dc550b96ce45844bae2c915abd308c928e43af4e22250b48851b0a28a1c4399c59957439dcada734726691a2aa3a06af2728da0697589035362f29))) (br 89 (k 6 10 0xbb1212862a9986f85b5428c85438892166e214873b88528d2e93ac44551d47aac50a5a215093b885d3c5e2c52942ee6b7) (br 77 (k 5 11 0x58992bb1216a921a0a9a49986558752749564c54126ad58ca421d465364333) (br 71 (k 5 8 0xc322a5da16d512da7912c910ba78ef1d0ab8a93a49aa2ada6743) (k 6 15 0x22c7b056adc9745d278aced5156d3329e579aa6196e53cc34289fab68aac4c930d33474d542c6492e9d3b8588ea8544851976b1162ab30cd52bd5b37)))))
(br 137
(br 144
(br 141 (k 4 6 0x23c3f99c77176871624e9763e98697) (br 106 (k 6 15 0x22c991bcfe9b0a3a2c6f264fe9991e35a8c99abcc30ee578b328d0f0b2962967228d332bcc38ab648a90e455363b94f4cc9959891c5d5eb106bab966298f626d0e264de27b2d3651e26f3345d5ebb) (k 7 15 0x9ddacaca9aaad5c436b230cfa25e2ea301da2ea33f95e49034986994b8de3b83ea8d0e5794c2757a9d9170ec7d519745292e4c99c4c97a619c452962649815253b4c9867b0c38a9b24e8bb2753225c8751e169aa3c42e5a6c97a264bd2c4ee265174b95ead)))
(br 134 (k 7 13 0x3f95f3725d171332bd1725d6225d496193b52ce4588a54ea166cd5c85d342250e338ae5792e6250b262c92944bb0d1f2f1024c54a207295654922e99ce52f5889ca5e8ba66b16cab41169995e8bac5716c8a125e99a2e57ac6724ecaf59c2894261b648bac445a6661c5662d5) (br 130 (k 7 15 0xb0b542bab295f432cc91a5e8ba669ad5428d2e57a366ade56228cd50b35887540cf6e22ae5ad1c2cd633d1764bad251987151aa8db66c3391b2b0851a1c4399c28966439dc6ca5caf5892325d234911b588b18ab244b851d843f923aba662cd46b15c6722bc97568872bc972cca3176c4a868f9786755c772665aa1c61a5e37291164e6768784b9c49d569762ee9a30cb5978bb22e56ac5ab31) (br 148 (br 138 (br 152 (k 2 2 0x4cd1b) (k 7 15 0x2ba99a3a1891b2b4615e94f2f5324dd4721c975294340c7751c9761881264a52bca2132bd38d849989cd85462665e50ca1d852f56a36b114f30e5ea689929ecaa8e735115a8d9332bd1b58aa3491618d8a1ac2d0a36816454779)) (k 5 8 0x2c2bcce4163614f566a1a632f0873aa1e6692f1b)) (br 152 (k 6 11 0x1b21e54958a5ea30a330c9b6c976d50bb4392f1b14a195aa0fe43a8cad0fe47976d561d79458bba8ed54e4ad46e6625e6acdc7725d8715) (br 100 (k 5 8 0x22eb14cc9d2730b14258c54475339cd445462b2d) (k 7 14 0x4d4288ad58d64a10a16a8a1b56925263697c743649d2ec1d533495086ccf46c976a140850a16d2966a1cf459a878512e919694ca377958899a7b6952ca5c2ec215a1fc8f51a2d791847d1553f95551961bca649baeea3ccc58b0e2b3913d48e5e48d3524697c767351161858a33551b6c95909b92e3edeed65aed26cb2a21c974de9e205512c49761ce62b2d)))))))
(br 77 (k 7 13 0x2744a9175292e43c54d926e3ba2e4bb0c52966b389baae8b8ee279fc97a1ac45345d61a0a2ec935295b2b62673725d17274ff430f21ea0b751b36b13756cd94ce875758ab44c4a151a423c917359172670922e4b50e3b92e8b0ee579bd622c5124989ca3d930935a8de8bd5c9690b6b5d92340c5aced335cd2724f670a145a125a987370ee9395e4bd0db2d5) (br 89 (k 6 12 0x12725c872ac4f54f5d915448871bca7a847724297589332d52185b542b8de5787b22d0b438ee4ba8c24562d181a52da789d1e4913bac5a35dc4eaa2388b198a1516454fa27a284913bac612b7) (br 155 (br 59 (k 6 13 0x1090ba2dc9730ce22dcaf16e8125cab16e4bb0d0a47d0c4256e619934d192588a0c544e9ed315bce44098612f432833958ab42bc9756d623f9129e90306bc1916add2db230cb532616d5) (br 53 (k 6 10 0x13d1ec5b9764b95e85116a322457ab4458c261973274d942cbb298b74bcd59e8c9448c32ad29294012a55a8f) (k 7 12 0x12f106b735456e722de9a484d96a92320d0b97cf4ad8af1b2b7418a32bcb7b98bc3251e23c976aa243488f428ab6c88f1795ead09730caf6a8d5a786ca3caf568d942cad15a835b91c3552e33986518ad5790e4cc571fd0b12e56b656e27499dec99d2cd916cab2828e9b26a9930b2ed1e531464390b5b94310b9796e6ad3c85a973d1928910a6cab51e5f))) (k 7 14 0x25c85909a6adca3105294c94bace2acc94389342d6f2f2968192f85850aa298d5e67392664992f4cd2385976d51164098645daa518de2673d1ac7f3646c94d732b4a68b6ada4d6e5fd5e2b42ae7aa795ad908b5b94a61a9e5195a9d09d56a9e931335464e3392e894788b30c49916b70fea323ad51864b89d24d6e4155a6aa3cef43)))))))
(br 134
(br 80
(br 86 (k 7 15 0x8aa66b29ab4922a9ea66c4ce55927223430b54b1998b1234d512eb3458d53e89ca92acac54d15958b564a5ac84a90334d252d245dd671a0d254ccc451523cb12ac9856b22d17b2892aec8f916b319ea5926b544913334a3484510f240adc932ad3a33d0b47c2ae929cccc55a2cacc951758c444e52f5657d5893d454894089ca5f1522eb152915294613825194b3da6c2422eb76a90926d62d9) (br 132 (k 5 9 0xac912b12a54d0875899ea3294678414f477588963d8cf35956b7) (br 90 (k 4 8 0x19e5293e43c44712a4a3) (br 136 (br 146 (k 5 9 0x5890a8fdcca9185589dc890ee4b91f9396f6126e9b) (k 6 15 0xbb25c1dc87b98d6988871f88a459392ec98c9ca6224a94288749daa21c775196f330429aa611f4ee4594347ec25653741)) (k 6 9 0x266a0b543b90e4ba8c92adc4cd6225e3e8587721c9710e8b51858c946790e7d5bb24a919e4b8fa13729c943c8a73310e4ba2c859f5aa2748accc58c956f21)))))
(br 77
(br 86 (k 6 14 0x8b87711684a5d6640c935d89745d6555c8ba871f0d32d0c49cab245e521b4723cc4455c2b50c7b30a12605454248a619dd9e4fac44a5054459e6a93ea903bccc1bdab091f59e234932ad6ad9) (br 106 (k 5 9 0x1575ac8f5d9128ab241dd2721cde21c6f8489721ca62949522516b1097588bb47e228496aa9) (k 6 15 0x8990e5ab24912a49d0a1a5a71588fa22c7d449224e83d95d2721d4a5a8872bc97548a52749147c44548af9b8b14b511438ee455091bc7d254a94ba8c85)))
(br 89
(br 100 (br 91 (k 6 9 0x162911334a89558899ac522531524692223e2dd3d3d4a8ca8b099ac676818588ff3b8f99f0912a4f891234a915c6b858952359e7d) (k 7 13 0x21c9719e770bc5899e6526e1bcb14386a4ba249b90e1b47d4b94c21c772266625e4a45a825d121256ae4391f9b921245315864e4545da2a85abc5b1a442d2f1f97854a0a43a4289b3c4592f1f12e3ca6e89c2cbb88a3c2244bc0c5b2bd3d5d8af16d1113eb1226664ec2252ebb8f8a92c493a94898a890a5caf85b542830b8fa86494b54248b09e6e2c46b1fcee22d0e14c770ee6f4252ea3)) (br 84 (k 7 12 0xad28ca52aca08e298922b71aa4dc775192e206829dc244ef310bc2734126904955b8c2b10cd16e43a8d3d6791210ed528c970eeb75888f2b577090d52acde1c53111f67d85165a89d3e845b3c9d2c4b5328b71625b9945e29437a1c8d25cab14ad52c51211242946cf25c8d2dd5b11) (br 88 (br 132 (k 6 10 0x651c495225850694b8ee1ed3e40d5667ab4439314f95a4a9214bb549b93727e3e428ee4393b4ba8c5ed6b1ae9e2448d27cee9e846d3d3d4a8950ec7b22c6b33d5ab7) (br 136 (k 6 13 0x1c451a24ad11a42d1f3ca529689396f433543b4b666565294b482a5b33ae94c94867a73430ecd54b6666114985a3e94887999bcb09122dd5a8b0d550e92596b22b67341) (br 144 (k 5 9 0x775252547d2d13334cbc438794b94a4fb544ba8c9693d1dcad459391e64ab7) (k 7 15 0xd54bc4594697a24791aa8ec94928f37924a96a9f590ad9992ea7a5e15c134891a6ae388913d9dc870ad818e28aa5c4ba6e8fa8e4a04bd5e9e9ba3e8b0dc9388b56e66a7d0c4550347ca7255bca492a5e26e1169797ab44153d5852f1a516b72e6b0a9e4bd5a22aad66c965208aa67434952f56ca44d3caf2ac9ab410249a55a2d96e4ed2551889cee664b4a34153398a8b39)))) (k 5 8 0x12156a9497ab2d5057c9c875284bab49d5589d5ba1291))))
(br 108
(k 7 11 0x44c122d59b8d5479215c4918fadc90a62b8921146b234ad447a26485718faec45c8b5b9214c4711456a5dca428d214bd6a5d937478b7354cf8f8b522cbb234ab89c44519174ba1245c8b11685c7d6e22e99c4d76b1)
(br 84
(k 6 11 0x828d2669034130271102ac99b61244499764e9124b90544c89cccb528d9f1117623d1394cc48f91e449aa8a88f5d99f09)
(br 88
(br 137
(k 5 10 0x22a91ca492c8445d3a4491a27f2545d2e41894c5d46cf1178889742a06bb0ce2b8de3ba2ec3)
(br 143 (k 5 8 0x4952f22493a4256e5e92ca4a092128e5339185528c3ad87767c441de7656d23948bb8b99f09) (br 155 (br 53 (k 3 4 0x16e6940c4b99e77) (br 47 (k 4 5 0x42c8b16e618c3679dcbb) (br 59 (br 103 (br 97 (k 0 0 0x0) (k 5 15 0x12e4090a448764a91aab42c4313a429ec8492c831ccb7)) (k 4 6 0x42c7b12c6912e44a2acd0fec3)) (k 4 9 0x528963998648a14310f6859a48597703)))) (k 4 7 0x25284a7c9708b38b1eb716ec316eada76cf))))
(k 6 10 0xa28293a49896a24a58590b2bc7f8fb0c208f2b513a85926b70b72d63e1a45d2355928647a948bb551309)))))))
(br 136 (br 146 (k 7 14 0x1434fc6aa1627cb5b490bc89035746bbe943aa90b2ed5196d5da7155abb4e4715d4c6ae87151afad290a7e96a5c43ace2628711f0a40d3f4b881a7e9759d5b8727e999552b70e11ab114d44b25912d70b47) (k 7 12 0x611623494a992444ba2c9d8be1223f90f33574654585ea24c92a56b3113257eba2a4c998aaa7d0cf42c296c2a4de5874c854977976a48b19a5dd849bd2666137555856aa10ab4884ba6e3bac4a12a51613b2933c90c2caba8e4b9235d4c8669532d1225493245cdc45d1c41672ae99a549de661ec99234ab27d6aad)) (br 144 (k 7 14 0x19347d1e16b390bab93e55cf72528c8f99f1b12a2362ad515946d3212e5e96a99928e225cc9264cf518bd264a54dc9756828c7b3fc543b86b43c2c28d329296a66b3c3b99e9d6aa8499856ccdaa518ab92ead1c443b54a3928399dc236731e5424492a872d6ab9468da5c914c87b0eea3142388f651a1c56a5d16b1) (br 148 (k 7 15 0x5aa1f4792b3ca5132518994cd492670556a7a4cd5d46e628e8459460e27b2253e7711da733c12b592a6ae8709ea14692f50f87081d5da7568e211c614c93151a5c8aa66abaaa55e1f4792ac42d67a988870af2f50f670e2989dc58a3a2bd5787aab47132429464aa5e4ac9) (k 7 14 0x11d10e9795a4ba2c566ae23b4e678a8d5d0e21f0e4b955a3c950527a33cb15ae9216246c5567aa28710f672ae7721e9caab47139859625da5e4a11d4ca852518492ac451c975092b590a39cd462a33d51244b1829331f42c6aec38bb4552ea3c948ead662c9))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, false), (98, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2.main
