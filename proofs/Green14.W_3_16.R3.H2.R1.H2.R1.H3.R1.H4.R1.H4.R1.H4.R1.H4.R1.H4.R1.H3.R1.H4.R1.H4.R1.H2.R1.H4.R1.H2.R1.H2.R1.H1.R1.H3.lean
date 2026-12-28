import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x40060000000000000000000000000000, 0x124bff82400000000000000000000000000) ∧
    ClosedState 115 238 (0x401000080060000000000000000000000000000, 0x800207ff80204000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060010000000000000000000000000, 0x100007ff80000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 103
(br 142
(br 104
(br 88
(k 6 13 0x5d96d44b523479585215044953ba0a429917d57a8281a5a25aa0abcc35589d91655abd6b3917d2d64693a0e87a822d45d2548d9688781d644dd7912e5be163f09)
(br 76
(k 6 12 0x9b5b94e4e93e6192f1271f5995f1914b89a4e244af50606ab276b2a3e57c8c2cd4725ca72acc5818d22ac9757a3f0f)
(br 52
(k 7 15 0x1462552eb727c2455651b2cc70951c84ac68951c49ab289520cea62abc7d25a23eaf4a98e146ab62a24518fe4f91663a345e5252f251cc512485414dc8199616cc525ac94b0893152a910baa38de5bb5c96a82afa484f8e2a492246c4c794bc1c6a232a54a396ea315132d66321e52184ad43e8519564d494989f51a2d48d62512c1)
(br 70
(br 132 (k 2 2 0x24d1f) (br 68 (k 3 4 0x156c12cc564fab5) (br 44 (k 3 5 0x32c7930c9d0f2b5) (br 164 (k 4 8 0x32615047105291144390c12696a1cd2a79) (br 188 (k 2 2 0x24479) (br 140 (br 60 (k 3 7 0xc1274b3674b51f495) (k 5 15 0x17108aca2693aa0872912d45aa541cb04609c459944308e22882429)) (k 2 3 0xc8cb565)))))))
(br 40 (k 5 10 0x1753aaf28c55acc24a7212e87a5aaf448f251a543e92a1644952490a25091e4eab50975796ac1) (br 34 (k 5 9 0x12d4644e884a329c9d56a3921e1ae84d2d235a8b58ce24465229692f1e4a35a9837110e35a4341) (br 28 (k 6 10 0x4652d1944498a609e456459425223c91958539424fab50955796e5998a16e59c6479489822cd1225c9f273131267915e3ea732f4856a75) (br 22 (k 5 7 0x2c852328f3890ea3e9822d4c13c919164794ed644ecf243a4341) (br 16 (k 5 9 0x504488e2608b3191194e44189a1290ad496842556aca44c13163205319564594256a5d) (br 160 (k 4 7 0x1242d5262449d25487819e459) (br 196 (k 5 8 0x93caac9721291ad4aca92848f30f1033c8b2254131927284891a74aea463371) (k 7 15 0x87a5b49665511493aaf2b2849256a21e4fa6284ac8d8f5a97d4ec645f53548d3b3914709112207313aa92244521d6728485aa24411647a244753043a966322325aa469315687c0cf20b23ca44b52565a464cb089328b28cabd2d04881a5a794e5091642b5910fa4a5a918798ca12126819e52d0f30916a60c66b3a1))))))))))))
(br 88
(br 74 (k 5 11 0x8fa829b825a8e5bc7d1b16f0392ca53925a9dc849d) (br 98 (k 6 12 0x113592dc89a862ae0e93a3779615612062ded248da151c5d448b0cb4af15f03ac8b54b503564b79ccc498a824cb0497a4e81a361befaac8ba5bca457a3624b4b5ec7b0f29b8fa7709) (k 7 15 0x5acdd5b16a7100a9c8d294b224691329cbd235138514748ed2cc8bf1bf239c8ab13b52923578a548ad5136d2069d89d95e34922894a5595aa82352da4696db496d48e725b6b2948891a4c35046a411369c8d29490f48d2d174bd235124d0e21545d2349dc29234d5394a559268b55046a59044a6b69565399886f2374720759948516963da764dc7caf84c94b7)))
(br 132
(k 6 10 0x69235191222d4526a2891e4d22eb144895117e915ac949285b96a91605515058a90a64ceb0a23f51184cea4585448894c8faa5)
(br 144
(k 5 9 0x44d474dd414bd0749c524ea4cb142d4a74cd594498b31)
(br 96
(br 140
(br 56 (k 6 11 0x5e91a92d444d184989d492e842d5233a8c2a89a15454a5ed04a1a7699a6e9397a978b58fca44cd4a5e95e51) (br 67 (k 5 8 0x1d4529327d14a4b9365794e950832fd4e8915ec5) (br 155 (k 4 6 0x10f49caea671f133a394b1312a5fa5e89a7723) (br 199 (k 5 11 0x27693a0ea725c9b29432d4a4d95e5396e950832f54e469324d94a57c4c5396ebf17e45) (br 74 (k 0 0 0x0) (br 23 (k 5 10 0x1225b26585494342919d5514a4612d9f42c97a4d0b64884596c7747d32c5) (k 7 15 0x395052914489a06992f4a515d4cc99b684ca0c8797c99c4c36a9cfa35e4a11f3aa2451294bd0e9a54a48914875224bd1a89294e7d209291d492a24511b444a34bd2685a9413e9d4512cac2a94992c85196e579567514489a658a5b)))))))
(br 152 (br 98 (k 4 6 0x1226915e558b54b4d289146578e45d) (br 56 (k 4 8 0x1d459184391e5512240dc6b87a3729) (br 44 (k 5 11 0x5a8ba34a82268b5a8923591e40fadaa4ab51e4ea2287d0f4ba1c8d289) (br 38 (k 3 5 0x1b51465654e894a4bd) (k 6 15 0xb599544616d452ad23491ba0ca47906a296b54cd4f57525ac84f1ed1a2d48d2287d234ba5e8daa5a579d45d234724dd23664d22f65289))))) (k 5 8 0xacc95610c5e344d6852a43d8b491373898a18b0f14b5aa1e5fc7c5fc6e4b29)))
(k 6 10 0x911e48917a5996e55b1448a94b294ab514a6115e105915c4795e9472956a7112a254590a2209f54a275295e98b41))))))
(br 148
(br 129
(br 107 (k 7 12 0xb52f4c523e5244fa9d258c93d255254368252d5b282bfa7e93c6d7e245419689892e8b16c52d1fb59ae1ea923e28cb2d2d3d8c90da091b47e5a52c6b2b36b1ed5b8788b56c9fa4f1b21aa55fb04a389ecfd3b15f458c93d2564e9685adb3aba4f1b5f8bf57e4a8687b2f4a094a5396a5997b4b49e1f01) (br 87 (k 5 11 0xa3a6697c3cb547cd346432e1ea0a3e1acab8cc9c58a328fd14a09a64f6333b) (br 82 (k 7 13 0x5054716b5893f4cd530f47c69c6d190afc6e821bda347e332723218258c3d1b47d1998ddca085b2c4a9878aec3e4e8f85fabf278dd8c2bb7768e32968549830f46cd346663591415490f46e024f54347d634525a6989ed04d38695927b2751e333b) (k 6 13 0x34ac896aa0a9a9eabb0f25e69a831b46487a828ca5a57ca4a630f10e4a97e5967b191331f48846932913ec9c2a6028c9334652d5064e3ed144664e92a1b3b))))
(br 135
(br 132 (br 101 (k 6 10 0x28c790e2a08c248a9428d525ac045498a80944809222454a6297452a241ae961ae7a0f2b52bcba29d4681) (k 7 15 0xb521ab1314409325898a85162628b13150a2317e629625a8c43b8fc21562569024d09b5897e6198a5b1524bb26a59be4f50a69089529ba5698a409524f5329310abc8b335d79499124f4b5b093d6e98a2149386d9452c915694a29a9bcc4912ce48a34a5549024f53216b253153d2b50d58c7c202baab3570fc6758858d6e7a4cd46af)) (br 88 (k 6 9 0x4950d28e2398f1f15eb3a02ada7a47d4b4513630c9b8f9572450a11a5aa44a09529b5e95d214a925c33c8d3357cc4be90d969534bc67578c55e89b52e3f27) (br 128 (k 7 15 0x2f259a1a932c6cb4b4bd0a5498a0a96924288d30c9b658a22d4c12e8a9224c13483c8ba51b2d02244a526d7b310a398abc24c852f52fa599651d2f17ab396655d2f160853cd2ca3ab26b254bfbd95d4bd9561ee624cbda98df576b64c53d56e47270df1bc89529ba30c9b294af548af4c96532c894c583450995989297535294895f95e5acc3494a72bd82156969dcaf5a8872fd7ad7) (br 96 (k 7 12 0x24cbd5de962fd5246d2ed72bcb0aceada929ba7a5295f59165224cb8ca4a9ed144f52f5495b46d2e504c34bc30d96ad935a494f8917a2e96a5287429692659ae9731091d06ae22ca72ad5b3395b4ccf615e52ad413e9691b0d414cd9652e5f27) (br 84 (k 7 15 0xa71220fb194353d52b2a47cbd2ce86a5e9ed8f02d725e43abc97919102b2a9a52cf5225253db8881186999be48a96c24f537a0c9c605b1194895847d254ad15a3ecf45e9af25488c335d03590ca9691ad08dd4f6e2a0d14ca93d22885a6897b0c91a44d724caf468dd464792d457a34ba18a9347ccb2bd02089aea6b370b5505969b9f45f92e5796a7116a5995edd528529e54146444a345f8f251ad57b31) (k 4 6 0x16a6297ad7514529ba6297b27))))))
(br 143
(br 140 (k 6 10 0x61aba6fc9c48ac33b13d65a6e6ecc437e63451274c6ba2bcbd2956a2ae48ace9792aa52f586c1069d2d1b4fe765468a2969bb22913064e99) (k 7 15 0x24f2d4ed23264dd34c9398652ac452962584a524a65cc4b15cd7eb4891204b19682b586b1295ba6993290830ca55ad2c65cb5831b24a86a7a23461484911e55a2e902242ad6e82fe626ea1a895298a296b52349bafd23171348612bd4a40b7552322dd5d4ad4950d4f5214c8d3089c2af29ea1b9117c288bf4694b5ac94436477f2baa694b9286962a7a56cdd6309))
(br 147
(br 141 (k 7 15 0x63d474ec34cf462975592029ecbc952c498a7e9ea8ebf2e6a7a8214a61982bf506935f14156d43808bf564b1988cb4ee7b230b59e95fa798a4bd3da4a872d0a526d52448854c9314ee1258b7424489529ba5e81865b2fd16bda7fbb14e8763d792cd5224ccb2f58216a5ba4c692f53319) (k 7 13 0x15b2b3434f54f1be25591564a0cf4bf499013482fd8652936a9305962ce954f55e52cbf5ec643890244a329089b1bcc7609571953213696a775758c3450557296a3a775b4de02628abced4d51d3f53e1a29a65d2cbf2c66309))
(br 151 (k 6 11 0x4f4d32933b05eaa56a458d2398fa14ebf374d343cc431cb15a9ba09652aa4b15fb0c8c919a591a4653d96833a7ea93057ed7) (br 141 (br 107 (k 6 9 0x13f27caba8e7728f49296bd0b5d2eaea7a8e4fd471e4895eafc4fcbf1a6ae2b33ba48872fd7a4f4bd4ed49a3c648ca02405434869f2d) (br 163 (k 6 10 0x244faa198b3b0c550d524ca424ed2d58923162b5609595153d2fe32c32c24847d316b6375419ea9f09) (br 171 (k 5 8 0x186974ec8534c9eaea9dd7430e629de94acb225ed815267a90898dc549a58bf6b4b9cf6bb4f) (br 175 (k 5 9 0xbb963315644c51949696accecae94b4f1625f8b12fe7ec326309) (br 187 (k 4 8 0xa530c50591a796290b74d327719) (k 6 15 0xc5add9f61cc7c7937315650930d232e65b98e5f5875c57b59521cbcec9faf6c893130d0912f3bc38b14258e61d975ad4e1633126c58aca65c256f4f0424bd91e1e9f7f)))))) (k 7 12 0x1ce9eaf29e9db0c4eca598f4f4fc57a77378098a34d331974b2764295eb12ae65afe6221c9d8d24295eb12fe4b090d5ad6add3eae999016989dd5cc332292d04d39f9bf0d1579b9be143aca7f5718f8137d861bf3b4f55e2fd3d2834737e8a4de6319)))))))
(br 154
(br 145 (br 132 (k 7 13 0xb109d3e95a11a54eb4b52975344835554429345b136af2b563315e41f50211b1321cbf549322623eace47a04892655a21e8729f4b306ccc4cbf528852ad3b2b655936af58c048997e1dc850e24dabd6325152429125a8775cd6524c854688716b134083b89b572bcaba1456f1457e0d62d1) (br 128 (k 7 14 0x9e962578cb439372734c3c953314ec9b8d593621d4e4e4baf626f832f67e25cbda594b26d8e53da71327229f2744d3b0b357ad45eaaec3ac8aca65392270298c8465868c1c7721c9765cc789955565135e5734f64e15eabaa4acaf279226630f) (k 7 12 0x4c96227c4cc3151496b2565621e6f26252f16ab144844a34a52f45a9126eac552162565024f186578e457902652368fa0f5768cc492a0e8da8a19649c3caf2f4b198d0456d2f13e27390ad899ba9e90798a3721))) (k 7 15 0x17e588bf2ac56d5e5290eb144cc4206b155d1f989e45466349262186579566ecc562a92644b4af87a4e4c58b56e2630e368fb45390a98f76b2acb58ee5ea834b878af49e06186579570f40e4a2ab0f3752d5cd5f4dcbf1a2b5986ab2faafa5a5597f5b89c0483a3721))
(br 157
(br 145
(br 94
(k 5 9 0x10150539264a9262a0b042b2994e60289a6262c84304a9438c13c8cb37e263064319)
(br 88
(br 160 (k 5 8 0x13f16663b1f07484548a5485599fa0f0d21a9b95b9893f52d2726cb32b60309) (br 178 (k 5 9 0x25b012868fce4b6a6e5998a9ea3686c843167290a8b09) (br 184 (k 6 12 0x6ead33130521404868e268a42a29e5892429911b98ab2a92ea576624950daaab24358521ad4b0a689c501a6aa24950d5568a4c4c590c24839254c612aea8739) (br 190 (k 4 8 0x38c369b094e4c1404a19594261b21) (br 196 (k 6 13 0x49cad92aa29cc2e9655d30426cd2ad956a29822d20284a34ad98280a12a511a8689d5a90d6ea8a96eb41d4a567495514e6aea7c22495345394256a80ad2a293151509469014c5ba4065b4d) (br 208 (k 5 9 0x344ba731674fce67524298a7280a134d2122ea9b5d26284a34c1) (k 7 14 0x5a5014c498ad2a91756351a606aab4c24b6ad2aead739242868af4cecebd98e9f8cc96748ada69e6d3f26ea79869fdaccc92269a7eb6ecf9611398a7290a12809746ea5aa2d34a51226e952a2f453f5924a9eababa921405093aa8a245751d45a24284a025d4f8c14050952898a36b524284da5451529cb7480cb69bb921246cc14853916a92c0492c26b3ad)))))))
(br 82 (k 6 12 0x54449e7a86a9a96c0493a6e9f94b8089fc0523411339eb62a293fa091944d3d53602a9203392033128265886a9b01ac931a590d4053189c24197658ca02c1) (br 160 (br 70 (k 5 12 0x4250d152c19664da3665a1c4fcdfac9ac60a4b75152609a2baa5492d2d21) (br 58 (k 4 7 0x11b435012a521424426969092a424f299) (br 52 (k 5 7 0x4050d2634b0c33c89f3d15a549828715280a9a9521321) (br 40 (k 5 8 0x2a5012cc86a02c318280a4531202af2b2a5a4309) (k 7 15 0x972549f27aa6a7e6fa9ec30f24a90e2a4c12d44b98e619825a9dc90abc6624243d954d2bcae30caf4fa64426ca52d216043ba1257d95324269a210a93050eba9314954fa58995367a43509908b454921169b960d7552c95485814c9095d54b486fa4269a39119304a9438f2ba9194c67a4264245))))) (k 7 14 0x405692a45ac2484a0292a9a90909405214f92120260a425d23284a0292a428d202abd342036dac92149522abe55864052130480982751beabb0c60aa290a3480a134dc49392a280982344c121b2146d648ca0290a7c404c1aca42c3be92121260a4280a9ac323290a7d89b891321a9ca7b6d1678ca8a9ea44a1a8a9cd5cd32429ed36ca99)))))
(br 105 (k 3 7 0xaca9b1346d1f46521) (k 7 15 0x1014e4d1484a51692f54d80ab29ca432d0a4c9d6a86835e02609a2b58da434123696a4292a3e83cdc49e7246a92a089cac489d654198829c9328d4a61c6d5949c40d3fb3aee9bc4d0780a42dd0589830793a62163079292d4de2690aac266b235ca5aee63a94dd8da4e29663a960e8f8c546c8349c63a670715260c7d7a49d39544c752c4fa1ab28a952d2731d6a6ec6e8319)))
(br 160
(br 145 (br 132 (k 6 11 0x56c5898a6396e9b202c32962790ec7b029097eb9a4c374c59087131562af087485022634b2fd52cb) (br 152 (k 6 12 0x1630f41d0d23686d642bd0d58a048da442c6b30127a9796224b446194a43d79295222b60221a80cb5625e9e45597a4697e24d734b4af2f6021bb2d2f4af588b168aa4ab9965784daa57a2bda319) (br 162 (k 6 12 0x304cb5297a57c65254342bd5d4fe322bd2a86861a4f1953e9697a6486a6eb14e493b06979624bd5ed1) (k 7 15 0x8dd1cc72bd335bd6724b571218cb7c809830f232aacfc50eaed198b576024bcbfb9901aa90128f739e8ab9be979564dc644d9570720260c3d5e183194e52115b010954f6329c982a5659552b4c55e93d96c9c4feca96ae64fd732944daf680a1eaf0bf2cc9b8ca6ea1aaa5698abd1555e6329c94acb4b64f6d19668aa62f4b13452d8d8c390a1a434c14855f4f)))) (br 129 (k 5 9 0x149494306368393187a9417f012c4c14c63655c9c55ad6af) (br 131 (k 4 8 0x3ddacab149939494c63292aba90d2c485af5b) (br 147 (k 5 8 0x292aed2c5a97e4fc8d2fd262c4c14c57a96c6d21) (k 7 15 0xbd564938da93313452d4e44c6926ea7e2f46baee2958d23555536634987a5a57c04a4c94589a230d499890f3452d24dae57c348d861d6692564b75e8d72f54a11b6baf6da5788da97572f4af98c6521)))))
(br 163
(br 151 (k 7 15 0x4c569545014849083b90ac35148dc4cd740c42ab645abeb299091a6f3d515514b54b4e4a79bf4d8094b5ae6249d134c632a5081c9caf30d13808af688d1a8927908c337d874054f6e539206b49239cdc481d6662b121e2c7132030f48507ad9011d889a9b5b2023bcd95b3d8d623ec3295452432735e964e489a6319486d6182b89494b55980c654d2c52151636bd) (br 94 (k 5 12 0x7960d132fe4ea2c654d4b539044c9d398098a44e3321046987596090744d624e69b31) (k 7 13 0x11a22d3e618c3dc95bceabc2bd22429a765232a1a4b5724280a1248498c046896b0946d34a292d80aa29c8b2c65012b50d516129889bcc58229f0126309a6a949094518642ab33127327ab9073750f23451531448c1629014aaac6fe6c4490737d16258b75b1392a60e5ba6d5e2b6a5a0ea6cc51b405214e65a424c14c63eb1)))
(br 166
(br 145 (k 7 15 0x1215a50110198aa417e44cc545549a25ac244da8a618accc569404b4c8498a4280ce45a91b09578b2aaf555a484a350a2266ecc569485394065a227315a53921b098fac46055955e4211f89b46721214355e49c4e021530d406129925a375594b50198a72032d7e8990e9120662dd40498a7e99c361260a9422562608ca44cc3266022c58abd) (k 5 10 0xa516a6ece5592dd633110d44d86a79bf011564351a4cb444c4d335e3683a4f21))
(br 94
(br 145 (k 7 14 0x97a7f192b50f25f014b5391019ca5e5496260a4296a4b130c148632568a1b0d5d8085ac04c5242b8c667296c9c0b5aca5ab4c0480a24c590a4b4f5149caf23c84fa246913ab1ac8628aa9646980a43594884b46544a1e5a8b23cd6582202bf2b2b5548619be4696aaaaa5458c856ab2b146501d08acc05213072b31) (k 6 14 0x605711c430eb3012e2c08c35ad5953e03491138ca068fd4423641eb2d749d138c95ac12a240e0260c94b15148cce446d8652e4f212b260a420894e56a5fd66021a65ad6487a6e69a056331))
(br 88
(br 172 (k 7 12 0x46e7a92c0446d4b8190f46eaf310d315eab89a4f3948484a1a9e891294c310e4c53652a8a619deae37c49f56ab66c9ea637b10f9793dd898f6b10624516b989620cc52d90d4f545b2d6cab96e249214c9829b57886a2683a1e6fcc4c14fc61a27214e65b23) (br 169 (k 5 9 0x98da4994e5652437d2dca5139b995151539b293959527516ae2a5399685b61289cc63f23) (br 145 (br 190 (k 5 11 0xa291f2b5134967286955436cb09304a5a72aeaaa92c0489a5b21) (br 196 (k 6 11 0x4c5514fd454e440612549329cabc0a2c52b4dd98aa215b099cc7c3750d314ad5a66290aa29ccb48692d90a72a8a8a4861365) (k 7 15 0x296a1cc551485391864e551a29dc54899d153f84a72af05b51384af254d2cc2af254a6e62424c1a88929a25a95b099cc7c1ba62aa662516d290aa29ccb496a42b4aa244e72a283984aaece4b4d161365084ad3315155148539ab9454f551406e627a5a68b31544929a24a9ba89ce63e0dfa1a96b4a73312458149d459696957521545395149cc26cbad14b98aa2486722d34554539849514e545426cba1))) (br 190 (k 2 2 0x54521) (k 5 15 0x53d4544cd261dac9922640aa539272909d48d15e489744e602a8a43652dc44ca998aa25c672a5)))))
(br 172 (br 76 (k 7 14 0x43d032972744d1b2a5513043760254c3446d0735d13499132d8eeab91357c64206a8b74a94de2669ce469c84465014e5256196d28aa8a1290a44d327297d5c489a653d09abe044be3280a7284dcd26425014850a1a7194053942521087b6919405094852269d9487916bd8b655937b9166359654589555eac9089b8986656c8b4392b9d2a260a029ca13732d62d93655d5d5f23) (k 6 14 0x4c5812456105b95e51a465e989235461aa28699e93d5450d46503014e42265b21d379187d2543e92b2f8c919525311a54580b044067ea2a7309)) (k 6 13 0x46545232b4a65511bab49278ca8a4061b4912343519516024097148ac240571a4aa44be32b0aa2a4b041872380953391019ca7e86a8b09)))))))))))
(br 97
(br 148
(br 145
(br 111 (k 7 15 0x1524897e3590f315d455c9332e626ed6465aca96cf4992629297247dba96ac46e8b92a6629289e2650e2b4c5374a52e57e494ad24a87b149dae562acc25210c525cb3a589f25d720f28fae6ea13e8f97ab9438a097a46aa57e2a5419e89dd2c794f533191414c5528c902909330d) (br 143 (k 6 14 0x52ca2d5d774fd3b09f2fd2e2d8e63fb0e579761fe7e4fd6763c244267e579766393f9dc345f8bf1676717f770b198d5d2e17f4f4f509514b58a647b4f4b438abd2ca7b2e8e52d8f0f) (br 135 (k 7 13 0x46d6b26ccb52c57996c0a5a9394ba7c354509f2fc85ab8b9375b218f9117e4fc04b95e88b2ad5e1e43654db39475353ebf65cc45cd2625c9f2fdb22374f515279695e4fd47514b3b472765cf457996564a2a7f735fd4f2b298a9e57ab8ab9965e95f7905e57eeca5a7a579c45ba381eeeed92bc52e9f57438bd2bd8f252cea5996ab96710e63d2e9e52cbf27f572828731e1255cbd32e8b2b) (br 147 (k 7 15 0x56cb3176435314f4ff5f1968f0b38dd3c86a9e8ccfc36662a182f4e22293143966a92e63253c5cc660290857eae6c997311970184896ac4d986afc9ea9e4b49d93c5aa5a911961a28e9fa870d16331848952ce49a1cbf8cabc8ca368490da78bd9f95ec7) (k 5 9 0x14b92c24549b30d2b3191454c50d426be5793b24b095167e4069ec7)))))
(br 141 (k 5 11 0x2e4b13667ebf31c5fcbd2724f410ce98ad951e9e65860cc692b2c3d2d) (br 144 (k 0 0 0x0) (br 147 (k 4 10 0xb317d2dd47a59965da771f50d5b) (br 149 (k 3 5 0x14b25d5f2c4bf) (k 7 15 0x2c52d12e438994ac6458afc585494968e51d738fa9e26292a934b9f84787ed3afe595be65d2d73af9590cb9892a62a92264c18c93f92d2ed62f319584c55254f28f25a9c3ca590e58cec1774b37e329697e14e629af7359c60d24526973187cbc60a9ea69475ccaf32e6333))))))
(br 145
(br 143
(br 140 (k 5 10 0xae8b737cc750e9652d3f66ece31cb72bcdf2a3339797f1d0c7a59319797ebd) (br 132 (br 142 (k 5 9 0x1636d07151cb958a965fc94a3ace5fb14a5aced1) (br 178 (k 4 8 0x5e54d4353b58d143456339172a5) (br 82 (k 3 5 0x364b1989734d) (br 76 (k 3 5 0x712b5392e46e9734d) (k 6 15 0x9295d175552350d54525289ad2628d439692d5313a8bf2d6722d569a69474cd3f4ec989d5395371227745555510a25ace50d536fab1))))) (br 156 (k 5 15 0xc75351d0ca5e8a5a5e5a97f6d715990c540994bd8eae45896a928b5374b189a64a923ad923ad1) (k 7 12 0x4d54d2e44cc745ea9a4963a5361ad914b2d64dc3c2a61f4d4ed6236456ac54a364b910e63c3c5c90248983955e843aae63c3e6a2265897ea58bf2d65eb912f5ca44c1344638bfa587b32e1e99b663b31))))
(br 111
(br 140 (k 6 10 0x5653b5956a2449dd058a2d2a0ad63a164b33157a991714ec9d95e9920682244711945f922c55eaa49daae244b327cab2657a25f514c63ab9) (br 132 (k 6 10 0xad26256a951d31462ab2908c589a1a990ea439569daaa22695a5cbf62857dc5354ecab536624ed5ab1055a9a855893255d4a8e931494dd9d996b9) (br 134 (k 0 0 0x0) (br 144 (k 4 7 0xa7ae44bd73311ba4a95a5c9222e53313) (k 7 15 0x5a4596255914a588aca74b32c4ad27cab5eae4226a55cd341e5552d57aa694a911593c8c713e55cb53b32d731d13b5ca4a535271969d89f5eae626475434f533390ee2c96626b31204915caa487adaad9bb41)))))
(br 135
(br 132
(br 142 (k 2 2 0x34525) (k 7 15 0x5ec975ac9aab24069b57504b6aaa6e98a42d942e66a2c54d98a4aa08fe438a54f8b15fb6449d4731c8718f6b1139398e4bead9b18f8b458962d88725d275593550656af07944c954085c92a9749d4acb))
(br 128 (br 147 (k 5 10 0x2645fa26bd0ec5796c6b11e4ba6cbd91e5e95eab1b2ab97b4b2825eb1ecb) (br 137 (k 5 10 0x5344bb2e63cd54717731e6b2b4bc6cc3465cf4c398f2d) (br 152 (k 6 13 0x2a457a5a8129a8d28e1e4bf4b98ea50a92e54d9695eb108d2449f5dd475f8de3f95e478bf2bc8f4398ebd) (k 7 15 0x2f682a8a446391e86a944c97ab925e59ca7d5e6aa694349555a0a1a365652bccb9ed6431c8792a7a21d2d2f69fa914a5897a9294f65e6a4d55196e7c4a9475f94353525436b297e542350d494a54d5b2c7ae62cab9d3d255e8a54d4bd65a5b8b0ab98f4f9aa9a32e7a86a5b810a56ca9eb9aae5792b6594f5eddca0a5a2fd4d4b57b6d)))) (br 160 (k 6 11 0x56412f254f495acb0425d5960da42ac872f5825f93ea9264b4ab2548ab4ad5e65b4495afe658688fb59475319292549d2ad9) (br 152 (br 142 (k 4 8 0x43b0ea398ed9304d112d4b90e2fe8ec398eb9) (k 7 15 0xb93045790e3a83aa5c6f21c68972c71268f2bee20d28f364af55ac421d270f2c75c922408872bd522a4b95656260af44391e17e58d5d2ebba4e365736385ea574b51543bc9575174257cab18e3f93e47af72e364b12acbdc68ab172bda888715eab9ecd4548dd32d0d315b218ea512e63ac44b57e63af5734d)) (k 5 11 0xb94749914a5ea9a14a4c8cb3d4b431d9954d329a97b2525a46a9b0daca3ad9)))))
(br 95 (br 159 (k 6 11 0x5351d4d4a50d98d8e657ac415184c75594e51928d7c6c92258a427511d46521579723faac8ca3a93a26bd) (k 7 13 0x7b28e13ed94b42cc9f98a32bd33c6ca3acec98576ce678d856e631b4ad2546513aba2c1dcb78d9fca3919abb2699abc5ea829a8f22942698a5047180af632466724c642535358488d254c51418ca26bd6c88da74932b4ab12e3faa6a55c8ab156a6c254f50d3d1014d54f4589655c4c45b36a5c3498a82849416cc6d621731953e3b27)) (br 99 (br 151 (k 6 13 0x2bcad256029920292a1a4aac4b917a608f62f4b9264d13062627aa0c05318d9258ea1a8323686b74589326ca342af592bd3255d714c4d9a08d98e847a6460c04d92e57b19) (k 7 13 0x17a7b12cbb52c4997a96a3c32adaa097ad794b4eede9f16e29a8627b26236932f52d47c9cc993b12e4eb7abc1e6b2234b5588af27d1bb38b746e969e9194c458acaa6c353d93d7c8ca12b7abe579094644c6b2a5d7c89dbc98a8647a7c9dabe8f571165d90157636c993bb79354745ec85414c64f4f1595351d4a919ba90da59194364246c4b6b26cc35629e8abcac3b16c9b4ee273f)) (br 147 (br 75 (k 6 10 0x955fc09ece599fd3f23b4f23c4aade44d2118ab121f622c458a94abcd51d2290153d4347519434c5be926af) (k 7 14 0x5cd3b57c771672784e598cb4846b2ecee7f056ece7f8cdfc13cb6d5886398765d9678d953a5cbc90a329ecfc80a3b4f17a599329c89aa8e9ec04589a2549b331156535ba5ace521898954854326b132833184812b59265ba6898ab12961a4bc5aa648992aa50a52150662af63225f1953e3aaf1766589f887bdaac1dc4f559ac4b66c2d4dd20d175b1091dd1a6eaec68b2d5e8f)) (k 6 11 0x15b4ad4b2025654553d01abb026ca5b1b1b2bb23a8696751e262b71953d0d5151d9982c6626c9a280c4c2835b6858954662acc66ae4acb75ae7eaf)))))))
(br 141
(k 6 15 0xc74252735c6ba4e97cb42d2b9244c129e59e96d9604a1cb4cb98897abebcb1b3130495a4a82166d932da284c3c0d7989c47d315b2042af4cb4e8516c96296cc57290a12bf)
(br 135
(br 132 (k 4 10 0x24a99ace8ca9232e3f3f15ea4a3eb32954d) (br 104 (k 5 12 0x23db22d8b9a4a3e57997311ec58a629715ec109d314c1244b1265b28f95eb3) (br 140 (k 6 14 0x262b2a4aa0aa29d2048d166bd0faa5147988ab9f9022ad4a28e529c48116652d457ab910e9394e2e4952d52e5994a910a52449526c8729caba589521d2e2552f93b04a09419f982496d299) (br 160 (k 3 6 0xbf92a9262962d9) (br 108 (br 98 (k 2 3 0x5e8bb31) (br 164 (k 4 7 0x9130448b02a893260c945e93a4294ab9) (k 6 15 0xa507547c28c8ad296af4a5b69696952d1a8825ad472d335269691e48d2c81c8a2b9329713ecc45e68627485695694b47d196635926260b22d28cabe931b493f2c4c125eb7da6a325))) (k 6 14 0x5297a0c5a5916bd2acf20fcab2e8ab359694b4512050e2757e17b4b5acab2d65eb925a23f4b147caac79d0d513496d2494abbc92dac8b26295eb1))))))
(br 160 (k 0 0 0x0) (br 147 (k 4 9 0xb325cc14fe96ba85b95ec143c646c962bf) (br 143 (k 7 15 0xb91626292a7952491162d9304d11a2b0a924aa340cba5cc4815c93260a12b527eae8c125c4ba1ece264d130426d8e4592e6f9e44118e6b9be4f27e60a625d16e6f9ac6096687a58a596e9997657b046f95e63acc6fcc65f19131534a6a945293ebd5c8b31fd3f1724891a972bdb222692ce459116b918abca4b0936562bf) (k 5 10 0x13331cbfa963389dc652d63cfcaf53c4658f2f172489329093f4c632df098b7d7248a4237d62bf))))))))
(br 96
(k 7 12 0x4648c8d4226324d156133192ce142ac798ca436d08913632469576116a14e58922792346bad4ab44cc46c89b0f2d932d13252328796a9199671242c2834ae2a0d266229d4110e4ce5e89b5e3246596a1)
(br 108
(br 88
(k 6 12 0x299894e12242cc43a2ce14538d438934b48f296a66539576d264146d206d98a1c36a52b93cc9541)
(br 160 (k 4 5 0xbf2965197f192b25197ec5) (br 76 (k 4 9 0x1c6a240994794dd232248d) (br 83 (k 5 9 0x25a891644ec9fd0a524bd3bb89c425e55a8f0f98a5a4698435d438ca4a81) (br 146 (k 6 10 0x4a722253815b57951632910e24490248d44ae89195ebf16d5d5594eb4c97c3cabb48af2443c93a4898b594a72331) (br 153 (k 6 9 0x1194a456d238caf351091246718caf37112238828903195b52da8b145f95e8f9ae5b88c86b9d25ac51948a27c87aac57c8d173118a61) (br 167 (k 6 15 0x245512a3492240a5214de20da4a39c5a647d1bafa6e1e64648d472fe1e5665a3223c9c51b3110f98923b891a61) (br 188 (k 3 4 0x2e27124461) (k 7 15 0x57a24aeb7eb92ba28cf2ba9c45c89348d2938e442266262e04412622ad72629843898a9691a13c7340e32911125c8c2810c55248a46465236bb5108d4b662c2a92184814b4911e58a144715c4918cec446522466e246549a88d343c83234ab98e8c5b441136629c89cdb44d8c8ab6151262e54144792352d19662322b4cc481245514b5720c2654b479628b90f271104812463387)))))))))
(br 88
(br 144 (k 5 10 0x5fae4351347112d5cb4c63a8483a56286268d9794a76a5a4df507522873a22c614ccdf98ac2c5) (k 7 15 0x5a8d6639d1342970f06a2cafc8d98e141beb91044d5fdb463d8431d395cc947109b348f217e639e42acf3390933c8524cda5514b572d317e4f8ae94e4cae48763a849c86f9e46fcb4a15c8ca852bcabb31494dfb48b9b08b9a06b4a5b31ac850ab29c91331a8932c51422cab34117269887a5ab96381e5121e541989670f2ad8b29))
(br 92
(br 144
(k 5 9 0x1a696c1d3314f2f4ad2717e69c6c2146149e9e245be34ca14c850cde6723)
(br 148 (k 5 7 0xd751c5fa5b2f1a62bca55fc7d272e2496a22d28cd1ca5a06adcbe630f0915f93187a5b1b) (br 140 (k 7 15 0x3158d112348da4c94a2952340d4440d842fc796b881585a6659c43c8b7699965fa44a5a069c95b5458dae827596bf35e6628cb3224c7865db4355f916c68a238a74ab0f29f6f8c72fd4f3129681a721e66622c71244791beba53932a1) (br 164 (k 5 9 0x285512722fd0fa7af22b28bae8a3c3cbf2ac916f94e5a64b31) (br 168 (k 5 8 0x8fc8d1358525102388ab48ca21e88117e711236fa4a51b485fa2d3329d4243c614ccdf29e5b31) (br 172 (k 6 12 0x315612fc5f848914295a66124a9d134c53c8539e469294a3214811e8559a6612045132812a24853146fa7431b49793165b31) (br 176 (k 4 7 0x1132ac55cb44e696c8aea89b4c13aa14b662bf) (br 152 (k 7 15 0x18952d714d5792e35d06f8c46995687af261246e204939408ab43cbfc4e44ae9894e55d5b7225105fa271a2dedf494711be6164a514e8d3144812ad8a1a6f36927252d034e5794597911628986ba2fe6653a845a512c69133090f53d3337d8b2d) (k 4 6 0x4edc5a103cb154230de525)))))))))
(br 148 (k 3 4 0xe2b329489) (k 7 15 0x59692b4a72bcac262c1d2b49c9ba5b132d32321e839ae35c823c90f41f620e20922479ae8a3bc8b735ccb998d721cbf28ccb31c898b36b997333785197e6f0f28ba08a544c6526c9797e89b5cc7146cb5a889b5cc753c6441d8a2a2b291262a05710814e91235ea2710d7a89121e45562a8413ed320c79628e29116d1953a62d063299))))))))
  · exact (br 146
(br 135 (k 6 14 0x679a2850f4a693c23556cd1116d8f6cd9cc55b36c595e9717bc91b6cdb165ee4d6f0975bcdf4db363d8c9d5ccd445b75307321497304cd155d299b536d8df4ddcc5fd5f13) (br 160 (k 4 7 0xadd5d812bc4def25fc451f22353) (k 7 15 0xdf15b8ba1283a9ea3a5e99d5c6dabc6dc7c58af455d9533c426af5b4b95e2b6972edbe2af5b2f67e0b4aed5788ae657a3e97b194758d5737e77372b699a265797a55c6fc44bc8d6e9a6259dcd3b9baac58a2280a728497255cc65b95b64c5d95e5bd8e6ebf)))
(br 158
(k 7 13 0x14152cbf15a689134ce962dd7e3173f2bc8bb4f3352e46879474d58491ad29fac62dd3f9b8db8794b2d3371726cafc36ec6a5c3eae52c8bc3e9a4c4bf2c6abcdd0fb0b54165abd6d139b956a094d29b5b91a1e19ea12bcbd59487a6757a595b55d4b29ea8a9aa5c8e76df0a12f56555e962f299aaf4bb48b2d2ca9d5e6e52d374cd53a08d71aedf172cd202cf91a3f07)
(br 128
(br 150 (k 5 7 0x30cdf304b08c36b69b290c130ccf44e2460a46b0a9ad92c291a0f79) (br 145 (k 7 12 0x1737d5b4618c356d3453e664b95e9f8c9a5d332bc6ba62619b2bbabadc5eafa564a7a66bd734ad2aab3a6f7dab8d9424b92669ad534662f2a352acd6d8b5fd735b66652e9f2f15e5596e5d97a609336b94b67c1c3036f564abb06c0db579596aa345170bba5a7f79b38af2ae9dcccb52cbb12cad15e6b739) (br 135 (k 5 8 0x14d4bcdf10937eaea69a397d2caba9a55a963465f632c2a69bf13) (br 130 (k 5 8 0x9d8b399adc8ba673929e2b4b7619ae365a32f1b667c1c55caf535a267986df) (k 7 15 0xc133cbd30c344bd83a349b2724bd072369652c9ac88fa41c6ad55914e95b2ecab25ea7af241e674b6457a55d3b364a16b55a56d2f59cab87d2755e5097a6cd553bbe9091f49d252bd5b453e5eab8bd83d2ee6b51764cdaa5194d6093344c99a62a7cbe965bafc2f6c2579619fa96424c3186bd2b46aa137dab9530cf5fef2849a34b1a357838a352e5e15e9d8bb7d10a50ab5bf37)))))
(br 152
(k 7 15 0x5daaad524682d34a9c1cadcbc5be76a320aa3a5e17a6caec2ee2ed2d6c55c24adabe4634509a99095a5059d9475715741e6e558d589a0a9dcfcb995e5e883a2aa3a76ad2f56dab8c3344abb02b9d3e5e15b91a7709a6d2c6aa5e2b4bd5b54d1a32fa594d89c3c3ea3a15ac12d2b1344b4de4d219ea1344f226e60a9aa155523186b543d722aead53612df)
(br 143
(k 6 13 0x4b429b3344e5b61675911635154796de429b6196933b492dbcab4bdadaabcdd4114d4bd07b78a6ae45f20e662ed33898b72ef7bb1d549ba2625f37556c64deae28666d1)
(br 131
(br 176 (k 5 7 0x1be36e7eab89fde6b7370aca84b9adc142e6672d) (br 92 (k 6 12 0xb30c9dcd65bea3a6695a48d055e85ed2d3f4993344ca5cde5b7907d6886a5e99a6d8b55052d6b9676d) (br 182 (k 6 11 0x33c66ac49c9128ab05092462ac9757959b9ad22bd6a2bcb5a08af82a6ed10cd5885aa25825050533cb2aaf372d5a355) (k 7 15 0x69ac8f2445b5185799c888de5514c8b584a84426f26688d33466a133711b1329d422dc6a212a12349a334b2424cab12a256b04132cd2f4b72d4d5509827d17a609234b505668af2ae96ccd9e8915a4ca7256ed25aa8282a6e1825695eba8ef7360456d949fa4c53d4154d4b9b8cd82c46f2424994e457a47792d505ce84990a8897c6d5a9a5959ada0c66a9cb2a22abcdeaad1))))
(br 155 (br 104 (br 151 (k 3 5 0xb1aecdf43d4b) (br 171 (k 5 8 0x1551693ed84606aac8a2aad27459982aab34b4a12b2ab36d) (k 6 15 0x6aaed3f43d4b0bedceea5d55e5d54bb28c695ead5f4cd5b54b58676df306828cf9f4a135cb3554b699adfada2637e7637d5e69d7f15a8eadcafb1963879555b4a10fa2dac1cdafe6ade69711))) (br 92 (k 6 10 0x14b20b574bca7b2a8b9be89917ada776109ddd5beab8a59b74f43d955065f6d1329d97a56c5096b3b52d2d64dbe276df554ad2dc56b06c379) (k 7 14 0x9930497aaf59365091b21628ab72a8a655936542284fb612c2212ad888a5d3d9597a2456caf43d4b88aea23a99125691e4d90d9a9a8e9da5aaca8a66ab423a99509f6c20ada976d56c451379165508b1364c12f22c8d2dcb5284a8622212a1aba5e5ec6cd4ec2285093e8bca122bd5756c45614bd1355))) (k 7 14 0x2726ca846cea4b4a52605659c8c1a68a137e23551424ca53911b2711f4569559c8ad88a24303659ca8e88de433d4d5a4894a4d996899d557e37e1f6105eab4df3549da6837ecb559caea1572d2fc6a9bf0fb0ae45595356c67b7cd553646b0a1ed1))))))))
  · exact (br 94
(br 136
(br 102 (k 5 10 0x29ca310a51acd4d20c9d23acf41d1508d215464c88fc555271) (br 137 (k 4 5 0x67983452be6eccc67a9a54e632d) (br 109 (k 5 8 0x2a493a9ca32ac9d21e93a069b24e8b9cc4c6a611b311f485c493749e3a87) (br 95 (k 6 11 0x25655ccd455ed6f0e247a2c2de0655d5c5396655c9c5396655c3c59a2a679ba3293b16d2b43ce6a3) (k 7 13 0x23c9b21cb6a3a37cdd4895315d1d4395145529d6d3c8e90e1b0c13751a8e947859cc859225d1669f08d398912e93f9f23a33cc1a2e444555743d27988b33068a43d378e9315b460d1482474599834527731398b320cdd274ada1695b1441d565993a894888f34cbb2dc40d0f4facc5ba642351294aa2a72a4fb2f)))))
(br 152
(br 109 (k 5 11 0xbb136559670f0a2628c55ca8c879365990345d4d4a51d43d467149c51952c127296a265da4f07) (br 95 (k 5 11 0x23d6b2e49f1acb329c93aacb70b9b58b655a8c2de0699a3f3b) (br 137 (k 6 14 0x136bb2e4b52449d10ea32ac47a0e6f1dc23d765590f2e54683a7c5493e51b7c4db3c4695641d36a7) (br 151 (k 5 11 0x19b62c5b1ac8b28b6b1762d917531174348cb4aae18aab16e1e91a3b5b26eaba0e8fa9b3b) (br 186 (k 6 12 0x8d27d1d17799a6e5dc9f2ae1e83a2e8e97645d1d8189f9da8c488374d248d67122ba52b893e51d3940e3a87) (br 67 (k 5 10 0x11f4756b40d0f206489174dd2341ea641d0f2b8c10c491469034e5498e93f59) (br 53 (k 5 12 0x9f2aebba6e8ba068fa0e8e9732ad6b50ca1d675a23b3927c73cf8c51647137722a3) (k 7 15 0x4faed3b22cab136b5976559899d947535954a51d2090f21e8eb744d9224fae448b16b214e5aa6cab2a73beb98927caca9b53477921769f0e3392d473dd848862a2b7a9c8e69b1376b0be39aecabd689b13f3b2ef3ea311662c5ad5cbb0e28b18a6e922ab51e444f9431a53b13f55536b5a765dd4c5597645a7d465d))))))))
(br 156 (br 96 (k 4 5 0x44cacd4cac9a451c2c899471d) (k 7 15 0x8ea24dd70451ae48ed242469db126b19b5d2463f22747b895d456fa94a3a7128a55cb52dcdfa8984b4aaaa984226cb52a4a3274d21f5bd336168ea042fa969acbed754738aaa13eb96556d56545474c24750361)) (br 168 (k 7 13 0x38ae4cd24685dcca9b1297a166b5754719aa38cdc4e84a3e545ce8a93c7444cdb335325b9476f85fd141af22b0ababac743e90ab938846a5e85a3a6b0e25c8fa44a3f5d51d223348fcbc8d42c6ec750242c919acac99a54a155560ca56d) (br 172 (k 6 11 0x51c26d1262d25612c2510c443d474888aabe97a454394dc446aa697a3a14654a34b750d1d4be52b6b048ea1e81) (k 7 13 0x17323f4721e455ba2fd1242c9b62d2427d0b4be8a5c885d75454f5474887919aa924e516e621d0735a8e91a4dc41acc567c8994aba42d4517244a4442cd62087f49b881fdc4a2c4da4b8a04beaeaa6aaae08aeb0ba1a4b222ee85ca6f242cca99a1d68b495b6e247444af329b4b0442d6657d275163e62a3a277034fe5361))))))
(br 143
(br 93
(br 137 (k 6 12 0xbf07e3a9329ca52bbb0e9da5c9d82e47a5e519515b57b2f75fabb4e2229cd5f2e28d2e871695553130523a2a5a9ea729dc5d47) (br 151 (k 5 8 0x314b7292a0a642dee27524699a8eb1d3491e9c6dced29) (br 109 (k 5 10 0xa2d5d4725b3715f2bf5743aee27d399bccc3f957a9a0f274a48aa6260c0c9ea825893f3b) (br 158 (k 5 9 0x127afa5a91d2499a3a57e468bce4a8973a9abb0950529) (br 102 (k 6 12 0x51a675112e4c93a51d7c631464f96628ebe7f162d349c5f8b33f8b32251a69a4fbb4ec4cea269a4f9f) (br 150 (k 0 0 0x0) (k 6 15 0xb70b749e3aceafaae93a86b4e875c44ea1a7523a46a1b174a423a4e9a68a2d89d27c5a13e71314a91b89f2a4822a49fd694616334a7681d145b5a4a3258a927ca32a8a925c99a7c9d3e972bf)))))))
(br 105 (k 7 13 0x11312e4f946589725993dcda2d2f0b92dd2e16ecfac53d3352f598b167c3ecf4cd44d9e4e52d426464e4cd4bd2783c2ca292a9ca2a9399a3d9299ea2697cecbda7267a7625d0327d623448f4a53b9ea269b) (br 129 (k 7 15 0x3fa6ea35ed0b06b0ed462d8f645a26970f6c5b36859169f04a487c18f77b42c7f51a264fa6c2cd6266a26cf1368589b5af0697adc2a54312c51952c1354c52ded6bf1315c9525a9626794d4a4874f97edb) (br 147 (k 5 10 0x2cd7b1ec599868b19d3b10b4ce92aea773d186cd0f69dafc2869b136c3952b33f8bf33ccedb) (br 75 (k 7 13 0x22a96dad8b16ca993ec3afaaa87727e7296c2c4df0666a7b3b1464c8fe28c8d1fd6d2dca98c64faf67bb58b62275f0948d0631ed7e4f96b7b1824c90a4fe2d16153a2a5ab12d73d44d3628294a72cfaa284ac52d18667b34a0cf488c4e1757) (k 7 14 0x9d9b6b323c6da6c9bb0c9daf6b70af93757137ab9aed657d3726f435ac9bccdb62a73716ca9d7e169d9334ed1345f0e50d132fc66a3aafa7689ccef6a30c3af73362d464da7685dbc44c7f16e4393745c772dcd76b62d462d84df0666a7a97a8e7627e17632d68583ba0c4396ca9ac737ab84fcdc6f16dafbd8672357e42d45c3ade48cb59b6c5d5c5f93e47143ab99d8705bc3a1c5ad7e6d99a9ecde668b))))))
(br 136
(br 137
(k 7 15 0x15353c61d176f9311369729c54e1d76698d355553a3d1442e76a9a5ea795b26260d568b570b4b1438a939d29355a2d4467a0e2daa8af77321bb528b8930c8ecc6d2314d3be987256b8d1d7755ebe5454f53545969bb330a99ab693755557eae21c6f37ccf26297c38cf25eee5152925b318b9515554f03)
(br 151
(br 148 (k 4 7 0x10d3748d22a869bba9286cd4c4ae99b45) (br 157 (k 6 10 0x4cc81a668aa4e91133b990b50cd628d33c49731ad23a922a93a66abdb45893a8ab3460d1437d6f8a96d34eaf31) (k 7 14 0xa3274a719aa914585adc516c298adab4a92959454c4ccdb6e24c4551f772d39d45cd0362d335d8629a771b5933ada5656d2bd3a1c93a1e545a95251d0bb59983453377251486db4cdb8899a9cbbd3a643169ec8a1a574a4882911ba20923a91666ea0e4ea2acd24ea1cc498d14bae28a0db469524a1a4e91282a4ea460d14a1cc4ea2e661b13a90d2915b545be90f4de3aab)))
(br 109
(br 81 (k 6 14 0x45ca88ea62b1abca1642e8a282a1aab378aa136319abca1619b374ed178a91753ea24ee8a84d5c26d29a1aaa2a6624dd8a86c0c4394ec38554c66f3331623d296293759a630f) (br 135 (k 6 9 0x4ba6c25d36a9182cf0c55493abf15258a7c1df5a4b86e1ec533ca5255d8721d1eb3316478ce60932ab) (k 7 14 0x96a8b3b54d374ac9d90b2774527683a165b4b8ab2ec4f19c5b1262a45cab2ecfe5151516cbb4594384d5c1245b1fca7a1a5aa9a9e8591761ca79d866a6249263459bc0c589665584596655d5c7721ccf2d95733c925389726ca9274bb32622686a72acfe07b12499306aa9bd6d0b112a9d468b27157438a1d5cce3b83f9160fd7d7f19d8753853da55fbb931176c52aeb350e6e4dc5dd7e4f33)))
(br 102
(br 186
(k 6 15 0x95374a8a9cbf28aa4af2388524746a2089a2c92a6ea3c69a4e49d7e1948d25552b3072bca524e92924485264ba13e614a51a7d28ea2a926ead30d)
(br 193 (br 134 (k 3 4 0x5152d5a529) (br 167 (k 4 8 0x5da06aba1eb362c95a3d43) (k 6 15 0x14516b28c2f41c839bc771fd665f9495151ea18fb7b143afa6e878a3264a92c4e21c479214b1265ba50d51514fa5d1474ed6647a8673))) (br 200 (k 6 10 0x992a43290d4a9ba3ea741f53a4ade44e92a4d0b323cbbaf89d2159e375568bac4a1a1681a12a2ca44694d2c9826e9414e92b15) (br 221 (k 6 11 0x13e86a9c86afc549767d15740d63456d657dc33c9695dacca1a9a0e751585459694369b0e5161e132dd2c561a0a6fad) (br 228 (k 6 11 0xe2b367425567791664725aa0a3c9ba827d33b454354306ed451528ab4ac4e22089bd456912a6e8e34dbc88693d8731686d4ec39f) (br 235 (k 6 13 0x9491e5de9c59dec5da169f2d30d026d4529585459b9bad2b0e53545879531bb4d96867de5455356d58683ad) (k 7 15 0x13349d4550d0d1f4832c2b8aa68a95118515a6cb496a16a1b74a78dda6a86a2c3c2ad4d4a51d59951bc91da1cdcbcb461371a265ba588b13896d37482b0d04a4a9a2a4992549d116a711eb12ec599765397e3e92a1b0e26e92a31d384b94647accbb166dd152bf1f49ba5a87a56f61527d20e51ad65dacc95a3c81a6669d0ce61f4dd2553e28b5f3752d5a61b9f)))))))
(br 95
(br 200 (k 6 10 0x29a94abf3321f5340c4cd163161e51ae6214a32de06ab0a2cdd278195f5a666bb15f176c550e668b93353d17506064cca93161f6b1695f4dd4de664ce4e50e1f2b) (br 193 (k 6 12 0x51ceca9ae6b5a7695aed6f051aec8b2dcab9ba922dca9b14a9524d59d8b795c0c57eae65c8f4885dd7d37a2c9c29ca9ad8c355a570f) (br 214 (k 5 7 0x5da56c5176572e29499e65e9b3347451eb6b58dd99941958a2c5ea775) (br 221 (k 6 11 0x5ec8b55c959165bc0c2ccb645ccc316d6cba530f0f645a56bd90f39a8c99ae628e6eb4aec5059d55549be851b15512dd276e84fa3595b685d28d3a54e3a28b555a61b75) (br 228 (k 6 9 0x2ba96a8b0317695a8f6f2be2ed8a8ec9c8ec3ca395f50e6e2a64e5396f3322a48a8ab78a8e1c675be665ed8d5153393a1f75) (br 235 (k 6 12 0x45d6c3d91e51cac51cec4ea3a868fabb13e5055570561526fa13e8d656da455314e8819475523dba5a52b86a3b75) (k 7 15 0x459673340c5154393a8e9badeab94343d378188b99d6c28d5b22e66a9a86aba068bdac4de1e2a49d29e668190f51cac146c51475f526063164e99cec5195728ebe55ca3aa92bb4aec4ed538aade8b8abad21a546a2cec2496e37546a2cde0695854e1adeaf6a7d7cabda48acde664eca9d5c9db2e9127745176cba6f33938c549e1f75)))))))
(br 88
(br 200 (k 6 13 0x1311094c45f0be2daf9095150e5a6525162e8d262425335150e255563459f1d1a24aa744c6bea4a8681843d7cbba2afaaaa830d1032ae62d494134a3add) (br 207 (k 6 14 0x1a75757d5b49f0a94aa7451553afafa516ab0d32a81a62dd2a31d103514e623a4e98345de97725a4ea3b6956d310d4c137507bd8911757d5b4a2a1e51b52b6a34dd19f1d449451a72d40e1b83) (br 214 (k 6 10 0x4288543c750d3744c62e8d4a43751d9ba564b50d305073762e4b438b750d678dd4757d558dd4365383) (br 221 (k 6 10 0x256de9cc87e9c2552e6e98259a0f7b23aa28ba1c557206a343d1a245ba8928b0d2628693e5255327d7b434764370a435524362f75) (k 7 14 0xaeb3aa7933b68bedec5d53e8a849228d19e3da0e515a22dca94aa748b903516bebe97daac34609274897d34b744c56faf8d35599f1d169b6a624895b4b5692d33b50d0b262b4cde8a25a6e93b374ae062bebea5a9bd143ca464e20e8d2751d8494750d3111a4ed161f8312287a66a8a063489d5f4aac368a84898d7cab33e3a2869dd752d25b5155433ec254e62a8a534528aa1da707c9)))))
(br 81 (br 200 (k 5 11 0x14322f4515695c3c9ba56a4c0c9ba9aa4c5428a98d7d174a51a869ba8e93b75) (br 207 (k 6 15 0x13a6eef458c8b4ed0b9bb5ecba568391ea1dec4593226d825398a5da24a2a070d37a614672a517bd8b34fa1b75) (br 214 (k 5 13 0x2349891add4750d12d58cab9ba8a4dd7322e2e87ad611655cde0625b3785a5643e8783) (br 221 (k 5 9 0x5345998a5d9568928e9da86730c54c66ea3a56a1deca2a070d21a4770a27ede8b95375) (br 228 (k 6 11 0x17694acd8b1bb5528aa6a3ac523c87cc4a2a070d50ca289fc6aba51d95505316e9314ea3a5161b75) (br 186 (k 6 12 0xc5256f65f4ba2ccc1675315769e45c992cd3e8d18a2c92a9d0cec2ade4ce62dd13b1d14753d8954d1d999695568b0d) (k 6 15 0x54d2b58cd337c9da169ba87452a64de1658577a2d5cb6a8b5102ed3b598bb62a5c2ad2e6f9ad734c66e958c58bc0c29f535dcd59b93753d4985a2ea1c5494a8a98a8e95a8709256558ab448e70f))))))) (k 6 12 0xaaa9329454a8a82bca2a0a9413ab2b6d12e67a0e8aada9d12220ada84d74306a24ec74293794a6ab0d))))))))
(br 129
(br 152
(br 91 (k 6 13 0x4dc9dab6bba66a1a4e9bd64b693a3ea1a8edd4aca3ac1a1c4ea1a84a3ab121a8ecbc2d884cec96b5956bf) (br 111 (k 6 12 0x22cab156549a66293b22cab51d64ac8f645e445593e51a766b2768713a96a3a848dd27722b12a699a7e9d917132772f) (br 96 (k 5 9 0x53aa45a90ecb95253a6c18d7e6794f4311ab788d8ea5ea688d94aab5114d87a1b27) (br 61 (k 5 9 0x44d2f14365d0f5392e4384397eae4a5415654d43e6ea3) (br 56 (k 5 12 0x9da7ca926c4b62e152b6a87534bd17b8a9aa090d9491750cdd5063aa3) (br 51 (k 5 7 0x33cd325c9f2ec9b11a548892458a112b124536a3) (k 7 15 0x163572ae3f17e58d0c43a6e93cbc468b929cb32368629c4f17cdb12c6f1dc7f21d36434dd5482448a5a8de9713f50eee9daae774dca691a4ea3b1762a8c4f88d50c8b8ee4bb1546530bf21d132c6ae2c4a6a1a5e224412345514e378ee3f90e9b1096ea1aa909b87831146aa535599bb15465d)))))))
(br 160
(k 7 15 0x45d791bb432cd0d22e29d0b21d3749d17b991749f122e502cd08eb0438a8cb7c8afc3a9435893a4e545ad86ed152dbc96d6b4cd4b4dda892d334dd21a6eafb4342c96c5d0f8ad64374cf23a7b264c12fcd61831d374cda18dd5b460b36aa24f1d5b4dd335663edd41c692188b56090b2764f973435550d519552e57956d15565aadb14d4a61a28cdf2dcc18585994e9bc2d5150cd32de2b2f)
(br 132
(br 88 (k 5 7 0x21b5b23a66da4628d666a1b3f08d62a1a53b3c8ea1ab3) (br 104 (k 3 6 0x599ba5550e3592b59) (k 7 15 0xabb34bf36c2ccc51f4ddc888ee44b25c9441bab6a9a86dc59f5197e6d951668cd2be94a6f51c89c41ba9d2a4b520af2389722869cb6c9cdd49ba9a9ce0d59a8951d0a044fd2754487c18bfc892a4cd430fb790a45a686a7a8a9be449baf351aca44264b930902488234b538902a316ad537c9a18a711d555184912050b61)))
(br 148
(br 102 (k 4 6 0x3ea34a926ea2c2cd31694df7743) (br 142 (k 4 7 0x545453634d162519b73f4bc9fabf2b2bf43) (br 134 (k 5 10 0x42d4397a265f962910d1a1a9aa4a1e89a5e9dd649da7e7d) (k 7 15 0x1a291041b4a2a608aa1c522a2df4292b331579ac85ade85998b59d4a8a45d735d2f2a18f410f5998b5910455ae9342a29ca8b0b43eba12238982851434e582c8ee6fa7d17e898bf44d1a3d9435453e97a8b4d))))
(br 156 (k 6 12 0x12d4dc689835513a6ea5b430b12fe5a6eacc5f589afa762fa4ae54d1624aa25b71348dd5a4b4d6d15ac969a2c3444d0244d8238aa27d12754d0b53d3f45d43afad31d) (br 90 (k 0 0 0x0) (br 164 (br 104 (k 3 4 0x15923ab14bd13) (br 168 (k 5 10 0xc4a275f287534bc57cd59faa693a5697a871d2bf71) (k 7 13 0xcd2e44eb1a62a164fe2a6a83da17732ae439ac89a5ee22ccc507b42ee6359134bdc7621ac97089598d662e47429112f4ef124be3aac8951acb31ba8eb150dd095f4b46e8f3a15a7826149fb744be3b69c88dd436e2b130697a26383952a9a9348a1af2c3abebeaaadd4b6b249d9a2d2b16d5a1224618eb046996b2ed3f59861122a2a3a66ac49fe361a19eb4e5c6312ebbdad3f2ed8b61))) (k 3 4 0x62ac48ecbd13))))))))
(br 150
(br 160
(br 151 (k 4 7 0x48c91a86ab287a7292871598aa0e85ced4d) (br 158 (br 38 (k 4 7 0xb52929512266b74591f487acd43) (k 7 15 0x8bd5caba44a35a451c3cb505d1cd4f48cb5479233c9765b03dbe8dd3348a2e9aa071aa6698a33d2a5a85455d0f3e9234a895335625a88c2e87a2c98a6e99a312d2aba1e5196a3f256a1a7641cf291ad677)) (br 109 (k 6 10 0x54d274acb1a77171770d27693a871528e9da4f0724e3199f0b28e53e1e4553b5d9794567e93f244aef2a892743e2a49e1759) (k 7 14 0x5c57954454972488fadd172b158445eae5e67645ccf4eea6526162d2a2b14306f2a4a54b958898982b1664609623be54b498258df5452c93b5ad0742c9898283ac4de25685a8d07354c127695a8e85a0e938fc312c6aba4e4dd190742c95de6c255cdf276a3515bb592c22a31748d1543eb2bf))))
(br 152
(br 137 (k 6 9 0x37c9cab2a895160cd5a6d5c356aeaaa9b3b1579da9b3309f22eae519575aede2776f454a76fd4c26cb4decdbaf8d53126ad7d6155e7660ea73f) (br 109 (k 4 5 0x2ec6acfc8aa1b3350c8aa9b53) (br 95 (k 4 7 0x1332ed3749d2324f17286c19570f) (br 88 (br 207 (k 4 4 0x10f41ca9c5cc49a6436b33b) (k 6 15 0x182a2976b591635459304d242c5c62b42c485dc36b33b50d332b32327631667072870f18348ea6a1a67ad)) (k 6 11 0xa6cecc486986a9b5317163d0dcdb126a94f31251c1d0f9994f49c629471724f0da997937d3343e475917b55cd337cb8a928aa1f3310dc4c8c20cc58ba4649ca4dbd4786d4eb287)))))
(br 168 (k 6 15 0x2beb8a8c5d9a77b55cb51f5a11156d0fe16af25c8bcb34b9b88fb9521e8998942d2f838cd8ab72e29074551ad091548d71cad2448d15a4b5445566e0d654d) (br 172 (k 6 14 0xaa812d5d6928cb544ac4839bb61112b0b04839895e6466e952314454cd374850e86ede555d282562a44a9186e225e86c1d4db0889112b312b7922b55164b0952a2b758349) (br 176 (k 5 7 0x12f54c6290d48df54d17966a7ab6859ae56dbeb4339) (br 96 (k 5 9 0x19a0b50d356da3e96b7115fb68fb7d171d4b2a5359a5f68b49) (br 164 (br 72 (k 5 15 0x1895f449d154a882869125c98a6e99a0ba6ec2c9ea6c62334ee745953349a18b0f50d0b71) (k 5 8 0x15348d5d4bf63895f4214955cb2a2c59a2568b71)) (k 5 8 0x3464d9bb791465aad33d19a336a715071226da2e22e9c4356e242a259a50cb35cac433563a1))))))))
(br 157
(br 66
(k 7 14 0x1290566bac6974dd23663151315a49128e2b4913155e2a918a6cc60f330e227ac51444f98555206c211a4fd8481d08a1cf4956888d335621625fd754d98c242c4536f77184c9c3aafa48d7d2e8fa2c4713059a28dbb39)
(br 52
(br 160 (k 6 12 0x515bd1f56d37486ada6ed646eafab6a1ab1334bf0dd8aa0e93a8b2f1278394686b6c6f97693aaf3d) (br 156 (k 5 11 0x2625d21a75355c1175514cd5b6be6e8d5b4dc43ab13a13044e8fa309837d) (k 6 15 0xbee84488e24fc5496f1518471a4dc499a2a204611049eac45984d64bea9ac113d516920dd5356e6f9ab09acb449f9a66fadeb4b8adcaae3137536e665d555849aa13f3adc7424359daca9b31)))
(br 38
(br 45 (br 160 (k 4 8 0x1276e8b237937154e53f) (br 145 (k 3 4 0xdd2268d16e60ac4d5) (k 7 15 0xa4dc561685394a4aeaeb312c242cd59ca925d56d5766242e535f1761775fb19be5b489d7e6693e6cbaa7a89931aab4c29b091c48952539b8939609a260c58dd52f989a7872eab8b7498a5241d57336128b86acc5a13462a4c5094a67e1d4d59cda46fac641d0999837cdbc4a5e6acc5094a67e1ab314a62a5c64f73))) (k 7 11 0x2e2688a384d8c6fdbc4f612d3262689be162a334cdf84d5ca08aaa82a31feae505be44da7392ea41d9f4256266939898ab97cfc9baaa2d6829ca932711351a4e69a524695548d3e4350919a6fca56211b5fc4a5f33))
(br 31 (br 59 (k 6 14 0x97cfd3309d4f4cd5891a4c561345aa3461709083ac6bec4a1657daa0f59d2747dbe844a747db49896ea4739226588df85a5f2914641d0d5899a5f9276d8df97a7b412663f91542d1351d4749) (k 6 15 0x4c4c1113688e240a6260a3427eb719c711ecc186a268bac45898268a725750d53662d524f2f2f631a570b48c41d0b4a515ba8ad8c6b297a7a49e9341)) (br 24 (k 7 14 0x12927e376137121359127588c238d24374b9225a1588e339145a486eb7e521fe72d122a94a72c12524fa9ac491a6aa5f3110d5b6b25f99a49e5e6da7b4110b84a929493f45d271125cce509213a15890d50d393150214ea1a13712135919a46b4329489490b14f61359217291bb39689454a56928b594e5824a5895349fa3484b552f988b699b7528b2f22b594f6825b) (br 17 (k 7 13 0x13f25268b4258ae30910d42d29a2a7e8ad0486ada6ece4a6cc49fa8a374711ba38982d0ac44a6aaafad3610ddacadad19c8bcb525c8e23356371163a11624aa7ad184846983151bb394253f4bd4d98ee41c612aca524a52f688235be69977092ae6f97669ce56260897a533f21a6ec54b8b133998e742d9a6519691fcb93367e5f5691fe7229d4744d0799885b077b635339390b3468b49) (br 10 (k 7 14 0x13f1aa30b42489624f5a30927e99cc46aaaab699a6ead291ce43350daa90b6e93f4e6beb4a47490cd5b6ea49db649e5e9ed044354d374cd526e265d3f44d69556c24cd824f48aa8b496896121260a26b14bcab9a6a2c2e52159afb0e69c34dd9c8acb4294d756d1a691c34dd53662564a2cbc49dd56e99ab6dd4abcf6825b) (br 164 (k 6 12 0x37cd328e8386f3f5a47f25e89a8e83ccc5f5463fce44350742c9b4891599c9c89d144fdba9c8c15c6aaafa825a49ed7d4f1b73f1a3278aa4625f3f37d33283274e60e57cd3898bdc9d454e6165b) (br 160 (k 0 0 0x0) (k 7 15 0x1290b1334cedd4db84dc484a4e42773591592c53d84b44c15842c73a388b121c9544da257d69b0982377ab3922a455be698d327d893567244d754be7e2fcdb99cc435672374d52170918466b3a33612b14bee21622cc26b213ab14f5222c43547b84a1699d653d44d2f688b1375821ab555a6c233ab13552f6843767e699be99e2437e2a3766759536626e486a26b14bc5b97babac669c2e525b))))))))))
(br 66
(br 185
(k 7 14 0x15953499a2ad4ad24cd0faca9b315f45c517879234567e4554334e67290dd1ba6697475b8b2a2d6bdb4459586b24cd3f4f6fa62d554c69b0926251e3a8390b28e9fade97e2c4f48d58ae268b14adad73150e1e27b0f27e9eabb1da898b50d0f42d0793836e8e5ed5143a4f0f48caaaa298c1e6617e6d946dd2755d2e2689734d4f62b49)
(br 199
(k 7 13 0x27a8ba8645d159f91550e67291295f5599baa6a7a9a9e8b0aa47d9f88ad66870925e54d13ac897b747d5751394909a6cc416f1d44d079f90744e662635f5555723a7f4ce4e4fc59a62a1d5c91f1ca192fb732fa721c238b29884759ddc4397e33e1c98c9e1f49)
(br 206
(br 171 (k 7 14 0x57487a128d0a89761e93a135906ece527ac9d457484d64ba5651bb92bac889bce527426b3ad159468eba12d268d8552509ace541e892b689d3348ab74305316eada1c59bad229094e45c8b9226629d63448a62dd1f440b34ba272dd5b49d3adc468ab24fe5298a134d09eda692cca4e8aab22c67256e137d) (br 156 (k 3 3 0x5f569262a3) (br 138 (k 4 10 0xea6ea45a153529155952e531) (br 147 (k 4 10 0x2a23c9a260a630f41d0b5f555) (k 6 15 0x51cb4a46bec75072569f9a56357b5d4cd574a6dbd7da389fd1c77db9430b6e3d1c67d3963438cd5746751eee152ac97e870dcd595c675df0f0f)))))
(br 213
(br 164 (k 6 15 0x5bcfd2716f11ccdbb8ae338b350d31abb0e4c497439434c64f0f13d878bf50e46b4c5459a865ba7293c2c21cd348d8a47a631326691a6307) (k 6 9 0x2cd4312350e7e50e2a99ca49193d4fd8a4ff82c595f65529a1c248397d57d33a1937e08a1b2aacd7f17391756e91ad690941ebac6889a5edd576524be9b31))
(br 220
(br 171 (k 7 15 0x669991f5752755d336b25d1bad6b1a9eada4e9d48499a0f4694bcc1aca3498b1ab693a216bdd651a3ea2fa1149585696e8fa66868b748d12adea74cdace544253113398a735d1f49d634cd2e898b758d5b49d3adc4565a2aa982b8a928490998d3485a2699a2a2870f4cca1c2d07a4943555951f672346137d) (k 6 8 0x13f23b274548ae34a8a168ada5331595487725d66474b962a622a34716327a1c3c98ac222d6243ce2a3))
(br 227
(br 164 (k 7 12 0x41e7e50d319c87f6349155d3193d7d3317b5ad5b55d079fa668aa876909755e7e99c8ca7a7e5ed6fa3859a6297bbb0e2fc85aa6a1a5eae28698a5e4e23c99a473150cce27e68acc8f172c54c468d0cee44c8f62d3125da7246a9d5d0f0f) (k 6 12 0x14d28e9ea869fa672926648d4f4cd3f4f58a4f53f4cf824cf1635b5d4f529a1c246eafa36d5b42e865f71739115685516e91a5b53a48d3356ebac688ba7edd576524269b31))
(br 171 (br 148 (k 6 10 0x4cd2350c9fb32374cd2c6e2aec2448e7e27b435ad239cc5c69abee98ab26d8a56ed698a470f22f1318baeb32bd891c3e930b) (br 190 (k 5 8 0x2870f4cc93aaaa1c2d0713db09a258b16aac244e8faa1aab39) (br 166 (k 4 6 0x1592e4b320e87d250921331) (br 202 (k 5 10 0xaaab254662a49a2dd1828d131426b2468ea345badea74c5aaaa4b358d) (k 7 15 0x84915316b24c509bab0add6356d4f4a8b32c298743d994deba3e9312c53a669616667a2629ced4a4d5585266ad991666129cd747d1174e66284a74cd2938db89748aaa284909b699a8d1611bab699b718492362d559c8ad9ba3edc5852e36d63663ad272988dd6356d4f4ea4c5494251ba1))))) (br 45 (k 6 11 0x288cea1cfcafa872712e93927598672a4bf6295b48e6249d5f2bf47a1c3c48dba4eaba305713469a5667b1527e9c8ee43a8f1314787a7293c2caaa6307) (k 7 12 0x41d1309b238ae3397749cb34b93125d2743c3c4aa7a669fc43e62b09432a4e258a8c41c3728e7e9c90b4757d9390744e6623aaca625c99b472b68727a3346a4e9a37707b5998aa1a6327879dc41d1d42cfe474b94c46b2628f50c3b90eb38785bac5463f)))))))))
(br 185
(br 59 (br 164 (k 7 15 0x1274cd3d4551d48d1324e99a86919234d933898950443d6cc5b936c15147f2d90f44d634fd332dd0751cd77b1134566655d7729e1e1d8d3259134ddac34cdf48a1e3f97b4fcb32d927515331370f0d85616c7621e5b2589743cf75b1275152e3353d3f91551aac6997560d3d4be4e8a92f87c2c3361e8aa66db) (k 7 15 0xbdd654d12726e9fa5f8d515155a6e22674354537aca9b315f442d23b886697e93dc491d757b436b256561be8d14c69b0927e2cccf2fe1e999a636ce24fc674ccd33d9822c57727d2f5196f2914356e2e85943615319ba46979be2ad2326d6b56d2f9f90ba290b41e4f41)) (k 6 14 0x14148d134752ea396e83cfc4f63b5123a2b357898d385d14558cd5d4bfbd93d3f90b41d0dab90ba2c9c93aa29894d86a268accc4f97d174871d4599be619a75f5351e2a58237d470f))
(br 59
(br 199
(k 7 12 0x50ee249e9b3158499a63595f489937879438a94348e7e44e67290ab36d8b99959a1ab6143accdd2785a470922e85a6e97a466f9434dd2f48db54c61e56e8a9f94393d04afa466995b4752344d079f91d41ea24fd135a5238a8a0d8d434ae4e455135a5239993f27e97d5c871a2a71326f983771826fc9e1f49)
(br 206
(br 164 (k 7 15 0x16957d2334c5ac66d6d2baf8a31fd562264495686d7da66eafaaaa473f246a3ce4286add7cdd4a67eb4a47151b663491516b685a56aaafb271625595258d434ad4655ca75dd276f89125e89b45514c88d5351d5dd830f) (k 7 13 0x12798d357966443d8d5d52745663715a42266dc3e62a2d657d0cd8ba1e85abab8a1a50e2a56d6b48e7f292b6aca8e938b8abaadaf73751e1657d29566862fd3f91c245c5295ed0baf9592fe464a4b699b95b4aaa1bab1226d1306fb39))
(br 213
(br 164 (k 6 12 0x42ca6a168eda4d322a51aae83ad651616a1a575f1be41e669fc8c58d434ae4e4bd2b9fd0495a2691a7e4ad3d48eee439434bc8691a6ea9b31ab869a3c9937e4e0aa68e5d4f0f) (br 152 (k 4 7 0x10728297d6ca32b3332e2aca52a0d0d13) (br 160 (k 6 15 0x13f49c62a2e93a869fa4697272bd96686ad685a46a1862290ab42ec6b5ab691a863f1b697954b5923a19ac51a1e9ca8a93ed493a16c3) (k 6 10 0x14326e9e9239f93d8795d33543a2ca4859434cebe699ba5e543bea6e50e473926687a4e9bab68595fa195921cb12fe4709))))
(br 220
(k 7 13 0x17113f4355d87a2a99951a2ca413743af943b4a6e919295f6ab391597048699b71247a15886a6da5497238dc5a14096928e99d65752bb3d689715353d4fea3090a3a2a979d49c8fa869ba5d356e24cd4754537ac95d949134be9b3121644d0baa9a6286adcfd472b6a2c9d2baf88eae2b5a9a97cfd4545533b491534c3fcfd3391855a9a6912c7321ccd14edf2a298a8c68a6446b061f49)
(br 227
(br 164 (k 6 13 0x1a35fada56a1c9c4aebf3f0fea1b4c56d6b9fa8695a728ada493a7f411a69fc8c91ccc91a7e4ad5f4feee435315390e25f234fd43ab97b42cb7ccd43a38479826fd6ca6ccd0b4ae4f0f) (br 52 (k 6 15 0x21a6eb6ac6a8b71262ac99a9ea72a89746ea729e9d484a1a66a34636e2d527284eb4336e3a126284d349cdf48aa1a4f6b683ad65c4cf85a4741) (k 7 14 0x131316e2dd2f298b174d50d6d27ec2cf49ca8684a82cd2b26aa82a6c34aea462b2c197f23bda26999334bd13c5923b59332cc9f96c9986c8999a2b12ca0a6eb650d6b4cd136d8c55c494d74bcb1785436163127e60ae255937bd9b64253927b4125f69adad6425074de662fd2f91a2631543436164d)))
(br 164 (br 147 (k 6 11 0x15541d0b4551d34cc595936d3d1fd45ad8d15c51d546c695d7c25685acc9b2acd34792f475826fc3c476c6a1a5741) (k 7 15 0x12b286ad85199a9ed7d695063a9197b0dc7334ca38995b83cfcb48d391a5e95a7e57d238ea274515f5067e8982da5c7322cdf34e471511341eaa536d22af1541e47332469f868d74cd37eee4fc9fddf6e43889c8d2f2b343ab855952ae99a8f2d689a16a1a8ca1aa2c1a3943435312cd4f0f)) (br 52 (br 160 (k 5 10 0x36c4fea25b9a75b2a2a3ab77b15b9fa5e83dac57e1e9ca4f4325eadc8cb899f0b) (br 190 (k 4 8 0x1094ea1a6eac491304d1) (k 6 15 0x27268a63710e21f5556f445b766268aa29e974b4ab26e90d1f4c1376729e9d48d10d636e2d5086d666248d559c8db62e13ad0cd4f75a4f4ea6a91ba1171346126095b4be634d))) (br 38 (k 7 15 0x4f499aad8321f6348d132829b9592fe462fd7556583b1a277b21e25917558d34dd079198b41e6643e276b10d5753d94aeeb5a2e97a8e6aa9aa0d6c87a72848fe93a6651b6ca8a4e16759654551f4cd9c9474f6130b) (br 24 (k 7 15 0x13336660a678b60d2344c48d625197e66975566c64e53f89dec698f6488aa6690e61836154cd1589643d3344d376b17e4ba1e598a0cfd172d8df0d87b15896505375b24e51a8689a66db252276e25070a4a6ba4a61b0b) (k 6 14 0x515092448d355592834d11742d43a0ad2b0ab22c4dd5567284b356d30a9fcf4ac9aaa0a9b0d21a245bb31))))))))))
(br 160 (k 5 13 0x48c589565c88751d1e25c6721d4660c3d070ab2eccf22cdbb1aa695a165363a83c9cbaa5f3f) (br 135 (k 6 10 0x27ca6ae468aacbe8ba438b13a89b34c9d2a6be1d57d474cd558914c69a8f0754b94d3390ea319a3a91ac1) (k 7 14 0x11d305713450724f0b10b9393f50f1a3f946ab889cfd71a89312b73f53d438a883cc4dd334c48ff1d4f57d9c92750d0b53c98aaf13a2d7c8690dac9aa344c1469272ed39be915304d14c69b5510d4550bb88558ce6796f3f4e63a34515a6da430edfa2aa2515a64554dab87f34d579c96b2beb5e254d5c5579f915998a6ab298cce0f23))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, false), (109, false), (106, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, false), (105, false), (133, false), (154, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 155 = 0 := hmem (155, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3.main
