import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x400061000000000000000000000000000, 0x11109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x400060000000000000000000000000000, 0x11119fff81100000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 134
(k 6 14 0x2bd2322448e3a6193f48e26a3afc2bd61a7a529d89fa07512a39162430e7e97e0579133a8a5f714a63a89c7ca6959618d328f435c5694bd298ea270f10eb4986489394b676b0a2717)
(br 164
(k 7 13 0x1235b53b4a51d44c448b52a572508a12cd152e55e2e489284fe2bd0e478a1122589425cabd2f1f06346d868991a5855144a7a34d7223542bf0a144d7ea71369992325cb5578a122b371432321261c2d03282b8a66a2a125854161c7c46d6685a0691cbd72b7)
(br 158
(br 92 (k 5 9 0xf64bdc4bdb13812c5611155363e9794f8ba1f4122e2dc9b2a66e97ce42a61e5ba6f59) (br 80 (k 5 11 0x22eb750c45d0f4bcfb514e559141455618fa1eaf2b2579929123e57a6d13) (br 56 (k 5 9 0x30d6d2449b2bac092f4750343c9fa4717a89f4a2d8513) (br 50 (k 3 3 0x2648993695) (br 44 (k 2 3 0x1292c541) (br 38 (k 4 6 0x8281185410c240d84b1) (k 5 15 0x30d1326c476a24891dac81063b515c491d486150452a2a76bcac20ff512dd86899367d)))))))
(br 92 (br 170 (k 5 9 0xbd087d74fb414e57d12f07d255671ba0ab2b4db54d) (k 7 15 0x96a9ab72252342d03213174ad1328284c3c28b1d4b54da0c7c23e7b23e9723eb32256933adaab31596afa6757a2828aa7294d759d5f4fa2128aa1f415669b6121221f1d63682a69394a54db0e1446d334ae8a5c42d66f4d8e88fa1eb314d8fa2e87a5c5363e959ee8210f9ba571d5352d456b36d)) (k 5 12 0xa2abd1744c47d3b4cd034bd1ba0a529c891a1e59abd135091355)))))
(br 101
(br 135
(k 7 14 0x29ca914f47616af050c2c6f4bae44a91d6889b50a1a1a297284bf5caac89a342854a9315e4b9525a91342556990954f572212af2164dae4a952a7c4489acf6124f549224a189a3a42ca91fcaf2fd7286b6c4d94a84b248687d2250d29294ae4dd388b91ec89376c209516692388fa5ca7a869bb613084794ea510b4b54b6914a57b751512e3795e97c8da2344b912e9517e1ed634ad3682c3)
(br 139 (br 97 (k 5 9 0x15f20d372fc6717e5b09590c96a469ce4c4fded2f5722c20c8723cbf3993e3391733) (br 134 (k 3 4 0x2669cd4513) (br 92 (k 6 15 0xd32850b10b4d4a98f8bca16a6a3ed337a5c77216239a6871094e58723f6f55d034b88348c7b25d42548a94993ab715225d035ba7c9793e5faacdb) (k 7 13 0x5853913d50d14592548928a9c945a0ae2286c228b41584c228902dd2668a941a2903a7945acb442dc5ba84651c67a42d2a448a08f64fadc7134c9ba3e95c2dba14ab72ec892d4952ada30908aa84655b9a63884cd42b72ecbf2acc96e91229d152650325c9f28cbb12eb52ada31d0a5615239e9ba31da313)))) (br 143 (br 91 (k 7 12 0x28a8e972a12768ea8ad112d8e87f9d89925d695368b4112e3d92d52a2b612e297891d3cc34cd41a2a965365a81d44555615254a5ca1a515ba91ca48a89d5c8b22e4e2a491548c4762a919fc8ac0d4550840d0a4d90e4ba943fa8aa11368ea16b56894528aa5344c910252545a0a64a6aae48cfea2a85bb09) (k 7 13 0x8929663a87234542390e4b90b25d725491d2a2948d117e834511a549a7332c31521669c255e0fa8d1369aae4bb63a94b7a6639a3615d1bab8abadeaf3f91e1bc85852d15154253f5722a84d8c379374b4b84693aaf4385711c87246975fb0c5497e6196ac9)) (br 99 (k 6 11 0x17291cbc97a130b43434d0b97aaf1323697a5689d3c1a2af8592f15e97c2c4693a4dc6d6e0af4be168dadd333726a16e9aa95152be9aaa3239b8b948e5e2e4af85a1a9f11d4264685a2646e9edb) (k 7 14 0x1151568ac4caaa929cc8c13f574af2627cdb218b65da665bc61a3a5c9fc6dd3c5d8da52a7e365153b1a2c314ab9434a7aa29cc8e5e4351b0b92941fef66dd3c9f4be363457b57cde1629b095152f81adc9ba665d9a62e461cde36157378990981a8ebf)))))
(br 91
(br 134
(br 87 (k 4 7 0x25f3f4cd2b25cdd1494b5aea1a5f23) (br 107 (k 6 14 0x1331b5452b4e4565398da2e525298fcfc47545105626892247d034eb0a46eee4e49db48209a34d272712449d9f9ec4894e619a24cacc979765263723) (k 7 15 0x45d0b50ae3394a49cd445391740ea2ac90342e529125e8ba3e7312f5663681a16545598b9514a63e870526e2b09231b4acd14a65e1231b25c8dccd515f897a72c78592d13b99a5ab0d452f2a3398b9715844b9c49f98e96a66a5d45298fb0c8da1655e3e9b)))
(br 110
(br 143 (k 7 14 0x9928ad16057123a5ca84a595e8a91b1749955cb6d368a2372f516765c5151fd458ed043454150e8a2e6372913b9985dd5d4da2d44a694d3f94db8a8a5c545c9b3a2a2d0a8345141a19fd9d5c7122e22ee24852659d27691d36fe1fd9d5c6ea141a19fc3d13a64dc59db58699464b90b0b52d2bab9411c446b44a2a863709) (br 139 (k 7 13 0x12b4f54329ab3a5e9c9394ce864e6564ce7b4114553e724e5455b67b712869593da0da49d93b3e90e4dd73611374cd723e90e4fd15143398e899b45875928a8aa8250d67455458daaeb0a9e47533585379e91b55e5709) (k 7 13 0x1869dc6c4fe364e453e7f1b95b1ca8a862c5519c858ae49cb0d3b8d9572929e8bba0c6e1227661c6d398a94328a2c6922c6722cd43a097f1b8ea5211d30cb3a0a929cc6e5737133a4a9e9c895ae34f21d4927ab6a9ea4b0c9cc753b29ea0a73378dcbc30d4d9fade4754b4ac94a5691d5c9fa97432129d9491677ba79495067f1b9b91528a61a2b2b50e5f0b)))
(br 104
(br 143 (br 92 (k 5 7 0x46caf10a790ba3e95248b4c584fa42a5c4292e65) (k 7 15 0x276a293d61545a8d345169b414a484a776129a59a2a91cbcc8b0a16b3d55da34bd4d616a2b08c8a44a6a3ab523612710529224d213855569abea8a18648a128517452ad67a424288ce84cf57d369614bc84d351a294d76554596850e24992c79d11ac2b3a9ed352f8ed248dac629abed253d45612575635854b4a5510ff099d9755368a969294be3b37)) (br 139 (br 149 (k 3 6 0xa68db1b4cd1523b09) (k 7 15 0x2d6a2ccc8aced2327ea3a8a186a563d3f48eb2a0c6c8ea829aa6691b1eaf991565695467e47d0c8acbc97a5b611459e88ecf682b0891d0eb35b212a0aa2aba5e4bd23a1d3c8aab69fa4623a4890ea11418da7e5db5c81d9e9a57d3fa1a5f37)) (br 129 (k 5 10 0x4550b12b4f53b9fc6ca193f8dc744fd415153d8d93b595418aa6694cdc5249ed463b2f) (br 133 (k 6 14 0xd74bc918a5c755548d2ba6a5ab08aca14b5292a09b57d1748d1f4aca82a4c752d8da5f3726e4795ea7839a9e47c6d6355e8e5191d9fa5f43) (br 149 (k 5 9 0x22b3751ca6a2aa3d3c9bcfc8ea135f0c353e7ea3b1c94a3b2f29aa1a5f23) (k 7 14 0x51c53e36b5aa3230bb4693d5569a4fe86615554d53d51453d1db887a474fea2d2459d43a4d8428aa15553527f435287d4b51d59a47590a52cce6549765d5615362a9fd06373726eab89f554378ff4925a9d96723d43a3dbca4a773f13242a46a1d3c8a94a4ec504fea5455234f8b0a83775ad239f89f4fd7ba7cde36d726e0b56467b494a6372f))))))
(br 92
(br 143
(k 7 11 0x1330a225ee2c0ac226c9758b0c5ea3a55c3eacd154fc924fcb325c49456c22cd3f2e87f2053d0745d1d42e8eaaaa769b410e2428ba47549ba93d1749db093d5b6361ae3f87a2ea14ceaf29eaaa9d2da75a6c2429612575092ea8230caec26c2a4aab29)
(br 139
(k 7 12 0x14d2834314d25d159bd84b0d6c8aab62944da6a464b8db9f9234fe874f25a53589a091d1f6136d2828495b4554db0941426db2b162c4ae2a7b02a2ac21398eb12b2a849118781586b229b81645618485d536833d)
(br 133 (k 6 10 0x2b228cdd2f14d2f49d9bd0415747653374be9e7d07314a7f9b9376393955d4f4bb0c2766eb6a3a48d1d4569b0915eb5a8e61a9e9fa5f43) (br 129 (k 5 6 0x5e56b1f4a39af0927a9ba5f151495067e9ca5f1d) (br 149 (k 6 10 0x2456630d4a8acdca7a8ec727eab986a38de294c351e9e5fb5c3ea9e8e8a561cbc1cd4b4a4b161a1323) (br 151 (k 5 10 0x14916d4d6924fe733d27b234546255f9eadb1d4a543) (br 153 (k 5 10 0x1239ca8248d4b849414e63a96a2a94cdc2fe6ea3a9f43) (br 155 (br 141 (k 6 15 0x11d36d5f05d2753d6044ed34a94e6825c5494249cd063a588b161a948e9624fa82618fa1f48584acc6463a6193d536831511d84a7323) (k 2 3 0x15750d39)) (k 5 10 0x13b4552350e9f1b27aa7ad629ea0ddd6b6b93d91a773f0a0a871b6bd1c51d098da82c7)))))))))
(br 164
(br 143
(k 6 15 0x5a932d708ab5e36a1a5f3b514342a09339909a495842da6afaae94d0b67a5b51a4ec244cae2a096a4552da6a5f1d)
(br 133 (br 100 (k 0 0 0x0) (br 107 (br 129 (k 3 4 0x4dd1d4ad7f) (k 4 15 0x1555049959896529076f4be6f1b55d6352d2b)) (k 3 5 0xa6ac28dc252f))) (br 129 (k 4 8 0x6b9925fc6d334ac46d396bc752f) (br 151 (k 3 4 0xd74ed232371d) (br 149 (k 3 5 0x13fa3b06d721323) (k 5 15 0x9e93d91a76d731c1624fa824eacd3f6ba76a291b55d3991a2a0913f9aea2c6e3a96cdd33))))))
(br 170
(k 7 13 0x10a9cb122b6d7a1c6c41a6f1f2732309ab5c9fcec9ba8e639374d5aea2c2453dae9dce63646caf9792f1099bc6e16322a2ab2b8aa29ccdd5b919414d509534854544ee82b1a66277414f612a2cdc42ae2a8ac2a6a0e3ea1)
(br 158
(br 56 (k 6 12 0x94aa2c312f4e6a294c74af1176493a5ab02a8c244dd354cd034ad170fb158488ba5f515c63a57a72a1) (br 50 (k 5 10 0x1326495281184c8b02abaa294a45412a29b8bba5ea8cdcaf9ca822691545c872454ea1) (br 44 (k 5 8 0x4e5090a3515849105d246c341091d3485a8ac253561a0a72a1) (br 38 (br 80 (br 145 (k 0 0 0x0) (br 143 (k 4 9 0x2d6a2c8d35c5625710d7a6d0484a8b61) (k 6 15 0x1390c48fb6d56d45c0ae2b0971565616254351672a0c6c8bccca295e8ecbc45eb2b0a829ccac9ba7299a564e62a535894fd39283478ea5f03))) (k 4 5 0x24539272815044890361)) (k 7 13 0x47c1146d4c8529121255ea29c904611819c8afc8a0425d154cd044e50246d436268379276205692453f2ce36949374a61220491265098a9094560620e3f6122e51636919595c541585574bc91d448eaa3399b91753d3b2eeada9a8aa4737148a690ab8a36b0a829c9b52d161506369c9f50635d3f1aeb3454872448a96709097a83175da94475156ba5e5fc0d4ea1)))))
(br 143 (k 4 5 0x2766ba6f41282a8941a6a2b09) (k 5 15 0x167411f49d1b5159ba6a2777d9cc6d2d4bc2eca36ba131722a97c0c6ba7657a132b)))))))))
(br 141
(br 107 (br 94 (k 3 5 0xa1cf49a8e2859a6b9) (k 7 15 0x12a48acc2cc834aaeca726c1eca7699233f923a1a164da948f07d45d4a97a8c5191e14638a1ad342c9b58a1c5a885134591947114a95435628d0895d96a0cb1d4f4698e24da1646a549d43562991a25196a6394328d7250ca31392152a4c94638b4d0d26d629f10a1328d1c6da1a35929523a18b52948523e163453d14a4fae66ac3)) (br 95 (k 7 13 0x2e4b5274a15b4671124f93a15543351865e8ba284bd3750a8d0f64f9594a5412c58628626a907b589264fb4c6e8b9112c344e9244ec222ab9254dd9493530c5cac4c9849c42c612324db8987f4d5868f08ea931544cdd2cd7aa3) (br 99 (k 7 14 0x246869ec4a9725e9747108f47cbd6e942991ba289a250864accbd4c8e247d132851e47cf71512b1c4b9af946435a6436169ace4a7a3a8985ea6d0b34d354c8bd2e4924d4b92990b4d4b92e8c344cb93893544c9b51d2c8991d44f3643471284d12890d44d262849eb450d2f6b210250a6d892c489b4d0b4d6725653b44d1d94a142125c947371732baf9234d8dd3466abb) (br 143 (k 5 10 0x43b0cd314a948bb36cc9848714f47d434d14a541618a1a6a54a8d729f) (br 135 (k 6 11 0x2b8dec310a2ed7c42c5d2f0e654a3a868c32f50a9f042a7e1289a527117a2249512a97a9c7f6194a2c4b584a26990a99ea1a89a1c8693d435862c4b5324d3848db34e268f) (k 6 15 0x13b13c4a91250972344b928e6e86a7d2f0d153a1a5f27e2e50d4fa5e6726e9ea1a6f27a1869f13c5fa1a56869dc4c8e25186dae4bd30cf62e4a14fa1a7f1359e93e2a54286a1c30e8695a1a8f))))))
(br 81
(br 156 (k 6 10 0xab5f8d326d8e2adaf130d750d3744d855c94544c4a962a535e7a86c5c5058e256a193eb94362f0b) (k 7 15 0x68a1a474db2f4b1585415c94b170b18bb5caf0bb52d474ed3e545418b9b71f05c9b66497b1f4f91e57c2c516269aa5a81a168b881cf63a2f4a5276b5a9696c7c9fa6a8fa972b40d0ba48a942ca2c7d039488fa168bae4af35e832f0d1282999b6b94362e2969f212a0c5cdb8f8af858af514d75248fa2e85d465f4d))
(br 151
(br 66
(k 6 11 0x22634e3ac745c8ec3c61a7c2f61e9cb5c4e52952626a793d29695a068fd25294e63a4e5156ba3cb9)
(br 61
(k 6 10 0x10f089345a69fa1ed72928fa1ac71ae9f10345d398e91f6182b98643afd1f45ca7898308e68ac3d1742dae8f)
(br 56
(k 6 10 0x1665396ac327c2cc6d6394b0c254d25614e52961a64b09229e9ba5caf448c89375869d8a72fe3ac9)
(br 51
(k 6 11 0x58c4c9ea92b4a529cc7458b5c2c539919568792343d869d8dd1bac334cc915e8b94eab8986ed45815a5294e63a2cc6d48d394fdae99)
(br 46
(br 92 (k 0 0 0x0) (br 134 (k 2 2 0x52539) (br 104 (k 4 7 0x35c5593e5da649aa5aa4ae2b0a82c3) (br 164 (k 4 6 0xdd5849512a26a7a6e98541) (k 5 15 0xa0a72dd3e83a268cb910c335f22950a46e9644a9029cea448e7489282a8a869a941205bb61)))))
(br 41 (k 6 13 0x10d13da88b356e9235e8249292b4e746192945626579af611aea493da8d349aa0685ce42949f2c4bd53c85a6ac34758e40d4e22b132a2b4a7323579131a6b4a531d878d1435ae99) (br 36 (k 6 11 0x15f132a29cc8d031415852957c7ca0a3b0f45c61a3a9f166a6ab691a7e9cb5c21b6351586525714a5398e9154f50d45dae2847d434893751589a3cb9) (br 31 (k 6 9 0x129434579294562642daf61145a0aa34d22654a1681ce42ecb12f58e538c34f88ac4d0f27323578bb34dae99) (br 26 (k 6 14 0x129434579866bd846ea92a8d3434e2685a073912a5a8ca5b491368d130c9f3256d3e885b1d1743ca72acb132485b0dba5e9515b54334e3a4e61a99) (k 7 15 0x14913d3744235d13a4d846ba8b414a44d4d389a1681ce447ca4ad29cc8d0f5788fabe7647c9f29d1743c9cc8d86137619a65d96a5eabd1f45ca714a91a2a6eb1e262ba7f5b4d32929ed442468d34e93815a46ea1b294e63a1ccbb18486d2c309773f4e5ae99))))))))))
(k 6 10 0x44c89cdd154d53326f2b162509bb2340c1f4611c5612c43fa86a19e8712c4a16e8559631d35e1b17)))))))
  · exact (br 100
(br 152
(br 91
(br 129 (k 6 14 0x5aa2e9112f8e8918fa2b770a11f63a95a5214e718aa1b3b16b6306fc351547cb545d225f1be4752937e5e9b88ecec9f32cb18ba2a731620fb2f37e3a8722a8fa1a9b23a8f92f2c62eb9) (br 143 (k 6 12 0xa59775732cd5535610c3246665c92b4ed619fa2a7f2e2b0a9a271868a94c4ad4b4889737cbb4da9a5c8b9b0d1452e2b2f) (k 7 14 0x15f5bcbf53e673733c48b7c2adaa2451548c5f05fada8a9f4d90e27abca2ad55c89d92696a6c9158939544a8ab6c0abeacc549dccc99b2c489723ecb63a1524e94e5b12c6b12e9b2eccb61c5c5a94f32cad9565d9559dcfc5ca2b5754430cb99dce5458bcbc2c52f17699b0c8aa671d8ba7f2b)))
(br 111
(br 143
(br 105 (k 5 10 0x1971751d234ed4d4bcb099a9da5e591625e976651524ba5e7d) (k 7 14 0x52aecc32d45f99e658a117e91225464b93b52c2f5462d92ecb5289bd84d5588a5618d55a9c42d4e263112a79865d86f1ec934ed6a2eef69b1426ea5a28a711ba1c8eb6dd88b59c43adb45dce9535dc65977230ca4eb0c5d93665c5c8ba14524e21c4fa5d4ef126a8cb5154b97899b74195bb6d2d69aa91866687139a50d84daa685daf7454fd15418cd274dd5369335))
(br 137
(br 105
(k 6 12 0x2d4bd2c43693a335625a89d5ea2419a895894e5e9764d17a2f512591625d97a6512d0e4254f49d548b51454a5389dc5d234bd76244b52957a7d22e9796a539770d)
(br 154 (k 5 12 0x22a9fa14a4e74a4e241f4dd529025a942375524e8cd2747d42dd4a8a8a87d842a5434d) (br 77 (k 7 12 0x13d244b12d6a999e9fa1e4f49bcce2f6d276a98cf4ee6eb384fd4d6b4eeae5ae1e20665244bad5e2f7b13bab93b9ba1e26f3320d1d8bd44439268b88a6a84324d3e1229f33d6224cb1538b16191725c895a91730cb1285775f) (br 49 (k 5 11 0x29445af4a72c465ad42945d244bd2dacd434e233cbf1a4c33284352c5920491214fa32dbaa9) (br 42 (k 6 9 0x8b2dac28fa2fcb16e92cb69ba310c7b085acd1942f4cd389292c5ba32875508b54ccdd52c59214faa9) (br 35 (k 6 11 0x4b9227b2b69d96c6b22c5e9865ab2c388ca5081682e71534a1c693d3350d194a11f4b21c4a1428a68bdb2894394f49d267296e962a9) (br 175 (k 6 10 0xcb25c4b99ea51169f29cc32c49ead4aba765cc3b0b2a5af68a1dc8f59c8725ca78793b52e7e29d0f5365aa9) (br 182 (k 6 9 0x9d93b97ec59306b4ef636b1062157b2ba3a66ad3612d7750a11f4853a86e84575536a237485534d59e962a9) (k 7 13 0xa7868ca508fa7527296a7ea5a662bcf4b117a8a94e2d65da0c9da469fc749d98f33d9d445297a5194e5887b2f4a726620ecd52390a59e8eab296209dcbf0aa9a921873b52e7e8b9c6a22b1164552dada960fa75594b131a96a9a4fdbb5154e5c5954566b1a2c5ba8ea7a2ec4fa0c4f976a1186bf0fa61ad2cb13e9da9d537b)))))))))
(br 129 (k 7 15 0x16362c731f4c5a9687334448ca17aa5389356e8711fd3534ce63749d1ba4ea44fa27cb12450e0e2a125ebf2259a2949f28cb51ba4eac5371722f2d4a46e97e658a32fcb12d4e227ca72acb53f8910ca5293ab12d53669c745597e3892d549a62a52d4dc34294e26e942214353766a698449064da44a155887294634d57f15) (br 135 (br 77 (k 6 12 0x9b92d8be6c47686cb64c45e878b22eafdec4de2f7326ea791730e876b25a8a896ac62f5b312286eaa6ccd4b) (br 97 (k 4 8 0x26e6e9967f57d3514a5a962710e2328faa9) (k 7 15 0x14b2be998a9ada962a4d3c592c389125095f2a4d348d8c4f8c7919574f08b979623d8ab52d225f1171572356d4bbb915052d896aa5b188f32d4b2f83392e63c8d15a79a4bd8d3ad8a19a75b2d8d64bc7b659cc25ecb16c7b389562f52d209421a654cbc559a654c5d29489f41eeb625ad6a591628556544a934d228715b549a69a896a18d3b58d628556a5b342f8e6a7897a9751388a7d0d5f3f8cb29da71d))) (br 151 (k 5 9 0x4ecd30fe389a7151a69dce4b1a87452be526a2a1a6a6995b5255330b511ba58aa4d39ca9723) (br 153 (k 7 12 0x2d421d3bab98e30d9f1ce6ea79fc21cc34eeaea7a8e3354f30e6ea9071a3996d314a5f962284832a2a1d6cad9c4a1abeddab8ab56cbb5e8b6e254d96871376760568a8f2a530cb52846196a9b13661aa48eb4d9717) (br 139 (k 7 13 0x56d470b54d8d655a4c54a84bd2b73b0b1549474d8bd0cb3767b57a184da3acb20da7392b69d8714ec508facb4de73512a650d5b31add17eae156adad757499611c438ac2913357a33b5327c20d5fa993e9b30d97451565da6a5e8cd2f5122acbb126893287f26cd5508bd27ca526ce31509d9c463a8b12b69574755f4dd97625152c239db53627271434a1165520fc8332da72d) (k 7 15 0x18f5751d372aea397d8b1165e8d62d99669d3c9ba8e7317a449226a9f41c6ae55eeaa68d332e9ea3a1cb9b1a448b65eb34499969a952c305299a9d9867faf8cd30e6ea387d1bacd2c4c354957a18b169ce44e6ae638d5a7a8f4b0a996266b668753d3b2863e952c3ab96d6385299b435368f2d))))))))
(br 106
(br 95 (k 5 10 0x47d23142284b329cb138d44a385dd5ccb4ee2e97a5643cbb91d0d13) (br 143 (k 5 9 0x1f432d2e5da7e55d2f4fd1569c5cc31a6abccc549a70f) (br 83 (k 6 13 0xab30c1c55b2695750cee659431715734d6b28e7f3b05449aa6cb454a84cb8bccc87cdc6594b87cbc8ba8e9fa5e54cac8789fc5d2f6993713) (k 7 15 0x14717c32ca14fc5c508a98799c899366f03994687c5d3e619dc87a7699a2695cfd374bc4d90a2246d9694245d37878b5c3e5e919fc13654c5d134bd3e87147a19522248343471286b908334d12389726aea72d152cb15258a862e53c5ccfe764ed4332c54c3e6e34e564e4bb1530f4de4697))))
(br 101
(br 103
(k 6 15 0x22ea343c791cc9729c47ad4e250c7322cc621b172d48b0e27d54a941c4dd2855252d333e933af8c62d5179ac4c8710f4cd1f458de12f23475151be9e43c972d225cce2e44d4e53d331fd569b)
(br 95
(k 6 12 0x61c3cbb21e45a064f94e07d5294e44d452e10f8ba66a52e5464cebe711031a52f44e2e18e9e5c98735266539867f22e9994e45d0d0e27d5285d21e4bab27d1649d43586a9)
(br 143
(k 6 14 0xa9a9aee43987572ed0318715054b4c9728cbb2e62e2e4bbb088aa7717978b9a694d999869f16a6184d952c34b854b0d614cd3f0f)
(br 151
(k 5 9 0x1032ec3e94e39a3a5cb4c9aa1c8f0d32a54e8b972618fe45d3f0f)
(br 155
(k 5 11 0x16f2df034cc30ce2a19363194d548ee3f8c353c3d23)
(br 83 (k 5 8 0x50aac4e952c308f2b88a878a526d0f4f8d38e98717) (br 79 (k 6 12 0x2a54a8e90e2ed334d97234d33af933152a521cb9b78a9474ab2e61f171365297245ca554d3c294ab2a61ec3) (br 67 (k 1 1 0xc3) (br 63 (k 3 5 0xc30a91732350d8697) (br 167 (br 129 (k 2 3 0xab1bcdb) (br 145 (k 3 7 0xabb0e975bcd352d33) (k 5 15 0x4546daef5719c45543bba3a61af6b78dea99a71721f474ec61a3aa3cad33))) (k 6 11 0x55c699bd152ae8f40c26c932a4b92ad2e15b25eae95ddcb94762e2a54d99825d4a7118ca91bd870f)))))))))))
(br 156 (k 6 14 0x1172a51334c5fa7e13b36ce35114e29eae9dd0c5d96a5398e478bd67a6c5c94e2d8bd4da7655b4c4ecdb38942a98b8a72a4b51a654abf1797869a5a9da86b944d3f958a550c8baa44ba6e06a3) (br 151 (br 66 (br 97 (k 0 0 0x0) (k 5 15 0xbf61d6f27d46ab9165d98e6988723e1e2a607171f4818fb4f)) (k 7 11 0x2c234cbaa6a9c2e4a53f9a654c5c4d4a981d3cb522a91a3e175755355229da68f0732a656ad8d38a85a99e61cae7ea58872063790ea711645656ad89f9dc5ca591781d3c2254a53972b5519c4224b95a8fa1523fc3da316b87c0d4e1dd867b)) (k 6 11 0x8eb3d3714e5c8bbce95b29cb90da6dabf4514f33ab96b36d33b98a1294b953c7326e0627cdb9dc5c99a9e5392b8b9171ed370f)))))))
(br 148
(br 168 (k 6 10 0xae9612652f3559a8e8a19ab1d5f55d4ad244be3e8991fa19025891f50ca1e14e2b08b3aab1350e72dd) (br 88 (k 7 13 0x2467b61215391224dadcd55544ba465284294b3d25585968a75749eb0d33268d512b794f5c110a4ad863a66ae43346d5f55d4759924692336aa8907197a726a96f0d11d22cb930e3e3b8a34ce7617e931dd1343ec246e72dd) (br 72 (br 134 (k 5 10 0x30d1d47e7e44e0699b7c54a172f14e5fd0c61a66aca064fd4b4ce3ab7) (k 7 15 0x668d46750a519be4d64465226a2a3a14e459773a34b61676faaea546a8a33544763eb7b084763e9794e5fd8686c8943c2ae42a92a54d542690a21f4f4b4a7c6d4356438ac31d1815c4e3451aab0ced132a4fa3285fa1ed523e879a629f1f85c6c85cbd43695733d)) (br 64 (k 7 13 0x47c89a5e9ca768ecf45a99b0d33add0a7c7d728690b4d4dd8990f0e2b92b73d3763a17eb94359b612c28e99a11f4dd0f4b95d9f9bb615c91b40d35aaec4869ba474a96967a2e595352cac4c449bb1d336c3a10ddc0ac64f50d899618e99b9112a139a79c5a55c99b71) (br 176 (br 40 (k 6 9 0x27a8690d8fa1ec323e8190b34d3587ae48da1669a871d217130cd555123ea7a31d72186a52fcbb264b96e96e61) (k 7 15 0x3351d19d6167eadae46a96e7d5549c8879f6b69fcf46593932d4a4cc349c92b8ea1a898a72fcb987b7487a1610b9ea92df4dd0d43c50e7a4fd731f21e8da73776193d5253f4dd2b4349ea1b1f40e764ad0b4dd1f21669c3e3a31ccf34d352730b899c430cb32dcbd2e4f24ed13474dd434b9b491340e722f4922953f09a8921edd1765fc3452ab66eae4c241)) (k 6 12 0x5390f48d7252cf44bd1b4e4d59ec4c3567b4522452a545291250d395c93542e264e68add12a2e5459ed250d))))))
(br 168
(br 164 (br 110 (k 5 8 0x2869ea73234550323b0f25e658c25b859a94cd30cb74c90b1f) (br 74 (k 6 12 0x1232ba96ada85a1eb1a2ac322b3b25e85a1e37d2d3545ba8f4358481cbe3e5853948d2f43e7b1d09d477620859689adf5f51dc488f28567b093223bb1264bea3b89584a16592d5e4b1285675567313) (br 158 (k 4 10 0x32d79c4932b0a7313354b0cec97a1f1d) (k 7 15 0x11330d1d45466a3a8aa6433d6996d85750dad5113968a18e91f668d46697989e144e5156690bbeabb5512d4d49fc75be34d35978cd9c8cd30d1d6a96e4d09a134c328962c2aaa59186668cd4753989994575159d86d6185f4d58fd152d4e51523f036690b27f0f143586da9796e26b6b1f8e85ea3aa123a652aeb0aea4752d97db496a72bce162671)))) (k 7 13 0x2eeada7f1350c26a97a67134552350abaa1d54266df4dd2f33c38b1e2648e86dd0a55e55558452a8497b74918b5978ae3699648d32999f62629e9bc4ec613350b1713ac897b2c91b026eaf44fca18ba4685dce3b3d))
(br 172
(br 156 (k 7 13 0x12d0b5d083a3a9324ec349fab686cf44b51db091d455036e845d3faaae5612965616e5f90b9bae499a6e53e1691c767a18f1d3361a06fcf6f66ea1ad2b2ea91bf0b4d626a10a18999a8e9814d5615c82fd724a942b099fa52a67a19ac8b02552a61a81) (br 80 (k 6 13 0x7b16e9f5dd1d08b4ce366596e6fa14459be1be7b27d774769a211be5bb12353037516ecaa9e6fd8485a866f96e991bed5) (k 6 15 0x50d3d23b0d11b59cb72ce7a3aa2a1ad3a6a8bf143156370f5c8b950cd53282ac6cbf37cd5449234ed2d868df40d334adba91)))
(br 176
(br 156 (br 137 (k 6 10 0x4fd5717a9ea7eabc5c9f92f6399e17a589872f475bf0b2fc4e96237512aa91732d72a4cd45288133e7a58858c34e2a48b14a94944972d3) (br 129 (k 4 9 0x27f172dd2f4b53b4ad0d17e8ba5f1d) (k 7 14 0x13b334c32c6a3c35be9f94f678c329265d15639b8a3986a1d167b1b286a78bd99ea3adca3d0d5f19e2858f0b9ba771d10b8d96e69830cdda2c6e7a8ea6b2f14585a9e5ba6e5f99e30e1b2b0dd9da8a46d865cccf2e658a8edd8e92d2771d25a65b0e1a3031d0dd5ed14c31becb5cd2d9b8b12ba6ea5ab914a6ecec872ee6eb0e56295576056926cc317a50b02b9ad31d37434cb12863acf4fe7b17))) (br 137 (k 6 10 0x2b69ecb53f4ecb3cdc969ab6d1222c8c22d4b12f4e24b52b44972d312d475be6a9970b1624499d4ea7b35) (br 135 (k 5 8 0x95986cb37ca297266a8e42d47a7c6c5dda14fd3d18765a2cbc50d0b9b8d3978d342e7b1d) (k 7 15 0x13f8fa6f4511ba2a7f2f13b51637350cd225458fa7e9ba5ed0a7b2d0bbc7d479da7a18666c6e5e4bd5396c349d85168737436369e89e9a71b978c2ad2b156da196c7433e8a9fa361a6a1c6d2d8ecac619729ea6e9a93f2e65e9592b4dd4b8e8df5751d96c2c2872f4ed2d1cc9b8e8519aa6f9331f6697303))))
(br 180
(br 164 (k 7 14 0x46cb755cd8cbd437145aabb4d5d49ea868513a993544b4b93562a2667a4e86ae846aabb3d2761a6ee0447d1521abdd3d86434bd5d5393568a13bb16562666dc496a8a244c336896b7d2f4e4d566a3a4754d28739214a1a3c47d8648936b71be5fb552a4e4d52725b9ab792d67a4e4851869994eb7355724e5bab1) (k 6 8 0x1733d09d89a9e66c3428ab19c43e973139e866a267186dc4336aa44d436e88eacac0a4d574b67ab1))
(br 184
(br 164 (k 7 15 0x96a462f636715d5392461ba96d1636b1ae49ea6a9ca2a27a4ea1b893744edd5393568a28aabc8d1f456ee4bc36a7a50e1a6ad16da28a58c7d0f2ae9bc6d15b1b0c4354553e368a91b91b342fc429aab10e261a16514a89b42c1926a5fce5124e5723086ab4d0b2a52227a7109d66aa46fa6c979966ac2d4313) (k 6 10 0x91a273730a81a2a918bcdec81af2cecd626dd172a2a0685a5a91d0c85a2a53d374bd0b45e8a50d15b188bdec5ca8b0b0e258972d389cf46698689a5b0d))
(br 164
(br 88
(br 200 (k 6 12 0x50ca94d4b70bf8d94648d136f91d5bce4a2dd48d96e6f9034ad2344ccd436722e495c090d549c45c99a898b734e3a8517237d9ad5) (br 192 (k 6 14 0xb28f95313244a530c6fa726aa6c4d8a2c7d86b729abaa724e54630d1d5b9ab0d4d4528c61bea5859365ba845f90b5b8b7538b71349d61ae426ca92de9a4ae72dd) (br 224 (k 6 10 0x2ae99e640363b5d23b2d1725492d4d7628511da6b3a47762c48d4434c2549c48999a9da3ad521b75) (br 232 (k 6 11 0x96c6c5b9728685cc6cb737cf3b121aa90c78d9462e56e4f4dd6fce45c9126c59950a148690b750a16f97ed5) (k 7 13 0x11b2dca916e24d365491daea5b4d136669728685ba9b0d548b93c9c466a3a11e50c4d376f85cc2d8e5f8b95bce4334a16f94e5c96e5fb545354628d4d2a4e228d0a40d232fe7234ca94d45fce49c8d5751729c8b93c952710a9a6a7e6ea8e36474b523e4aa1a6eb0d6e4b5452a4714e489226a290e4e93666a84dd6f8b522ca7142df2fdabb1)))))
(br 192 (br 56 (k 6 14 0x1a13ac342e97a2dd4d3561b3d3428988e8db89534d59ea551523a86834c4ca52e51d9e93dda872128df26866a3a6109436cf6f227e8fa1f1d3351309a66ae4d58a84d264eaa1) (br 48 (k 5 8 0x12f4c90a47d6eb91bebac342a5352de9a2dcdf9c88b42837d4abd3746d33532a1) (k 7 14 0x2d4b72e8db3d0c34756f1523e35a742f67a8a8794eae423eabadd2f23d865a89b4f49d6f9344d9a630d0a6a8cd2757237cd51b4aa549945367a4f5aaba94d5d53b0d1be4dada37e1654b74979aa5b9754e52f3551622eba2a50b2dcd55386d09436cf4754c84dc4ca2a9454b35bea117252a3a6848535435616b69a65bcf45ca9a4c9aa9d0b1c7c8f2e4a15bc552251))) (br 80 (br 216 (k 6 10 0x22a9ad3c52d1454a1686c4c6aa72978614594e4cc7427242a94912e61637cd54e53623eb92368f94f1d5b9130c24eb3553a1) (br 224 (k 5 7 0x13a969394d59b4f2da2a6be4552d8593d9ac4c5362a9ccec308d5538c79c9331d) (br 232 (k 6 10 0x4f475454d50d4855d4a2b8aba93d6d5a55d53223b1b55d2f23a85d098419a9935743990cd389aa42a76a9) (k 7 14 0x1392e4cd2ba8aa8a2173740d234be731d13d9aabe37d3f695153561713136858b95149b5b86437cd54dada1320c90aa526cb985891a3eb91371d5be844e74253d729d8559730b8988fadc998e99a310d54d8a544cb98596e1ab4521713c8e641ab5d8ea8a8989b1be6ac2c9994e6fadf429110d2f49d8982a985652759aa9)))) (k 6 12 0x2e5995dc2dcd561c54a53350d12a334b91555c85299c4aea1d5652a93d388cd6ad144e89b94395a54b93753d8a899154d5a2b3221ac2cfd7b58d5d40d15d2c744497313))))
(br 88 (k 7 15 0x11d19e2ae96c5ccf2dce30d0d586905550df28ef6af96e37c8f2dca3c08b74f482dd2768ea26a189b2dd438689b2dd5f50e7aa121a6ea249e9039ba265e4dd1473dc0ae49196e6397e4ed1d6154f44d2b6e889a8489b74369ba891ba4eae6aa12d67a7e9798ea31528f3548eade1bb10df8596e9a8899433d3750db990a4dd334bd0d1a71348eae4360791) (br 80 (br 208 (k 6 12 0xcf37c2aadab2291d166e9ed7c95863a4655d5626bca6e44d6353cab26cb34767a31d730b0999f5958999aa911722f4f4ed723750b26691a2f3d4363ab7) (br 216 (k 5 9 0x10b50c8aa46a2a775519aa2a772b04594b0b2f335aac4c4752340e6e9593589b744e9130d) (k 7 15 0x4dd2f4ad0342c8b90ba790bb1ae50d15218edd5566a295952e5455e57343617131ba898a1a17736e4bce74bd9ea1b1d115aa9bab9a1acd2568592b40d0b3769e5568a9da3a152c4a6b55152dd898899564dac6a79665ca3b0b2a48eac6a7ade7a23a9d23b3d86e044353d21b818e94f66851a66a91235aeaab2c2d3589955614dd43677c1))) (k 4 7 0x276268e99b0d2f2b910b89ac6a79733d)))))))))))
(br 148
(br 92
(br 152
(br 161 (k 3 6 0x19b374fd2f47523) (br 151 (k 5 12 0x30ca50569966ad04a72d61e89a3ed321e8fd7c61a06b7) (br 106 (k 4 5 0x1a630cb5a2c7c6d9a66b53d335530f) (br 101 (k 6 15 0x5055955515ababed28c39a9a70f21ea5a668196e91abf37103abac6a5935a2c7c186afa466d83892ec34f95f5731e1f890c35057ad691f4cd374550fc699a8edd42d63e4d4d387a2b61) (k 3 5 0x40e8261c7d23)))))
(br 160
(k 7 15 0x97a9e9b9379fc2c40d1d9b93b4757e63a9e9fa6697c5497a7e6b8d72172f9e94fa1c6c35e365e68a5dcaad156611b9e932aba96b0d3d3b47545b485b8615f832b49531b6e9613767f1f0aac6d575869e669ae8e9aa97a8b0f)
(br 88
(k 7 12 0x25f0f1269dc6d230f655a471324645c7c53cc3166379ba99978d74b63635d1f2bd236ac2c1469930dae5794e46d7e99d0c47c61b5c214e2bf8da733526c6198e6b8dd2fd3f50cd78d9374ce46818911ba990e663b0e3eb7)
(br 72
(k 7 14 0x11f48c1f5558796e29e298f70b2ddae2ea2dd0b34ec2c896b5867b3f225238fb542dcbf51cd79e8d7899470d79f9673d5544ee7f498fc6c61a662ac99a06b7598b34486bcf67e584b72a62b2f0bd619325f51d5aa6647d0348d1b4cd15aab0a1af4f17eb517ec34bc91dac8ea3691ec67a0cd9fc7d031ae8fc6ec343)
(br 64
(br 192 (k 5 11 0xbcc2d0f48d1b44c4b54a9fa471f0d72f4bf216d336e3656d2365846cad85b5e7297cf4dd) (br 200 (k 5 9 0x4d579614dd5544ca1e44d1d5391b43d154b4d2da539a796b61) (br 208 (k 5 8 0x13e8ea2695c6c87a3699b2c4dd13b0ce434d0b2dec24f9572f) (br 216 (k 6 10 0x23723614389533d0a79fa6687b74bad541af7947d0f4c8c74dd1347d0fa78c743d4e156d32deba34d6b61) (br 224 (k 5 10 0x9ca3e56de5551598da3a85a1e4be262de6ea1a3f61) (k 7 15 0x29f9d29ead4e4ce95a48e737927b8508ee74e256b755510b24c9f36e362ad0b50e5e2949756d9623b5d13f8fd3ca75b8772152d32cab36c6ba9e53adc3247c5ba172f14aad8f6cb2d743e486ea644529e612d27d16fa316f8716e65de45bd74a19465ba9cb5188a72d4f229f0b4751b1369ac4e7361))))))
(br 176 (br 40 (k 6 13 0x4556e9a9f4ad294252d46598647d035b9aa791154b6169a90347d6ea1864c689a50e5aae9139e8d38eda49ea0689ce41ecd58590ba18ad355a69a8af31d0314a63c7d6e61) (br 32 (k 6 10 0x1aaa712e63b0c6aa645ea2c6b93740d6e44d7e8f88fa173f3771abd93d2fd1342d1f63869b561e61) (br 24 (k 6 11 0x4dcd747c3d9966ac2c2653932d4a2bcab5e9aad32368fd0c2d4858dcd46ba6e63a064fe3eb705eb2c8fadcd5a789734cdd3553244d0f53887a5c8da5e5bb1d8612e81d0c1ee36659333534d6a71) (br 16 (k 6 11 0x1153744b89b25d0a2a84a5ada432cad6d96e2ddaa374ba191aa7925681a27390b74b95b448c74bd0f8a90b43e7e42d0f6e85bcfe3e61) (k 7 13 0x10a1296aa561513454dd2768e91b43c97c7e9e4ed1d9e8d74bcd58994b4bd0b40d15a1da48da3e89a7a6e91b4bccb2b46194eb70fa5296a1a8aa9916ad5b496b25f5d1aeb7354c32d792190c329cb5528c75e88a43cb56a9e442e569ea6e819374be273908aa5b576b93f63869a7b2f35c6bd0e3635c85cbe266357b2d60619697a369ec2c979966ab4c9b4d61e2c63551ba799a9dcfe3e61))))) (k 6 12 0xbd595455f489cb4d88c31d14f47d478d9969c8b734ca7c2e5e51d2fa1cf421f4f475139ee148d9aa48d3756eae47d37a1889b5e737927247d4325e3653cc34cd6edd)))))))
(br 76
(br 88 (k 7 12 0x272d89b68a34cf4638c7598bb30cc73567f1d23427a6917a49d145b91a916b88f8b7232dc936189cc8c97899694fc49c8d9aad0cd1a55a8e8cd15561474669aaaea3b5123a31a4a245d98e6a8a966c3448d1b6fa1e8f90f03bb7c9f6695f1f6996612691b7ca712e57c3d2f618af26d6edd) (k 7 13 0xc89132c99add1f4ad6143355a6ed250d10d6188dcbd1f37e76668dd5e68b412a2ae94a2bd4523ec2d45136e90f9ea1a7121a699ba66a0416f91568c334cd5336921747d3889794e99a268fa1ec33361a91))
(br 72
(br 84 (br 134 (k 5 7 0x81cc5a6b710f4cdbec315acd0c36fa5e8f95e5653140d6ed5) (br 152 (k 6 13 0xba37d0abd1be5190a7d043d231aa7adf28d7a3e9c4678bd21cbf6f99a4bd866dab48fa46b717a43c5ac7d5a10abd174cd44b5543) (br 158 (k 5 8 0x17461a26ac891c4f2237ca7166c32d70219e3db0d3ba0ab444d9e2dd867d) (br 74 (k 4 8 0x6196e699aaad1742ed747d) (br 62 (k 2 3 0x19133489) (k 7 15 0x3559a96981237a15c6fb4903d96781a4e740856fa366ad557a24cdb35441af422854250f65e9743da155ace8591d4bd4b5628919a328a194e41b0c9b4dccd059aa91f1356e445ea5a27689d2411227912255b8514f0b761d14ceced1356aba71)))))) (k 7 15 0x98b351d2f442eea3511b69a16850cad56144bd1b26855ceb0b612fa4be6285aba2ad5449a268f8df9191f40d5b29e86525716c5915045068ab1a975525b61859364cd030c3a49071f5b91311f50efa8999b4921e8fcc6a26448fa2761113248f20f3bd5e94544e5b492873146ab45ba3a369614746d216366a93daa91348c89d455a950b742daa3549523cb7978c3334bfa1840d5b2f50d1b0d))
(br 68
(br 88 (br 152 (k 5 8 0xa934cad0ad335a633536214cd54b7c545a64d952d523a9ba4743) (br 134 (k 4 6 0x34a3b2f4e4a18d2ad23ad5) (br 110 (k 6 12 0x24652b7d4346ca30a8c7d5b50d376f8c38d946712376119a34ab41865eb7cbf33e26a1a568da3b39) (br 86 (k 6 11 0x1496f94ed721cc323e2fb51a4a9452de46f986691134ad1f69a6abc93b85b345d94311c87c2d9b61) (k 6 15 0x2160caaab0b51664792a45e8e21a90a616c3134ddbe28a9da5e99a06df42d1da18cd2ed43518715d5612155b4fd238d837e3ecd475ab49))))) (br 152 (k 7 13 0x1c7621870f47f3ac4af443d2347d86ad312cd23f7503961891b0caf0e242a957a674fa62461a7e81a3f752b59a86b7c89a3e35a46b0d0d3361ed528a3350d2a38d52c3ea1a8587886b7c7d29cb5819452d4c38fcbd43) (k 6 15 0x89d24515baa50aa92a5d12451214d5a494956b0a44c91d0cad215396e8a586886a954538d443355a52a1a81)))
(br 64
(k 7 13 0xa1c74a1af53d1615553b35d4a3488fb7d2f50e6226735005794c59aad16e5d97e6b99b0d0b59ea1a56a54294cd5689b294e2dd0413eaf2ac87d5667a1631386833cdb899f50d654e25285f96271214ad6e8714f50d16286de67611367ab4dd668ad64c856746e8e2ce89f56b7c47d3f6fdd41c57552adc456268fcbc6693691d0e62a9)
(br 88
(br 110 (br 156 (k 3 7 0x67a8e97a6f1343523) (k 7 15 0x19e4bd0f5453f4cd7e59936df286a31be5f98691a66b72262769761c6c11e7129e365184bb0c9b2bd6e59d574d5232946195eb70bf33d4a2be97618da4d8bf26d5e716fe2424d4a5e94398849b7c8b4ce2626edf2fcbb618479a49366ab433636898932be1f61)) (br 134 (k 6 13 0x1ae50d0b478d327e81c2d4356cbc5189356a8e81ce487a3e5f90f1ec974fd31378b34c526a393391b544ed1f31cbb2fccf5293647d86295ae1af0347e3a40e62b7) (br 152 (k 6 14 0x1612a26f8dfabac2bd6346d28ca8946b0c748d04dc3d374ed3f4cc4dc0ca4a6f1f26a999a7236fab487a068f8bd2b5a62b51a2951faf9532f0ad15b3d8fa46b724743) (br 56 (k 6 10 0x61a9436a3a4b51da18a948e366a8491e41e73a0a461bea945e8b424904428926956d246389b2951d5b90a30cc74791d6a8a298e67a94c30c38fc4d5b3d) (br 158 (k 6 11 0x2d48b16f393036116e54a3c85152d503cd153b27269937136a712524525b10a68b89c08821870b50cd2294aba9ea19a66aad) (k 7 15 0x33b492aa8523aaab553903244d3747f52334b2515812a20daa51a4b24d49b19d433cdf4a791fa295b48e272d18925a1d69aa250e6a1b536cda4837cc2286a5514cd3c893491673a28abd28a5292f3551b8989b66d272229e9da2616d2581c290f4dd1f30235e8a4b57d5290f66d26f2ad2868d9aaaa85e9648d214879ae46d3989a948192611cd342b355b61))))))
(br 152 (br 161 (k 4 6 0x14952c34cd26caba9f23) (br 151 (k 6 10 0x5a54986a94cd544296df5054a5a9870f19e6a956618a2b7cb530d4ac7859214dd49a8f132825a9862d6071f) (br 106 (k 5 8 0x2a28aa8abd27a5d5d487a3e456ea47d7546ab49fa1f0d) (br 111 (k 7 15 0x6ea1a2893d6b443d3f5167ac2acb8d21edd434e3b116b2acc387a0633cb730e3e86e74679374ed3f4cd0d2ae33a6f2347d865bab42467d2b4ba47d3b4cd034344cd9e61c3c5ba6723388c32dc6e99aa52888faf50d334638913755dad99a0647f1a669ad69d59634cd91a1b75) (k 7 13 0x61c7d0d455031333746eb0ac69575167a71437622bcc326695a4681b3cb71165a9871f56829d8699c3c56e1e9996eafcdd032071fce95715aaf51c56a5d3729c30e3eb7c984bac62d5410e24bb0eae53c3cb592e6196e81c7f12cb1969185a986cb8fa7f75))))) (br 160 (k 5 10 0x10f21a43702ca8869c5754e54a2deeec31be8d86ec6e3f3b1baa4b3447dbb45) (k 7 13 0x12f47d2343d867d29430cfb450bd36cc33ec4c96b3abed249e89ea06af26c61c7c61de68a0faa2cf626ad23e99845c7d3f4e52f4dd154cd0f579394bcaf1574dd7a5697edf15752a8b3322e26dd066a27917061a28a66a1b916155a174850c3390c5ba19aad272dd19a308b30d208d55f489a8abe99aad434dda491350c4e54ac0e145151356d244e4a5a7a269dc34e351)))))))))
(br 152
(br 84
(br 88
(br 110 (br 91 (k 1 1 0xaf) (k 6 15 0x11729c244ca5286911459334552049110265a686a2ccbf2f4e21765f93a5ec5d4d48eeadf08ba5edf52926166df91a5686ce4a1a5e9c94ea3)) (br 134 (k 4 6 0x21e1a4858bb54669665d8a526d9ea3206b7) (br 91 (k 2 3 0xc321caf) (br 106 (k 5 8 0x8124d2f4aca3c3d232471710e4d82d926652f4919d59a89) (br 81 (k 5 7 0x1c4d309366a065eb7c1c59b0f0cd2ed3d2f5bf1f) (k 6 15 0x2bd0f2ecbf19d20775625395ea9a0cace92489ce59a2d79d2d69de2575102272cd4f49d2f5269ac4d2f17f0314a33cb54d8cf4797f1717e3351259c8c4b43a26cca1aa7a42c3ce2df))))))
(br 91 (k 6 14 0x32d2f34c6593e619396aad6a6a5e25ed330ca0986a6996dbc68d530d0a30e6a34c976ec5c8194d8ba9e1844540d459984bb2cdd34d2f3e8974bd871f23e61830cfe33cccd38ba5f23) (br 106 (k 6 12 0x50a1e4fc5d2f4ad1527e4f89f87a5f1348c69a7e4da1e9713329c8587abc5254d6252f4f96b879334bd5f1f) (br 101 (k 7 15 0x11348c4cd4f4f9871f17f2f13e6d91f17e66b78e622c9f818bf5d8a322c9d698cf1710a4e9165195622d8940d2f50ca34f9572acabafd2f50d472f8ab14255a869f33c3c3d9165593e619dc27c774de1e979378f9fc535398b90f47d176190247d2d23ea5498c4aeaa6a72a54f95697156af) (k 6 11 0x11714ec30ad8ba5a9595e2b61e91d0c136a38ba562fd8934e269195f391a6538d33355b2f09334d5a85)))))
(br 80
(br 92 (k 7 13 0xdb0a23d87126d35528bacd49b50d615e956cb11732d23a19373926a3f95650caf2ad972f0a5659628525e4ee3e53d339192336e2e27f170c29f8fe189225af330fa18a327caf4db549794b4553ba093f378aba9a7f516664cd7b5149155c672aea6a7297b1c288f65f9ae6da8c8e98e6e97e65a5e2e2fca522ecb35e0623f3345e46b7) (br 156 (k 6 15 0xb51572d6a25bb7c35ce227e5dcdc833753620d3b29cdd5bc5c194cd8bccc8bc746ec352f0b78bcac22ed72bcdf5b93695a1b0319e5397ac18ca5959a33d3713) (k 7 12 0x12328c47d1335cb52ed369ab7c63adcaf8d29a8a7a833528253a365e43d1d48e864b50f2473557c38a07431769b6f92d50d4d4bd2b4750d21b035b89699b514bd0d4752b605136ad246a85e59a36b7c89b55362f4ad9a91a89)))
(br 72
(br 92 (k 7 13 0xd50531ec9b6ad7c5591715f1f6ab4c61abea393e2f4db4ec9db562e45e4681d0c40e8614eb12ac5395e87a7ea5b55a72f1b650c979264395ed52ad4b25da64da8c3798699945a687b4565e266969cda51a6639846aa9a96e0426cab99a14aba6663c54aba866aa5e2e4b4c345c3550a39a9733918d335e06b7) (k 7 13 0x3545363e9790f9591f8193337e468688d89ab41257526dbe4791f48c9b56b742668bb4c5e9869b5682486a2cc9756b4c9b6e9a4124356f94637d4343c8ba3f4156a1a790c33355a6a8428ca5eb7cd52968192e4288ba26bd535be5191486e54b5698d34b46d474aa075668dadf28d3689))
(br 92
(br 91
(br 145 (k 5 7 0x55d4b18e96a96c307f27e7257cdbab95f69c5c1cd3a579564d8732bd3f33) (br 129 (k 5 11 0x28ecb50d2f4b52b47434d063fa3a519ae6dc5c8ea2e6d9f46b93e5f9b6a723f33) (br 139 (k 7 15 0x2ae55e8a6a9969711d6a9065e97eab8d555c7747db6a325aa28c890a2ca0d5f36eae9792da68959b671294cb4ee72c714595a3acdabe4af16b988ecaef655d1f5acf66591d29d564e5574b53f62e7657d3f62d5751686d30c728cd3ab89f6a8cba188564e9a1bd9f1fc9f2fe7333) (k 6 13 0x14555c5068a6bd2d2d4fd7358d3b2c6a5a7f6b2c69d92fa5a5ab5a7e6f2969fb0cab92b52e9a13a8b33))))
(br 106 (k 7 12 0x13743d2f48c3da46459b7172ae2ecdba2a1e99c7c8ba5e21d265795643c216d62168f1753837a8e91c5c8bc7d2ed309fa5c9f8b8b5a7e610c4bca7e712d69fda4bc93f3889255664d387d0c0a347d3f0ae3d8de7f40a5e2e27e99a04b15395e9b) (br 101 (br 87 (k 3 4 0x21e97aac9f) (br 99 (k 6 10 0x40c7d4f43c932f43ca7c27cbd26e1ea5aae1c475a2cd48fa5697a267f0bf43d2f528f625cde318378a2a957f174bd134385162e9192387a9526d3) (k 7 13 0x12d19d16819769b25c81cd481902558bb4f9034566a2be9f63d4fa18a30dda7174bc30c93204e2558186a54b916c0a26714f85591761a5d3630ca793699a869f3f9a70f1031864fc3c7f48cbb18e862d30f2ec91d5ca098715515999a8830a58ba8c9d0f6970858b9164ba1c515158ba3e87a4da6bf))) (br 151 (k 6 13 0xbd5251f40caf29e3920691923a5ab65591c6399a7f1ba4f4dd5e917589563fa8c2bd491fcdd30e1e81a47430de3185198ea52bca740a463d89dc5d2349917439172bcc721e3f90e57a8d7a28d56d3) (k 7 15 0x30c9f23e8ba6c4cd4543e2e43d4b49956d323e57a8a45eaea5cd435e2a55d3b2f5450a72d4db1fd5b032073314662eae818a52c4c399a162e17b171aeab27cb58e24db0e1e4dd1791d0c6b96b2ecdb0a36392ea793e9b10a5ea774310a4ed4a54d1d146b19690e3b851ac49b49893276a326c8735d7a55b4e2e17ea796b28ebea1c5d3f958d72871d0838b956d3818af0a35f8fe578b59fb4e2739)))))
(br 156
(br 137 (k 6 9 0x61ab463b7d332d46696aa325e9f91729d33569171176b48dbe6ab4c679656fa6e9f90a518b5a471722f3f69dec6795e5ac6aa4dbe9b) (br 129 (k 5 8 0x1471d15a8eb4c9b16a998d72ecbf33e2eb74ad0d) (br 149 (k 4 9 0x569066a96ea19bb171baa1c353f) (br 151 (k 3 5 0x1a72322eb74750d) (k 7 15 0x13335c9e8a5336862b4dd6996edf26e5b936c333a5ea7ab50cd498d2c090a5e8b741b6a1265eab48523cd52dd4e2f4b79b8772f48f2ddbb171496fa8e146d35444da0c38adca78ba6f2d06793b6f90a4793b5bc5ce22871744c745b8d2ced2d5392dc89bb0d)))))
(br 68
(br 106 (k 6 13 0xd722ccd21e86a2e8ed0c6656954523668d243b4c022dad4d26a8e40cb49d976692f62e35e46544492d63e9b) (br 111 (k 7 15 0x10f26f2345c9da6697a0614b698ba3a2c25aaf5491352d624ad13b1ecca4bb36a248c9bc5cf2710793895435c872bccd9193f97a0619ea55ad238989da4ca32bca39aea544e3e2944592e268becd247138bb4c89961674719691345c26d469a33e3a6254921ec4aeab096da691f45d131ade59a9b) (k 6 11 0x249ae538d222b4c712346b98666d442b62e1aead8190f40e5686a3a91d0c43caf40ce2334c62ed1a34cd72eccd519031155b2f)))
(br 60
(br 151
(k 5 9 0x47d1348c8fd24c0a8a1466f9c4adb4c3c50e1f4b0ad3762e95a3a8693589cfc9aa866996f03)
(br 111
(br 110 (k 5 12 0x47d1d0931dd1f66a46679865ec3c81a268ecfc47ccd49) (br 164 (k 4 7 0x16e69a6b1f25a99c8d132871d) (br 196 (k 4 5 0x40d2320687d6c9ac4ca7) (br 204 (k 3 4 0x26f1747d13) (br 212 (k 3 6 0x10352d0f4dca715b13) (br 220 (k 5 7 0x1a6ad15a8ea6c91a3b4312d4de2e5a63e89a1f61) (br 50 (k 5 10 0x2d2c6a5aad25a2115a3515a96924852474322e87b928fa4775) (k 6 15 0x14b4cc6697a96c0cb4c7523038a6c554d4b78ba475b21e91cdc9ac4ca72da26e7a2907a9e8d73690f47ca744d5a3522647d13caa825a90343ca744d235693491a6e53a2659))))))))
(k 6 12 0x61a56ad1034ecbd1875b56a6f171032f62e51b751d4352304dd5e2e6ea1a8e8c326cd73763e81881c5d1d47ec2b7)))
(br 52
(k 7 14 0x53461a6c45c9a2fa1ea4d0c21692ad90637e26d329a9689bc0a6aa19132866acb49d476a2312ba8bf2cda69a936df2ae9a936a30a540e2ea098625c93294c321c9b6fab48ba264db544b4ad4f55b87a0630cd78bd0ed2711ab0d0aba26a5a6681a1e8ea3f696fa9a23e5edd)
(br 28 (br 110 (k 3 4 0xdf0d4ad2674d) (k 6 15 0x1be1d1be6adb43091a2d90a4be9eb2a0624e4648e26ad0d4388aa4b50343d1dcaa824d1466a913569945b896b7c91d0d5a0c291e74cdba86aa68ca6a9645b9ab0d)) (br 20 (k 5 9 0x5d4e242a9b2f13a8ea1ab737c5155138b542dcdf249036069add) (br 110 (k 4 6 0x24cbcb713adf23e95a46ad11f99b034d) (br 134 (k 4 7 0x1439796e6a9258114334e5e61) (br 50 (k 5 12 0x8d12d6f9aaa1a9a97a568184db7ca387838b7d3389a3a49) (br 44 (k 6 12 0x10316e53d5a5e8ad66a3b2f09d2f4cd2465bcb51d3892d474dadf19a968ad87a068ed0c958ea4699a5e8cd91dd499a5accb034d23a8fb32c08ead5) (k 6 15 0x22cda4291b1f4bc97a1f2b11b031334291b2311b1319d2b5896f8cd6aaeaa1a9a9793f958cd4b54d8188199b2f3554d899435363a28697ab4a326a9699a8eb7e1e71)))))))))))))))
(br 137
(br 84 (k 2 2 0x284af) (br 77 (k 4 6 0x29e9fb1c972aa2ca9caf) (k 7 15 0x2072f46ccb13f56cd7456c235e9245cbf2bcd7bc9c422a4bb5ec26e917bc8742bcd797a2e28e7e2b1ae5193f8d9964725e8b9796b9545acb530d7963861a5c4bb1e2e4bcd56bc2c22e97a64cb6395e2bcd545dae167b09baaacbc4095a51c5cd79a9fc0d75190b568a24bd9761528bd4c840a5ca72bd562bdaa1ae538a248ee2a5264e2246c729d3f4bc37b5c639aaaf2fd62d3)))
(br 161
(k 7 12 0x27f1d4dd2d4cc55d4185caccfade2768ad3c4fadf376b8d79fc6c6b9632306dcdd4f4fe3699a2a958b191afc6957d42e7abca2a24779376e21c4b8de555408dd1b68eafdaf1ba8aad35f20665a76abd3c9e95930ecb3fb08cd35d3b474bb94a91d149f94aa34cd6223b7955499b768317)
(br 155
(br 133 (k 6 11 0x97a36c72d42bd9f958b32254d978b191881a954d8bd1440e56514a32d6362e76f4fe2f4f05aa8ad72deb78da969f9494b56563c740a525cb363cf49d508c735d02aaa8359) (br 84 (k 4 8 0x3e986acadd2f27a9f9bb17283152b323) (br 77 (k 4 9 0x13eb7097508d6b3aaa4cd6f1722eacc8d03) (br 189 (br 145 (k 3 5 0xb8963453351d) (k 6 15 0x16f6332c52ad617ea4d145ed3cc332d6f1b29f3316f2d0c335d6f150b89715093240962a0c6d5b52d332bd6f1d0d75156e8bcad03)) (br 129 (k 0 0 0x0) (k 6 15 0xac96f4fc5268aa7ab35f5bc6c8bccd2f4b446d6f2b14f35d598da6696a57a5117a799a6bc540a4d7e36c7514a352d335ba5f1d0acb022ad7d42284e235c71206e2d296323))))))
(br 164 (k 5 10 0x35e8f1b27f0b4bd334b51525e6bb02a2c8c9f94f4fe162862a4bcbfd16472b) (br 167 (k 7 14 0x25a97c5d3306aa5ed9b4aa1197712c56e548b13557751d2f69c6c8b91d8a858c5d7197c2c157a68bf792f2afa6abbb4361224dd60e2e1426eac3178aa0634d6340c34c97aba06d71a6586af174fe172b) (br 170 (k 6 11 0x58d5928aace24a90a09872f5bd5f85a468d8b75a4a3514cb2c6acd95570bb31e5ecfcee2e46d5d48e7f2b) (k 7 14 0x5048a9412c46f6bd9f2af6f57e2f7912f8eac61365ba168ec5c4758e6a97eb1cfcaf952b1a172f1175b91785b5d4231c85e057110bc0ae2d758caf8e2b8c750251563474b1e9445d57a2e255f2c69fa3b0b26d633d2c6a5a5e27f0b5ee36115376a71746d4b4be3a14197c2cbf2bf1b1159a965455a62833534ede9792f85abf17159859ae8dcfe57611239792b4bd0b9f9235768f5b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, false), (104, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3.main
