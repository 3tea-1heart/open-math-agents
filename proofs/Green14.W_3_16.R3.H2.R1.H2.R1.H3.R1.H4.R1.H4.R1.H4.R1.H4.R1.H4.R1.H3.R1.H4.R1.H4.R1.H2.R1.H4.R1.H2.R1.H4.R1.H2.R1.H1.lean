import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0xc00060000000000000000000000000000, 0x1fff80000000000000000000000000000) := by
  exact (br 92
(br 144
(br 91
(br 153 (k 5 10 0x14750d4d52c5793e9fd645793ebfa3f7713facdb49cd8d2f0f2c7a8e9792f68a7f4f) (br 83 (k 5 9 0x4bd3f29e42ce67f13f61e9e17c83cf8a1d3cfe1fd3f53ede4fc6c4fd4349a62d3) (br 104 (k 6 14 0x5653551457996429b36d0fa389225887d4c9aa364ea2652b1d2b29a8af32cd98e90a5d1b221461364bb4d2f26c89558cb4564d5309628aab45895a3a90add) (br 139 (k 6 10 0x58c9b1ccd713f6c9926ba8d2321628579ada46c708fcfe165e531b5a869195665b4c4e54317e9e2734f67d433f94335e7e25d3f1b) (br 76 (k 5 10 0x11935aa48db9fd3c6356dc0b5a8e8c735cdb31de48d9362f2a1a4caf6997a4bd1f6592f649b76b) (k 7 14 0x2db8526d371a6639e4a198c47d4385cfc5651d50e922f4adb6a325b48a5b4dd29d04858d33c94352cc62b53935431b5a3c91453a0de4364dd57a366998e5e5a9605774656d58c6aace56a87595146ea32b6916825e5430e64395e6f29dac5b5311a65798c8a93a792da4d6c298cfe9e2bd1f2da274c6354f34fbc8b8897276f2c2897256da988972acaf6ed3ed67d))))))
(br 140
(k 6 12 0x2cb592cb316b535272ded14265393eab26bdf4a2e346d9926c97b6d0992bc97142a7b58ab27caca62d59991f2f4cb2862e68b34aca82a29b6a1a3edd09932a824894126850d64b54c5929d)
(br 133
(br 104
(k 5 8 0x96b34d725a4aac266c744f9ae4546135d5eab25e9fb54c9)
(br 110 (k 4 7 0xa75654f14f3f48d2f15741) (br 188 (k 6 11 0x47c53d4b9a8ad5d68233673810e64ba366998e48d394b7024e5234d52dd691f27f2e630a75e8d3589566a9e48fa6aa0a876b) (br 164 (k 5 11 0xaf9fa46b3a8650e8ab1ab36b14d5667e91a5f4f29e8eab341) (br 194 (k 4 7 0x1414b43356d9fa8697a5b61) (br 200 (k 4 5 0x409924d254599565e9936d) (br 206 (k 6 10 0x5b52f11db09ae8fa86b3c5c4d6c2c09691b66cdb67f4f27ea1a5a9aab6658d3364cb2655936cc9b6dacb5) (br 182 (k 6 15 0x11f50cb3166d70b4d3d1734ca759cb36698e2652d6646145dae6cac44fd438b94ea0af4a19ae65aaca5a8697a5ac9) (k 5 10 0x14f45ca713f6697a8e91d8b932284b353ed44762e4cad6a79f44ca9e95)))))))))
(br 105 (k 7 14 0x48c7b12e6b94f1712e3b8fe6584d99ca35794eab22eab96196a1e3b95e4b4cb1dcaf55a1c2e8971fd5a658a31ec3d9469d15453ab49558a4c498ee8f95e282af29cb355a642ccfe2f8989674f1f4dec78b397a1e2adae4e54b4bd236392f2ad5ebd22e162d4ab74f63c59cbd0f43a3ea18935393f47d2ec922e55a461965dc8c4aaac9357897a4cb32ad1753898a1f4754d174bd0ed5) (br 154 (k 7 14 0x8bd0d672cd1f5e456ef245d416e89f4bcb1b09a34519629779214cb3357a344c75884fde5b65b4dd585925e5619cd3ca096acc8632eef253cb5b08ab6e5a2d71b62f58f605572beee2f32336f365b4d11b7792af61a9a83592ae4fea6214ad1c54da591753c5ede64731) (br 182 (k 7 12 0x27c4fb34dd364bd324db22e4f8c92c646262c721ca76d8af55a6c3669a249324286c99b4d32ca312485166994d9548f96615f2f45d2327e862cd5b50db6711b68f96614e4cb6c53b24669b2b7af6867f) (br 63 (k 6 10 0x13f5345d2336c9792f48cbb4f9922ec68abc8aa725da7c975585da9c9f6dd0c50ace59a3e9889fd648ba366da474f25aa4c746dcc687a51b636d1748d2f2be8797) (br 56 (k 5 11 0x10f27d1748cdb15e15ed5344d7375263553222aa5b54dd4f84d8b6af3757a27db743) (br 161 (br 42 (k 5 8 0x10f0f29f1b2af25c26ca116c42aacdd5792d3752e63) (k 7 15 0xd725c91abc919b69b1ba6c99abb9495e63a326626d8974c4d753c6f5bd3f1564fa46af47cc7a52466da5e1dc972bc91b5f4a2b13f4bd0f539ae48c930bd454c6ab5787453ca9ade99cfd2f43d4e48c930d1374c6ab5793f6b8e414731aad531a2d5a8f234bd5e6d8976b93f2ec91aa69798d3e47)) (k 4 7 0x10f21e459769f2469713e55abc9895ea7))))))))))
(br 140
(br 153
(br 152 (br 102 (k 4 6 0x1ec9f0913a8afc6a2aab13ec9) (br 78 (k 1 1 0xc9) (k 6 15 0x59427c2d4fdaa6998e64a733d1aa3d6f46389f2dca54e4d331e7a1ee749c97464e34429528aa72bd))) (k 6 13 0x2b2beb1a5258d4559a2de8fddc9fa9d7a4e8bd336e2a10ac9f4a150ee28fa04aca3e9112259a3e529039118935575a2945b693bb1a8631cdd32c9eb56b3411595055d3e96715f8b50d1f6e99ad1))
(br 141 (k 6 12 0x48942991029a922b89665bd3f27d42a1a9c5c67a4eb2ab523e9fb224f489b893f4e6c2606cb5d03ab1aadcd5374e68ab195d5b53dac8c2d7d1f1baabcfe77411b2514c944dba2eb1aae99ad1) (br 138 (k 6 14 0x47d2f09327cb75ad9598931565422f6b5b2b314ee863255959a9caca64aca7ad689aaf495c691f565bb411914f54b89a92aca3e9bd743548598acaaea824edba32d316692ad1) (br 156 (k 7 15 0x6da76a299aa128a9dd0cb32765bcc460d6f4f565a989fa8cbb34e8e3353159eae4fe8628eb7cc4afd868b171653663a3657a66e540e230d862e2f4cd50b2a990711e85a268ba3e8893672a4ead417aa135d1d336e2366c35d28a9aaba28ed91b2db2f4cb31d3b8e8b2d151d50dbb41) (br 165 (k 6 13 0x61d6b575c126e6ab449baba8fd84b59a3312629aabb4113d5ad4e23abadc569525614d5955a961ae8dd6355d365a21a26e9b65e9ab8d13ab513ac7366833f) (br 171 (k 6 10 0x4ed41344a14c53d08966952bd1a2a0b54bf93742d5e4f53742d3eab2ce509aea18bd2758d4f6625ad0b8fa6f3f) (br 174 (k 4 7 0x2b6a1cdd1f48d3d23a2ecdb8fa6e4be7b3f) (k 7 14 0xd109d4f54a5db266696e5eb1c8fb4ca4ab2b0ad651ea6a1850966a1cdc9dcd52f8597b2e66dd4d6b50d4928b678f8cd27497e2d6750eb62b6a72e2b52e2acabeadc5e7b3f2468f93756d8e5d9412acbd2dd5e23e7317d3150d5312e4c54f13156d72be7f6f2c298898c5ca1a9cb59f8cd68da434662a0a6e9e8515336b26e51662acc5c8e9bac69b266b444e97a6ed067f63))))))))
(br 156
(br 152
(br 137 (k 3 3 0xaf2a49fa5ed3) (br 145 (k 5 9 0xdb2ac3fc5c31cb569a966f15f2dd8ea5a7d2f2bd33) (br 142 (k 6 11 0x18e9b34ca7947431475bd3fa7e546119669a867d143a7a2ca9a869dde46998eb19634d96e9d93ba1c5c4d9a6b5) (k 6 15 0x18f3b159a9d3c8b4cc4fd36594bd29a71b18af97c7f2a658aaf4f4fda6548d32a6e636d6e192669b7576ad652cb73a193f9d99f99c5c8bcbca79371633f5bd4f4ee2f2d))))
(br 160
(k 6 10 0x2e32d4d53329a9ac6c10d7731cfa1e4bb32c7453d599693a5cd3b4b63a47547aed84b1a8a8eac39112da78c75863a9da7e97a66ace14978a3d3d3b8d9434ee3add)
(br 88
(br 153 (k 4 7 0x4d4b734c5bcde2fa9e592cd43) (br 139 (k 6 14 0x6751d4b442daeb3a86abcf434c6cc6cd731d57a78b1aca91aa6d359c6391cd72c66bd7d43378a150cd74fde42ddb2dd) (br 83 (k 3 7 0xd32dd0b4d52d4bd13) (k 5 15 0x32ed69771d44d1b1569d93235e6f34cbd8d8c2638d331d169ba5a9aa5e89aaf4f))))
(br 64
(k 7 12 0xbd2caabcf48da5a918c71963a4746a569134b489aa4d79edc45499acb90b35d4365da5b8e142f54256826a3a2a57aa19e8d7c2e44d28e25b95253da550ace6b866c6ca7cb53527723bce04574cd8d917574cd9a84ed635e62f0b96a5e18eaba5b4f35ccd8a896a9e979af0b22a26cd6261f4b52543fa7a5a9c63b61)
(br 80
(br 176 (k 7 15 0x4752d4bcaf2168ea6a96a5f4f44c9aab228c545c69e8b1151d69e9923b9523a89a6a96a2b791562dec755d3f858b2c6d574fd7354ebe31d3f5b93f55e8622b7d4b4bd2766a4d65f1726a96aa69784ecd6268ed749a932b5) (br 110 (k 6 11 0x22b732bc8ad25573648ba5e4ee464d6268d8a78ee848da2a456b22a6268ef04214a31c6be4553f46d6e54933a1ec48da5e918a78e93589dc489b0e8da4781) (br 188 (k 6 12 0xb74d4a2ac68edbc85aa646cc78e8bbc6d3552c7f4f11b474ff5f26650d3542e9e42d43b78b1b1c66c6d4baf9bc1d4d94553d4b5813e8bb8e8c74cca95e99a9f16eaf) (k 7 12 0xb544d0b2ca85c6d154744b52fa79325ae04575174cd6e548b545e16afa873d25a6688badd5f50d0b23a899c4a99edc42f742668bd24cb73253a4b49d6ca2a50d5f19263a9c2969e8b2645eb0296aaf172d489d75339ee44265335b9ae3037b9e8abd3c4be9f49858cd54a8785))))
(br 192 (k 5 7 0xdd22a8d88ad3cb528896883792cd924f57d4b6b361) (br 176 (br 40 (k 5 10 0xb72ca5797a7126a6996f67164aea9e85a6a96a2a4ee2f4316ad723a85a6a96a5eb3) (br 32 (k 3 6 0x8e9ba995c4c91ba71) (br 24 (k 5 11 0x9aa3697a3a990fa8b94e5ed0b50d3527cb736d327111da78458b9132cd4f7125a8e9324b54f59) (k 7 14 0x46d1503b1d2261f63a1fcb555e86c909d2253d5eacaa489ec750b4d48ea172d4bca1a7b170fb13649c49787159e3a5989ec6d3744d2f45533a126a97a5a4d56735e260d75bafa529b65a9c63b7114f9692d8ed645e9ba96ab22dc9f264bd3243a264c92a92f4552d9a8a722e53a949f22e53af46eb6cb51965797a9923a9aa5a97a2e89b24e221)))) (k 5 10 0x16b2342d2f45c6e9b71d3346c93f4be92abd3c5e53d3ec4c2d6f2d7))))))))
(br 108
(br 160 (br 106 (k 6 10 0x4fd374bc4fe3699a5e8fa2f3b13b4dedac8b0a2bcd343ef29ec744b6364f63b5911fb6b229baf28da3b45) (br 166 (k 6 11 0x11f2cd4335c97a767b32c3a8dd408ba4893ab725a9313654946658753749d5ba7c4d8f61cc972449d5b8ceb123aa2adadb) (k 7 13 0x8fa3a8ddb49ba2a87a67855249d93f43d159ba669785125acaa9430af4db14aa134439a965dac7124f5916156d374529baa12c446d2f4cd0f2c6daa4dd7624926e99a5e276aca3b3d64499e145ede4dd27ac29ba91347125d1454ee3ea193b8594b4fe5e9b86ba3f6f4ec9da7f4b2ee3613faccb57725a6ea7f4f47d378aa1f61))) (br 176 (k 5 8 0xd1226a6a172d4542dd1713b8bc2cd196aa645d0f50e6f59) (k 7 12 0x16f1d3749d0a19e9378ae041aa911c58128e445151d4b69e50e6650d334bd2d43d1353ac4a2a5a498a54f962d108536cd50ea294db4292d6aa84509ae81c893d4553f4df0214d9ba7f1d4b48568d649f9234ce7a96a8a0e26acb54d374a2cf446d6352e6e8f8d12d65aa2c7693712e228b026889994e5adc44bd2da794399869a1eb350d4eb13469369)))
(br 160
(br 152 (k 7 14 0x13f27f4b5ad3b27eb1ae69dc5c5b9a634e2f33147a59571b7635cd3b8bcb54336263a66b18a5a7eb1ab49dd6848ab4699c41a78554ed65db02d55867a296b757c6dd0cd3968c4ac2bd0e248ab4651d71b152c663aa69da9652cafced539fc749789ba589fa1a670f) (k 7 15 0x5b54d3751d26ab08b7a165dcb54b43d33a19668fe3443f0224952474eb7918d5347d3769e4b5374cec647d431f456cb54d16edd5267614ac76350f1e4918ec5469a8657cd38aa1628ab78fd9442d5a8f896da5810669a46dba87a3ab1))
(br 104
(br 172 (k 4 6 0x43d1327f1d1672d22e9692d9194b8ea1f31) (br 176 (k 5 9 0x1439bc745d4d42869558a2b2d0b6a873558b3442b749d91543edac694b43e3aa68ab27d9b31) (br 180 (k 6 11 0x534851aa95588b12d6f28acb411d1f50cb758aca8aab49da8add13244d62cd10a4557916eb156b1a2dcd32a65a2c59b31) (br 184 (k 6 12 0x669bb4528b1d0c9356f228a61604429e5632d13f8b854c5d439685793e5b9532d4ce461a654cb63e8e8d31aaa987cc55d) (br 188 (k 6 15 0x515334ed2347448d778e99a9dd0c9699a43e3aa2c7c2e99ab31852b43996a762b66ad722a8ba46a28afac61ec554548eda2c71a5954596854cb69a2e8b1669758ea1f31) (br 192 (k 6 9 0x4b47525a9bc54515623a92d3362ad706aac5459699a2eacc59515698c6962ad1754d9a9234556e6355331) (k 7 15 0x56c551748edaa296d636ca2e9652c59a52d658e9453354b4769b8915a42a9aba975a2e645ba9a5366ab2ee48da5e91a3a968a942d354b63e3352f4b5452171d15285a5a9ac7f3a4d44885b1d174a2cb4cd5987f42d151628acb430cd5ae2ca58c74cd26e99d8d77266b2d153ba1965334157152c55a97a1f6d4754d4b66349)))))))
(br 152
(br 153
(k 6 14 0x27cab2468aa764f90e53b5457b2c53b2491a768bb1c3555e4f8d55594a2ecaf65aa42bc4db1e46a9a8e1fca74fca947e2ed329e8f89f8b93b5ad6545e2ab722e96a1f43)
(br 139
(k 7 15 0x15344c658b78fa26d32a66da8cbb50cb2b02b9ad62aea68f9352a6773f11f6cd530eef625ad66d9769d85dc7cdb28454af68b630ab4b93e6391348d4323ea7a7fd966579a2d5c55d4f6998e5d89f2b27b66c63e2c26cb76998e6bdac5192c639ae6aa2c54aec5db6ec626ca934e2653e772d06dd8d46b78cd354c919c7325e7e50d762cb4f2ed5929e9f94f5317b436995754d8f15)
(br 90 (k 6 10 0x14544d5752c34e272d15697c3c2bcc734e8ab494d276ae26c712a4d3a594326cd32a65b2313fa1a1ea58bb4d9a71d) (br 83 (k 6 11 0xd355d4b4fc39a9e57a5e4f92f27cafcd8db31cd33271a36c698f76f1518eb78c7a59535acb5b6230e5469d3e7f1d13e5ad4b55a5f0f) (br 69 (br 188 (k 4 9 0x1232472d44c34e46bdac6a18b1b5c3d1d2d715) (k 7 15 0x12f29691a934f2bea3af6b1a8623b6f47ed70f063cbca536c69aaed715296246559b661b589f3ecb451e1ea2a2a2a48fc3c97c5545b5f344f646a7891a3f6b8782965e6d9576b8a8d396efc8fa2650e1e44e2aa2ec448d7369abe9aa2abdac6a991552c54c3c6dacaa3a1f45b5e8c91aa652d5751d1f48caf9530f24745b5e5497aa648d2f2aed787)) (br 48 (k 4 6 0x4b53f246b1a870f2969fc74a9953aca9315) (br 41 (k 4 8 0x12f8ad2d3f55d45296abc8c559b70f) (br 34 (k 5 7 0x70dad5aca9a6aaca93152d70f29234e3a8aa1f3f) (k 7 13 0x11521e9fda44ee045689d32a44b7ac650e1e4ee7ea2ec469abe43d4bc4a6bcd18e91a96a28db6061f7924696a7e52e3a4d4d350e1e277590f2c0da62a7d092b49228a94b55c6dc3d45b583ea3f2d43c2aed7151092d55d0f27715c083122a492a54a2ad0f4567e0d0af31e2a9fa8a31d4b1a73f8ea1e0c787d2c5ed16461b25a9f96f52e3a36cab879613562a2924650d2396aae2acdb878b74be2a54e7e37)))))))))
(k 6 11 0x2cd330d45ab024aa5e99c7d4314e5adc4a7a7e9694f611366393f5ba169a93d50d354bd2d0c31d538bd3351d4c9155c52d4d54399a848792234cb750e662cd432854eb1))))))))
(br 108
(br 107
(br 94 (k 6 13 0x107415ad172d5b5272aea2e7122c268cb9128288db4b595e5ac4c1be9e8caba5a921235914c8b258a8349161504fa329633d) (br 91 (br 80 (k 5 13 0x4e555096935a23796a4cd240da3cc6c333fa96398f623c7b5d90b48d5e1dc7b51a0c8ca9271) (k 7 15 0x7111e3897c90a0c90a47a327647d062f92d4e6b70d1a23ee74276d1adaff790cace959269234bd1f86e445a83e90a5ac852d68db42436d23c6b2cc83688824345296b6d0a4833e896c85114e4e3610908d64797c836889b5516d5544d20c4bcee5f25e419ac96a5e8f2cda225ab52449911a429224cb44e22cd244c8b0d6c4d20d6d3ecf4519361f54a6890a4fd1b4551a49891b45220e24ddfd1b5253b19)) (k 7 15 0x23ca31428589dd455f50d0b6884990e5190a4bb453d09768c35a6b126c8c942254a15056225c9309a50a95a2b314a46932b512346885264af43497699364bc4c8bb23116871428cc5d4abb18e9ca7a1a30b2ccb550d3d589369f)))
(br 137
(br 104 (k 4 8 0x65a1649946af2a4b523a42a22b1) (br 110 (k 4 11 0x4453351952bd1115e9a6af25ccb2ecc9176b1) (k 7 15 0x2a22ca046124571139208b29512f9ca2a9ed851105a95f513e9c4246ceaad24584915e6928914e5a9525d9622a5926aa842668ba8cc70e2a75e8bd5799645c8748d765a85e9224aa9ca12a45eabcb532d265e5175ac97a768bcccb56495552545584a1445aa14f3f45d6b2d5b719)))
(br 142
(br 140 (k 7 14 0xaf6a8babad056922f3d122c8a821247168d1417c9b2bd374be7f5d0711748517657b567f510b55aea2a49755c589ae95d51da20bb3b2f4d5a0941a2d2c539961babb32cb3529264493a2ec935a86ea9489274b54f9b62dcb3574b5648aedc4510c4575026ed057b39) (br 104 (k 7 15 0x42d1e25e651546d43a6479092ac8ea5455d564bcd05154c9f44fe829693fa8a041ba7d4ca344ca9ab68a1acee29c54d266924b6b24b6a291282a4ad416785968c4872d0a825d6c44ba2a9925b4da493b5751548d2dbc9895d6e243d2da88a1967374b6b2a525a132a68aa5aabea2b88997159d27e8dd36925d6821259d12e3ad254ab1) (br 134 (k 6 12 0x14790cfca8ae2b4ab33d29e6dce53b1764491a5a93216e5d91351564996a8a1485927d0b13548d69932485926597687a1c50962485596a912af162599a629c996493d226b291) (br 110 (k 6 14 0x9b53b1c1f45923682408e29081f58f4129c7b50adc2348129d6e97a46459218b90e45d3ebb13f515499084924499a0844c867238af44e57a45d76b114e29cfa2f53242e2ec9) (k 7 14 0x2d4af09b17c875e99664c8571244204c916579132649c6a2206b23092227271246e25e5b162459a0cf4b10a75049a2ecaf244ca5655f0d52ed6ab5a2f51504538e3439e95f50c2bd4e4c8a72369e5ad273a21c911150ee7453916a093450d1b539164c96a46ed68ba833dc89412e22663ece8c9a1d270a11a6a93b8515e6511529c3b9d159bda82a8abea1cf6f2a1)))))
(br 87
(br 157
(k 7 15 0x85a32cb18ea308ca7d67a5919b1af620c932051923491274a5638a1294995d88fa4648a7c8a91488a1aa1cbd0b68adc2a54342da25dac44f8963197691a1658926184509f56e5992d48d0b24d6ad5059d04b5286a78ca9248d1926ca76e912bd)
(br 172
(k 5 10 0x525793468a87a73231895454f91a1f330d15b9125ec8515)
(br 177 (k 6 11 0x65cbca9a7c93196b5a8eb717a8fc2cd9aa214b9b0cd6b54d0e54d2f4f9334b51f4458f4bd6b5b90d465264361745) (br 182 (k 5 10 0x24c2de96a9ad72f51ca0a2a97a6f0b11947e8e498a0a434b5ce5eb5a86486a64661745) (br 187 (k 6 11 0x48c872f64553eb742c344c7354bd2964643923232a8d1d2f4f96f5ec9b5ac91a5f4b26f435b92f4de1745) (br 192 (k 5 10 0x4dd4f24cb714554696459768ccbd6b1a29b9418ca2b0b2a28c885d166e5467a87a7323) (br 197 (k 5 11 0x48d2f246b742ca9a96a1926554d1294cb91ad65ad6e5465e8594f45) (br 202 (k 6 12 0x14397d2c9fdac5bb2d7b25e91c2c62519a594bb9af6c7a86b59334bd1f436a625e4fadcbd356464650d4b61745) (br 207 (k 6 12 0x91916b5d2c9b5eccb42c9985d9969f51c2657627d964dadc879192651ed62d78934d435465e4661745) (k 7 13 0x216b72f4a5a1691196bda16a523e969119994b2aa9b15199aba68aec5b9aacb918a8a33234b4a1c851126747b5865a969f246a89bc8727e93a98a5a46b5adc43696d350d51978aea5b4928319436174512365897d4696b5aa6a1af685848a7ca59bc8724ca1a9eb715191a4288dac5ba86a8cbc90a5a8cc2e8ba9))))))))))
(br 82
(br 135
(k 0 0 0x0)
(br 167
(k 5 13 0x25eb732c284dd5b936c72f4a0a86a8a7e9ba6696a5e85a2e91859b44892f62345)
(br 172 (k 5 11 0x6e9a34528aa6c6d3d4e4b7ccc9ea932d44445cd14f8de3fafeb7c8c9691315) (br 177 (k 6 14 0x1411a3172931f05ece68248ac268aa3190b72c4b36891f4de33110bb8f8b397a7e07c2b55d3f1673346c5b9a2734f89f4fcde34459942b73f84fe7c7f55d0e4443ec7d17639371a29ecb52f3b) (br 182 (k 5 11 0xd14f5492c29ec644bda24de331126697a2e604d1244856248f967618c88c9a333889118aa5b3b) (br 187 (k 5 9 0x31d5152d5725e8fccc376731b0d355e3e8585d5d5714e6468d8a6b46222f4d132e3345) (br 192 (k 6 10 0x5e42c66e8fa82979cc5d9965e9a28725f8b23e88a6c46d3e52cde48d1b57cfe4563e2331f9f93f52e5f3b) (br 197 (k 6 12 0x1a2daaf2aad0491d44baa72b0967190b368a331122e99a36918e64cd17264d12cd8e3784db745db2d5b5b97b46d574392e5454f3b) (br 202 (k 6 15 0x17942c9d2669c93a969cc99a5a8724688a5a9b161345454555d3eb5a3691ac693a4657a9691748c42ac319445bb3b) (k 7 15 0x48d4325e91ccd1b1625b8b3688bb659115ea1c46e8296ae2a8a465096288a6ca194b1673346c8d9cc53afec725c8d9675f4f94b46d333792d28c91d5c68c6cfe52d5116e43ccca0c6e3e4b54b233339788fd05394cd2f45d2d455199fcec5c64696a9a85a368bac258632584b19c8d146622684b14f4a2a1696d456127b191424092fb0963391ba8cc46779f))))))))))
(k 6 12 0x81b092250962286831b4444354e27cfa37a7eb59395a89f1be6719133574b54f8de3fa9f2314f4fe1aa0a7b2d0ce1cd3e3f92e6396f1f))))))
(br 104
(br 107
(br 140
(k 6 11 0x8fcec4699b354c4559aa2dcab11a42942d5a892f4d56f47cea4ecab44cd5c6cfc559aa6699e5a9432116e6a92e5199e6399a5d875285671b07d528ba4d6ba5d99a6a94315)
(br 164
(br 68
(k 6 15 0x6a87142cda4b545296faa6a3a28d1ab112e559aab50da468ba23aa521c8d24c9f2c4ab162d526aaa2946a935b50d4e2b313b519324591e4b93e57b34469323f9aabb)
(br 76 (k 6 11 0x1b57d17535234cd28a43e5e9fa76a088d9aac466a9a9095a2ee84a2a829aa1e90de4445134fd2f4768aa0a4287d9487a3e1a6955b63a3353f90a6b51) (br 60 (k 6 12 0x8d25e98a3a9fa4287d9434d6e679841c55a42943792da15b45156fa42e5a2236d67488cc45546849674d58eac4b6a5aaea3a5dc54469424f8fecd) (br 28 (k 5 11 0x38a22b122a58b3c24cb346e163f91ad51223a9163790e498ad558b5678916a88314656a4d6249) (br 20 (k 6 13 0x7aa695a66a3ab10944d1847559467c542da26cb51d2b4cd58aba23ab742c932accf3562a4b46d47589576a249) (br 12 (k 5 11 0x8aa945d114d504425282889aa4d5e48ed445996a445566a90b1c48d2d59e69) (br 52 (k 6 13 0x4bc34d623a8b33dc8c589670b21c2972d4fd62932348a90b58a7c52d3f4b51569aa29aa1646aac388b52cd1546e163f91ad5057a372d5052f858e23f91acf) (br 168 (k 4 7 0x6acb496dc4b89b58914a50c755d) (k 7 15 0x5594aad0f55d474cd1742dd2a254aa1ab2d4754d334ad3892d2b4cd33d0ab10439b48558844888932549aaeaa688288a15624d10b46ce22516a368baa6aba669d4229aa5a95a2e866aaab12b50a5084a3ade452cab28cd35b98e6697715)))))))))
(br 76 (k 6 9 0x23a978958fd148fa3b3f46c8ed642db434d56220cbb0f4855b9ab2126a5b94aac9351fcb790a1f11) (br 172 (k 5 11 0x1a651a36b72ed1331cb318e59976691314456e6a99e7917689) (br 68 (k 7 14 0x2c2b8cb45896b354550d2c2aaa1b891895890e498b14f85d55c8496a1a8ab1290e64535613565a8fa6a50e437913543d2126a87e2562242b13557659c4416969a6a46ac4912d4a531399b686aad4bb2f8bb1a683bc8bb36ba96645ade62731) (br 180 (br 44 (k 4 6 0x58d052144c50562679aa6925a6690731) (k 7 15 0x4696ea192b2d5755743d1515788a1e8aa368fd05550ea58c8444562bc8ea8aa2641cc42c4cf3554d96a7e2daadd0d3f90a2a2daaaac4aad466a21eb12548d888b1a088344e626928298a2225b511d50d454a896b3516d56b12a6a1b41163114c4d249)) (k 4 6 0x2da41d049da871127641cc513)))))))
(br 102
(br 88 (br 133 (k 4 6 0x3132125a90da447e42992a479) (br 84 (k 6 13 0x1230a50d68aa6a6a87c44a68e32d5e5711354b496a5e8fa1f858891191da488a7696a3e57cc491a5b51) (k 7 15 0x88db435375552db214c49aa9a9689dd0d6da483493244db51d53cb4cd64213ba4d0e62631499aa635f08926a9931d4422f690e57916499a892f8897947e9254511af92345e867111f21423edac29bb114c8854c4f21c5128d23e42a2e3d885439563b88728d172adbe2ad1746d4e48cbb2ad5ed3))) (br 79 (br 85 (k 6 15 0x5450b464b0a22169e4a6a42a48ea3fa3285acaa8a6481132a48ea30a323c9668d0813c9154caa285ab4128ea8a91588aa491) (k 4 9 0x234448fe858a345632af29ca931cad)) (br 76 (k 6 15 0x42c43a16af2a445ea2aca22ad0be43cd31e54e4ed2e2a2b0ab243ccb4de424552f889f48122c4b916374273f9dc2062a1ca84455ba0287f2fa3d5e23c47abd76485111498acd4d342d5aab) (k 7 13 0x2bccb092a6911534d21085a29a871ca848126ab48924d692204f222da685ab4508d342d5a910a121655a9cdf14e8f599192332f564a925e894749188f559a4acc2d5e12f19247496390d4c5110d34956a945458d225665493f23c5192d484fe97a1ecb2cd568d))))
(br 137
(br 152 (k 6 12 0x585113547f15264ac2428c9889aa7d17663899c448558a340cab6b551154aa248cab69cb46991a8c9ab1d2c69ba76544d3998d3a5a6a2a68b4d1493fab21c8b23c8589e549469a633d52ad) (br 164 (k 7 12 0x23a96db59d15e5d934cb12265994ce89a8315e548ca712329a9524697d5690b4d5192a48d11a54ab73aa111a54a3227f2f2a32d48caea5b33b39ac48d2db696d0e8ca1973a236a5cb53b4ccd66754379) (br 136 (k 6 11 0x52d5351c1f6dac4abf3b48d374bca7a8e4cebaa9867cce97352bb192b28c96d332acd9d4f58519358b25096d464fb45) (k 7 14 0x5f4bc8da3edb5694556526b5d092389325f5ab45137a2aba97c746e8ca4b53525b7f6a58525f195845865b79358b51795b5616596aab126c0aca96b3c8ca6ac92b48c9154752dbcebcfa515474653f4cd2315ec0a5a4b6c335b38992a4c928a8aa3a96de44b6f2c48b264d848e91a42c654351))))
(br 142
(br 140 (k 6 11 0x15b1766f9566aced411654caea6acdcac8dd276579c4ba924559665a9925d2fac89959da5e9916aa2b56a216b495d5415648fd155d3a89dadcb52ccab13255abf1b3f) (br 164 (br 87 (k 7 14 0x479c4a52d45470659eda69a829529627aba6fa8291122a0a8425cbb3a885c854543d624ed2fa89378aa642769bc5532192ca508a2a0871194d5535621d48fc544587a6eac5322916a47d2a48942286bc942b70da1e9bab11263fa16d54c8e4a6876ac8cf32ce23f92d4561624c872ada669132588fe4dd3b4561689) (br 67 (k 5 10 0x56d6e85a8c65a2c7f0995b8febb262df262d31630f) (br 93 (k 0 0 0x0) (br 57 (k 5 9 0x9f5299eb332c126dace83a4aad4455321247522a7926522b7354b0b3a4fe9ab1) (br 52 (k 4 9 0x2ee9d92eb331ccb12ab5354b1) (k 7 15 0x30899d8aa224d1f11a6aa852232449168d342c6e244834f16e2d4993254a638c931c5a20898adc6e08c2d1043759849225636316a4b85ba7e8da8a93615433552220cec284712487f4493214669adc892ccab2d5224b044932a5599965a8324e22e8924ca456e4ed56589aa55052d22b72c63ebca625f)))))) (k 7 14 0x544a193b4bd6da8a6e991e4a68fa4bd3f19696db6a2c928ab685ecc78aced2da8de571276bc9922762f9433994b4399948b265a13232d932f09121d9257cb6436115196a46a19439bd645284dca7488fa5a962b734cb68fa9bd0d9227f3b14e9bd0c8d449794dc5d0d4f3310a2973356429da3f791159d8cb60643894c865b03214fd314b6b341)))
(br 87
(br 152
(k 6 12 0xcb16a488d32ddbd568ba2c5419692155d2da6d2469d644295ac68ba5065aa68cb8694e43562a907d434b15487d2c45d9a8932ada68912210a831225f32ca786b1a2e88890a549236d4dcfb19)
(br 157
(k 7 15 0x283331495868a9a82c5533fa0a222dd3599c7cb4933a0a922a2a09f4ad3755244c5426697db5376b4fa2cb6dce967268bac68b76e831e9642977334be1b191495768a86ad2aca222dcd58cc8c91ad288ac2ac9132d)
(br 172
(k 4 9 0x5146aacb2d5050b435111562b53244c8519)
(br 177
(k 5 10 0x14933d534bc7f11167926a934c51d32485694cd1f4b68a54add1925f0b)
(br 182 (k 7 13 0x222a0a5b6924288e245e64288a2488b12a0aa425eaea9a96af26bb386bcea1616cab22d0b4790b59d24594ad4b622a891154d51869692d3510deb9aa2b2d26462ca89544448fa56de458a66421325596e6accd354853f4de3345) (br 187 (k 6 10 0xa3a6f0f5a56143511504376d244a932118988a92a8a3e3755543456abb4944646526423758d5750d3563345) (br 192 (k 5 9 0x22a96a8b4966496de485a6b6925ab4a8288aa519) (br 197 (k 6 10 0x12f4546996e85911a2da59924696de45894a155699aa222c4a5445a685a248fa5a516468a935b494588aa4b293ea09ab19) (br 202 (k 5 8 0x4dd2f48ca1cb4bca924cc8451d19a5921466d62a29f16f654bcaeb564648d2f486a745) (br 162 (br 140 (k 4 6 0x2d6a9d04529a46ea7cd5) (k 5 15 0x29eaac8c5e5335c5652b646aed252d2965da8f1f4356115244932a4c45411a62b5324b69321)) (k 5 9 0x1415452d1324455233d127d1524490ba4b1291096cd57b5450ba492d4cef24bf12a5)))))))))))
(br 152
(br 67 (k 5 10 0x29b4926ac92249b906a92a28ac642349327cab5999e5696b2ad4b25cd35ba44bb) (br 62 (k 6 10 0x12d2ec428a92ccc92254b6d16e63976295063b14ace97621464a96da4d13bb688d6b56596cdc5b95acb) (br 57 (k 6 11 0x5bcec930969f354cf03fadcdf356765b13ba48be9b9ec6b22c5b4da2e8a732e1a47d45a68b132dad5065a09296a9b491655aa5) (br 52 (k 5 6 0x10d2d4ad31ca4a6eb3145a68855b65a32e1a32c58d255aa5) (k 7 14 0x776b22d4b2973715acb2ec459565352d2b54a3705bd8d9653e2c24556458ab22f464b5bd1b48d536929b8ad65d3c968834651f5267e4b62b3b07f448b2ac9928c856a0c44a32a72333729a46d25224b1851965a14b2d32d49ce86d0f48db69613548514ea55b4cb8695428c559a67f25d6e6498e2345d11264c3454ab2a4a3ea2d34cd93e58a832d292ad529765f)))))
(br 167 (k 5 10 0x6245455b91a3e8dd24a4d85115044b6828a854c552f48e9255cc4cce233b) (br 172 (k 5 9 0x4cadc2ca923499ead2a2a4ac24ca228cb1ca4acc86a2e889518ca473b) (br 177 (k 5 12 0x13f47d2d4bc1798fa5f454552da8ac22cc59aaea9a09334453f456925e551456333b) (br 182 (k 6 10 0x1895e56115191a5a88a374925b4126e88c644b50d48ea2c4ac2515114553f4be924bd494b68254475296afde43ec56333b) (k 7 14 0x1795449bc6448d6ba4a32a09cc4cac248d2d47d11a4a828ca1c91a5e969558a891d14d88daa8abb15a4ac24b49accca98891516259a2aa926749a090d1537d456333b0aab33512668a516f2b8ac2454255623aa2aa9a095d8ce2c4cae2b0a221cc87a495d1b50d8c88aa5b515844b5534124697a2b4921a6ec66778114146666aba968d88fa5ea911fbcb33515851123e88d2486afaaec668b77)))))))))))
(br 100
(br 102
(br 140
(br 89 (k 5 8 0xe36d4dc246761c49721d425ea22a7044a85112f54e7d) (br 93 (k 6 12 0x1fc8f4fc99890a14a323e2e285322648f53a7c4ee664e62eb5abb2f0a18b8c2284fa6914e4cb54539331d) (k 7 15 0x9b42dbe8bb3c8336c9711b3093a8a9b69f0a1445be285314446fcec4796d139992e525a6ab142478754555244a8c4c8a155a942453b54a92268df44c1f4f64faa54227698a264c5533388a9c37ca7508a14e8fa07f4f94edf34d1227489bc9391c4a7122998aaf42649f50a221a46d1c4910e485265790e3151f57a11e48a9d4ac7)))
(br 110 (k 6 11 0x26d0b1216fa964b89ca227f99946ab1c4448a72acc62ac772853638a16b109b9994e4ed214462ebb2a2588a726692a9) (br 134 (k 7 11 0x11b48d3916160563a4cb42c6931d564294b12a65a4ccdf14e9dc5cee1c48326ca950cc4549315e5715a65ab08a9285655e6ba162a92c6d350e924be7311166444a153888a9ed62ccbb3e898b4d435b6664c9bf21) (br 164 (k 7 11 0x6f30ea719ea3a46df4bca8a6a544aacd5431149aaa26f9989da667f50c26aab3513aa9538559fc7126c4eaa5be1142a9b4851c532a114e4f9be6984db7c50a9d62142a757490a657643c97ccd5d26a69a9d6689) (br 170 (k 6 10 0x2b634a671b4bc6066f1748c2ae164d9531326e4deb25454342ec7211be37937a7a2e2854e0686fad699c4d2326a69adb2147cfb31) (br 182 (k 5 9 0x45c6f29cdf1be378cf36d4e2c62e979c437ca744994545111d556599125e9527d) (br 68 (k 5 12 0x4c9bf21362a782ef624d998bb2c62e6f83a47ccace9133ecc417a8f9959d1f66379) (k 7 15 0x4d54f214e55d0b190b7ca8a643881ca6b3744c368722aa9c589225297a598bd2cf6271268b21b43f8aa54a9c595155e96654a5e4bc52711024e9670a50d132a51729f3b3106fa2e53a26710e23598b3a284820c38fe71c2cc4b3790a9154575389a8996954515474a8e3453a2f4d389949ca3e90890d44bb2ccbd4d4a91565da0c5f1667125ab2a6a4be1e90a9c389529ac4e627d))))))))
(br 137
(br 136
(k 5 10 0xfadd524a6cc4a7aa22ef518caca233bd65672a6a922f54d98ccc2a54d9892b2d)
(br 140 (br 141 (k 4 6 0x53de56b37ca3ad69dcccb5) (br 138 (k 4 7 0xbd2459525f335acb5a6699176df) (br 153 (k 4 8 0x5e93aa12049164433eee97acb510d59e97b31) (br 181 (k 0 0 0x0) (k 7 15 0x12f4ed4e5aa2ec75ecd3262ada6edf0a15388a308de31cfa6372a245954c9495a93b6fcfc9ca2e6fd8c9889f5fd3f2d58727691a62df9cd5c4ed7355e2eca9574f5495a9be2ad951765596b1d2933d37673510cf27d4e5a9714d53b48c876f98737e7f4b))))) (br 152 (br 80 (k 4 7 0x2f52d3eaa45dae26fa6655a6d35) (k 7 15 0xbd204912acb16245eada96a9a2152d2f4fad30faa5a1e8ad7c4dadaaa89b244fa2ad4410481155513e964559626317a650fa8acd49eada9697a42922a90a94d54a488fa16b4ce7a1287d3aa2aa92948eac424996449026aad4d231c8f25c93276a7c384b67a12a2aa90dab1b8a5e71)) (k 7 13 0x2c2a88e218e8e93aa72acbd28e1654a841c438a176118e99aaf513e831cdf28c9d5397a55c2ca950cf455962388b154933a8b74a896248aaabc8551be4ca6c4c97a55c2c5eaa5420b12f4a99e89aa13886f932998b367152a15552b49))))
(br 142
(br 140 (k 7 11 0x9edb57556450b6244b434916a638499f487408e22249d4f5755966218f1729d43391129cacb5d2764ef624eca1ba89b6a93f58cd328cdf2cac7102b59cd444ed7347ea29ea92acaba26ca30fa52ad48716a36b3e6394643b7e734b) (br 144 (k 7 15 0x28450a5450c34dd2864796637cb5989ba32e1a50a6ca19ba10a9b9896532e1a5f13637531434a32f4bb6f8a6434c28b96a6916650a62284cb869ba732a216ecb4de622870a4a885126da32e1a6e9f445cdf625514d9175b9a687) (br 152 (k 7 13 0x529c491194894344d93b4890ea9995a5a9c29d222a8be348912149d39914389a61a6a7488d34394c1fc9131d0f539f417548aacbb2c53659d531f4fe69a1a34cb138b7c65a764ee864e6c64ed1f32d63a88cb2f465a845e9c62a2db6396c5c32d375b5b568487de49ca7f3d14e9ba74fa1f4b232e1a26c489c512b5) (br 168 (k 6 12 0xc728cdd5e445d973d16b4fca51869ebc895ae8a13745923c9dd0d7921c9b538914f471375be254594f56b49) (br 172 (k 4 6 0x9ea840e9652a9bea7d84c0ac349) (br 176 (br 150 (k 3 4 0x1171623094349) (k 7 15 0x1695753750d3d17a50aca52cdf9da9e1be71204b128536102cb2848226c3ec2d4334c96142a48e289185652c4aa1f4812c4be42c6f9c4d339863942589469b42c5e9434334d4a26d97146a5adcd343ce50f)) (k 6 12 0x27aa121ab11a13e94a4da8658b748da2a6c5394b5621624ea9c955744aad4dd2670242cb110ea7265434904aa7a6eac69369)))))))
(br 82
(br 167 (k 6 11 0xc725cb12444be73615655125a8ac44a4b22659391124ec56ee5353d1f4a12250d4f9394fd15a990d224a1588a5c565f31) (br 172 (k 5 10 0x2848da2e96d85395442264626f233ea1a37a2a8c94e2e733454bba7cced4e2f31) (br 177 (k 6 9 0x139375615453d23688a2a9b96a99d2499ad68b9515ac64a399e4b444c7d195a90f47d156f8db64499aa296a2b6d14296cde2f31) (br 182 (k 6 12 0x1baaaa2b115855115199a2b1902c56a6d534b085b2d2f258c345867a26af4e217a718c8914b5515341be9126c351227abce04a912d43d2f38d44fb31) (br 187 (k 6 11 0x48d2f246df29286a7a2a6333352c8cc551b18e9ba869da46535499994da8a9687850e743889a50cf62b31) (br 192 (k 5 12 0x4fd511be87454bcad6e390ec59bf4b48c14e8b96b194c5234be724662a4f65a13349466373b) (k 7 15 0x48c7d37d1713e52d62979cd531be8b8b19989f2c52fcfa1c3d93348d3e4e53f45511286a64349d0f5629b1624889cac6f24fd4b4bc51e3646e16588b18baa697ce6c250d2337515526a22f29fad68bd84910fa6ea7b518c9194bc54a1a8cccd2d4562247c53996a4a6e9f2929b9a499e6c99d4cb14be633b22246d2f47ec2a8a7a445518c8a993e97b2c8ba1ea8a2a97a9e638b)))))))
(br 152
(br 67 (k 6 9 0x20d764ba1e7d0bd349aa58a2e6f1424f9525189f5d962df1524e962a70ca45c54b7ca7ca854ccd154b76291) (br 62 (k 7 15 0x42aacb72a4b31525dcdb5593a8314b258b6559b6a717a4ecdc55886a1f1124d3d0f72d2f54e2f4b729ce22d4bd176354969c5215a97a4d0d55a97a2f4b7388a4599765b97a2a4bd2dce23b069484915a90a559765497a830f65b9aaa7b68a92849f29cb52f4bb2dd964450f2436d2f48bcb66e9b) (br 57 (k 6 12 0x25ea74ccb507153966509133b2965b1ac7b36c549222086a07f268ba1ead485388ca276321670d2ec9d449429b) (br 52 (k 6 11 0x589bc285566395258b7c4494238c5cb51463f93e4b84b956589142931e2e5d838aa49f284a32c4c72edbe09b0d10d4b9be4f9c4275be5da256a9b) (br 47 (k 5 8 0x14e47c345e96a891c4434714654e1c4895a89728cd331e2e3547b2c5be9b) (br 42 (k 5 11 0x389134d4b4a592e6f9530d174bd05a8ca7f0f4e250a3263579176895961a2e8a72d57a9b) (br 37 (k 6 12 0x34e9eb58d39996b4b296558f69db7c5ba33150ab284b16fa2e850b109e912ed4e34c7f37854c8a285aa4faaca31ecb12edbe1c4890f24e913392ed6a9b) (k 7 15 0x162559bc38912b545ca72da53e2c16ea720d37559b74f14e8b96a999bf3b1aa428ba5e8d54e8b5534a6974bd16a5e8f41ec9f5b54d0f56a4297a7f388bd274ca16abd5b4329aa9d8c86fa44b10baa9059124ea548f2489122d926b51629d13acb86841a6e65c5c55946639625db7d429b))))))))
(k 7 14 0x22b815e481232c09154cd03595a4b113f58d5752e33610a99bb338ca9a8aa6b514b4374fa2ea38ab6a4a3286a87022b6a1436b2566a21be6ec651b4b559b0963392463750d46666245815b5558a90d37e5b11))))))
(br 136
(br 84
(br 102 (k 7 15 0x5e9aa6d994148c385151456922758d457222758d4573a2f4af45455635511a853c558d5470aa11695662a5653a7d264679024f9aaa4932ad22a14eb163515b489f36c8b29c9956845743313edb45995e5593e4c89dd45aa5289d195630d07127539578df4e537274a7598a14e49dda8b3d08af2cf1a06265284714d57a15652accaf3a84f94aaf244c319) (br 137 (k 6 13 0x2ac2555d2b576d536c5795acf292aa85b66b456955d2634b44898a24a146555c68a14eaf4b11b627c9d5e963391a1634752c58398aa32d) (br 157 (k 4 7 0xb72ccbb26c4b8b72ad5e518df25ca352b2cdb) (br 152 (br 82 (k 5 7 0x45c4e87d8a8b244b2c578e2589662757adf16269956cf) (br 72 (k 4 7 0xdf29cb316e5897a55b3c5257a5596e59962d3) (k 7 15 0x197331156b53c65a2c65b7ca713e6d8cb5584fa2d1729d7a58867b7d665da6c234bd57954559625d8df29d5e6d97c1855a599766d9626919e5d9965b9b67315e3c956469a65997620cab34caf4557a5b9b67d1665b89b679b687))) (k 6 15 0x1647d21a3ed5467c64951560ea652ad9e599625b97614f0d464ad6997a2b5aa284ad2c4b7354bd4369e1378c95aa7ccd394552dacabcdb)))))
(br 88
(br 156 (br 110 (k 3 6 0x136cd2ecb734cbd) (k 6 15 0x9ab34b7274bd19a5e9766b8a2b352d2f4bb35e86136c5c5d3329da65bcc4899ae35cc70cf31e66d32de62ad17a892545e98e69d54a1abea89765b9ae6394535da70d)) (br 76 (k 5 8 0x2bc5e96e87b5cc29791c49b56a1acd11356b4c336666996edd) (br 68 (k 5 7 0x35c3990a44e964c5becf1226f90abd1aa485aebb) (k 7 15 0x2ca6bab4a158499d0535375552aa6ec3d210715e54f504d226cd72b46998ac2aa89d9a5ba4ada491a6aa8ab64be9e6f93b53891a1a374712b6daa7ac6cd14b3b0d54d91f37da633c9fa196f310e25092a9896b65cbb1cabc5092b13998699be5ea9b3115a539bacd2629bd8d4f35e1e0691c4adb6ac6cd5147935e4349))))
(br 76
(br 102 (k 6 11 0x272bca2aad15a8c942bb25e43abcce919c2ada3ea1a28c9711a97abdba29223a5f3534c9b56aac869ba43c9b56a7c55a1e5d89b56b6cc2a6a3e89d63632bd) (br 110 (k 4 7 0x2946394ab736c4894abd34c6d97b13) (br 94 (k 6 10 0x5e515057d268a52a2430945564a544a2b555847d17930b1a37d128aa8437d4b5a4854e512c693b19) (br 105 (k 2 3 0x89ab519) (k 6 15 0x9aa2a4dab58e51956232cb579be26d6631d76a50cb2ed5e4885752adcdb15e15e9ca5ea536d215d96ed7)))))
(br 68
(k 6 11 0x11936cd733cb33546b90e1854a3c8bb3fa1e235be4eaf415f4326ca49bad30dfa2c657a5395a36c5295e6b95ad35992e91)
(br 64 (k 6 11 0x1a5432dd215446b99a52b327914a15e5d97a9b2dc53d0e6286ce42757b1922aa88ad374cd2f5993c8cd34a3291) (br 60 (br 72 (k 6 15 0x19a569b66b9a6b331c6badcbd29299a2bc931ad08ea3362bb90ad2966213aada4949274755092a6ee24c6b42b2e6455869569aa5e9bb690bd4e8723aacb19) (k 6 13 0x13e3499ecd354638eaa544c2955a6393731d665da6c292d54d9c42cca52ad9a6b9aa26d7635d7b431618a931bc8cd515559ccd451515529aeb709d5e8ea2f4b76a94b19)) (br 56 (k 6 9 0x24cdb1d4bd0d52dcbda49245996e5e8ad0d561376f2591aa5295a6914a2ddaa5ec645b9aa334922756d2b57a2f5131c8d5334b33484ea94dd2f63291) (br 52 (k 6 12 0xa5354ab2cc569bacd4645f50da4af2aa8c72ccbb4d8b32eebe2ccbba1861544db9a85da6c5dd7d430a56eaab359c85d966cd2a23aa9632a1) (br 140 (k 6 10 0x18d5e56531abcaca3af244eaf3b10d552d9a52d446e8529b6b32ad9a164393747d5ea4414a6d956cd10d5796ed5509846697b39) (br 156 (k 5 12 0x155436a2da84a186f28aa944506e924c21f62a4eaf47518e6d9ba33d9a558614549d4bd7a39) (k 7 15 0x6d9aa559665b97a2dcd52f4ddb496428698cce2a2dcaf2ec8aaea824595f4d5beb2aa226b1516ec6b422dd3a57e2a9113ad0aca8a92443d15a4d443553566c84b2266878a5cc802335312950fd8aa290d26f2a112d98aaa3e92a868ea8aaa2284dd334bd08a3757a3a8a18a92f54c45a89642c8498a8eae4b6a29046aa697af5426e92a568e692614652b555266334d72be1e90d26f261)))))))))))
(br 144
(br 140
(br 152 (k 5 7 0x334bd2d46a96a4d19a5a9c45796acb0736695ea7) (br 107 (k 5 12 0x834493abd354b50506cac69128aaf49d33506634cd26a92a1) (k 6 15 0xa12fa5eb54dd17a28abd2cc9b2664c94eaf1cd8162c5595e59ddc59d8d422f4cf36d6d3881769f37ca74caf4af2cccf44922cd)))
(br 76
(br 80 (k 6 15 0x31cbb0b1a8a9cb2c83292b0e2536388a8e147d5551a2c7496455b43457a9c7153e864bd3f8587d56555644ad9ab34589aa6758542d5166a1b1d23a2b483a487d194ad3892ad7) (k 6 9 0x176d72dacd194639766a91226d9b0d0669af49448b3551766aa1a468c7354858ea544997a48841c7d9aad))
(br 72
(k 7 14 0xc7374bd3345596e6a9645996a334b5a1a16a883353ab2aa34937712691ae989e450c6342cad5ea241be6b99a4594ead18e6b96e9519add0b74a99a989ba39a486695b49254dd2c8ad374f22466e90a3695acf28e91a164db340d4ad268da42af4452d512b1)
(br 68
(br 88 (br 107 (k 5 8 0x47b34bd254cf10b6697a4a976df29250a62b50cd569422ee6317) (br 142 (k 4 7 0x272bca2ecd28ebea46cf2ecb5) (br 102 (br 152 (k 4 7 0x124712154d4dd4928e9aa2e4f97779) (br 177 (k 3 4 0x53c534cd17) (k 6 15 0x4d50b51d4e37ad36b5e448d47a4ad29caf2df292b4af3331bb172c2c4a7242e543750db6e2c539be5252399a2f770ad86ac2216adbcad29ca934f))) (k 4 8 0x1554e68acf2f4bb08d2b59e5990e5e97731)))) (k 5 8 0x33c7321c59996469764d48d42c495eb34cbad6aa9565dabc2d6922d506d7))
(br 64
(k 6 12 0x1314e498ac271434953742b5ae8e9ba791625d97a5bb4a5550d858cda1a6a1625db34d72c8d71969ccc50d374d235cf2a1)
(br 60 (k 6 13 0x2841396796a4996e5dac6626e92a9b0d58e9f42dd5a11eb5868a7ab245a826fd257912b554c542d7) (br 56 (br 156 (k 5 10 0xdd33cc72c2d72bc5eb342dcc7c28ca4754d4a8cd86891a6acd569ba34d432de62b1) (br 164 (br 44 (k 5 7 0x25aa690f315145b9965ac7448d62468b16a9b6cd) (k 6 15 0x19a6598e5696a4993e6d97a692dc5790e5b945410d22a94226e62438cf2dcbd8e8b56b8df15a69668af5151d35c34a5ecd14ac4668cd348db16a5ed0c3496b5142cb75092a39)) (k 2 3 0x131254dd))) (br 80 (br 156 (k 5 9 0xcf17b5948cdb2e65ed0c6d92324cdba19fc6b9965799b0b1363990e579aeb71795859aa29af35) (k 7 14 0x5dabcd737d4109b1547321e633314748dbea7b344c4b14d83935446ac42cd1a678b32b5ab5966814d24506924d255ae591156aa9a0755a2eccd2fa8eaeb49a89490a8d2536c899731377124c51d3351a23a6d9ae66d245259e6da3aaa99b3737495a186ba8a8ed261615e6bcc66a3755508d579aead151a491aaaa8685b56f269)) (k 6 10 0x161092752148d19a34b746bab435d8115545a482490b498eac2950cd474d7a49ba0b5a4b5d2a591ba4292a568b72b66339)))))))))
(br 140
(br 84
(br 102 (k 5 9 0x37c971aa528e22966248d3550abc9110e469566d94ab31155c55998b024554248932bd) (br 137 (k 6 15 0xdf679aa69abcdb0911c49aae2accc428a867ada89ccc4a1d08853571a604a1516f24cc7d1435d29c998a8a14eaf46d9316aaec284d240932b5) (k 7 14 0xbad44bd0e219e4f94ebd17ab52ecb34d93729cfa2ccb743cc44c5155e9be6e99e911aa32cbb2f4d5a0922354bb508834dccb13967926a7988a394a5b97d97132ceaea6ad153f456da2dc934c6c61ab334fc48b3a509ab45acabc37c972f4db2942de664c9be53abd9615f51284a2d0457a2b3121dab3b)))
(br 72
(k 6 14 0xcf15e8d91e4591563a94ab37cdb35c574df456c204f516bb3d275c5584df454e2bd0715e95659b3466a141b5a609d38b7d155e8fa22abd29c9d2adba668ca99)
(br 68
(br 80 (k 6 15 0x32c458f24e91b5a8fe335714c6669f81fc874f91e53b347d1a4d76faf46d93e27cd732d4abb19651aac4f9ae678cf2656a5d956af1aa334a51cc872bd4eb3) (k 5 8 0x1aa6115ecd2f46697a711ba5a88a96aa55b5594757a81))
(br 64
(k 7 14 0xa7639565da943e9bebd07d5ec4c89996d52d46a97a5aabc5e9aa1c50d5b56ad71ba6a97aa0842a943e8e232a7ac893aa0af6731d17a6f8a56599e5a90e6a88ab5463977635655e07b3e91aa50a51be3d9f6723c971584924e4311619c924e24caf4d5898b52724eaf4cb3563a4741c4995e9aa831aa4d0ab5e99e6ac4daea1)
(br 80
(br 102 (k 7 13 0x8bb7ca310e9188b1dc6d558a74c8369844d13d154f88ab7d5d4cca7678994cd5d5e51552abc2a226a9d79133155288dc4d3b6db1c1ed4a469322953e5e539545b6bb0925f5594d4a58a9591c8af99e6fa633934298d149aab315bc9393549aaba714c5614eaf417a8b37ce20bd29672868e6390958d21a578e69d4554eb3) (br 106 (k 6 10 0x2bcb72cc9eb3c9e8fa86ad4bd0a7578a73e91a8697b3107d60434a758d5a84f93a4794e34b7d7b130bd418b72ccbd2357d1c69246e26d704b95eb52f67e14e57ad4a0d16971d) (br 94 (k 7 15 0xfe8fb1cdb2b20de468793886f51932c736cfa0c71c7026d9f4d313272388f66d89996b394dcc422c9d899b6871763ea7e43c741e58e0dacb23d6126516574fe5d87126898b1ccf8aa949c86fce626b0852916a0ce5065e515274e24f5491c532d7) (br 82 (br 103 (k 4 10 0x2728aa6629956af46c8f32c8b) (k 6 15 0x852651f2a2c2ab298a3a14553932999f46d476faae91313247a9c9cc5d33575419e89ccf59d5748d476f25748d565318ab1c89a8e5592f2bd594c61a10a4ccf73abeaba468c752e3acb1765996ed7)) (k 4 6 0xd71f45d98e4cb6ccb1ae1d55ecf)))))
(br 160 (br 107 (k 5 8 0xd52f53d1947d14a6a97a710b5294bd388c232db549) (k 6 15 0x14929d6363966559766997a186b2a517a32e764aad4d5097529565d9a65a97a6a9334d461acabc5dad69d97a9ba7a2f6731d)) (br 56 (br 192 (k 4 10 0x18e6b9968aa94db3745ab543555ecd22abd) (k 6 15 0x18e5996e4e479659aea527cdb37428a99d456a53996d5091b555ecd13a8aaf432cd7529b66e8cb6a852abd9a5eec434cd7529ba6a97a66e84d091d4eb1ab286ba94dd36cd5336a391)) (k 5 9 0x6599a5da94dd27cd52dc1b54a4e9aa66895868af2acb76e8ca61))))))))
(br 84
(k 5 9 0x2f54d15e5eb348d17a5b8b5678a54d5232059a7114a66912590af1c59a5b9226519e48d9b0d)
(br 156 (k 6 12 0x34cb75196ab498f1d4bd331364593b41869b34c7538bb2dcc79bc5c4d8df4ce922dd069bc8c4d92351d3f4bda713) (br 180 (k 7 12 0x42926ad0bcd1533b692d29d0fdaa7a2f48543d2344d5a7915a2993b214ad3c994a4891a2749568ca5917a6a93345c8b4ed0a2f51dba86bc5d13569a422d762465ddb59d4b56a35cdf5e92d6789b21c912f4ad43d136a8cf2363a29d17136df15a9ade59a89) (br 164 (k 7 15 0x26c715d4d32dd432beb2a662ed4b8fd14516db511a666a273f226a5a9ea0cbc99a272d15152d162caa8a6a2a94238d15be0e32d5356a26c4d95ad32de672325e286cf24c9f48d364592357c9f19b47bd8bd3355618ebd336970f0d7a386aa9ab51ab3391a5f0d181245aa4b69b1d) (br 68 (br 204 (k 4 6 0x1172f31f2772d14f4b43c6796a5e97650dab33) (br 72 (k 3 6 0x34cd51b4cd2f543) (br 60 (k 5 8 0x35c3885ed150f4d6f2cd0a124d36a19a569ee489a6fa9) (k 7 15 0x21b895a966d323ad5296cf2f2cd08b9259a96a1a4688d2a97a37cbd5a9355472a1434552c89c3c8b96a86cb48fa7696d46f2234bd19a3197a5da27796545dad433c908b2d53624da65b537a1842b3cb535cbb354bcb36a3b914d3351d436a3a9)))) (k 5 12 0x4d48ea9db513b2f66632a96277171965a91a1a8edb487a3b3709a9a789584e313)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1.main
