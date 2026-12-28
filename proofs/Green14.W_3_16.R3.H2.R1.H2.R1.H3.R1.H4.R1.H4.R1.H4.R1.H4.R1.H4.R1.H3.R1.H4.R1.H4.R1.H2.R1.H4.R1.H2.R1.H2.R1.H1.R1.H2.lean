import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x40062000000000000000000000000000, 0x124bff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x4000180060000000000000000000000000000, 0x100007ff80010000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060000000000000000000000000000, 0x100017ff80110000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 87
(br 135
(br 66 (k 4 5 0xc7a7c0492942285279ac251d) (br 147 (k 5 7 0x1336c963310c12c67a37663290d598a529aa3b090e294a6341) (br 57 (k 5 9 0x12f9888f69d7fa7a27010c347aff09186638ce4765ebfb6447aff29) (br 84 (k 6 12 0x2fccf30cbd8714593a488b60389f1386f471094cece2277b6aeae67125535c36ad961472d8d64db2f26bf83891280914adab9452650930cce970ce4a6ae2f51e849454aefa87) (br 75 (k 7 15 0x13245b04b330c2bbb1114adc9b864590126c449426caba8ba3b2c675fc4c4cac193142522b6e9c4052942597b7101424c34797157cab65ddc95a8a89adaaaa1a1c4cb44d6d55460ab6aec04235824e963252295b57) (k 3 5 0x1314a4bda662d8fed9))))))
(br 147
(br 142 (k 3 4 0x282c128a9c92aa1) (br 132 (k 5 9 0x252dd152589ba505424a5133115b2cb47a695959d559d8b8d366637652356630d1ab19) (br 134 (k 4 9 0x1ba58ca4895653128498a52d916d6aab319) (br 140 (br 80 (k 3 3 0x13341282d5) (k 6 15 0x37513255324694a5eb0448532711a465a04890a52f4894a5829117a6a889be87d264be97aa45297ad9)) (k 3 4 0x5acc53919721)))))
(br 151 (k 5 10 0x2de54cc53950431d4f89a7f014cc4ce9e98c844fd6f4de2698c642cca18c9b258a4230e631d) (br 155 (k 5 7 0xaba534f4eca0a629dc64638cb67c4c50582909b258a4b1d) (br 95 (k 6 13 0x8b2156f5ec4651d4052e89824b09bd98699a3c339cc478e69991c97a382c55192c25212b489c06ae1cd8f3f) (k 7 13 0xa0d74732142734d47612a091da7a8428672278b739ad4464854c94260b745bace43a6629e99162b54248ca128ecce8e15ab553cdd63880a4253d456089e42c34a92aa92a622c4dd2d69e63c26aecf29ea191353d194f543476ce5fe8e4756e2b543ab9194745b9012df2673109504d9485194ed1d508b15ace446a158f3f))))))
(br 103
(br 132 (k 6 9 0x12eb120262a26928a53161a852d44b8fe2dcb38d98e495139fa0e93cec40682628b531525436529aa3acb) (br 128 (k 5 8 0x1578798e22c7d48cc49925a5ea7226676a529f13) (br 140 (k 5 8 0x1414744d8a544c9b54af4638b55e9126917aafa0e979dc49d3b549368990ecb) (br 84 (k 5 9 0xa560c6c26d25295830f44d392144c61e92a6f29) (br 76 (k 2 3 0x89c8539) (br 144 (k 3 5 0x94a448747513) (br 148 (k 2 2 0x10f1630d) (k 6 15 0x8eb051309b4751360d6498a4e89a042b48b2547d60a4415a4d51d134fb31554c5254a0c35824082b56331475227922539))))))))
(br 131
(br 67 (k 6 14 0x32d6e5988e8b74f57c8f6097a338e74b1825e91d425964fc6c5be268e93b36612bb132848a6459094ef3e4c5214269e53ebe2dccb2f4be182b72b4b32acbd37c9c2ad823657b0f) (br 132 (k 7 13 0x364be3f877284d94faec1a68258b14558de4f98acb0a793f4b5bd2e3993b3f8d94ee4e1b29d9fc9f5dadc2653b57c9f5a9b227c5092ab75298a285760d26ca7c5f2956287b1c2a4a52dc9b3149150aae8f) (k 7 13 0x4ab048c98290a844792e4f890cd51d354fb1314f55c8f4b8fe17c8f16a7f27d8e53cc71fe4e0b55597ac1264d90c798c061e9b2628c8b9dc54d2acbd13f3ba08c113f4145854b04ac9130103a9f48b98a7ad9a79194e50136532464c15aa941f4b5265574b8fe16aa097b314ed1d8d8d94061e262909fc7326290a329722e4e91)))
(br 135
(br 128 (k 7 13 0x2ee43ccc63a6c569b22a4949328f51cc75ea5ab6b0c15cc74b4bd10255d37414ce62a518e439361e4a9364bd0a54bb2d874f0fa4b4d92f58617b354f533130ab364a15f850afd5228562598d92c5862c58f09) (br 132 (k 6 10 0x49c8726cc524a6e9aa4a51d62a14c714a2c57e2958e4a51d62b645494a6288692a62a4a44a5d6a63b2c23d625f99662a3aa1) (k 7 12 0x5897a9aa3a17ab1286d22f4cb44935294d52f45eac55331093ae2589532d2f4bcae2cb98d64608cb449424cd449ea6a8ea4a868a7a2cbc9aa7d27aa3a2665b0cadccd2598892cc54f17f1324aa7c76a256465ab7314952ba0b6465a4a5698a6ea1a95a8a10692ab652b6455c6711e5fd1d52294bf6098ecb17e63af6621b2968a0b04d965cf4c7054a5cc7659b25ecc64f29)))
(br 99
(br 151 (k 5 6 0x3e8d3135044ca82464dd5aa94969015e90a8c9b2c3) (br 155 (k 4 8 0x4ca949b2624c58290c74b123290c6d012af13) (br 147 (k 6 11 0x8730c8326c732125f2ce9da864769e899bc849b21cd824751319709a791d4254fc79fc8490986a7a286335f1678ca9e26c7ba1a273f142849b24251d29562bf) (k 7 12 0x1b26597d671134271e8f237af1b2509962f52d32d1f6f23a84a26bf1199da3a366268092b4eccb162b7b66133f276988c34fd3b32e135f1134251e2128fb7abe17b135f892c250146e7f5719625ccb23cb644d165d889dcd3b32ede4251d8d8399b31346caeb4ab78e7094767f4f))))
(br 147 (br 75 (k 6 12 0x1090be98a6e6f13d466ceddb16adb3e28b192433dbf9fc86a4284a6e8ed3c8ca9e9bcfc9ca42a08c127a98ca6362850d3161232ca1366324663abf) (k 7 14 0x1314ecc1284d94a44c94a364cb6193f4dc649894130e324c6531b0afc64fe4ecd937a7ea795798c244fd2f8ca9f1d1824c6524a4c12861a9085498255b2ca1142bd35632464c12c50d529192c539484d930d4f898b12159d604d90692ad6252a84cb8485292b198eafc4e95a339764645f4c53d3f91b426be505214251da7884a35195052929450a4289af42849529632a7c757e87)) (br 151 (k 5 8 0x2bb1b2eca3aae4b56ec31874f21b450c327e3246e6292c7513) (br 155 (k 5 15 0x4392e4fcc521263194ec5356e43976a793ec39164baf624ad9486369fc749b27f13) (k 4 8 0x3f85f29b4f4b8e70912584a32c324b1d28f13)))))))))
(br 148
(br 129
(br 142 (k 5 9 0x35ca0c9ca0cfe32a493f51d2f98b044fcb760a5f2514198a4ab1) (br 141 (br 151 (k 1 1 0x131) (k 6 15 0x1314ec9f94313f315f9124c5224cafe80b5c9da8b1959d5f4b46ba825ad1c33e322fd41a189fd066327)) (br 134 (k 5 13 0x28e99c3d430a74895f2f0b094a4dad53315eb1879b28ca5b2724f3b096c9d474cd3b60a02d7) (br 146 (k 4 7 0x13f5149b09723caf988c16bc3d2f) (k 7 15 0x4c4bf12e5a86aa8253aa4993067ed72d26b4d55067e98a77372ca6a93fa094e245414c97f283611aba326d826cc9c62d8356e7a62a929b86097eba9625e9012c72aa6d0458d74a3a9b33136578c558ad6622654917f012c53da285aa82aecf49bd24b18cf93a8b192823dcc45fc05af0f)))))
(br 156
(k 0 0 0x0)
(br 147
(br 144
(k 0 0 0x0)
(br 135
(br 169 (k 5 8 0x1193756156c54a6661af2a0d242f4f6a08a65055dabcdd4f) (br 153 (k 4 8 0xcb0a633996979baaf2fc33a5ed7) (br 173 (br 151 (k 0 0 0x0) (br 175 (k 3 4 0x354b11eccb) (br 163 (k 4 5 0x2127b19d5729eae9b2cb) (k 5 15 0xabb2665d3c4dd82b0a62409128c92213962b5264a7a1caeb3d09)))) (br 189 (k 5 10 0x4dc57b2c3b99553d5f575fcab98a3394f5059651d7e378a3afd0e4dd9e2c58f4b) (k 7 15 0x5fc65d7c4dda31dc87212d7c7d5cafe9cc387b55f1f632828ca62a5cbc526c6afb0ea7d1c5f571ab8b8d5ece53ebed38c1534ddbfa5e535a729eb3b12beae3574bec6c3e6c50465ac69798fa39ea9e58d0d366922f4af524cb37662525472f34b8ce4ca4a9e3dafe2bd96979575fd9317ecb14d2fa5e2cc79373d9314deae55cd92f69783)))))
(k 6 10 0xdd13b5a95da09ba374b13665b3d1ba4c8dda19b3491528496227ea7d052f5f8cb5252e29c97506be6ecc40a34b19fa3584dd215521a49321467d943298abd4c8a7295b319)))
(br 135
(br 142
(k 5 12 0x29454d1b4b86ca92a09225ee8c5129389a5b042bcc598ac509)
(br 132 (k 7 13 0x4dad4970a32d58e6b88f35cd533cbf2d6ae9310d49d94354c3ab93d406ca851aa638bf30cc7958c7a38bf31e9e35cd531ea699abc4a9aa4c98a52b645f9565a95e26caf24a86e5c86aafb7257a74b854d5d3f3646e55d013648e55cce55cee27aa927a86ad4c5b398ecb) (br 107 (k 7 14 0xbd26225ca5224ab2b4b333d2696889112a55e95ea917e204996198e4c4a562d8153d595e8bd6ac045a84fea74f4dd2b25b1b4b9594c44ba669b25b3515f6154834d240e906931063796abd1265ee243b94696c1) (br 152 (br 87 (k 4 5 0xb13422c5baa91b254d741a65697) (br 97 (k 6 12 0x4799cab9b29f1264f91f4721c30467a5883495b214b4ba488caa50120491314c12d59652567182cb8da5c589b2c7) (k 7 14 0x16355c672c7474dc245932a6c66928e9bd3c52e8e5f31c5a92297065a33672c4d94b8ee2d497a389f9b98e730a92445047b52b04d5659266c9f448a1c169c5a9f4bab94bb3a6e504b553e8e297671dba5d5d7b4fd37c7ae633c58a5cc7b58cb24d492f45297a449228c8974f5525a9a4d91ec6796ab1ad93721e669b))) (br 97 (br 177 (k 4 4 0x5fd1c6ea1c6e86113d82c7) (k 7 15 0xa940459a7e91101478b686ace4369a59a948ca4a5fd5759ea6576e6b58c721d5751e9621e6759296998c721d013069fa912252925436b39f24a86858952629672543501a7e549fa5e46e9eb9ad62af4fa5a578b296b5a5ea6a361ba52a9a59c6d732aebc96643ace63d2c96abb53a7e04304ddbc90e59a9b45)) (k 5 9 0xa9304b12cc21d5254c65cad2e398d93045faa44deb6b9ad6971376097a63d4c54e1e9eaf))))))
(br 107 (k 6 12 0x1a4772f5214244893e5292a44a023b852912a94857abf2763ba5ca493ba382d97b3b9fc649e85faa4bd80a332d) (k 7 15 0x5ab0d3b475092320be2f49339cc55953c2a662aca8a53d4148a428c9b2c32caab8d5659b3092931d5fcfc2c5ba5f96a565658c8731bb4f9884c98add2d5478490951d2d8eb3c16a9114e63d0519376621ba63a96761324aadd4723c9f29cc761a3b2f))))))
(br 142
(br 132
(k 5 9 0x494224a1366929293f33c5467e67cec5098b394963307292a7a7e9a9622c64b0f)
(br 88
(k 6 15 0x187855b434c944124a59b489b30c916287913459cc8b4c3d4b44903226b3310aea673789a073909b30d3962907315122bd432110798a7250ab2d9)
(br 144
(k 6 15 0x1513154904dc1e924c4bca830734a72a1050693071a4af2fc83e254291137508a183a253320f2f29244a632b14262949306832729e0d240a866e2852313)
(br 108
(br 146 (k 5 7 0x5597b514c54121e4c5415f9569d0d243cab4097ac1) (br 140 (k 6 11 0x53cbcc713145a5a27caf999474cd37a09870f18f2b2832724ea38bd49e1f0318262a823797a45859a94bd2454f07) (k 7 15 0x2741828b4ce1e891074cd2b46e5a8797e4890f4e9f443cb68da21cfb4152b12294425045a1b535662a51c8b3304a54cca26456953460d1653d25793223eaf341544a0dd51a2e34f4e5333a902a111681a2640c9744d7e2f49f879422dd56c5)))
(br 140 (br 72 (k 5 9 0x449d53b0b55fa94513148d16e839165aaf440eba2a239564815a89fa4f0344e66a0986c1) (br 68 (k 6 11 0x2d46d18440872348a2412669b937bc90e59eb45add45ea627915eb591692a665d93f4ed252fe064964e1565eccd258788b2cc6b97a4dad4408725ec960ec1) (br 64 (k 6 11 0x6643ca1ca098695cec4d9465de0c26af44acfaab0b18a24397a39a8b1a20ebd268b51f4ea2d58aa1) (br 60 (k 5 10 0x2544d094392f4750e36531452a765e9826a89a31c693098a226b529ceaa1) (br 56 (k 5 8 0x2ec195753aa764aad4bd107a8925d0aca20f51073a114212e344d288cf09b8d54682c1) (br 52 (k 4 7 0x10341c5d4ea9d97ab516a5e89a62d0498a7f33) (k 7 15 0xb50b5506a2268ea41cb5d0959626ca7d166294b72d4b34acc23544a268611371a1ed2b3aa546b9360e52a28b14ae94ea0a721f4a79fa861165aa830f9b93f9d937254cb998a74ccaf9787f4fd2f2670f93a5627e9bccc529aaa70ea9d97ab58997d14a5597b7908b2d54a3e96cbad8c87a1e06a1))))))) (k 6 13 0x26881a1e3ce352a256da12a4b4931551151284393485a9a4490e4a16284d09a8d2d4c3574575427549551142c5a484d544751e45a902c5ac81f69e5656a5264a99c3c4cd2587afcdcab2a4cdd1331))))))
(br 157
(br 129
(k 7 12 0xcf4bd334b5252bc8da5b0d13d2c6364de2686cc53925a6e8dd89a1a92c044894e2ecc152850ad450a9d334957a2d4bd30457e369c93698c1c609765ec9c5793f37a082954260912b518244a027d2656b4cdab1911993a1a97a2624a62c660ed9)
(br 131
(br 140 (br 106 (k 5 9 0x57e369690967e4e7f52ca89478da5a93cfc5a9962d49944d769f17689a4f2f) (br 94 (k 4 9 0x4cd0452936a70c144c9b2456bb2a82b51af25) (br 160 (br 70 (k 3 5 0x2026caa497aed27) (k 6 15 0x4045a85a9fccf4fd2f27d322d19e97d946bdf460a02549b2451ae5118a27d325d19652d9e639766912f5d9826593963a9657e362b33d684613659719ec79b383939514067ea5)) (k 5 11 0x30f652acb32dccb33d4e19f658487f33d2f27d6aa5)))) (k 6 14 0x316824fdba2929ed049ea9add8da729a8cf4f66289a4b090b192867c9d2f4c52d56c6ba7b255448da6297a5b0da0b0417660b763655a6a96a5e4264b0127298a5e9b96b1f5414965ad9))
(br 147 (k 5 12 0x67cf5250dd4fe82b0912504bd488c34958250c64b12bea6a7e639416794d6ec245098ed9) (br 149 (k 3 4 0x26e53cbcd7) (br 151 (k 6 11 0xa3679263fa9452a7c33d4aa70a54fe329896a265bac31b290a62c71415bd3d4ce325be624ce422831928602d71ba5c5653563235672588af27cc3304cf809b313) (k 7 13 0x32d7b53d6b25a8cb1c17ebea78dd24260a03414b45297b190dd52e9f57679314951317b193068c90a51d25a5acac79fc6c55e5a8c850a7f415542d583312a50120290a8f2d0c349462a03412f67f198db5c4658e31d8732d9e04c6831967a9498b1c262972029f29d9f13119378be18262a5d9e4053ed78dcdc578fea785797633c652d6b9414644fd6f2ee3237b5e3733))))))
(br 160
(br 151 (br 129 (k 5 9 0x33d3d98c6d070c11f6630f1b283a1f2749487a4a93a72af) (br 131 (k 5 12 0xa15263296a4a868a1908a12a539406b6a1b5c4f63298a1a96a8aa7a9416e9133ec66ba9727) (br 156 (k 0 0 0x0) (k 7 15 0x1523cab2a4cc433e7aa2959526631b1832b4b45fa5a14a61cc61ed9292618a14b5ae35e7e0fb3117e63b5cb5a66a5b0e1e58d3327d5e2be57011af25182488c32bd32509630d16527f2b2976b2933317a2f6931b27f636b9495ccbdac8a956d5e46e631914258c849891b6ca9ea4a4a1b2af94958d5db2c6e32a5833e334963cb136666a1a4327)))) (br 144 (k 1 1 0x109) (br 132 (k 3 4 0x4c459c05071431b) (k 7 15 0x4ca92c10b198a8a524bd6bc6d2d04b4c3795944ccf4b160c9c57a62588614f4b193a572506bb06369690f4c4b192c0c46d4f26c2c47d5953d3769662e0629265de4b1a9c9c939af2560c1c6193130e1e46cc392a06d9054b5d2d87a6695c0539))))
(br 163
(br 154 (br 141 (k 2 2 0x42545) (br 129 (k 3 6 0x2629c9b3134b527) (br 131 (k 3 5 0x4dcdd44c84c3d2d) (br 144 (k 3 3 0x5a4dd17737) (br 132 (k 5 10 0x4c563089b9a926c9422c4d992c3c87a9733142be8b12861ea5c9d2b) (k 6 15 0x2921cc618b12a56b0f2ec5a97653d8c5a9866ccfe631306ec0626a4a87334e42c4d998a929ca026bc952d4ac186589b2a7a970f98a7327)))))) (k 7 15 0x29aac90f9e90d96a4b0125a92d25512d254854a4ea5ac70f618d5b5a9e43d0d41e4b3106ec04d989a4f3910189a4e265865c5514c501ac8d758c2857eb988e55a6f131832715e61c3d074c57a2eec690b1346d076ac6521))
(br 166
(k 7 14 0x109044c255b98d54236c198a72651b33d262dd0a94e4d996a0e98a122670f95c0450a62809ba96c8421a5eac42d50fb7ab68953eb254a9244d454c52d4ad0320655a970d41c31d870f8084de031349e7224e30e630f0bf2352d619429394b1b41db225ad730d272be432f)
(br 169
(br 154 (k 6 13 0x2bab5987134952b26e96b6539096cfd3741e263754b93a6697c844fe2695a6692c04a5a570912798a026cc0c52959939864bd2b49602286130f) (k 6 15 0xd72632749463a026c901366b246531305014dd7a588989af274dd076ac4c89a4e92c0c9fa5ab4a1aaea4a9ea8a2f4915c492c06b22ba57987194f525516a258830e32a2a4abda49276cc3d21))
(br 172
(br 151 (k 7 15 0x21eb530cc516a5295eae986b154487cf55b2a46e9334f53187a0683a1a1870f41e4a29f315153d8dc04b88915c57a30a6211232af58217ac16a85ea4461684498b65797ac115e5edc5514c887a276b4ccaf494c380c642bc9f878b124e81a36bd5f8af29556d90dd264a94b4d989a4f3911b6b9869395f21) (k 6 13 0xa4ab7132ae58c9c58c0cc6903bca7a58c6c5464a58c1cc6a7a6e962a926696832ad30f4de4a30e3681b653922699a4e8d9332142435d3753d3387a0e1af3389a4301))
(br 154
(br 132 (k 6 11 0x31cd78d8589434b46e4e99a5628626b527e5f64e17198d54b335d3f8dafc2a4a5354d998895a25554f499496a218f2b496022cb012256249cbf0ea55b2d430f) (br 144 (k 5 9 0x35c53e6e83ab64dd2d9fa67131554de27271871b) (br 141 (k 5 11 0x30cd562439bc949c68929a58944a7a16a53a94c3589b331) (k 7 15 0x13d30d4540d250bcaa33756cb99966ccfe261626cc3cd7959133664e2c551306a8b64a8c4e4a0b187c95273660731256a794f9390f49db23652d81a4b494e4b1986caa664fd5b30c87a7f2f1bb3389933364a794e99a6e9fc4e5a1ae9bc4d2d81889986162c31f6630f4de5615f3130c54982d792c048993d2c64e226695c52f2c64a226a794f2f0a756d2f4fe266bcb52580a7307))))
(br 106 (k 6 12 0x1495152d296a1aaa5c69224f495553750efa52d3750f2b19099c65aea7a8a81d4489967391514f56a53971ae86ca32bf61a9f311869395f21) (br 94 (br 178 (k 5 11 0x5251b6b95e838cf4b55541d5b899495764f19514404d989a0f3920e9395f21) (br 196 (k 4 8 0xa7a4b01202b7cc5392ba92aaa9ca9698c6521) (br 202 (k 4 9 0x1138ca0751495452b680cc45c62683ce521) (br 214 (k 4 7 0x92a43515744062693a433951531) (k 6 15 0x695c6926cad281a0e87a4b011ae4894a57a0e555514de2693c642d6deada333122683ce521139485ae4895e61a4ea2a63b9))))) (k 6 11 0x4b41ae89d767aa1c6450a0260d2444e32a2d44d91012a4d989a4e81ce46265a9ea4a2a6626caa29ca42b1)))))))))))))
  · exact (br 150
(br 136 (br 188 (k 4 8 0xf2b11f4911622cb04952b4bd) (br 68 (k 4 6 0x20e18783b4ac4bf17f2f) (k 7 15 0x1b69797ec11c491334beaaab11ae41f161d566868b4b359f36d2f21855abe9797e43c68bf36d2f17495429364c44bc9a6697b696e43a97a7125562a925e50531c49415154ddc92f11a86b36d25a4d25910b505b69793e5b97e61902488c3588bf30d5a2342d5c595668408eaa9254ad2473279))) (br 166 (k 5 8 0x156519b62e4a928da65faf4103614c48554834aa471204b2334952f4c12a5128d) (br 94 (k 6 15 0x14334913692d2ae962b966591584519b65fce579032a6240a149b2c561548a92493133561cc961bc8cd4bcbf4484d9470f30d73711154c5522fd124c4b72b5075c91541efb89) (k 6 12 0x5e4c8d04589415ca722d16921552bc8ada09145cb72a0944125723c9521e4cd2e6f22c4b94e6825d0b12289cac4ba690a9224b8b2ab94e5627525e15b6943448cf3792a6e37d19a97ad28d))))
(br 136
(br 135
(br 84 (k 6 9 0x13a5ea82b1266ada5667afc9897e6b8ad6099e5eb6c2cc2ea18b333cc158945534b2cd28aa1969a8a829aa632f) (br 148 (k 5 9 0x28ea6d7ca39aeaba9a9ba2ed325f0b32a3ea6335) (br 76 (k 5 8 0x25e58946bd08d6754d2f6b2c108d59912ad99e60b446097b99) (br 68 (k 7 15 0xdb2c4bf2872f1824f93a569a25e8bd4d8d142ac2234ad0cabd58d646d97e97aa25848d546b3c91336d9625f951978a6da51529b8129b45546b3b9392dea8aa88c13549d286bd2c4d1b4ea436d7a2f46d235625a48d569a389) (k 7 14 0x6daf49533446ac467b4466b0415a476454f608e2409a25f45d1b55527562354a7af6c8b04d12c752244cd2c4d1c48cd2aab1322c1bc9a4669662fcc3588ba92fb4acd15688472b34f608ad2ccd130732334b319a6196698ac446b06f279)))))
(br 153 (k 6 12 0x2349f12766ab2c3286b116eacaa2938cd2dc44a6ad5afafc4a59a69479acaea4c54d457222c575be886a357d56c6d225314554daf9531625ed64bf08e86b345edd6d2d3) (br 147 (k 5 10 0x455074c4cf17d676b25e8a966cdcc48ada0e67d14bd55eb266b4c33e764dd55ada56bf) (br 95 (k 4 10 0x2dca9a2ced4f51ca2cdd2f5452b) (k 6 15 0xa3a5f455444bb0e57a8a2b3454d5be13154ab345ab8cd2f6a33704dd91b493294ac451cd79daa683a2e9ba87595d43cb322c55294b368a2a5594a555abaa2d3)))))
(br 94
(br 135
(br 171 (k 5 8 0xa79175b5ed6b27a51da65a91b0b0b59ea6c5494f4697edb) (br 185 (k 5 7 0x5fd2f50d6b28c58946609869b12f28d1a4197edb) (br 206 (k 6 12 0x1aa51962609224c8993047b550a930c7b7d0cd44946588d31a4a32c6b26093228d72510d3335125490a609aa152db2c53251a344c952b5) (br 213 (k 5 9 0x97a86635a5972876b2d25acfd292865a57d2d71249d862cd5a5366381) (br 220 (k 6 10 0x234a19a7151a685b344a51aa949cb522e938b9337125ad5f50d862165cacd7955543a388f2cd5a4a66381) (br 227 (k 5 9 0x286635a5971a65acfd2915fc5936bd97d5a4b5ad89b919895e4b94a61650e5781) (k 7 15 0x2e4b4848d56b29495550eba40a628516299286ad1565ab041457d2e96a4fa8c63d174ff161fca96d89fa3c536ed2f5feb62ff5bbd92f4dd31b594f49d478593d4bd3f91834ac56d4bca33368624eb362d7950e57810b531ad250f2e5a49928cc130d31aaa7e948b555497a6ea1b0c9fe24554b5c4af2ac95294d1c59a86ad4c703d5)))))))
(br 133 (k 3 4 0x24ea6b4d23) (k 6 15 0x67a62d31a655982a31462ad9a6dcfc69c9c1226694658aea9eccca9ce5276993e122b128d2f5a82c58f69ccd5791c1c236462a57e54d7d354891c451a7a992a5a715)))
(br 157
(br 145 (k 6 13 0x2f6cfce465e136f0b1354cf1a6bf3347f2be13571aa66c5453d5735cc3a6aabc1eb266ccc4a54166cfd3d) (br 105 (k 7 15 0x169455310991c56a5b9225693f4a57254a8c5c9a254a1c565aa94a829519eb4a628b90d2b5bb8495b93a669f95b4c5334ff5a4249d4351749d3f4cf3eb111a535418693949e2e8aafc654451748d5888da08b921a8bac491505aa33d0d4fe52cd2128ba2b3d) (k 7 15 0x49c45dbe56b34a2a4f2f20edb4f46f89ec26ae19e55d64b8a82cd4f64e5054d8acdc6f976aca824a8d54a55937cb92ecc135d415190b97a7a41d1719e9ec266eb50b749eaab4abe57d4d86a828ba2abf)))
(br 87
(br 192
(k 7 15 0x304a921ea2a124250dbea6a3a85a5a90f424a3295545693a5496a609220db56a249d2d4c1ac8c12a66a8d08d4aa5e43946304bb2e4ab6da6451486d651aaab422b28d6875a2772ac4884a353d1b50dbe8cd436e249d394fd0f41e6ab10b94b9063051a43c8d918b9245a62c4a35a97ed5)
(br 185
(br 160 (k 3 5 0x50d0b217454d527) (k 7 15 0x25cd32d448cd32fc9d17ec1152cda6a3427d0e979466d97f350cadcb42b496aaa8b5d690d4690f2ad3f4dcbfca99523712be97d5748d4f4a93066ab127e4697b27d235552e166bdc2d5b36e1e244b96996a10248c24b95fb54698bf2d4d3848db87859cdd634bd435161729))
(br 206
(k 6 11 0x15d0db4b8b13361e2c556378b1335a64557e511aa264d5be8689825cab2d5aa8d5b48f487a465f9596257d4d5624e9525e529625592c59a424996aa3458902468b14bcbf9a8a32fdaab5)
(br 213
(k 6 10 0xc3a4f0f2d455af64496b3726ea1a4e85b4c97a6e69afcbba0f230cd4bc839189730c8d87845936b1254a35a8cf27a66b545ecee5dac5a62ed7e2fdb757)
(br 220 (k 6 12 0x49e82ab1aa30c4fb351a559434bc3cada16d324eb52d6b19a6bf2ee83c8c46a8656d0b50cbda62a1ac7375052e42c66a5d0f9189ba8e93c2c9ed6c9b2eda62726fac49528d6a48d154357f57) (br 227 (k 7 11 0x4d529144849825cb54a0a469927ab121e28d6a56d0b6992b5f8c4a0a6a408a0c353158909305aa4d24e9b8a1a5cab28e1e43c8d9190b6990f5f9a487abe919a65f9594a51ab4a144be4627a46d6d4348e1e56c86a4f0b2eda621645ac49528d6a4357f57) (br 234 (br 171 (k 5 15 0x50c4f537d2b22c3943afad2975554120c5daf723147858d64d976d3176435b6bf11ab5) (k 6 11 0x8a28b2b294d49ea1ab1282919a6991915a5414ba466997ed5132b50d34dd235569a304996a9622c4bf9a8a9a08cd2fe528d)) (br 171 (br 66 (k 3 5 0x46c3d2311a58b4cbf) (br 52 (k 5 12 0x9bb0e4defaafad2aaa829709f87a346691a879072313751d27858b64dab65db4c84a1abf) (k 6 15 0x304ca8ea9aac45fa04a69529aa8294a341c4d184b549a9594d54146828cee1d93f0b5ed6b1829b1acbb36cbf5890916ab94e5aa31))) (k 7 12 0x235414a45fa0446a7a4e8da6f99a6dac42d4b1346122fd72d520e9b8ad10d4b906d528e1e41e465ac9b56d0b699234357e693125351a2c4d12a66a43d695668224669425aa61c874dcb79493413e6da5c8d879569190b6997e85)))))))))
(br 149
(k 0 0 0x0)
(br 66
(k 7 13 0x27ccf2b6c589635a164db4c9fa1693a2aab24ebf1a3231722746d43449d0bac9755568469aaa8797f95588b14698d4f55d19b5527e8d19a3e95b951725f9b6609d65236c8797e65246879825f9b679181aeaa2b0adac6a345897e6da5f559a90f16ebf0994f99e85b4e9b57)
(br 93
(k 0 0 0x0)
(br 73
(br 192
(k 6 13 0x1591474bdb6334d733eb64d55d5ed4f49e1656e870f2ac2aee624f73ada16d324e97afc8785890e66a9a97c2d5b5ecadce5154feaf23)
(br 199
(k 6 13 0x28c8593667ab66d9470f19eab0cd28d5741156a9936ada16d32fcbda0f2310b56d538794356d0b699154fe4636d7f57)
(br 206
(k 5 11 0x1591826a846ac59a678995c8d533d6b0f2ac5a99e669725596e85b4c93afc4e5154feaf23)
(br 213 (k 5 13 0xcf1592c4cd26ef6ad92f54db650e170f2ac22e4ea1a2ed324e97afc43d154feaf23) (br 220 (k 7 15 0x49d3f28c2cccf27eb685a870f2ac5ad041624caa28ac5cb751ef65ed9b55ab685b4c51afc9fc8c2fd2334c919a69f96c9bad97368d9727f6350c9b56ef613f0f34d2385885a1293b4f1619a8ac3db757) (br 227 (k 5 11 0x33cd7ad89957c8b56e8650d7385c3cbd91616c8bada16d3216ab116559b6bf21e4e5154feaf23) (br 234 (k 6 11 0xa9b6ca1c2c4f93667d6cada164db4c5cd042c50b69aaca8a1226e1eb52fc9fc8c53535506b657c9956575bd84fc3cd348e1621693b4f1619a8ac3db757) (br 24 (br 109 (k 3 5 0x2c628ee6a9a170f) (br 133 (k 3 4 0x13f0f24e5bb4d23) (k 5 15 0x1752af2350c545454fcb7af8b741aea83975abd6c48cf79b17e4b2b625a478b2ea6b21e919a69b))) (k 7 12 0x6099e51c3cab2534119ad3166bf21f2304fc2c9b56ccf8795b26c8b4fe462c458b35a656d7e43db75727e938b330c9f28ccf87858b34cf2e4b76992f28d7e4fe4619a3299e469070f1726795b5bb4c6dafeae69)))))))))
(br 109 (k 3 3 0x5cc3c45a66bf) (br 133 (k 5 12 0x27aa093e669ae67a5cdf28c4f99f0f06b5cc9759939bcaaa27e8e93b4ca1a1e9ca5f23) (k 7 15 0x10f455234cc5067a4d6ea978cf2dcc345d3f2d8974ccdf43c365d52f158baa7a979ec762fc9627ad55052f30d165d4a0cf5375b1375aa1e698b12fe464552345858ab27b234992dcc360ec626b75addec51d234cd5b12c9b699334589b879476b))))))))))))
  · exact (br 132
(br 88
(br 135
(br 136 (k 5 10 0x2ad9a6a97e9761466d6cc1b4e33652254c5558d335cdb315323aacc9aa523aabf3113132aaacf) (br 87 (k 5 12 0x17269d0cb4afa628a2112cd1b57d4349daa91a8517e5c92ad511a6296a5f9b66a99a8f262a3) (br 164 (k 6 15 0xad4f59d27a690cf5ad3fc899a6d9539eb723c93db491b1d27a9f8cf9adf4634d7254bf4750dc891d6d9695559abadc44692329d866d9ae2cda65f90d2b59f59) (br 66 (k 6 13 0x36c5749d2869fb353d2e9514f75a46b42ca93f5a53dbe8b4c2d7358d4315a2e93a669a466dc5539a826a1a4ae4489236b357) (br 171 (br 52 (k 4 7 0x6aab2bec349aab2cd4f4ad) (k 7 15 0x1432878156c868da9e95b6691a4e9dc9eab29a8cdb8f544988dae886a5f02b793d2748d549be5659b9d12e6f90e4f97e0d79aab33d2b6cd234ee152524388f5584eb54a1b7ca33b88c66a7ad093dbe9aa256b22366a568c4cdaf633e16b5a86adaa63f0cd28ee26a8cfac8d79a934bda1691a86adaa65b)) (k 3 5 0x11e6fd6c9b17edb))))))
(br 145
(br 172 (k 6 14 0x85af6459be57a66434ad5f4655a42235d0d20862a1a7724f82545374cef35707754d5e49dcc8695a5750d4489d2b6f33b28ac3a9e5f535aba6749) (br 200 (k 6 12 0xa9907c7abd810a7a871d6f85bc767e4fd7b6a93fbea6a4d57d99d24245694a5a65bd695da671f0334a2aa974869d6e25c48dd6b4213a56a1b71be899a34cd274ad9a90d4d5ab57) (k 7 15 0x5ed2b22d332bcbb276a485b15a46b4eae26ed333d16314bf2ae45a56cf2f64fb4d5e13b551947919e8d2adbe2b4df2e4d535e7e514b55de0cae95d9a9552d75adcb4257535c48a2ca549be849df58d2aabec34ab8924895b5db8867c7c9337d736063b752522ae9da9257cd42d474d55d6d22f65b4cf4a34c552869cc2d8918a56b3f35356aa2e355d6844cd5894a51acd)))
(br 105
(br 180 (k 6 15 0xadd5cb723aa986aaa75b2ad7b81931578c19aa5ad6d6b54eaf3753d0730aac9ab0b29ea4a62a19439ec7cbe8bee0d7556b3a4dc4fa9f5766abaaca7b3b27a27d9a475594f57733) (br 170 (k 5 9 0x76a9916c9b3c42f06869575ed3366911ba90dacd6c55d1f99c1cb68adced1f49ebb31) (br 175 (k 5 9 0x35c972769390354cb562851c2d3b26e3ecf0d586ada3695a4696b31176adaa707) (k 7 14 0x6d224972b7a166d074c42b53d43522998cf4c50751907cde9499971685074c4f25123a5d65225ccf41d31dc89128f4a47d8f54d7b40f368d20e98ad45ae6e9393767894accb5c28ad436622d6a9dce0f912662b50d0a4a9a06cf41d31c88599ae86d6cb6a1b3141cf241c67d6481ca51d469075ae1c5ecbb5ae6e939594f58b5e4d7436b62ccb5c29354de0e2064ce6f29206a99165a8dd9f7d))))
(br 155 (br 90 (k 5 8 0x159306ba91b6d0bf5f4e2ac92a9d1295658a8fcf462a3f1d) (br 95 (k 5 8 0x2bc819034b95257b145db5c4ece21c96ed5116cf) (k 7 14 0x2aca1ab23349d1b52f5513a12e62b349daa96c5593b47eaa6f183b4862df67aaca6218acd566aa42d2bc88b925489559032acde5119e5d972669ae2c693a7ecf2ccd524ecd23ec32ed2e651ae62842b146aae4d730cbb3352e791274fd9e5c9766199a1459b24f592a58a40d3f6b8c535d56830e24492a40d464468a19d43144da262c52b52237ccf2ecd7335568d))) (br 95 (k 7 15 0x98a34bde94989aa5bad4576b65999e98911469592a9332bd8a5bd5449d2b6793340e6259e4420627ccd2767a6215ec52deab8715535eb649c889aa5b95b03678bb59df498ab6679274ccaf2eeab732662b46d2260623cd55797769) (k 4 7 0x2345652946df45d2746aa52be91b0d))))))
(br 92
(br 106 (k 6 13 0x20531244d343c1e42db697121d8d5f55a0f25d0f44995eadaea3a15e41a692345531d6afc9512315f0f408e2b895510369a89551c75acd21edb) (k 7 15 0x9e99a6d9c45a59a36c61a6d44914c4bf1866b88fa0657a7c66c2cc39481529f669b661ca6e28116a38855a1e3cb34bf2dcdf30d02988eb350db30cb7264e21bb1f2146dabd03408bf2552220681d08559126d8fa38882dd114911b65120443d03692d6a31d))
(br 72 (k 7 14 0x11d18a6b8b3699565b9aa09aad354c53c881444d54ad6434caf67834d0f4fc4434d0d43d3f294758a558c534cab2756e6aa8c2693a5aaaa0b746b1495156ad2d45d94854ca50216e69ab4955d44f8fa4e95a46b143295a3e91aa9888adb14b52ae3a0f627a5645ab43896e46a74956aafc5b98a5ab422dcb52649d8e91da89022669a32269ab469ad461451c8aa6533d) (br 76 (br 136 (k 6 13 0x43c2dcbb0976eaacd343d8a54a8c6e9e41562adbaa362987751371e4ad558cf8789f28ca72acc312918c8f55b15bacd19a95093acca962abeaa8c52cccf55976db) (k 7 15 0xf2beb4c99a6eab18a6ad545698b0f18add1b64a5baaa8ca33cd54f46b986628af5a8b544d64535badb0455ba4992e69a249529d5e20649aaca947d8acd28d4443cdd518b4a5c8d1e4d343ca6b759a4dd359e8af5246299add6d94d2d46ea9a66b2b3743c9eaea6ddf5710af5a99b1d35549b09c45496e13a2e8f25692b555a956918c315e3cb345796c772161e335ba81)) (br 64 (k 7 14 0x2ec46926879763065c75a4eeb2d55f956b5254df3746e96ac30566aa28a1ed54a51d41d6a6eb6c6197656b340ca51e94989468d5f8bf4c4894347d1e5561356793ebf30cd536d6a33488e95b91e4b5878792d64636cb5335baa9) (br 60 (k 6 11 0x3552921e5f96ad091a2b6b23aa3b6117e61a1e69843afcbb2acc35685fcdc5bb4cadc3d526ec44868ea186a936d1a1b6a93762331) (br 56 (k 7 12 0x2d4bb043a7c4e92ecf6292a5a4dd2355a11a9d2b5aa30d6abf18a5a9badb21e6aad2a6a6a6e8d546ac2cd0bf4f4db0dbb8a9a9eb76521467b2dc1957eba99b371b630c8727d7e66c3c3299ad38892334d7d2d5aaa9) (br 152 (k 6 13 0x2a5714a5113546e8cf30c9d2d494b8a4a75acab12a9468a9274b5a6846ab446aa622274b56aafc21b29c8b2ac496ab88ea889bb751295a952879badb) (k 7 15 0x548a92ddba56a34c511a28952d547416b290bf334db28aa42565262e5494e2453512c894d314c3594686693a8d2a4b59a828c3c28b74b58e85129cc32ec91a1ea92d5ab5104f91e274ba33b148d1ed7e11a63da92fd56c55186184a46afc559ba46a8d5a2fca311a43ab5aa354ad4a85194e57986dd2545fb55b60cabe91a09d28994692357f3717e66b4c224cd52591328bf28efa2fcd530ccd46c3d5311)))))))))
(br 136
(br 84
(br 135
(br 77 (k 5 8 0x5e93ab10892c586699e46098a9517aa30c34ba66558f2db) (br 88 (k 6 12 0x1839119e6097b4913a5ecc466afa9693a5e9c46693a5e8d44b97e5999e6093133cbd3893466a5a3a89a5e93a469641765a0db3ca5b312457a46a249525abe97a2ea52c5) (br 154 (k 5 9 0x8d5b44b8f659982679f4b48f660a9a690cf4ea5213f695058acd25e6da5331) (br 44 (k 6 11 0xbd3548718aa318b619ae51982629aa950af25d865e99e62b6c619154c57a629832f09720cab254a21e8bd328ab2f4f246a5acd) (k 7 12 0x1b64c99eb32a2d72b7311129892e5fb1435d7e6799a2daa2d045689a3ada57d0f4558eb2d62859a63150fb290a26b682bea5ac500d842d34154d3351cfaa2a625257d5a52d62931224b4afaa0b149899a282b4b352d62d842f8d1ae6990e679464a895b0c87234bd1863d91aab27d7e23460a62bd2ac988f69f978469546929ea89f5b685)))))
(br 105
(br 138 (k 5 7 0x25e3c99127d9a33d7f6909f66aea33d7e54d4397ccc47d3e2e912a3) (br 147 (k 7 13 0x8d64458df5375044df2247cb1be8b196a824bcbfc68dcad8a9a87914368a1311a9b8b196a8249276a1ab62c4bf4bd5bab941ea92f2ff864dd7d507624ed8b42d5bcf8cd2ff1a5b0bf2c65a46a8291086df591b9a6f33) (br 129 (k 5 12 0x5052d1314a5623c8b75f99b3719b0b19f171625f99b432771316e26ea0d5e632f) (br 150 (k 6 10 0x1126290c97d440117e4ee2697e34aca5e8999a5922697a1451a269b20e98871224c5b4bb2194c526289e485533772196b2b1) (br 168 (k 4 7 0x2247d29a869135652f99da444e942ca5f41) (br 171 (k 6 11 0x8693e8d12f85a879130aaddf4b8ab33725eacd04a6a5ead93554d3b53543b4b0e50d69be94dafa6f33) (k 7 15 0x15f29aadabf875f494ab337664ad95f1ab87468afb0ea9ccd43c890745d2fbe95f56c8bd666f45322469bdbedd4add046149733f22bea836f09bf251268d6f47c9b4e8895887d62a52336e219eb71dcaca6aa9c1cd72eb37536676914741ee6536be9b8c54a58d2f66a9771f11262d848698ab1a2d8c57d1a57f2241ca6d7e6620eb9d16fa23fb54bc4da74b14a46bcced35d)))))))
(br 95
(br 150 (k 6 10 0x11551c62b065352fa8a2b610db2ed434ee2a62804454fa1355a4498a1748d1a4878d2623d9824498a6788b2bd2761a14c299e6094563792dcad2b1) (br 160 (k 5 8 0x55cb7c0cbbac28f95e2ad771513581a2b5113bab93ba292327) (br 180 (k 6 10 0xcda8cdca72eea996255d772296e538b6a9b9133498dd4bb963599bccca997b2bd332ee6f151712eebf45) (br 185 (k 5 9 0x6d9473755d6f25c28adb3355b9bc0c62abf2713729db6bb) (k 7 15 0x12a44a52336be4cca322549dcb5e24e5dcdc9dcd8228fad73370e8d0a6ab2b0e65c96c5759995750d5993a8a575271b655ad757312871b65898abbaf9438ae444a465262a6d7c989128d1e666b7abaa89512775f8ae9422a872ef12a996128aadd64c6e65294566f7d)))))
(br 150 (br 75 (k 6 11 0x48c554732e66adea8931c1a27616346288d3159a1a59e5b964629869b0df5190733c89cc6ae4c4b63150d44c8d335221866698a4d236d2b1) (br 65 (k 4 7 0x455071ec9f4348921a8aa9a2c6623d9128d) (k 7 14 0xdb17a6099a58a6244d7c5692a5891337136137152278d544fa17a7d30d8a1d50d314b14a8cf30d12ab1122627d186c516297a26895591c454a35699a4a912314952255651161a883ed862a30cc14499130cb722459c69624289b0b2429367d0c261b146296295186895596cc690a2256217a58872594c48955994584592162a186609f459c6912588988b2651f4952255679))) (k 7 15 0x25ea3a634529a9ad4466ac24dc54a68cd2ec9c93a6655d5145533b48ad1749d28aa89be93b3430d276292aab2896d3354d254b1a4ea8a2a81a5e82304bd334d719a4a95e55e8a6f8cd93a0697328952b294ad28a9be81946973c91541c7b27c8906d92b0337d276295e589aa37d865ba5d0628ac12dcc32bcdf49d030cd1f5664192a44aad1b37)))))
(br 76
(br 110
(br 147 (br 204 (k 4 7 0x2acad2f46d99a631b78119a8f09dac99a79) (k 7 15 0x11d60c2ad1e318f2cd19a34b02db07919aa0a9a7fbd987277a70c15897a6299a43ded0d489374be1e1e48f99848aa28f1626de042eb22869e6af591b64359a434d298c8f556b3a914e1865eb6cb721cc65d455d5d58d6455b3487478588ea4ea2b5917a91474cd3c843eea8ad66ab49)) (br 129 (k 6 11 0x23d5acd11e3891ab126c58b4c69acc4d94e2ac8f36e1631b044dd1725d565189760966c51731ac44aa35d204fa2f3a918b59168c5147a956482c091321d1748a3abd) (k 7 14 0xdb33427d7a559665b94f22582678a766a8c8b16eafb0e4bedeaf2b22de5e2b59ad31136293a29d070f285c9885308791cc61b78d3153aca92a336ca1cbe2a28d131a67936cb128641246ba15fabb227761d0729d4720ea394f7318a5694e948f33766ccc34cc13c8c334cc53590e678bd314c15195d17a67d6469605b66056f574608d2975888f14e358e247d0c7d3159b0f)))
(br 105 (k 7 12 0x20e8aaf44f89f4742d9172f5ea1c22abd2de5e6b0fa790975597aa310733d7b130f66793617a29076a18d2710ca595988d6286d12e2aa3512b10ba2f4f20de93accb741c8928ac8a4e9733d6233d3389ab411e9f12e83ac4cf568b23e855a4e9722e3bc1ccf2c58acd) (br 135 (br 102 (k 6 15 0x20cab05431515b4ab29494495a06ada869790637ad62b55918a951f75a35cc51c495c08c5318ab27d1f410fa94a34568fa4a98279) (k 7 13 0xdb166b10b36daf45e946d712e112359668d1b45915e519567d255b66bb042acbd2b4b3305b611e49accc1ba8ad4392a14655accc197846a3a9730562c5029006aa55487238471e847a08a22c4b62f4c1328b11632941956cf)) (br 85 (k 7 15 0x51d4d4a53511b510bb3352b6f57599aa28ba07590bb18d1a566fa328f3450c55657536d2f8a862974db2af9118a6ddee4e28d6f2ecaf49d03a2d04506062b4898a8db99da41ef3685a3a22adb28e835f21a565275058a569273156355) (k 6 9 0x1551e46d8d257ab2bb55c6d8f256557305455899b2718a608a7668468baa6b14cf335471509d2b4b32c58a5b98303)))))
(br 96
(br 148
(k 6 12 0x455514cca18b181a8a99afc858ad1347d3148e3177a4a97b314956f462534bd2351228a98e0ccd2a359a7c3c5195e6f9474dca72de6619ab119a97b0c97af61edd)
(br 164 (k 7 15 0x1275445da4f45455335a466844aacbd30d22368b1dcd5f556ae5745b9b77361c9ada666476a2224ad1448d10eafa76b11569310e93b6e0624f4353d1f4ed3361d558ab74ab9758a83f922ab2fe4f4118a17edd25c9b2bca725ead19ec515a62ef48e17a791d495c88b130c24b3c62334bf2a2db5669e2fcdb4bc98a2aa2d65130f) (br 172 (br 44 (k 6 10 0x16285aa72d554a78b142d2f96aaaab0ab1e65a9b95a8ed043f8aba66ab29e4e37d1549cdb30e16146b1146ab628a349d335bb745ed4f8a9151551211c89bc92750c35adf0b588dd506a30f) (br 68 (k 7 13 0x5155140c235aa5e99e1348d5884aa34de428f32d20628adf33cc59690b476be29b2daaaac5684716c979689b2f47a1354d2f4ca354b126cf21bcb15bd1b0f24e6291abf16256936116b15194e2c48d0ee459a422eae51917b493d562bcad11aab29d7a1a586dd) (k 7 15 0x314dd2b4b112d628dd5b52d8a9756752d6156d474ad58cc48a8bf3758a21563911622075715a914cc58c3c8e2b4351f4c5de8ab2fd0f08d5595e569865bb746a8c55b4eab1bd897374e779087d0d334b5534ed411436e8ca56cc62a1274697b311275b55d2f662650d498ab56214ebd87a6697a3752265075155ba668d44108ead1f49512245546999cef279))) (br 68 (br 212 (k 5 8 0x2fc952c4a1a66a6a62db44c6da5e99842b6d2f879336e86ecbe5a2357f69) (br 220 (k 6 10 0x21eb125487956db11abf44c2c702dd12d40d0f375622357e17f0310b0f4cdb643cbf3765e3762769) (k 7 13 0x4b51a08dc1cb5566ea1eb12545899e6aafc55a1e604696eb6c4ed4d96c4c81a664bc58a628d968235632d4b8c523b352357e16357575335452d6e82352e8190ab111abf26629b554b93342b6c54d4329e0642cbcdf87da45892a3557e655316da2630248a3a98a5f0f5748ed449bccc53f02caa62a8cb6d3c9))) (k 7 14 0xc68ea5899185941bccb423a9e86d5c2fcca3e98a208b35112f2c65a235352dd7e2ddbb3311a5fd1413475c88b136ccdbda9f0f0caa3a5e91a9acc44dab49a965620b798b7441164ea1b4cd2f4411647d1865eab49519a26db62a6dd1f6ea8991c334ad2f48d589555762a3a92b9111a4b95550dba732aaa992da0c36f279)))))
(br 68
(br 88 (br 150 (k 7 14 0x187143c1a26c8b3d0732a34b74aaada248f33125653d336bdbac98c5a67935997b45e0e24663591932cd07acf6433d07a2b2a545bd34899b3cdd41eb21e663c920ec28aa374b341eb298ee4a9abeab8c5a28c599a8650c62a8733cb943c69312aec555543b7897d14911a56d566a22073716638ced4385da420e98a57599d83492b3baa9594c55d2636da39474dea260dad6468779) (br 110 (k 6 13 0x16f545576055d0c599b7c9730e48a3a348bda1eabe055d546b256436e044147772d495947469a48c1a5e911a7132728699a6a3889babc690da91629a62b57e4757b03) (k 7 14 0x1316855b41da6791a791043accc0cc5a68d079235a699df446897afa5e95b4515b5d11b5754483ccda76928abe933514f22ee5eafa56a3b4555d514ced294cdc0df2b57a9da2e9490d67d15516981eca32b68ad355957514554d4c52357f55031245ad56955be84bcab48ab2a2a63555e8bd36a3a34cdb2fcc33c861c746d2f4ca28d1b0f))) (k 7 13 0x1a6bf678bf44d86ad1ba34d2d13b4ad5e56956dd978dd33d0e25ad3266dd8992757ccf13ed35faf44e90e27cbf578bf21c975995a2ccad498dd6193717e419372d43c5f90e89936dd5eb14538ad25c95274a75f946d5))
(br 64
(k 7 15 0x12d4dc4b5628a99a4ea5c15ab1669866296edd19a26c8d58c3c2b49d314ddbc8ab25cdd2c8ad314d59890f5544b8c5126632d09b314ba22a3add11d878d5abaa299a5b69589a4569ba668b72ac752757a4c5771b432a5c5f96e6693661b7451a67070911b4ab5064eae93187a5a83a678919a26d31328b22dd5b69589e45f9622c66631467ac61e25dbb29)
(br 60
(br 88 (br 110 (k 5 12 0x9f21c43d33568ce47887474e2bf0979d8d34393e8bb34a4ab22f92748af4b717ac30d297a6729) (br 131 (k 4 5 0xa2b4d374ccbd91a38a1b2d) (br 152 (k 6 12 0x166d32ecbd36cc30ad1ed1d698914696e1486abf21e50487a6769699be6d9865a50fc490f5069243d37949c4a0a5b0d) (k 7 15 0x17e5bb4ca2aecdf55d0343c3290f4b86a26ac22c8a2a4e87a5ce25050f36a1b5b087a5d7f7719334265bca5226696de6d25a6c228b692b3bd68411a482dd4932da5bd1489f19b491a856eb236b42ad2c369145b496956893d0d249a25cab4d48d2c834d355eb4ec1897afda4b4e24b4ced494a4e215969d6e1a17b0f2fd411d6eeb3)))) (k 6 9 0x87a4e18b0c5f8d356af451842e2abd34d5a4eb7429d8624c69234bf558690c4875697acd19a5eb1a4e8ead5))
(br 56
(k 7 14 0x33cc32dcd52b5753344993a2272d4cd0f13abf376f651557c894556d513990fa79174fac443cc3468ca21e8d5e8248d26528a8d2a2dd58ca424aa205246b4ed25a5a549d5f5f4654892f334650ca94afa4a51ab187a8349)
(br 52
(br 88 (br 148 (k 3 5 0x1553346d434dd) (br 164 (k 6 11 0xd3544194c52eda7690cf32c3d5515f33e1e3364f4121e99833d232755d694cd0f47933b589ac9eaadd) (k 7 14 0x25d7741f7ac2887892754cdba0ca75374ad276d2e4e44968d547535b4cc440d2dc086ea82aaf06eaa299d5d591d886695a6e98a911d591276d2a8964baadeab94687848b76666468aa889d3346996ead31499a1eddb4ea4aaa5a245bac89339897d4d49d21591b4e2411e2c974656e98a226dd434ea4b55a2fadd4e9bd6152a15a911ba96a3a75276d379))) (k 7 13 0xc52b4d519a6a9642354143d15628ad6e82eb755f29b412359a6ad2415e4da7cc32dd8a5655a6acc427cc32dd8a3292a1664197e4aaaca3668bf254a314d6ea8296b355a2ab596ade417e9f30cb76289f2ac55b0d9a6a8cd18a8aa635956da45f8c356a1a4a8bce9446da59b29))
(br 148
(k 6 12 0x29abf34d0d18a67986228baad0ab1647d46ad2cd1a615abf34c6d46af40b23ab4c494dcbf3285170a6166698ad2d32ae99aa3371669892e41c3d1a0b24a8930faa897a668d1d5bab1)
(br 180
(k 6 9 0x17eb1354bd0ea4297add091ab9aec54345104ed652f3357a6a8652350f55423e06dd5042458a56866b5291328c53a9454ed656259)
(br 44 (br 72 (br 188 (k 5 11 0x16b23d5558873435464ad644cd626297b7506e8dc8f58986559aa4697acd25b13) (br 196 (k 5 11 0x25e3364e81a2add504545154b44dc3d330c74e2c44d18515544c5bd86297a61b74e64ce9f59) (br 204 (k 3 5 0x5e8badd5052d) (br 212 (k 5 10 0x99a2add25f0f50493ac6aba66a298a375555062a9686b5979ba82dd4b6a359) (br 172 (k 6 15 0x354bd0ca868ad69a864d8cf8596e2a91346ac430d626e97a2c59a4d17a669845e8ab30c8d2f59a6ac54a0a2a455ba2dd9d96b141cc5d5ef822f59596a8351) (k 4 8 0x5f45d64e81a2a66b74ba8ab97c3d41)))))) (k 5 9 0x10f5f5552badd504a28c4aa92b510aa2498a434c52a2c0b75314695a3753a4b52b59)) (k 6 13 0x6997eb1354bd0cf11ebf30d6223c46a449d1b59a4285fa5e914757add1626a99b0d0afb755548b14950cf6297a4a9aa510bf588b1669765e86eaaaa0ac61a2aab16292a61))))))))))))
(br 96
(br 148
(br 95 (k 6 11 0x2342a61ea2a2a43606c5374a1a6a5485ac3d8ab122a47d55506064ee66314a94d61ecf133a1abe24c97628b1548548dab19ab6c8a8ab81a66b7) (br 135 (br 94 (k 6 10 0x79374b5103af9523366a85e8d5126a3361637552371123895a6e959599513ea628513658a5ea8a6b55) (br 129 (k 5 11 0x4fd1d4bc56a3a189128692e2251a5aac4999125aa1aab2569fa66cf) (k 7 14 0x66a4689aaca0a2697b6c5ab3c6da7e97a46ad93685897b6c58aac9b44c5593667d6ca2a5f0baba4c9fa5e25eab264dd36c9b21689a46c333eae850cd5892f8e8a93a861b428546857156518de679be6719a6db3ebaa6a85aa29715667a1ca7b5cd257d514d46dded233bd245a891a5f575dc335128696b4cef747216a88db2c6f7372d4d22264aa5d931325ce046e98462a16cd4574236ccf26eab2d70eaf))) (br 110 (k 7 12 0x44d3911f4b91744e7225d17572268ea1aaf21a8ea265ea7625f0b45d13a2b7c2acc366a2608dab94e5ba4cbd51889a5f57634a3578cd4bd136fc543599a6da5e4be1a91947899738eccc21a8eaad9a5890d2d4c550d514765e4dd476d80fe6feb55653b362f3f) (k 7 15 0x4553f1b70356446aee97a72a891737e8a9986d963035453f4ce6eb515189a1a19a9cc0c6dc55172731d9baacb09172070d5351d6d9395f475476ea4fd515165e36cb14bd6a2d4cd4691d2d456a3b75272a2b352f4106695a2b35d534ad3368a86a5eae5155e5251328b17435be0cdaba5caf19a89b7e2a335830bb3361ab19f90d2d66723))))
(br 156
(br 95 (k 6 13 0x751b73512d2b50d2272a548eabeab20d24483220952acb755d2b66ab123ea4c7429c392c447939461f66a40d274cd6ed5) (br 110 (br 94 (k 5 6 0x145163590b7ace845190758a277d0fb3534258aa31d) (k 7 15 0x187155445baa661cd45a8faac99a3ad0457cb72a4cd60541d68328aa56916b23a90d40d13be82ad234489749cf254954050b52a95a1a8643696a69206b0d64abad2acef4daac2cd9aac444b42a88a34cd51818b12dcdb8f8cd546931d)) (br 90 (k 6 12 0xe286a829aa3a436eaacac496a8245eb2ba92d6ba8c9baba26a8296a1a8e95adb1324dd038ea5491a5b13) (k 7 13 0x4d59aacd5d030ad8a962be8eb3b2b24ca828e8cd2b48fc752f372b2b48ea0b4cd36d595a5aa2a41d6e2be9c4acadc34afaa0ab26696c19b712db42beab39f2826a90a6695b6919a448e23a95aa358854936b48da51ac458b22acafa3ad05572d11d6f95e5891566a2626a58b345c55950444b35632d2928fc74ad4ba6723))))
(br 164
(br 160 (k 7 14 0x4fd2323b0f34a87c9ccab0234cb42361e234994354f5589fa4e8d265badb23a47d0d235353551dc8972bf23e39a1a091c551d5598a8d23a8fac44ab5499c8b342ab156e90fbe8bc92a62a344565491b557d96a3b5921e50cd596a7e93cbc9a850cc59899a48e351a22a55e4e9fa35356e8c5be88aa7edd5f4eb75) (k 6 15 0x48ccacb4ad3746e9d46eaf449c2d164ad3165aba90f6eaba4b4dd5ed644bd5946ae34d16f48d475461e93cd45461eae8dd9fc744690d5fa3ad5))
(br 168
(br 160 (k 7 13 0x4bccd04692acd1f7522c4e22caa5751ba86ada51581165b6968d25f88d3549921a4c9a59a3348fa06ddbade45a8a69a4991665e1c45941eeb69034cb4ddbc91d06b41f5acacb4b35903365aab30c5a36d59288d2228dba6a6a8e9aab9) (k 6 12 0xa905a5a9ba122dd2d57a124692151a839076ad64b4962bc97a2a6ba2b2a96ecd42f48d5bc25409aa0d6815bef25dcc34bcd5acd340cf8195e5eda4b587a466ec742d63a0b47d475aab9))
(br 172
(br 152 (k 7 13 0x2ed475bd232bcdf54c2ecdf9daa71328e8ea0f332f2ada668ec0c968dd4b76a4b5754d6f226b692351d2b5752268191b2d58c3cad94308d2d563756652d87a0f27195555ba6465a50cab43d7a4b50f505ab15) (k 7 15 0x264c545428b17ab95e91a0e2ae6f95e51b74ad5f62a5b61e22add8183e9142d18a3e9a57d1d441d17d1936589528d3565b7917996afab69075151562a3a5687d6e84685a1a89b2d5b51d2b4dd1c8ad3749231533610bcc0c4cc5458d15ba35adaafac50746537462a04d5968d6a5a812bd35569038e96424edd2b56d32b2d2dcc3408cd5b5326aa3ab9))
(br 160 (br 180 (k 5 9 0x23ec50958d11fbd96ab1058c0d4543e168fab72f2068e90355e1ea2a3f75) (br 92 (k 6 14 0x4d52d1146953d23474475565f9273156aa7b6c6e979c088a5e499374cd634c51bb155f4d211d232f335634c51ba91c5491e57723aa3b750995597e879aa9196d6853549cc55aa9f2f) (br 188 (k 7 14 0x939950d169e48d374ad16218a811f50d55822aacf29a86e92a39aa51a6ab34314afc8afc18acd2b47d1cd0215a588b4968fa455f4f212d1f4ad549157d34a6a5ed910bb868e65a9e51a2d446aa5aadb0f23e99a1b47d4d4d2634569e4cd5b51a3a88d4d5bb7511a23f6d53459314456f6de96aa2b747d434628fb916d81deae9db14956688d3147d2546292acd5b6ea99) (k 6 11 0x4bc5912747d8a3ae448ad8498a8a878a343e2a628ea22a58822a8ab1628e2cd2fc8f8b29898a588d58ab6c6a895588ea3562a62cbf52a9)))) (br 142 (k 3 4 0x40d3f27e81a1f69) (br 166 (k 4 8 0x18d31443d2d376265f8896dde4b9) (k 7 15 0x44d6910d1b4add690d374ad3172a3a97a25b950e2752f6d208a791d4923152744ac4195696544d6e8ab0a758a5edd5eaa4b90bf2c44da4f716b5122c90d2355257572d514f8fa26aa8a1da5798782c6d289b753743c87a2487aa4b99fa4f35)))))))))
(br 92
(br 148
(br 143 (k 5 7 0x669b66ed5c5f9516ed8c28d625b96ad312e59a6303) (br 156 (k 6 12 0x85ac551204b8b42b0aa28993585a2b570b36ea7a2c4815e8dd2cd0a34d2644d5f8122b3b15169aab032eb41) (br 129 (k 6 12 0x1622cd56cd2ecdf1be3c956c5504d718aa0a5c9fa622b4bd2df4e4def62b512d319a699465bafc6295a6b97e699beb5) (br 153 (k 6 13 0x5eb4cabb7454932669be2a441d74cda4937c7ae6574cd2a55f0f48cb706eaf5951d6631519a37593334dfc785ea14611b7b764ccd2eee71d) (k 7 13 0xa8a62dd2e2d0a6337504b50d34997b1748d3b1864ec56a9f41558bd4bd5944cdb30c34b35ba25caf2ed3f506462bcbb5f8752f5a715216898831f5326f8d726489a56a349861932184bf6d8bf58d5d0a53c85a7c8a99a990d2df1554c4d2ad0f2aa87a6ea169216248a146f9225d1565393e531be9599c6f9c44899a9926258ab42ce9e9893ea35e86d9ba851a6992b55f0f)))))
(br 160
(k 6 10 0x3748a9bab6a9a96a04878a3d665ab129ad547428d628a89d37483aacbf6d8690dd34c0c6ee052dac82fcd3030d33b606eb39)
(br 164
(k 7 14 0x42c6ed8448efa41d3f968699565fb4ab1b49036edc45c5a66d9ba751a66697a6eaaa990d319b233748fa175558aa238cd42bb69699565f9bab0aa31d162aaa5a2c4bf91b54c695a1765a6e88fda5b92f262cb4dd5e8dd25a676aa6eaf6b22dd0725ace93a5e9bb593aa9a2270f40e6a34cb4c3d23272dd8e84bcb52326b69555ab31)
(br 168
(k 7 12 0x123266d323a4770edd2b26e97aca9ab372d448d155e923455ab2d2463032334cb53766b551ba1bab11a66a375691691b8c689d657a2f69a574bd1b6accb54d6a8d3113b4c3d23312d08c262522ac8a240d1f40962dd2d63b31)
(br 152
(br 142
(k 5 9 0x36d5f3f574aeaf4b49ba5a95d37d7b334e51f1ba4fe1f03)
(br 106
(k 6 11 0x2b59d24687d754d17e60d62ac89fa9ad343cbf899b72d10f588db44d15c4ae243c752c6b29ada49393669b4234d3526cb758d54534eadab42b5)
(br 166
(k 3 4 0x2aa998c354e5abd)
(br 154
(k 5 9 0x2d4dd5a55544c83cfd2328ec1ae691a266dc3d27)
(br 94
(br 196 (k 4 6 0x9cc4c97c3d0712d8aa2687a0f59) (br 202 (k 5 9 0x23f694b5395e46998ab6a863153e57d395b5433156261a5f59) (br 208 (k 4 5 0x2b29cd546998a5ba4edd) (k 7 15 0x6645e76add7045d4db4bed39d6156d16dccd552d21e8a9992be91ed4c55c5792c59d6e893e656d5c45b9639daa861e65792c65b591595b6d221e9ca5b716ef1436e1e81a3e8994351eb3b927e8a99d2c49cdc5ba28e8fdc65a566abad))))
(br 196
(k 5 10 0x429b662ab32d35aad21e9cab2dd27444d4336d5996b1a4cd595690f6353a5d159569ba45)
(br 202
(k 4 7 0x1ba96da496ce44e9bab6a865bd64c5)
(br 208
(k 3 6 0x43d276eeb49d1ba75)
(br 214 (k 6 11 0xdd574a1a8eb0abb2d0db3c98a3a879604dab69ba56ee436d9f28e5a568a36eadb3928eb69ba56ab759) (br 34 (k 4 8 0x1595573ac695a6e975c5) (br 46 (br 220 (br 192 (k 3 4 0x23f5d3752d) (br 48 (k 3 5 0xaede585634dd) (br 198 (k 2 2 0x2dcc5) (k 5 15 0x48d1faeb8adaa1e3693ae695aaab7a6e8879ba96dc73a79)))) (k 5 9 0xc6cb4c6922dd0db44e5a28dbb395544b4ad2755dd2aea1bad32dd43ceb0b59)) (k 3 4 0x12d5749d17edd))))))))))))
(br 88 (k 7 14 0x5651d4d46997f715848992385a3a48e3e4751fe191f47762374bfcf96c6e9565f91f919715865a247353551d24696dc78617e66a7a89dc4d5477624b46696edd16ebfcf9b44b469af6fa246b4a5a6ee0c6eadacd36c34e1713b898367cbf36e6a2ccd721743acd5c2cd854fd074dda6aa8839aed39691f40dba23a83b4d0b55a8c8fa3a81ad640d7689aab33) (k 6 12 0x25cab1a5b8ab28ecdc6aa3a9aad5552e2accb42fcb55552d6a9ba408dd5ea6a8ed84227716e9a6c490248e6a40e3a71)))))))
(br 76
(br 88 (br 135 (k 7 15 0x21ca74dcd719a2a4cdea8a95749ab369233606428b53757a35079818c223c896690a4b8dd2f50d335522a5ad2f5691d7a218430d158d206abda78212eb31866b17ad723ccd16a6eb1702314cda0aa2690cf818b62d52642844aa35d0a46dd1cad5e86b4348f57e1c6197a4d9a62f55221455c0e2e40c9734d2683) (k 7 13 0xb65196a2dcd751d17a2b4c3763e5ea7619e59ab6d32168ea2657a2edd5068b631b6b1ad6555412bb39859695cd6b48d5b8b85dc8d556f55b4e6263757756c6ece6a286d5c5596a9ba8224c852f62e9da461772386cfc35da691a6e63c858eccc4fd1350d174bc67c7da636c44b4d6a314db3366f03)) (k 7 14 0x154cd37421e8d434a2144ca3347d6e90db496b5124687aa26e85ea1f7127a89a5edda2b7aca8aa3e8b53747db09c43c8651f55633646604cd6e9592b56a8111a2dcc33296a910dd47f22b0a923751f58549978b5375b6336ea1f4cd3767b41))
(br 156
(br 88
(br 152
(br 142
(k 4 8 0x1469996a86b4cdd23f2323f37)
(br 106
(k 4 8 0x12d50d3b47d2356454c4c5a8b52b5a70d)
(br 94 (k 5 8 0xd349d474eca99b69dc1d030d391c4c28e2e89a0f59) (br 196 (k 4 8 0x869ba5d16b2d25a455a496e5555) (br 202 (k 5 15 0x1462289226ab23a8b24495b2d05b67ca3969746d27434d5996c3555) (br 208 (k 4 6 0x36cb436b76e3ad24e21add1656e75) (br 214 (k 5 9 0x4dc86b4c47cad2e8db23051b4ca9b8b7455d5f50c93a878351d1fb8cb555) (br 34 (k 4 8 0x22657a9286a3ec334ccf) (br 226 (k 4 9 0x16b7196974b88b46d0a9b8b756d2b30d) (k 7 15 0x1034b491a6e428654dc919e53a56a1a5756a4ddba2f6afa879d227cd724a3a3e24b3e36947a56058596dc5550c1a4683a268fcb496c3436a8addb8ee430d56919ba6d9762dd7e7525a085ae9949d2b50d1a6dd17e249d6e22d))))))))))
(k 6 12 0x27ead8cd2f51db4844da53f56cf25ab4c85a3a33cbf8f96b3710b2d57a57a269d9518fc8c4d59abe8cdaea1a5797ace9239dd5424e2e8695e4757a436762b4b728cd38fb74548dd2b722ba99b41))
(k 5 12 0x4f4dd348ea208fab0b2a715445a57e5a8cd4f646810d26d99aba8eb41))
(br 160
(br 72 (k 7 15 0x57c91abeaaaa6b5d25a96257521a6eaeaa95a457d75bcab6d4eb486cbc51e5a93d648f8c33165e1a51f2359a15f155453fba91d21a91a2f3f23f511635d6922b4a34995f0f19e6697e97c0d622070f5d433ccd81d5e7b29) (br 148 (k 7 14 0x174cd12fa2a2add19b0d4f497a6247cdd4bc5166a7b4d15b5a7029f82c9378187a2a5d68b7d0df30cdd978a2a7f310c57dba8df30d9a8d2ea9e9d44c4cdab91db491f32236df51d256dd1bacd36d2fa291f19b03a88cd206a4c752329e48ee66dab681c5e7e32297a7abaac7492b6bda1691a569317f032be1eb112f86a3a2fccd8192342caf17f03878bf5d4219ba9db362a81) (k 6 13 0x56c5c56b5b55f69713914bd7524ea292350c3c91fd2d4d6d5ad5fc885691a6ed5d47586eb7924e48d0750d0343c83a1f274ff2297903376eb4925ebada496aea87a4ea3ab759)))
(br 88
(br 164
(br 148 (br 129 (k 4 7 0xafb4c5de66314cd34e7eaba5f0f) (br 159 (k 4 7 0x12357c5bb746b99e2a58a6999b0f0df6ea1f1d) (k 7 15 0x58c6f9575ecaf919a70b0df91c4d1d1be668f64b855e8ea8d6d0b2b72f4ad661a5715155b42d2f4adba30cbf34cd7c295b2b74755d9e51d7b53e621beba8dfdd99a5ceb289d5c2fd2e3bddc1ed0e33aef8735e470f1baae97666829f4a852b4df574cd8797733d7d5562733))) (br 142 (k 4 6 0xdd2b6a1a9ea3c3c56ed2879bb3f) (br 154 (k 3 6 0x147a1a4689c3d27) (br 106 (k 4 7 0xd325c89afc34e5ab997e91c355d) (k 7 15 0xbf8f9a69195350e8e44cdbafcb4174ca3a8da34d139d21e9fa0634f1a56a7487abe91b7248d5f96c346996e47c9d54b746e95a5e481a1f7162489b0f956f5c56d4af96e69e75559690fae955bad6447ed221f69c08a995a44e15955565a6e8aec3d7541eb2bd)))))
(br 168
(br 148 (k 7 10 0x1be51af4cd21655cdb8fb74b9c745195e2a4612157a3750dab845a5655a16bd6fc3c3747b28e1e2bccd86a3b3f0ae9bebd87a1a8988f58ca32f4b7b98cd44d35abccc57cb737da6214d31a65f99462945918795d334bd9b91d26ebd336d303) (k 7 13 0x206a9207791a5690cf9693a2beba5e861cb483a344d2f5124b4bd274b24b45d574bd629032e6b5991ce947bcaba236db2d2d61a17a8f1ecdf2ddbb590a9cb50d277124b5952d535bc8a9cb49d5b535b490dacb548fa06628b4c3d2344ab31d))
(br 172
(k 7 13 0x55d7b173abc2d1d1be5d946abc5c48eae247574289b2a5355ed7a23ca357c3c679ba2f63a918bd87ccc45d2f69a1e2266f030d337c8697f6f9daaa44d23a9a6e4ed3741e8e36d471a696c1d4317b1d999435a53329f2d4de065546e93a4695a57d43cea3b6915ba529e5e583a1d749bcb61e43d0341d0d26f5d4b64f31)
(br 148
(br 129 (br 135 (k 5 12 0x698c526cd3aecfd2b4bd314cc5767f352aeadcf44dabe69a1745) (k 6 15 0x214b711755cd723a56aded25a51a5a9172badf2d2b7d28ad2173651563587222bf3fc392f4fefa4fd43516e6d32ba9e85aad35750e3e55e1737)) (br 135 (k 7 15 0x34ca312e25cd76f91e5189bb7cbf18a5fa3cee2fc8b226df20ca32d93d28d0d12ead34d5c8585d483adb4cc33155f44d232e291cd49ea5f0baba144c4915499a34c8d315be256df388a2a3add33d312cd462cd313148d5550a13dc09cc8537c48a635d56af486aaa25d8720d1e314d333546af) (k 7 12 0x2168b96f5709dd5d132bd1d6ea8c45d5233d2e668cd1a49345cbd569175bb4c69aec539aeab8bd2e2bdd5d3b858bd2ae938ba3adf1439b8d34dc851a7578b9572ecbd91a763752386cfc5f9a66eaae2c2d3574dd19b5586a6e919732163b33)))
(br 142 (k 4 7 0x1374ccaf2a71f2d257c3d032d29fa0689) (br 106 (k 6 14 0x24f2d5744b4df4fd0f49f13816a493a44c1a7eadae29998989a1ecaa6b691355aa460b52694750d4f32e24b0eb5955e65a145bcac32d2e92dae93a625a95761aa9) (br 84 (br 196 (k 5 12 0x6b4429532297a62ad2b0cb58d1463d8bd6f96edd25a5aa476d2745a59141e7e87a4735) (br 180 (k 5 8 0x10f17b2d3145ed758d0ea5ea742293a5a97add21f35) (k 7 15 0x32247d0f5ad75ad10f2e97add21e5e9ba9d13f43cd2cea8a2d6ba28aa3ad6af994b53165a4b471314eab6887d750714750d5d5875ab6a8ac2cb57a674bd3753b791379f9615e6069197987cd45e6e250d4551ca3b765b95))) (k 7 14 0x1c65a869748695a18b2d48914c0af418a919696a24d1f40d2748d0f0d3452778d2869398b2d24e96af4f37913f49cb0c3ef3350c51856765a713a8dd634ad4b72a18a4dc3d1f41d7a0df87a3e83af4721d49218a4daf45eab51226e83cfc9faaabcc3e6b69))))))))
(br 64
(k 5 8 0xdd2d5234dc5f92e4cdba91c5419add8ba1a91cfc37cb79bc0c4990a314cd818dd26c855e95f0f)
(br 58
(k 5 10 0x652d48d0d23eb2a488f228dc43e85d2d48d48d8430cdb8793391cc46f9b661)
(br 70 (k 6 14 0xcd17a3d96e37481d646ee54cd28d448786197b0f4fc87c0ea38114e499565996e29cb522d9e5d8412dcb5699ae2dd86226acb3c9f2dc5bb0ca21ecb730cc44288fb3cb730d5a30e1a47cfa91) (br 40 (k 5 13 0x374c884d2b6925dd1f214590f4cda88e26e8ad376634d29a6ea7a66cd46e9237d) (br 72 (k 5 12 0x534cd2b50d2d41be4d2b4cd2d5b15469b6903b7d2f45b96a6697a5d) (br 152 (br 46 (k 5 10 0x1e4e21ee444fa5e4bd59455334fcd2dd12f5ead46e9849789f1b6694bdba3774a41) (br 90 (k 4 8 0x1c4be679124d5ba30af4349134d) (br 94 (k 6 15 0x67c3d2311310abc8e43d134651e4714f8d230b1297b7491b3aae90f45d1f6e8bf28d755dd2f30c8369) (k 4 6 0x35a9a96edd43499a8a189bb4d)))) (k 6 14 0xb496a6e89f9126eaf46e9143757a5db88869bb5140c2f6e345151348825dc08aa2f5516b43c9143c974fadeb2a7122a99ab2a899b61)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, false), (104, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2.main
