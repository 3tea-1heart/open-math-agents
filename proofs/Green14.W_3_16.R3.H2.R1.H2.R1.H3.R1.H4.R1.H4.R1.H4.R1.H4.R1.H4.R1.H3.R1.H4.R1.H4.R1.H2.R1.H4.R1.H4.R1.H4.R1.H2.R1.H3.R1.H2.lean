import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
    ClosedState 115 238 (0x80040204000000000000000000000000, 0x7ffbe908800000000000000000000000) ∧
    ClosedState 115 238 (0x80040000000000000000000000000000, 0x7ffbaa0a800000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 103
(br 132 (k 7 14 0x15523c9bdec4466e92aac17eda23c6b5fce249e022351d5de6f4b0e29295645d27a5dac49e976326a9baf6b3a3e9392799d6ceda0292a6ee587fdd95f49537d59174cd1fbd88f2ca9bb59274deb61ec8724caf2da80a6e9ba5d4c5ecab52cb3d6eae52f564d4c94773a4d51d5e8851c6ca3363f230ab1567726269ab85326c8f2ad4249890c955b4057a5063f1b) (br 128 (k 6 15 0x44e6a1f4915e91388a9aa085e905451f491dc913d48bdac87d24712991225071251515ac9a56912588aa642d539a8ab96b4b28c95a09135e8992d45d45ccd58aa4486ae499424c5215a63e79) (k 7 15 0x2b254c9454c551d1414965a24b318da66494a78e7418a93349e1ac924ca093245cb55066ebf8e21c6d652ec692ab64b51519b2752d1f8594b08f549224cb3447a4aa324a26ac66616a52e2f2d4c5252f6c798f2789b8b8a9335673389c4422e29a8292a8491ac8752f4579425eac51213666a8532284912969994b89a642669639a4e898885595f4b223151cc59c9d9321)))
(br 100
(br 75
(k 7 11 0x11b47d274b48d91f46e4a93cc4a094136c548fa5a93c3493a2a86b645092fa091392a2f1114d446823e8a11d53256c7b24ea9a9e9ec2c96c6c85c4e4a2834b58c4d88e35ad75346d232662f2128297a6e2ae86ad8558d67724717a584aa6c4ad2c3d8e6318d75ba98a12f63709)
(br 87
(k 7 13 0x4b52549c4cd1f92cc493c7422ea1496831522b5122a86b644be6ebfadaad8a359e4a29a9ba973345e271111388951109279286a1f8924951348ca62e8a5a2b332827d24eb524e8ac951e455472109ed44a1166173263b9b8852835b4dc9a10a8f28c9b245722848f24423e96a33893d1375348e4b09)
(br 63 (k 7 10 0x9d264559122c4ab3d915184ce42a6c215564aa3c4d91a478e223690cb55747d2a55acc14c6f42858a669b2aca09b31b8a9ab48c849b290c6c9ea31b24de12908a111234a6cb399890cfd17213672ce36bb) (br 59 (k 6 11 0x16a37a6c991c44cd562d936b1a46a3156b30335ac7b48d361476d6ec6b23a8726c351a55626c5b2ad0b1c5668f) (br 55 (k 5 9 0x99226669b1acb3146ab12544d3661c88cfc88a4a89a176718d56226ab42d668f) (br 51 (k 5 9 0x9b28c444851daac631cc35a2e2a6b393c5ac5d363184b17ca926c5b1ed4617699c5d5687) (br 47 (k 5 13 0xa30bd6dd368f1f42a51e398f65c90a4493a5093631aec9f87631a2eab) (br 43 (k 5 9 0x518a65aa6c44c9faaf474da3c731525c91a4e94209d3639aec518bd4450eb3) (br 39 (k 6 10 0x172990d22a5663f09c508cc4cd2344cb31f88e9b18ca302da3d525c92a4e87b1e4854d8bd215660a64cc6c7b26d4687) (k 7 13 0x99166510b326cb6218a6358531ac4eab0271b556244454fd4663099599565189928c7b1ad361cc6349c5b478a317a88acc6349ca6870690a67d5588f17ab3438dc10d612151e21c7b1cd3614c7317a88a1d660f635cfd9f49c7631a2e3f0f61665b14d563191b1b29093a3c96a9b12a4493a4d932bb08559a7e8baad0e47))))))))))
(br 88
(br 87 (k 7 12 0x496b31122286a24a92e4449732117254c042ad95ac97254d0492a42a0a628089bc45214490126d724449b5050154c5c44a02b509aaa8248ca399aed6ad91709c8a9dca90ecf6223172f4a34d89b0ba5190aaa9dcada66cb8ed5709) (br 75 (br 132 (k 6 12 0xaad2c9b5ad6323f2356d1b136559358de3c4dd21a5890d2d36b5ac647e4628493214bd8dc5c6b58155473a58f68d86b1ced622f1f2f5375323655936b3) (k 7 13 0x12526492a8a8da2b17142284f2b4893285120e3175c8b93083b8d639a84754c969224b928aa7a5a9bd64669733592c8450a5a49a3f510934b485acad2285014c84cc857254d04929522a62e13655c5d120dc92cfd13242508fe7327e27a2e59a1c3d8e6914cc442f6f245d4149572496d2495121855331)) (br 59 (k 6 11 0x264a91732cc993da8d5b254518c23990aab146359329312351a6c4c9124690a185214dd151cd36599461cd267f) (br 55 (k 5 7 0x2cc90a2a39a6cab24c59926358a319d5628d3687) (k 7 14 0x244951175091a59aac2650a266225e88555a1c156992cc8f9427b22296a3f1523e733fa6c4d90a3fa4c2cca62acfe4d8f62ad1b26cd649a8c26e3f2cc7b4d89b4382986d4da1d464993c1cd154dc1ed32874d8d621d2621d66571361469b438e62f487498a31747b21d565f07b2429bc55366690a42c7b0615a8fe548f29b438358853fc5c428ed560be870794da161793d2667)))))
(br 76 (k 7 12 0x870a32850e4d923112a485a3a97ae446d23928971d92f5cc24518d2bb8978587f25d1b012ce2492ed9055f0e7f1dd4225a7f808932143fa861224a8086345e267f888334623bc4488a025ccb4932152eab) (br 94 (br 132 (k 6 13 0xa15f450922b0b123513d8da6691c9452cd69090e1fc44509223c924508d2809b25c9223c94c4d9523c974809b254922468f2850ab9785092335516429eab4358b98d88d19597143814d854a8556a3) (k 7 11 0x1176a4a98e94299cc48ea5f250c25ca2e2e66692922173251851750c842356598846ccd1f4c69a2e4a99a91328ca5a2733968a92e45cd664a45d332e6430114221725184329f5521d4a2df5b22362f11)) (br 92 (k 6 9 0x4950907d336028685041b4d90a040ef21405021a97480a1a929a42ea4a0434d1245d9083b976131d) (br 128 (k 5 8 0x81030a86229a9a4409e50909d1766a42d412d622a9) (k 6 15 0x858e8af1dd1746c242751a15a8d84a24318eea08878b8ada868984c4488a04184a18e8b32663ea4a8496a8f28c8522e3199c479bc479dc89abc44c3f3d8ce51a5e22a9))))))))
(br 146
(br 137
(br 136 (k 7 14 0x13f0914b8cf5712e872bebea5b1711f4b93f43ace27d674fe8e40d3f8b95751d170e88755d4745c5e21c9759cb3a7f4745c837317f47c2f9052e47e2fbb0988d68943896a7d7b40d214fc9daa290a06a1a7e359052e8b93f4ce8f9725a1ed7f23d1f4b88ed38ce27f5743ace4b4cf2a33f8b8cdab6c8cfd3328b552ce8e9b25a4852d4fd2ed3881a7e97c3881d5cce25a9099d3fb3a8e4a62ead) (br 144 (k 6 8 0xaca648d216bd2d225d152beb225ccd9aac442d7a3351558ae425d325788fd1d8755d1e27a44a5d46c9) (br 152 (k 7 15 0x21d172ceab92e59d3fa3a2f7311e5190419243dccb3429152cd46b10791050a9aa84a918628d7a28d62b902ac87299077325d0a25d468beec3d912488855095225d728de5c122a32144bb528f649422f57228d629b04b9c4b358942ad) (k 6 12 0x2253d0874292e39952d0a069123e25d1d4da7a2648544a84ca9478ed4442ac42455228a8da6681b42916485aae4388a2c9a8891d5c59a1c11e06971674745d6329))))
(br 143
(br 88 (k 7 14 0x4444254549e76ada0633e168d9232473b20c91c2d1bcb8dcae99a325711f86750d014b59e574ad3352d4c9115ea2f551925491b989ad599556b6b626cad918b328c9b6788526d5e4d27aa387b56c9b59d4745e8a4c56328b5b48eba28b0b26eaea88ad9ec9bc2c9b8184d966dba5d972ae77262add9d478dca4569464d8be28c93338de25c9b2ccad2362da16a33b90a79) (br 103 (k 5 8 0x15e42d1b278bb212164d8978da8c2d4b36494290a02952169da36cd) (br 94 (k 7 14 0xc9404a11c4912e51e56897145692cd154c84cb24b92ec8494885a3cad909e416753bda4699898a23150ad454cd2126e7625d312cd158d856a9eb35352385a8c2cea691a664dcaba9eb3a8e9bacd4d48e162430b4ceb6121c3a5c90cde772f) (k 7 13 0x1d552809722eca51d0a326d528092250a4266c4450531245012e6528e92128ccd26e229312290a22809428d11e3b92e424669371114284c85014fa641dd1e28699a6d1b252a0ced0b519673c88ad0561545294267a115a995b5a6168f46ca390855d4f59d474dd6691c2d5b2224ca52bb12e9bcee5ec9))))
(br 89
(br 155
(k 7 15 0x1623ca429919a710fa852428f28cadaf62648f28e1628e7681d84264455894666a43cd21258952648b19887b15296ae72f28cb18892d4ce42213434b4a9e6a24203594392a26541908cf518b9a8d629b17a48a0220296c852f4c959264614245561296f356158952ad26656541859595e9094567623e0696d3c192d8952916047115264ac612a8a8290a5b3d)
(br 147
(br 161 (k 4 7 0x8d92f731dc9b1328095284ab53d) (br 173 (k 6 13 0x404404b1dca3423d7f0a69e97c77b99731dd3dd7b245799e4fad490a6280abba511117c8f54ee787058c26e62c62280df44d95a165a92b6b2b791180d5451d2f4f61699aa70f) (br 191 (k 4 8 0x217735454760c99a37154c54d) (k 7 15 0x2768dd853d0cf85ac681a768d8c9c2c67f273b46cee32667c2cbb6ad1b2f93358d0319f0b46d1f732768d890a6280a7c238beaba3647b3caf15e7723697b9f1c5791b152ad2f9333b88aa9b0b58d3b40d1bb3eec33d03b995609acf69cab3d9765ce5e42d1e8debc15f51ee6a9e4d15536164d9768de8c9d95a9ea362cf6b32698a66a9d5c4f95e7b0973e95296a3c80c6ee78b))))
(br 179
(k 7 14 0x10b46c50c7b28e7687a4619eb1818ada7e365be16770a9588ab668f251a4357085a7d8310d5b1ac7f3b95e372765793b46ee64fd1b56d233b92d2f4af4492f22485956531742e4a6449c485a3ca3a78852433b4b4bd2be7a484b14d9474ed5b54c9b88a1c4ed5351d2fb08b151d5a4267a57)
(br 195
(br 167 (k 4 7 0x13b24685a769740d5715126d0a26a761f57a87) (br 163 (k 4 9 0x51a1caf33c37bf92e4bd0f58d5b25d1f73) (br 75 (k 5 10 0x2b49b428e2889465f16b28e7e97ebc8f26aa0abeab85693242d6e768193d91a5f7f) (k 5 15 0x48c1937f11c5f2e4112369f9ccab23c47a26e65bd5758d0f56d534fd1bb08bd215362f67a87))))
(br 211 (k 7 11 0x277732774f02652239a7c7f58844a7d9a53d57909dcaf94711e770ee2fc6d3bb988f44936bf83e95285174712164da3e9e870b7dcd8b53e16a1a3626c8190b4f23da362c4be1621e377329e4a91e66d0eae97) (br 219 (k 7 15 0x11da6ccd6342d0354d0f11b3b86f3f13d4bd599496948d938492f98a4223c6f4f26664e16a993343d0b478afd25815cc374b53ba7d1c8585eca551a788dae6b1a169dd3e8e40d3b46d23c5a5c42551505314869e4bdfc570cd4f4a7a7b473b91b51d2f43) (br 75 (k 7 15 0x2ba96af6d5b3eb7c2d3f4ed7f46d4327696d3c1dd0a27d5a4c946d1b16264ab62d1ebf8ad26d3d2da4e9067727b7f23e8642d434ec64e12a8a7e85263034b69f571419da468d90ba7b46bfb1646d0342ee656e8642c85a2b5b54d4346c8dcfe8fc7) (br 67 (k 7 14 0x1411328926c8094d99ab6b1888a428ecce7e879212253385aa656c5f54e5f7307b2ac8aa9b0b58cbb56d3b54ee61477344887a82ada77734dd1ca0a4251e533d0c2548fa55d3297848a1e3fa14a62e85c94c89388abc2c9b5192d17685d5d1f4f) (br 43 (k 4 7 0x47ac24da7b5b51ca3a464f68677) (br 27 (k 5 7 0x5cd4f146bfa364f686a7858984a940c55b36ae77) (br 19 (k 6 10 0x5cc9dd3c43ee64cd0f4854719a9ed0eae2c53d33521c582a5623c99a90d5eb6262909929f23c479465a9fe9e77) (k 7 15 0x10f5541ae6697a1eada169ddcc96a774f266b1ab69d9465bd9fbfa362c4cd5653da190b4b53ba78244ab2e50a548feb11e42253ecd19a54a8d21ab83993e3fac44f9624ca8c679564fb3521e39dcaa890d5c9ed0cee17))))))))))))
(br 155
(br 71
(k 7 15 0x42a6b5959c8e93e2da4685a8c81b3415197ab2bd848a9948856485461242a6b2f564a388a248e946ac97b56ea65351533c94a2616446062ecab19e41c2cbda170317851c2d033bd8442eaec092f5657a9690981d3caca5240d0b88a022ad4612254c45294059aad15359d23438c333d3348d469b05ea24cf4561294cf4ac880ab2bd2bc64a12d8ab3114b6a721)
(br 77 (k 7 13 0x8b986848be8aac52128627cf69189f448a90f6732429167a64ac8c94a8f29ea14286ab8f67f2526d19c9f25d622664225cf2ad346b596b30f551e53fa989fd4d6bdd8a9dad811e529d58974fcaf22a429524ba7e57d4ef621b15574a999957919474f4794a676a3) (br 53 (k 6 11 0x9733c8715aaf19e85b0c2bc8d569875b0ae3d986bb073a1a460dc6d06a914852e1574319cfe1fd860ba3aa14ad578890af61a3b331ec972af2312f0b518852650e77) (br 47 (k 5 10 0x19f0b16c7b56c06158aacc3568c33d90a04619a6691aac3fced0b519dcbb) (br 35 (k 6 13 0x10a978ce3da245dd3c99a165e8ce3f99e6195e5dab44295a2ac97338ddaac871f8819914a55d9985e85a8e9f33c9730cf677) (br 29 (k 7 13 0x27c6725caf33c3f99e579875b16c4b99f0b2ec4b95715b4348d035595748d0364cbaaceac8f24ad0eb62d84ba643cab54110a3dca4c909a9489733d1558c46160ad218ae85a7c4f9fc34aac2ac83abb3caf24264c5e760893f85e0f5ab99aac5b48c2c4fe178862b8f6a0ced4677) (br 23 (k 6 13 0x28c30d1d55b56bd8cf49e7627e1681dcc33e1681a47a30a3858965588c265231eccf225565692951ccf9dd0c518ae6789f3d986454c313e61d34cf8597683) (br 17 (k 5 8 0x33d5b08744c2cbb0af2d8af8595728f435581127fa1aad3311151d125753d8ac2d4677) (k 7 15 0x1fccf9dab6187118597689216ad9774f0cf9da66ad8b128cc32bccf85976ad0276d69f2bcc3998ae67a4681858a824b27ca30ac571eca6d1ccf9d89f0852b40b50d5d51d3e7b33c2199e97286578f6c3ad816c331e4ada18ce519fc534bdcfee6d187b55eb61ec892b687332b69da4603f3d866b125686cf5582e8ce388f7092e4c95044cc043cab44894225ccf455625cd470fd0f1112e41a9a91a8e1677)))))))))
(br 161
(br 71 (k 7 13 0x13d084a9f674a967518cf66a7a770a39899e46d6b26d3d56ccfb3b6e4bf4e670ab8aa9aad93633e364c4cf99a5e4bd3d2bd1c30e36b58f628d3d4d8c913d6d5591b57d5740d3fe38abdb92fd3a8e9719a979014aa7b27) (br 59 (k 6 13 0x98a7ca30feaf25c498ac7b126cf12e4cc573ddac5b24e25d273d89ea7caf2dd6c49d174f94624c7f4bc6c132649ec3f8f24bb1ead5890a2152a9e87f2d47d30cbd265469b) (br 53 (k 5 10 0x49ca7a5c4ba7b5b07b4bc6c17a578ba8e9395e3395d40c4562e673f817e7e27a8e8ba8d2e9b) (k 7 15 0x11749d6b24eb3aae4b16c93d6c8ba4e33c6c9ea3654d1b1ec2e9712e678ceb58b74f19e01751a7a1ec8933f8eb39fc519bc5195aaf27e2e0f256a7b6727c8a9134f3383f87f4c95ab128e51d573fa8cae28c9e9171e5477f15b4f4ba6cad8ce6792e2150312a58c5c5895c5195a55a5c6f27c93b3d365f))))
(br 77
(br 179 (k 6 11 0x84d5d172ae51cec8bd4c90aeac7c6d030891eccf4c93b21e2233850a1e36a1c794291e08a90ac4a91e55a485295067b5b) (br 185 (k 7 12 0x13f43c4a53d486371714647a1e9f93d4862f53276b5a9a87d1c33c67c3cccd9ad627c8dcfe675740c4853d4795e6788503e992b28f4387b43d3b05f4f95e47a07273393330d1d3b91b40d4f4eda7243274b91b49d0f1418dcfd7b40eae23c671ed0f53d7f4ee8f5b) (br 191 (k 6 11 0xa993f8751c8da1e91af75719ea6aa691c5d032924fb029daf64f521abb4e46c9155d214ed2ea3a4f5b) (br 197 (k 6 10 0x11d3256ac48f2133d27699a4e87c855913e4ed81276bdd5d0e3b861b0ea323da7207574b87727d53a389948d5340c94ab62f4f) (br 203 (k 6 14 0x13b5ec9f27e8da76c793f1388ebd93e81d5c4863654e462167681a5c4ba9a67d1c9d96ba99218da07171814ed57439213b91b4ee8e4ed234b9214f58346e4f5b) (br 209 (k 6 11 0x8f6049ea435725da7133aca42afa1f2751c51b024cd5b43d23aba0655c89454ce55d034b890af6c7c6d5340e2e46d5b4ce8f4f) (k 7 15 0x429328715943a3c589419ea4357162ace9c81aaa9ea1f270ee9dd1c264c0a3ca306d42946bdd5c47e9d0e48ccf1b5033b8a323cad69d2e29a67c6d3313f3ba39474f551264ad27701237214a62f4f10e2675733b4e4ba4e25c58ab3a73b88193ea6a7e37a4717132519dc3b88ecf21c5195a9710e5895ba710e4be1e9fbb)))))))
(br 129 (k 3 6 0xab33d2e3bacf09) (k 7 15 0x8ac6d2f29b0b33c84871245015e8a94286b33d0b508cf49a5a2ed67d3a1c52581c3e5c4c5234fb6e46c6b2ef46bdace48e7f5723685a4642d1bb39dc404c9505298a8da96b26a6a6246d5b54d6767d1c46cab2ed0b5e90bab9233ba5a2f49933d4297))))))))
(br 134
(br 136 (br 139 (k 5 9 0x99aa65da76a5cdc52e6eb3a6c4b59ea293f52d45998a9564c94ee9a4b5459893394c4c67a531f) (br 97 (k 6 9 0x9712128cef3719a484a33366e8f2424dd6f59d469b252a699f1f25e1fc9f2bd314fccf9b85f20c5326c333352f13) (k 7 14 0xad16267a974910f895e4c4af267a24d929a8ea4296b244f99e44cb3438ee2637352e4e530c990867cdd57898775849b2cc3f1365994c6799c67ac2714384daa4585924990155d2d462e6c4a62bb9ec8926e89cfccf28d62b510e21d7715e26b383ba4f33a19338f92e6f166b3852d93214ce3ea18909866f41))) (br 86 (k 6 9 0x364809526cca4468bb410f25491248a5e90942810ab84a6661931525411158b98729117a0ab24f6524fc2686b1) (br 151 (k 6 15 0x4dc99c4c42cbe41c7c4bacc85933266bb5ac84d6d4b0ec6b2530b648c9424a14692617437a974d28659d85562eaa6cdc849729749d868f10e99956619092349330d1e85) (k 6 10 0x559dc24c9f2ae1261a5c670cf30d368994b4ee3f170ee4b4ce44e2f6722e4b89f2ac3da968fb0cb53b90923ec32d70a324d92d50944842b0d092d53737))))
(br 128
(br 136
(br 137 (k 6 12 0x1872d4fd3345cb513f9b93f8b90e6792e17c4b9ac8373058cdd772974719e665a9868b92e9b16a4dd2d6186799896b0d3f2b93133d3f8b92ead) (k 7 14 0x4bc6d5b0bac1cec8dd2ccd1265792e6b0e65a8b13355a13e679ecb5a86ab56ca0a670b19b3b16a8b931456664cf762d5174cec34b3bcdc9b933122c3668b5518359dd0e8f0b545e961474d456669d8af25c4c96aa306956932b1a185aa1c5aac6b69b1524cd621236726c4292e54ac44ba8d325aacc8daa28aa662b56250517b3917505332c6964cd174a59b1f))
(br 141
(br 137 (k 5 7 0x4c9626799caba8e3e95c2cd323096a3ea1c5e53226d8697) (br 143 (k 6 10 0x56e8c9f59d87292429912a2354666d04268f2aa95d2bb452652d30cb5948852b4b5b2ac44254699962bd) (br 89 (k 5 8 0x2349916728c95485329f12d4ca1299a42bd25a5cc9b2b6122652da088751e66b1) (br 77 (br 161 (k 4 6 0x11711a4c9e44ca54a32f2228b6b1) (br 185 (k 4 6 0x12725ca6aea25d5a519334f) (br 191 (k 3 3 0x2c496af48a8f699) (k 7 15 0x872544bc84772825f132b12965688ba1c7d5d495428cf5184bab48758843b3d154cd3c4392e3b90a4c8bb9dc6793f1721c43e1c58a5e9fbb25aa3b0e4ba2e93ebc5690a1eccf45532d79214791710a6d45455d473baa68bb3c50a5e9fa32422c44cc869f9731e9f93f27e9f8b)))) (k 5 8 0x9930cbba2e938ae9f17a9715a46932cb8a35e891a5b4116a84ca48a92e992cea589790af69e8f)))))
(br 161 (br 76 (k 5 9 0xee35cdd1f44cb30ae3f966378ce3ba6c52cab59cb330cf21fc9f25d624dd4719d1725e26ad) (br 71 (k 5 6 0x17a4bc4c46986793341dc97558b62f48d33d36a3) (br 66 (k 4 7 0x53d330d92e4a71726a9497b091847d) (br 61 (k 4 5 0x589dc67a6c1e5023651a45c94c2562ad) (k 7 15 0x3ba6e2b92484a1e8ad845e91b4d0cd1e50689913b589f59ab613eb144c794d8832cc932bcd60773fcdd132cccf5588d1454a612b14bab43c9526c88d1a44aaa4499e44bae4d9519742f4812be2a27d139892e22f131dd1f6799c898b3d054d4a4bd9dab615e4bc4cb3358b671))))) (k 6 10 0x18630e9679266ab8aca666e2f4a1132c32b92e8bc4c565494cad2266523c9b3211565e8a945586a31212a47912628a4652cd))))
(br 137
(br 136 (br 86 (k 7 14 0x67ab6d8b2ac3b0c4fa62b54cc998715a8ce1433330cb519f1e6ccdc2d53333d1c4bd7761c67cdd47618de1564f99d6a271662629fd5c94a168fcdc66d1d86570a3264ab26ca9678a92f4c3578a94fd3f1714247e2e97) (br 77 (k 6 11 0x65d3726e5999e992668507d2a4f65190a2c532872b630c8917c6da69339899c3d99e1fc9f33d86570da50e7e4feee1eca39889fa1413d462e90a4cae74b2629faa59f1706623ea31ee2e97) (br 68 (br 203 (k 5 8 0xb4abf4d2f4bcdf490933a2db48b96b652662b93f8b92f2d) (k 7 12 0xa6a6b795b5870cf9b8ce42d2ec313f9baeea389f4feaf3329ac892d98ad496a66a694bbba7e98c5c5eaf2c394d5f52d6185d9533729b479987b4ecab2ee2e1632d5356b851865a8c31f4b52f8ae1f56b2653743881b0d2e6145597e2fbb12d6185d2672d338bcb2ac3ad4c3ccd0e0b12fb0ebe866c34b93b2ec469ec5d19c4b952a312e43a662fa9)) (br 203 (k 5 6 0x8b96b45534bc96a99a2f2d0cf9b8b52650e33d3f8b97930d2f73) (br 185 (k 7 15 0x28cab33c8725c4b88c519563f92e3b10a4709e669463390e4ba3c4c4ba23897bd8e66b08f19ccfa3aae27ca3264cf4389fa8ec35ad2e534cf4fe2e530438ce5320d175acc34f99e4b845ca69ba3e974c82c338a633ca35a85311d864c93133e2e1d07f33c279b94d33c99438a3b3cce8b8bc2999e11d7b27d86b593f13f29a7d7b9997b69c9f8b8d92656a41) (k 5 7 0x971477961c9fa6e96b0cb799b3309955c5c4c65a368fab5)))))) (k 7 13 0x30d331f45193394a632f087cc70a9ea9e4a447a9ed916b3197c74456534d115166544818acbd7555d4d949156ca643ea662c5332d65223ab3b0d332d662455294c5b31b132509b2a6ab45662e9996a17a9695b4d5428faf26ca646cb0c28576b54ce3721))
(br 136 (br 102 (k 5 10 0x24456a525d91e990971b45f2775b1b89a94ac44995e518be47b3cb3) (br 88 (k 6 14 0x2346e45c99aadb5290d26491a4d17433abea8b3b33e122d35b4dd319489b245294c98699a2ead26a94a2a45eaabd09b1d) (br 151 (k 6 13 0x4799c5725c9bacea39414bdcd4308ca18bc649124ca66618ca3b13e6192e42d1e2091c25cbe530974dc9e25d46832825aa66b3) (k 7 14 0x10b1773346c4cd4119c5ea66b6568ad19d172f933504e24ce6e411b24893719d92332ca5a8489529f594b5ba899a6ca3c6d0bc893b42d1bb391590a8c4ed0b9b9063249942484d56425d29a8a937aaa924c498e449d98723e676d08f67a9a8aa6337525465342d28a87b614c66e41a8cbb4b)))) (br 142 (k 4 7 0x4f4cd52c12e33aed1e0a6a795e47d2d472f) (br 144 (k 7 13 0xd930c668891929a963311ecce3f99e1676193f4d33cb3a384793273334a3acf4b3b866972991f46693ec31622e5325ea5264c252f1b176858f6d189719d674dd061787f2bc3da3c8e2242f1947661d7b13ebdd5d6751ca611e6714656a5c84a83372f8974dd672f) (k 7 13 0x58ae297b255113d9da964ed0b2cc598fe992e22a2bb5ea3e5e163412352f2f55a27aa293ba0ac44b96667a6460ccf9eb24284b1a4af637094d49d91e27a5ec25414d63656a9b314b41b45cb233d2f4cd8d95b4dd5a323692ba56a7b31185aed6c4ba8e9bace5f29)))))))))
  · exact (br 110
(br 129
(br 136
(br 137 (k 6 9 0x4cc92a6631d44388fe4791da3ace495558bd0c47897518bd2bd265596735256a7a962acaf5dcce2b9252d54f23d2e24e2ec5) (br 149 (br 83 (k 5 7 0x15645967271563397a5698c4b9165989751c2c64932c5) (k 7 15 0x1512cb4317b0b314ce2bd9c5ac3753f2ebfa5c43d1c5583390e3da0cabb385f2716a20d5643856a0d5e21d2647043a0a8328d2e4584385e45a0e4e5317c57ace4391659d56499dc5445899b43a3a6a62a161ed43b38ae5181febe9aae7474387b73da72e6cb9576b1a25ae66a3aa34346e4eb3)) (k 7 13 0x49d5121f0b2668b9359da634f093538a798d6c22c9d5893f53d3b439463153598acc938ae4b9273154e27683238a6414be2b4d135838ac4bd3151e49cc555ca715d6619cb329c1a4af6b50647b3e59ac44595e5396651d645688f45cb3a7b364b4304795625d46b1314b52be8642c55c9c4cb154e42cc51a2b9c9d670d)))
(br 146 (br 132 (k 6 10 0xa751b2451dc459d471d13fb3d3451d6429cab2bcb38e8d1a6891604a15e9033d0b38eae22ceb240992cd) (k 7 15 0x46e9eb0a3ca4ac254a72a32b4b394e41844d0c3154f4f4ad1f0915390eb3518af14eab10ab36681354e959664386e29e7ea35893189b24934f4429520e23a9223d90ab32e845532b34748f439392355a5a902648b311655a3c7115447a62692bc59c6cad588ad5355f0b34cd4626d1)) (br 86 (k 5 10 0x5247916339264890b38291a5aa72a9162d90ab9393d2353349d398f94d46ca549e6295c252d) (br 141 (k 7 13 0x1395252b588a4a733d59a271d0a35897ad923ec90ab28d626899262859946b1324d18ecc464cb4a4851ac5b264c1451d66538596e6b3938a7a44a162862cf5278f859712bdaa420a4caccb55599b2757cc59593d52d273166309) (k 7 14 0x12d4550544c14ec98e92b4b61a2bcc98aa27311563e91f42d7a5ab644ce568fa4e2bcb3364c98ea6a968d18a88752d3d848a914b44d3b2ae9eb0a56c90d6918898f91d53a56d91612251a3f8b322552afc254615299364d1428a32ac8eaaa98ad4b342458b451f39)))))
(br 133
(br 89
(br 141 (k 6 12 0x21e918bba4e731fee73d334a321294a2b4f14f4319a588b128ccd948b168c9424e7328cde5d6bf1f) (br 81 (br 67 (k 3 3 0x49448a1f11) (k 6 15 0xa0c954344442501446ae50d094472e575dc91d9c88a67875ed6f26f3f43c91a7ec3a662135757444509abb0e6b5ed339b9431fd3787adc889434467e99af6a7)) (k 7 13 0x4de239310d3350c4d90e35adc3449ed5c9ba573343d6ea197310c9be4d4326e80a87572130f091669633344e2210d9322733929fc88a26a181acad9ba7f1149488a034387853c9492cf543058c4525b9aba56cdd13998254b11ae6e86a3f112228499325939cc4a4b192835cdd1f2132593a9a406864dc66aba35c9e222535d67e668b)))
(br 81
(br 132 (k 5 9 0x25255e4b4f24687c042dc99c95114d9114954f370ad2dc8935906c595729c7c9987f2ae232b) (br 128 (k 7 12 0x97a191f50d3b8392b88cb45b9565ea475108b2d65b570bd2d4ad96d2c88866d0e522d626444ad50e562ce47a6f4391aaf3f05ea9e8616b434a58b418b595a470f14e3591e4f5452f72d83856cb5114a63f1b) (br 108 (k 6 14 0x12b4fd332568fc451b4d499a360b5a5aae99c1c52e0f4325c2d6964bcdd2b88cb450686a6a228dca408fb88a64accd374760e89c541073f4cd6e5593f4cd6223d6b0d) (br 148 (k 6 10 0x2a57a8f9c4648e34119a26d52812242f4a940a8238a6446d2b8f97ab112b5b9565e96a14d8717a7f2ad62448a53359311) (br 136 (k 6 15 0x12d4cd8b53c2b686a7c944d8a64b95a2f8a7359a15b49d47cdc13da322d4b5ec6396a6e8ea4a19aaea2d7b13e670709fad6992d65a9297b4fe6713156504b529e7e879074dca799cad1f) (k 5 7 0x99c950720e8fc6c5064b2d0825894229d074de83150cd50a3f0d))))))
(br 85
(k 7 15 0x970d1284c5a4a82949494fd371ad2b84a0227cf444557534b513e4e5696e8d864a0254add161cd2e9508350d3388856ccd27929438d88b4cd1b83ac418d4e95a4622d2741893c460ecd20ea5823e7f114952f13)
(br 65
(k 6 10 0x20e7313c5ba5c50d075897a7f23e49d4b43d33888b7334bda6887adc87a5ca7a184792eb11accd9288f2026cadca733493ad480af60e8b)
(br 61
(k 5 8 0x5314e7311f3318c31a668985493d1318d6739967285132b4fe9b)
(br 57 (k 6 13 0x23693c7c888ee42a9c589b28894e669234dd6f0720e2dc80af4ad3167a1a2b3a7a5293ab72b4c53c899c45252871b1156ca0288aff07588ad3152a4fe269b) (br 137 (k 0 0 0x0) (br 53 (k 5 11 0x1fc5b20e5897a8690f2f4a60b12f50d83c9d0f49483c6e462f4c68b) (br 49 (k 4 8 0x20e888f2bd314b52b4cd) (br 45 (k 5 8 0x11e8fa0e5356c430f2588b129a6c9288b83a3723) (br 75 (k 4 7 0x50d1b49ca68f1dc3f8fa22d7346ca69b) (br 69 (k 6 15 0xa5a1e77029adc57a1ace4ce1a3e8a1a1ab7648b73254a509525ea6c8d8b75fd0726e6623723a189b96f430f29b218b12d4b749d3729a3c838a6a7) (k 3 5 0x14314c4a9625697a7f)))))))))))))
(br 137
(br 89
(k 6 15 0x1114048897a7f4fd0f2bc1292a6be55c6d973fa1e1ed5e7759cb395ca324a8891e256a39fa1e0de278fe1fc8f8743e3687099c455e44426cad99d0c8f3f93950c9ea564dccd4628d2b2ae7e9da1f37)
(br 81 (br 90 (k 6 12 0x17b1d8839f8c52a656b110780a4a6c88b5310746db218c952ad1b4ae222c6531d05b43c831fd0ebba8e9b86e8392e7b) (br 62 (k 5 13 0x12ebd8e8f711295314a425c7f5e94b0124a83a02a9334ab222c5) (br 146 (k 5 8 0x1510974d95a29cc454902448a64c963291479fa6711) (k 6 15 0x222a1cfc366a69fa571b08d91abd2ac83ac4af80a1a8e9394359252d6313d2b43d1b9484fd8a4dac47b2f24dc7622994c40ae5594e6e339114560f33)))) (br 85 (k 6 10 0x4448895a444ad4951f3f0589fe2256a4b3304051a54937394c8b1a96999ec45d369988abc56f26a18e616311998264b5809925f49388abe970712e1389e25c6795b1e2c4b53ba0f1b) (br 65 (k 5 10 0x11759e86a5a6d0f4cc26e2221c9b56abc3650157899abc7f4dc1c8f) (br 61 (k 6 10 0x548973fad4c50d68392e33abc4ba1e628a3abea5a6711267251172669707578b12968d9ac3655ea123d5a9b) (k 7 13 0x10f2360288af41a5535688eaa71b1fd1eb5222c507641cb614741e86629a483c74a1a635335abc16387438ae3ba0e41d1b3988daa4c52b49e22292a3c2b66ea3d0c5490b6b41cc508e2b8ee83c6cfe25288c9446e227121434636a5ab52e45c3bccc267399ba2e3ba6488a1488a672514249932a991aad1013251d445324462e928b1235254566707578d12c4629631b2b61e9b))))))
(br 141
(br 89
(br 130 (br 143 (k 4 8 0x15f26aa3a4f875cd9b0cc93927c3b365b) (br 128 (k 4 6 0x123412868b122a714994a4693a22d1) (br 161 (k 2 3 0x14749d3d) (k 6 15 0x424b1345414e49ca6614550c2595576c248891a0962948912c62268cacaf96d9ed3cb6a8e9a8b18d1b9a66b72f6b4a6656946a9d1e5749)))) (br 102 (k 6 12 0x10a50c952b47d2d2573927ab8a7315282b88852b4a350c244951558ca45b98aa1c4450a7a3c8a39c84594eb1295522c53d94a1301) (br 158 (k 7 13 0x5142dd27a4c745263ad14d5391a33128a689922c4d18eca52d11da0ae223b4168ac22f51d4d6629cc5495aeeabae6539732832b5b83fdcd2b938abd055da1c044394653d2b2ad1f5b93617a914c5416958ab6839dcd872ae4f09) (k 7 14 0x264a94551d22ac90992948f26cb6878a1a568fadc95a9e92a3e990e6439ec19a3d1623c7b087348eea93f8a72b4993251148849d3598c95294453a1324d96d0f24a8fa568b1fc53a0264a229124a88a773eb10a9abaee5ba8e2454e4040cd0f1f50d774ac95a028fadc4c51f4059b4acb6234de50e1ea751eeaa3))))
(br 85
(k 7 15 0x1ccb71fc97093b9a4624d36998b1988cd929474f09b49ac699849cf525ada9c18d6e4f54b335052c4ce2152e1012ecf4b13f94652d05334b15387f28c429224b84ea71466313cd622242922971627f4dd0c19c8b116a7a1853936b7314b549905334b119a58a9c829624aa6e6625c2fa7eb751cac5892a828b7314b5146b18092b50517648499169da8e1307)
(br 73 (k 6 9 0x2dc6b18a5cd6e36511a1a3e10f4514c9595a9c2a6a947d0e8f16a5147f14e12316030714b80a22508398fe455dd1d2357a10a5b1cc6ca756e9b) (br 69 (k 7 13 0x11f4f4ac809630721c87962a725a50a22cd23e959435390ec923e43a56838a62a54eb501f61c5b43d4e3892ab728e9390e4b8a90e6919ac1c68695a2283c148710983a8d7a146bd53849d47a1a64938ee4ba3ca194e95a8e43a8c28e0307589234cca5e1d6f25c4ba1f43031c8d534cc5e25d6d2b1b24c96284c1d6e9b) (br 61 (k 6 12 0x2dcbf1f50c7f07f9586b278ad318770711fa994341cc628e8f9b34525656a70a631a663994621c775698a4cc7328d6e5386c9cc7fad8a31cd434ce0e9b) (br 57 (k 7 12 0x2dc76a71ac43a3c6ca5a428b70714ea18d94b462b3e5b8389d8f14e838be6306b68c5318e0e4f0bd96f7353876a18a635cfc84a22828c52de029295327688c5d7721e9724b272de86063c3a7ea5a9c98a869745c445054076eb71629ec969e6dcb716f09404ad2c4c55fe0e9b) (br 81 (br 131 (k 6 11 0x50496ac28ab642d5418ea6a9694b8aa4b390a6a284ddc45351499a7a7fa9b464e5454eef695c245e902a6932829454551aa096301) (br 149 (k 6 12 0x26c6b4945ba8e4b4bd3654e262bd5252d3653619c6f43cbf4528a2709b3354e2b8ce4389757545a394c5b95a5aa5417d367f) (k 7 14 0x2a63fb2ebdaa55f2e611aa6c50b1c3837a5caed3aee12f3fab97ba38995ba6caf94ca997c9296a0fa9b24a3e9326b4b86e07d4da5c371ac5fbbb4e1b33f18cce5ee8e5bd0c3792557d31a994b202879b353a18a5b15972dd6d10a889b2d3d0e7e5d4bacc543bda9cafae6346a1a674103c332962d8d657234c6c7814e129767d5704ea61ac9f1f))) (k 6 10 0x5bc8d5316f434ac3c8abd3e46828b7588a620f052c6665b256a7a0e2c5732990fa18b143e467f0fe21e369ac7921c95414c62b4568b647ac4a697))))))))
(br 89
(br 145
(br 146 (k 5 9 0x2aea321b3f4cd0f21f3111f589594c993290af43962d111d518a3c499b09) (br 161 (k 4 6 0xd187adc57a1ead09b4eeae87a6ea3) (br 156 (k 5 8 0x13755c7f23b274fcb3a4e1faaeaf0aba669b9ba3e9ea56a3) (k 6 15 0x8fc250134451a1e276a349d0f4c941184a126529404d1a695a285012c4d1ce88b49d0fc493309b51ab655d5c55d33ada7a95c3efe5048ecc4abc04b1ba92709b51d5ed6b7))))
(br 157 (k 5 9 0x56a865bc9d6f4fc4dec657e7ea322284c3c55e9e28d274d64a9e8b71de3f33) (br 161 (br 149 (k 6 15 0x11651a66928ff0f4fc06f112b4b73f91657a3f2717347e4e9f94657ddc9c96f670ad2664e5791c9395c14d4551a9c8895a459275794747) (k 6 10 0x43d3724c28d839b88e1ecb7264ad87dec57a6e2dd612b53d5193d45dac9388e8784f9bd6c0f9559baeeb7a4e4dd6e04f5ae6e939fcaf238b751d2787a6c8893d2c4fe1fc9e16f114b4e6ab)) (br 169 (k 4 6 0x24e95a7f391a243c51c26572509b5ae6f57) (br 173 (k 6 12 0x5ae229295a5bc9d6f088a4ab73fad73f2225ba4b0f068c751f43d6e94a0a8495d24f0532759142cd2b2b18889bc451f4255a25284b35594f64b33) (br 149 (k 7 14 0x24e8fa1eb70b74dcfe2d642549324f67f116b7938b58f7274cd5e14c3f1a2b79f8692aaa89ecb1878cd215471121256a224593d998cd234b1878b5434cd5787f0f54551c945b90d9b94e0379fcf71149499266a2ade4e0a61fc452521292ade7e0b542533509a311265255787f2544466e57d6e5393b635bc435259bccd4739) (k 7 14 0x7716e93a6c4756ea392788dec92aac2db9b3152712a82a7a51a14cdb5693e8d554d8a32c48b146cd60ef621aa6a5a26e2257e4aa3b592720a589fc2b4b73fa4ec593c5ba4a88a2d57372daaf92611d45d4535c588b4def62dc7329d574f0af28c88a2ed71f)))))))
(br 145 (br 81 (br 131 (k 6 9 0x2d54f8ea6696a1ad92ae5595e504a0d152b2ae96594a5d4d4199c24588a59574157672234575061301) (br 155 (br 149 (k 0 0 0x0) (br 143 (k 2 2 0x4cd3b) (br 77 (k 6 15 0x15d932738762d3b2877b084cfc8b59d9324b87cdb76c5a7615c5f4fef6bfadc4551624a579fabd33) (k 1 1 0xab)))) (k 7 14 0xa5a6629e8b15b4babc7c9288a90a4967eb7aba66a5a6c9d96a15e9b2d516d5af6a591e22d3f23cce8f86e296bda7eb3a6cab1674d9ac5f47d6f4314b16f3f43e86569059ca4a29f3f43f2e4fd1f1b89fa1ee3add972b9251fd0f2b))) (k 6 13 0x2aeb726c8353c5ed6f5b8ce45a972b09fa4e3fadd062fa6e09557adc7f4dd0c9ba9ea18ce8f0d18ea5a868a09625ac9e022928eb361307162b1aae45a672524e365094ccfead)) (k 7 15 0x9d5353311d1ec6724e2252ca5a0c889a284ccc938396313733109509b26499a8324d6e4cc934cabc2be664996c8383b906b72b60a0ce5ba0c99c1d9a16f632c683358006ad2768633a0e64a0d627f126265062f8b72154e4cc9383a2c53893aee8bd8d3f177b1dfd4b0c6a716ea5a6e8629c7749a5c26eb3cfc4956eb3d8c84d2cd641cbe4754b19266902b741d06a3)))))))
(br 104
(br 93
(br 130
(br 137 (k 6 13 0x9346d0721a3e87b1ad5a609aa83a36a925c5dc97154f6a99633518283929c98d5304ea50a348d90e9b1524d9154760f51) (br 129 (k 6 11 0xb749c6f21c8b1523fa4ea89ac4385ba4f2b2f92ba48d546d5b9e91f3051198a1a8f058add27889aa8310e2ba4e88a36b3) (br 141 (k 5 9 0x7d49a664cd3635cacb9927a9a671f24e2ba46b303ea4cb395a669194193a6b07) (br 145 (k 6 10 0x8f19d3549c8d09b8e91ab7086bd91fb5b549ba568f8d6c120223cd511ec19b9454ce3f570a9544b7988b7365595468a3642b4d26c90e8d909375354b2973147421a96589674593a6b07) (br 169 (k 4 6 0x21af74d5849394d99b0460a8f57) (br 165 (k 6 11 0x41cb51352360e2a53524e9fadc34a351e45d36930b74d49b8893522d178389b6aa0c10711304d59588b13193a432b0be098e61d9177b45e0e4ad3617c9b23e3f33) (k 7 13 0x58d6f08f35e55c1c9b49c9c35a6e8389749b264dc850910e4dcfc16e4dcfca0c9e2249d935160e6aa0c11f278892183acc2fafe0a6bf96eaba6e6e22f37478939529a9371129ab5adc2f90e4db044dd3641b56565355722c43aae9b23e3e11f3749d4708f93c45661562eaf6b72da526f659aa45ecaba6aaa5668a2ae832724e8ba3f512b2a4cd60f33)))))))
(br 100
(br 131 (k 6 10 0x42c8d9cc8b8b1b27219592b48616831572d63a92a1a284af90c8c4356290925ac883a5ccc4c95e50acc3e9523891b13) (br 141 (k 4 8 0x446629b1366b4ac81c7c93acd13) (k 7 15 0x25c26d0b5fd32a694c4a90e4351f535336b11f928e3570d64199c54867859ec47c8fccc8fc2d2b92a3c26d629da164ad0b9093b47d0ba5a0626d0b89c4444439ced0ba789b86890a233152d3b42d0d2228594c5f2228f9ba064f481c352152450a9248e76819528bc9481a2f4d29658a4281c46562969ec8c6313690a973340e3eb7)))
(br 145
(br 137 (k 4 6 0x2731742c355062f99d3708d42e4280a4b07) (br 131 (k 7 14 0x47531435011563495eb121a2bd63830b32b49d46962c18f25aa1c42a3e80a542c51d9ca6a9888792a1a36613671626a8d1e75af47d2b59d4f6156d8ea624253580d2c141354ada59a5092c692ab856a350a2dc4692ab12d5b213c9322c6318256932589a5420e285a0c992ad5f21) (br 141 (k 4 5 0x15f98d3c1ae9e9ec94b3) (br 89 (k 4 7 0x8f494d549c484b1568b16a8b192d5c3f) (br 143 (k 5 9 0x26d094696b6711d4c5094a56e2aea6c7529405822d5ab4b16b3d) (br 155 (k 6 10 0x2bd395fc4ceb24aa7b4d277250871bece436b2908d92847648457570b749c8b13d069597c25d0a495428f) (k 7 15 0x80a93214251d4f417d67a691e656af0d49423e02989aa4050d60890aceacc345b9aa60c06ae14281a3c4d92a5ad9c99d644cd1f3d92d3c92892a0c41abc55b38fa2f89ccfd364e52567d1e23c6b1064797c7d26f4e4949fd372e272bdadcc1494b54394f65c5bafe9b23d2e4262f2b)))))))
(br 90
(br 165 (k 6 13 0x46ca8c4c0867b60c932ae56bd8738b92b19c7345cab1d917071392b4d52631115aa195a76859073551189a0c21c5497d2645d5310f2b999338582fa4e368f) (k 7 15 0x10b4cc889aa3e849a0c974385ba6a2b64e832acbf2b30e3792f1f10b4ad062d957070f283a4243acc354acaab1146e564f5678f8875996783dcc998870b74d5065f95a3e59a0f690874f52159e3e22c81aa64989343a3e5616e17e4e2a92e3e88f43cad064f487598b19672b42d3b83d7d131662431111ea147e66a98ad24259c4483b665624e831ccb341e76217114e4d524299c1e2737))
(br 85 (k 7 13 0x5f2bc93c0c52d171f65612b2b17d26254b181a3c08ec4696b722292a3a90911a5c9c3495f1795a0c20ee60d32103d98cbe1d92149d2b45d063983f55ca116d1f4b9985491a8ea54399e5270707f9995741c7b0f22e91a4592ab741893a7f2b1f411c66c18198b654cac8b2f8b7234a6444fb3347cdc1fe669fa0e20e8daa48d42e9713) (br 80 (br 165 (k 5 11 0x4dd1f0f647937330c7532562129aa3a3ecae6e9ea628312a23c963e8831f4f24da4d13) (br 170 (k 5 12 0x14992a628aa22b12542cc9395a3699c853d041ab4851b49d5dc8d58a7a4a9114d64337) (br 175 (k 6 10 0x20e9bc853d05f479368389bcad0b41d0626d6681ac44586926685cdd1e53d0624e0e95222a6a0f13) (br 180 (k 5 8 0x132468d29bc84a0a6b3d08d9baa626c694196681ac460a0f13) (k 7 15 0x10d2063789597c9b1a506b124a86cf43792b42d336550721088cad0741a5431a762232b4192653e06971514d4198c63ec9d0612bb0c9daf545471637b99826d6290a7b335992529a92ccea61b2d1a0cbdcccb38592754cb39d88ea4339444c10be41c1e273721a849250be349368354cb340d1b5888dac4d64951b9e91f4f5311631126f254a91141e2773))))) (k 5 9 0x24ebdcac3ea1b6352d1f04a9a5068f18c444a713)))))))
(br 129
(br 137
(k 7 14 0x50d5122e4c95a87b148723487a0aa70629531d609325688eb158950e22152c1444ad82883af856c961e2a4c55449964aac88a3614e38c44ad35551829253561eb30c52356a26471446528a9291294fd31a1a9ac1444d546e0a93)
(br 143
(br 89 (k 4 8 0xb735563232d5754f4939aa5695f5ba4705) (k 7 15 0x20a17cb531443a9e965b20a4ba472b0b75260b1b1324b95e16c56eaf2367caf5b8a14782dadd0b23ca63250552c975388d2d523324be8b0b62bd1663098c15822be4656962649ac22d6a1ad1b22e0a731415a9262d69629cad1c4af12eb716e29e368b829927b))
(br 149
(br 89 (k 6 14 0x3250f16a21511648b787a1c435652d68287cf421e1e4e956b1048956529264f11e489fc2f90ea911e8b5b8286922f91e8e17c7120d5b9394f0514d4e56f23) (br 65 (k 7 15 0x16e93ace5461a47a1694d0cc48e21657752e9a262a49777ab087fb7c7448d0d5ba65090952c56a5585b92e9521d672c61e59d921fcaeab2aaa82a4a9ab7283278285bd5550d6ab7316971116a64a124469691ce42dc8725d2a2bc87ac8d648d0f9e8b525c91abc8758c94284b543d6e21eb7438244f29ca12b75452ed5) (k 7 14 0x1231625b96a91a2c285224395e4b833d2c60c3c9745a9c52c6729d23499925f1925794b48cc5499ac458578f24ba4d4e359eca38cebba4e5b8b74a8ad268972de4a49cb5324b72f8b7045adc8d8ea1e85a4a84a442b5225512aa52c54eab)))
(br 146 (k 6 11 0x504c943d2a35d0c578e65596a6487347ac4870b3a7eb9a9e87a08872868b2ae1e13249a56aaa70c911f2343eceb9a9e1ac5d9e84695b0f284ab3247f05b90a8d64956a927562b3) (br 152 (br 89 (k 6 12 0x10e82aa5273143dad624f0f45a760a9a1a23054f55620a9ed3646b720a5aa468f4e41ecab82a7a58ab51b) (br 83 (k 6 12 0x1274ec535164790a22d694ed2252d0c1ec8f24d5262a4e4750d5bc443d8d6878c52c556ad08b82a1e41556c129664ce42556a45956aa9931b) (br 161 (k 5 15 0x1055cd692aeb3d2d5b045c157343d4152cb6d85112974d5b8b74294b4794b56a7283) (k 3 4 0x2c4c55ed51)))) (k 6 10 0x43d154cc87c9c9492982a668a8c95cd0f93d0c4760a8f0b59e90f3250e43cab32562444a1ca51d82acc8ed3c56d7f566aea798323))))))
(br 89
(br 87
(br 130 (k 5 8 0x7b26c1ee668993349d2195c1c4d887aa5279592ba184dccd3f89c4421d523e90a418a95096ad5) (k 7 15 0x12104b2b2424f4ec48a430b07b2b642b5242c91216497495a670f1374ac95c1e432321e486466b15f4dcc948c919750f958c943cd69dd9d4305355d4387885a1d0f1ad235096a10b2550d3164cf4a3a7eb194341d2564943222a1b26be27f375a8b1a77074dd3f9181fc961f13))
(br 135
(br 136 (k 6 11 0x13140456a3ab124a95e7c85a57835d492a566b2762dc7b95a1c58a564ad0f6707d1b4ad958ad176628dc1521) (k 7 12 0x48d3751c82c9c43515428ee4567650adc4556e50a3a9903f9dafe5b889a628acee864ac90e4d7f2dd4350b54a18a4a6256d6d67116b3d0e47572e69d8a4c752198a8628450a9c9d9dd778987f22ca75de571b10e5893248c11d6e53a4f2b59c8dc4c3b94e5ba4f43a48b128499ac62988639a1ee64dd430892d5213bc6c2f93643c8eaf25))
(br 69
(br 141
(k 6 11 0x162ab13c6b10a39c853d16ea3a4e53b2492a6280907406429ec8cb5091c1d8b56d3d53c5bcae9214f2b8895f1be3f05)
(br 171 (k 5 13 0xb12ae0ead9aa5bc8d4314153d4941d2547d3751e4220f2351cab589379e9371232351d0f33) (br 177 (k 5 8 0x415414dcab24aa49054de3f331052c53d99d0d3b20e277074364f23) (br 183 (k 4 5 0x14950d3b48caf956a4a7733) (br 189 (k 5 10 0xc1b272b51d5b54d3b50c2860f23123c1ab23560a8390757f7623f3748d0f33) (br 195 (k 5 9 0x10721a82a22929119b9118f96b5fd3b67dbb83cccb5a0e5ba670b) (br 201 (k 5 8 0x2be9ba3f3354c4dd1f99d0d3b15f2ad3767e4f0b) (br 207 (k 4 7 0x20c9dd7d2315f20cab82a162d70723e4727) (k 7 15 0x137889326a84e1ecae6dd6e83937a393c41eec5449b2dd0b9ba1c4dcb741c9e1f0ee5ba8e83b76439fc9ba8e99b464ad37c19332aed64153711f33ad905a994120aaecde864de7610a555746b8588520e932864727)))))))))
(br 57 (k 7 12 0x24a4e892b24831aa83c150a5a94110e90b24b50f64d95705888adadca70ab5bd3d1341d479d9052d63f3320a5a9562d676a18859368520f3b91c9c4e91364921276465aa0a414b53b890a8e83b25132270542a2218766cb637c163f1b) (br 141 (br 39 (k 5 9 0x9091d3927a58a4289b244ad6e83a4e49c572dc7744ca4943073fc14abafe92a0f23) (k 7 15 0xb129f3d4849e88d2156290a26c924289ad441ee6091838ae3b9015b9fe922d513889278fc1492a0f230a7649562851f0622e88e8fadca741e0a918935a87c2d89096e82aa8c944ebe16f494443fa0e9396e0a5a90544d5641e462b1053250a06f82992853f93a4e5275a8dc2da0a20e8fc16e65a8b54155643)) (k 7 10 0x10a10f6e41c9c88a72928852456e4e52503eb743925a391d4dc47aac88b24b51422d6230593cac3ca7a4f50e215624f4b12429ecdd562148f41c8ea43116492121d3d5a8a15244d8f65596b1114356cf64db545265655c1e0b331aa21655a77432236b58e6e2acb54ee0f13))))))
(br 133
(br 85 (k 7 12 0x24b4f1572dd6792d0c59e4aa7056ac456a564b3726645858cdca79392157c3443caf5b93348e6e11f331ac47a0e4e53cac27280d2d279194bb9a8624e91d2d592c458c950d296cf95a95c86662853b8dc1c9f8a5c1d5eb38ff13) (br 65 (k 6 13 0x14b55d27919136494eaf0af92a570f1fc2569bc3d4b5b93a47942538a752d9229c8f5a8b726e7710aa741d5e8b) (br 61 (k 5 9 0x15e87a363fb246f234a1296378a19b8a74ae1e8b) (br 57 (k 5 9 0x26d0744d1f21c8f11b2be4a89a0ec914e47ad4a1a6f0f) (k 7 15 0x43c9b25611e2de5686b24a12353683ccc0795ba2d3346c6490caf4d85a8868b47c8c24f230b599cdc5b9925ac3d165321e9988643c434d849d3695a2d1b43caf9196c8795a578c12d4af4598c24e57a2e4622d4b4fd924952b2ce95d0ca7879ac29d5e46a4713)))))
(br 137
(br 73 (k 6 10 0x2d48d10716d6b1b16aaf1825795a2b4875aa5ca11564d9073f8c141e363052e52d2b2ac9b57c152510750c9b57a7f23) (br 65 (k 5 11 0x10aa19b94e82992af2de4155a92a5c829fc92c3c3f8670ff0757892ab61eab) (br 61 (br 85 (br 135 (k 4 8 0xee3392e53ad6c114e4bc6d25) (br 141 (k 3 3 0x314b5286c9) (k 6 15 0x27f114ecd901544f3a93a8926552298c6628489334b12305358998c692932774dabc41582484a1afb3f4ee2218b4b4155a92a5c4d92eb7ac6578d67f))) (k 5 9 0x2babc4f0674b18297234998fe25d5f050a12a4a760a4a1bd5f0f24a4b853a6690abc9788a36c9)) (k 7 14 0x2d6c14b897a1d2c495434b9933f15f3315eb592e7f2025fd6b11b436094992c3c56942629931b0952455e468fe8d826ca91fd0f57c74c95dc2269691a1eb11626c8d250a35322d4364694b93ab15692343c98a7241d1bb994346d07a484dd0d1b6c84bd2cb588c74475b2a4ddc9193346db243e7650a3582ab))))
(br 141 (br 73 (k 6 13 0x47c955b94a5495b0516ea11fc8396a4685acad3d4c63a20e8aa02794953d13c45a5483c8682918952342f94ec12b483ad53d4060aab) (br 69 (k 6 9 0x14e92d0c48d1f4f13ba1a670728699cac14c73649421ce1e43e661dd27324a19923b91eb716f4f1825bc96469b) (k 7 13 0x9517c3bc950114398a4aa704899c7f508b152e770711e4b94e41ca7a1943298a799cac18d92a5a0a21a1e3f887cc5834951f39855a0a911b498a4a0983e15892e457b174870f24a8f90f829927320a7fa18c943c3fcac87c951f99927365392834f14955cd9adae7314f480d0c9e8971cca958c96469b))) (br 153 (k 6 12 0x485053488b468ad58a83074dc41e974f2822c505889b2a485b95311192a1364934588f17c9b20c54a84931079f13cfe13653c44c14961e22e5b8f69b23a588f627a0d5f2b) (br 157 (k 5 8 0x12743c4fcfe579168324ca1a729293949492a353252d8258a0f23) (br 145 (k 6 12 0xa1a1aa78779b8af50d0f22e56b70b79599c5067a58c944b9254ae1ead21aa4a029ba4a43c8b95b04494774ba3c12a82c75412c55e18aafab85789c9315e8b0ee4f07) (br 73 (k 6 15 0x4ea434b10c488d37b0c12dc6726c83a5886bdabc2be962193c41d5e5b0835ba2f63105c9af645ec6579fc2de0e57a2c16f4b414d697) (k 6 10 0x12729c4ba3c14f0f8889b6c88b5084719cc110c35c1d5e1924060b274fc58cd6539170f29d0c52cce22e4c96f6343c4f3f8a13650f4581fec645adc3dc1d5e83)))))))))))
(br 98
(br 129
(br 132 (k 5 10 0xc948c23e59a56a3648b359d5b4ad1f9199a9ec9419b2591a7b0d) (br 136 (k 7 14 0x4490f4a882278ba43cd76710bb3e4487dd453e5b590ab969425a992b1142cd1172ca58a3aaba58b7a66a32bc9329c8ba3a53aac53ad4a8a529796848906a751d1725caf22e53aacb364c4c89897b4853d9d5908f3496657ac44bc4c42c4550b365b0d) (k 7 14 0x16691c94a187745c4ae530f24697246ab1232ae528d21eb52772d929238dac4a1046d2544a9f1d89891c965648e1a28486ad63ec116607ba8a572545443d4e4bc342252b92d254612b254353213253c351523e9596655947255b8a3c4d2b47e36c9)))
(br 89
(br 100 (br 87 (k 4 6 0x8729d472510e90a270714711) (br 143 (k 4 8 0x19f136aea178713c85d5cc389ecd866b9c6d27) (br 137 (k 5 8 0x998dc41e67872664f5bc9b93751a9aa1cfc538ae8390e51c6d0f) (br 134 (k 4 8 0x153112dc929494b4d24acb64ae22a349d0f) (k 7 15 0x90ccd0b12a53c9c90c6c5aee6a7ab64855610aadd25214b4bd8d8a0c6e865552927e90c6e7623c29a7ab769d6755c571dd079192146c48a665aa432743c8394e87a8e172514757485a8e6628eae4ce7e575434ed2393a1f3722220f6b62e4a44556485078d91ba9ab6a185ae67154448a88a8dc967687884a3a8da1f2591cc493a364444496b2717b1b0fe5496b0f2ba2d52354a8e4b2b))))) (br 85 (k 6 10 0x41cb720d2308995a4260e855891341d53330a9808b183a271b2ae44e36888b15696f0f11154a0221483a23091146f5896e7f) (br 90 (k 5 11 0x95a8d1b43d5293c4428d2746d0f88a6494a4f2127a1cd325489e3c947090a34ca221d55301) (k 7 15 0x1f47929c4cd31928c208a53a8c5b20e7349c53c6d1ab12248d891a529ba828d51813695a0f2346a8c28d2191c6e029912b83883a4266c06361228aa8c6f14699236518deb1162cd92c25112a4a68a7a1a222363628651c2d234ac9092d589128d05ba86732bca34f489858b648e56839294d4cd2550e1a50e270f))))
(br 133
(br 85 (k 7 13 0x4451b25a91a374309b9dca7c7b461d93750c9e28ecf250ce5195e938af16a44a470f4cd2792cac4b8b5214b73055e23d470d2424855e18d2b51a4e202778dc1c19d25519114ad434952e57888a568acce0f13) (br 65 (k 6 12 0x4352b4b8611f49557adc7b15ead07344d222794299286a5a1e26e8f91e89c9480d3543a98aba971f44d43278b74f480cdc48e034312d4ce22a6c4e7e0f4429a45ed144ba5656a3) (br 61 (k 6 10 0x4bcac44d1f32a7a5689795a9d070c62797c3254693a3623e89a0ec957851a27b712d2b1dd2e10ea349d1b25d429b) (br 57 (k 6 11 0x485011363ba5c47d825492546d2780a4284c8c518630ec4f59c779291149626222a34860ec90955391eb524a50d470f) (br 53 (k 6 12 0x83d2c50d2e83c6c2996d1313f13d2bcdb0ea588aa9684a866e24ab72430791827a579b61d234dd4b64853c948f24b371370d2ee9da7ecfaf6b7cad134b93724a91cae1ea3) (br 81 (br 47 (k 5 9 0x84d4d372a7232ae9ba461bade632368491b5093c138c62787e41eba8db249b89f0f) (k 7 15 0x16719d3332410a550fd4b4dd425ec7d4dd4b4b8975a99250c5ac961e8da9c95921444c929c1c2160290a1221c80c1cb74dd4254c80a273f5bc8fd2d1b4b875224691e46f64896a4b374ad6787a6c41cc69b90ebd85ea124d98d7b1f52e12e633389ba9757b386e53d8b50d3d4dd139f8971933f4ce568f)) (k 5 7 0x2c509226a116ec9246a1a9689a5c91a6623fb74bc6ca1a670f)))))))
(br 137
(br 73
(k 6 14 0x8db0a4da5683c750d454814d443d822570f48e4a8dca48d8a4c747b23575608a5a363fa668aa860e92c84569822d63646e0f0104c94f4b335468d93b46c80d2c34933555a9061ed1d4b9074755711)
(br 85 (k 7 12 0x101112a788d5dc692931da6b0450ab44b94e2b6626092d4d457b250f9093b94c94a4aca9d92d4b88099250cfd2b53c6c80a3a64a42578e63f83995f21456668dc1c1fe2ea3a0e1473f2bc53a0e8bccc1ce5aa2d2d1b13596993893d8a716a5392ec92050122e5aaa6ca13666cfd4b0cd1750d8b96aaf14e52e2f3346d6252d2d59ca741c99cde3b11) (br 65 (k 6 10 0x8ba6d4f80a3a949934325a8790f988a32bd634cd9294c944b8cd32445e969fa5c2792e39ad54711) (br 61 (k 6 11 0x10114e1d9371e4a94da5c304539995ea5a364b82a62e53d948b9328922e9294f0d51a8457a364b84da0e9592aa726546c91824a818e234b62d3b46cbe178a108d370fc76b5) (br 57 (k 6 10 0x2229e96d070ec5f2c6a58a5a64a7bd9aca5a6687a7f3b14b64831cb52e0fc695aa1f1b20e0bd5195ea764a461f4a70a32bd9291c952e29c4725e1e9b) (br 53 (k 7 15 0x48f3e07db6c45254b864d2c29e964bc4525c3a8c5ad4b5193c2226082383a8691d2d476f09db1695a8da748e4a12e9da8e2252c4f56e873f07da599c50e7e7f24a53853a8d924babc278fe095a9d251f52e83cb546324611f6971b0a75ac7d8da86ae9214a64b0f) (br 49 (k 6 11 0x4453d41c88a0f2b23a8385eb58d24b08d53a0f1b0ec8d8692594c52c692597c4954291842a8c8f649114952e25ca18d8ad3061e9b) (br 45 (k 6 10 0xa5a5c4b89952d431b1328dc3c5a94e4c8ea4fd334ad3b928a743c53b244bad636247212a4c116b018391b2976b22e9fa5cb5cdcb52968decc1b1622bcee22a3) (k 7 14 0x12b29c0b06c4783653c6c17c6f1e4a14cc1bc7d43a8653c3d4621c5728e360ea3684321546570c28715a92946879bd2e28c92a5d1b48c4388e4bc3cfe2b46f1fd5e9b0b199a464ba1e16a3e90e37d2d0f46c37a468792e3ea6c8ba4a3e96a999368da3c306568ba9d464b24a83a22a993f4cd0f9d8364cd0f2589712cb506d0f8d8973252310e2b94e4bc3d3653)))))))))
(br 141
(br 85 (k 7 13 0x12319aacaea90c94928b152ee6c19214949549a669b19290a133d13731252648971fca321e4b8fe9b80a7b4322e50e02ada9c5aa5a0d22189e3fd0c4459a4aa42930a6a380cac508c148509163018b85ba8ca08c6671cf1e42501bd9172cb3b13890cb4934ec90a039f242670ce5b1627f3b94328e5707) (br 73 (k 5 8 0x66a5a84b523e970a12d60e4bc8d0f091274893051a3f853265429b) (br 61 (k 4 7 0xcc5b96a8c4da5c264a751b2425e3e95a0eb5) (br 57 (k 6 14 0x21ca70a7c3ae69f8eea192d1dd2e91a1e48eb612e93c8ca756d0f80a6c96a764b53b6496b070954b8975196b1f) (br 53 (k 6 15 0x4b9928794c632864865a26c5b4ae8225a978092b87a8c40425c7f80d3c43d25adcc53d4d860a5225cb749e029ba1c8c099b7abaa599a5487a288b6328f3230d242646a5b254707) (k 7 14 0x14348ca58488f221d4b1e5525398c536493d16f079196c50e5a215922c45892b254f54391a5ca1a6695c3cc5ae606922c947d265365d5213345acf480cc4a626cbe3052913701a18a7cb4b543c9688764a1e2e96b255385d2d40c1538a7658796b012028f958a161c3325b4b25a972124c92b53b245492eb58f90129e0dacb4110a52ccd2a5423cc8c92a2a2572529e1290b2454ad60ea3))))))
(br 145 (br 77 (br 81 (k 6 15 0x2a49b8a9d3e028fa56b714f80a5622f574ce3ec109945e1a8aa3a8fd0c12a9745d379f8426cec7a2e31d3d1d2034347c9fa6f3bab92b87a6725212548609128d31909aab2e47885284f22659307) (k 4 7 0x10120298a3b434ac2648f58a7b2515e39a4f07)) (k 7 15 0x12525d37085336560ec486c72b09913caf8092a64d2cd70747c60a8641e961fd3f95a3c109326aed59ad8b50e0e8f88b877079d97c57a0250c4b89fc5d674dd8b51a672547866c048ba1e3bc954312ea5a3e56266a32574b2667308a35afaaf2cf2783aac95a3e15755cdc5b56d3b0c9425472b47e4a13751c04455472932686830509ae0e8f86b2f91e23c4191e3b9094764b2b15e93c1d5693)) (k 7 12 0x94d0c9b96a4b94657894b34a999a4f113264b890e4e4e879295268649d0f19a971825babec62d8909fc41abd0f9991710f8696fa79ac99a3d472512e579414454b49858c3d4ba18b52bd0616e692bc8312e5323d470106692a49abe66a1844466cf8c73324cfe11f4b4cd4707)))))))
(br 128
(br 83
(br 133 (br 85 (k 5 8 0x2e67312e4fd6739d0c399168327e3ba571310a669163b87e5a942b3) (k 7 13 0x1ac25ea68794c29d0c1dd432bd6a2bd2e73336c3a7e107508f32da588fcb52e5551b25c4450789a874b5a8a125c2d6569aa533f2be6e24b3725a8dd0c306ca2174e2e9125acae1ea30ce57a1e2e2a2cb5219f93f2530f5165652c972bc83c9ca1c3d16830b787a3617b0f5ed1b5193f20cb543d5e2d41de1e7914387a0ce6b314b504af61d2e93a3620ca346ca5d0e1e9b)) (br 137 (br 85 (k 3 4 0x2364ba349b) (br 89 (k 4 6 0x12b5bd3f1cc968e6a1c6c1cd438d9ab0f) (br 77 (k 5 9 0xbd16c41d5ec3a7f0546c569464ee3697095abd3f828c14452f3723625d830f) (k 7 15 0x2dc6c972bc336a6bb89d89695cd48796aa95882a6a7d2e724de0f2b145a5a7ea6a1e5b0b6bda871b2551a16b356aa8c14683d2cb687ad625d0f3586aa4e367316a57a2e0da83ad454ac443ce21c4b231abc9fecd7110f28552c1255467b15e8783da573554495a86358593da354683)))) (br 89 (k 7 12 0x9929a8aaf2542554520e4e87a2c878cd2a539a2887b34a64dd0f4aa8cab16a879562432d14595a8e9fc144151a3196eab0a982a7a90ad457d6ec3a8f0f2d8879e4b52ace64b4b5085444bda1c3d471b) (k 7 13 0xea5ba8621c148b286972870f12725c4322e86b988b25d2610d4b22d064a43356f4120f2726c5b9367b0915a99a8d2c636ab12e878bd304c647d5543f664ad07cb8bd334829425aa82a9bd83785ea6c152d2d438a5c95aa69fc3e862f4c143d362572d414a1b0f0f5ba8caf))))
(br 89
(br 137
(k 6 15 0x1464a9aa5ec15552453748c6ac3c832ac20e9baed1a8d8a346d87878bb509569913255a376b23685a8e28f395ad1150ecebb86aaecaf4fd0f9b90f46cee2c6b7aecaf13254c6e0eb5)
(br 141
(br 130 (k 7 12 0x57d232ac235524a9aa5e962299575d07f28d0f549aa5e92747d43459bc4697b43d3950956284cd4892715c8741c77378a12eccd29854d947325b3945d0493a3ea18934451f548a5508acc9c8faa522b5) (br 135 (k 6 12 0x28aa0d6d5f4fc0f79722d5f17899287a311a90b6e8b3b8a92848eb732e1cc8f870cd234ac99a9ed0c9edccb53bd5c3997362cbe5cc433b90b57cafd6efe57ca31cf6ed396e95a1c49686c590f47) (k 7 14 0x2ca949bc5b11292b3492c844f5329282eee62dabf651477b176518b73917647a0a842f5595899a908bca2ca32a483a4ebb5088e116b133521284a22429ec1d8b5fcabd6cb6121afc1d571527749d4337858d64cd48484932a1a84f323132aea4a255592563ba0eb116ecda08b1336aa2e7271dd435fd0791aac354bd174959e9461474148eb22db554b642b5)))
(br 133
(br 85 (k 5 10 0x3d9cc2b64c4323c4f1435ba4f0f24e8b07f5ba4f3f) (br 135 (k 6 13 0x264298f616b9310c8b54d23abc942d726d395f56d3bbf9375ceaf110b52bc8b95a4a9195793b54399aa91a4a4966f431325487310c8b41942b715d9ba564dd6ea3) (br 90 (k 5 9 0xbb509215ec9c5e8ef6f1165dd5d3f0f683a424aabc243572ee0e2b66ea3) (k 7 15 0x265251274585797693a3532574b114657a64a24fd391461225b572ee4b230af4ca124709fac6462953259d5f335534113292957212a0cfc9c9ab2791cdc099968ee8d588e244883a8c3bac4cd549bc459321a43121422d09abc7c77919e42bf2650499bd8429aa3dc9d161394850921cb79191147d2d9bd5c9b96f3f519270a3a0c1c28d5ab9cdd76a1))))
(br 145
(br 131 (br 147 (br 85 (k 2 3 0x7316c8b) (k 6 15 0x2a4952c4cd48457d792a5164d976a108d84932471225094466a829e96c45936c5af6909bc42926264bb509e496abb052ba4c82bdad16504b126676831aa5dad684a76b5)) (k 7 12 0x2a4b10ae991e5052d41fe56cd8b5bd97b5b5519d858aa49cd450948577631052d4afa84bd5ddbc5a9396dd812a55d335599d88d4ed362c5412ce5899b2d48577570a55c53520cb541712234a950f362d491b2909a09aaaf)) (k 7 13 0xa32bd5b09b51c7c15e7e2d73fc3935546c62428915a285214d95eae24b6316b4ecbb2bd5c4f372c69fa8628caf176adabd9c5d91c4155eab916355574961e7715a1cc8b2993951845d5c53256aba6ea3928abaec9b1cd1e872869293d20a418b72b20a9b5184247d1e53641a8eae4151650509494d532f4315ab9d5e1eb708491f6b2dc2ed5daa415212429ed9d572de7215e992d45ba2e8727))
(br 161 (k 6 14 0x10751c2224696341494b5434fe829412ad172728d3f17f45a4a2bc4595faf1ab312de4eb388b1fc4ca4a6ad9cef0f) (br 149 (br 135 (k 6 13 0x929ab7f64c44455c94d522cf61ef26770d5bfb4ec9d9c5fd933b94c356fedd89a93653c9a1cc9993576223039392c9c3e94d2648b54e82848ab22e4a6aadc14d6ea3) (br 85 (k 4 7 0xb75ec4364d6f24e3b96f6316e8b) (k 7 15 0x834fc5d9274d57b24e54a6abb28d5aa3cdd9b1419390d9fa1373213691419395e9fa435f08b2ecafaf9255766e2bc992393f49cb6485113792743521444f22bc88c9d3f41cb426aad575479bb3641ca3b9ad24fd21af9452553d4865ab524ea98af2eca32226acfcfa2ed6f2d6bca83274582a64e90c1c28e7f113556b05))) (k 5 6 0x494cd435211469688d4c952b528257eae4b557939254466ea1)))))))
(br 77
(br 80
(br 137 (k 6 12 0xfa46b04d5294ab2c487af4bb236a5899518a33052e28d6248d075dd3c46d4b20ca34cdac23d439f888afe83aee6ec38bb4fede2a43d3049babcb12229718283a22bba58a2d2c566733f8295717) (br 133 (k 7 12 0x304b7212a7c845696e871165796e4bac4792563c80c46e46a0a1e96ae65594c2bcd63c90e6309722d622dcf243a0c14d63432822a75746d0f4ae4a4ae1223e43a0e4f4fd2b4c8b15050f4dc4b57a58a1d16a3) (br 85 (k 3 5 0x2470f1fcb1106af) (br 93 (k 7 13 0x60cb7a8caf9394b67e656ae9383ea12a35048ba12a098ef72324c55d7b919275b1574966ea7a3e2d72753657532a6498afa6abdc1d5725d2791d2c90a7a588f241ae62988fc5d2b14152e9f3f5193749d932dc834e557a99273b141519266bd0791831aa6b9c8c9328e5b1b) (br 149 (k 5 8 0x43d07212a792e43d2ca0a1e304bd16c8b319173048741cb7519271b) (br 141 (k 6 15 0xc110556d1749582b995fa7c8c60d0c60a4c212bd4b8ae8f90e50d4183a8c304a35ea82a90bd4b884af546ad1b791a1e4b89951adc4b89716d0f1b4791fe4645c8741c3885f432dd46b1) (k 6 10 0x25a42541bd9176ed9f4867653d734ded75720e4392e47e2ea7907a1d2c45d4ba785e62d1e245435ed8b5ae6f3f22e5b92f0f)))))))
(br 85 (k 4 7 0x43c8ba4a84a5c44e2e3ea1e92b043992eb7) (br 130 (k 5 7 0x9713f37a8c57a3e5f4b75d9454e5218da271717741) (br 135 (k 4 7 0x958d6504b7a1c6d3725651937a1c2d13) (k 7 15 0x1b4852447f1ccaf1473f49c30527514e61cd136c90a4895e07d838b143c8d468d24e5787d21d4661d6b53e5b4b0a314658a36474129e92851d5cc9a4a5bcfd2791cdc1b236c8d768992344e36518fe7927648d1f50d2b518519f5094961650e3645d1b8990923e9bcec84e4e9608d9de46b1364a9a08a1cec89a7a7d2dd414965a97)))))
(br 74
(br 80 (br 93 (br 137 (k 4 6 0x4449746d0722254c5cb5) (k 7 15 0x9757d1f24a8896e446a2c9a0c4951141dcca0a0a8fa4c54a8c2438d83a56507724e63e42963230c1496575312b46a4e54d2c214b1446566354b214b183a3f3b088cad3d41855b065aa0c5a9172328e0e1a51f0b2e6ad8a395a3f1b)) (k 6 12 0x97334a92d4af08d20d5e2be165485342c995b96aa31072dcb551c6c5ac4c930a90cc8d42d1357962ab)) (k 6 13 0x25e824ca2e0af4ca35174949791a0a414812348391e8d9cd135aaec34a829294a9192e5656b0b12193925264b58586924cd9294b52c51a2656eab24a8b8af5a952a3))
(br 71
(br 80 (br 93 (br 102 (k 4 12 0xfea090746a4f2314c9328c95d4d4b46d13) (br 42 (k 4 11 0x58a0a3cc8c8324ca31474b1471b1470b0d313) (k 6 15 0x27a3ca0b231051e4d20da469a5076314c9328c9ea9e1a59f49e575315246d2c41e46499471b10622c46299470b0d31314629926898dc0ee4689a36458bd2b4a314c9344cd24b))) (k 7 11 0x1064992748e867f16d4b1628b26e424b5a594b4fe561aabd2d4b1458b155a8c458ce58943182711fcb511a92a12a09165aaa5471b09752d623c897318bd4248b2d54622d063d9570b0b5518b5a58b54ba3713)) (br 85 (k 6 13 0x419267f24ea4ac621c8d0b16b1352c24cfe89c6c0cd31d8d7b95886a5a364947791a269712d9185d3352623626bb11aa3) (k 7 15 0x2969fcac6b27e9393767d93a994652442d5c468de4ba0abd20e95cb436c7cb59185e9028d246a9a5aec919052347f518f71b0b54fe5635a364145e9028d20aa95dc4c425463d891aed0628cb74b8d91dd6b0b019946b51bc8d5d8b548c8bc16261026caed0693)))
(br 68
(br 80 (br 137 (k 6 11 0x10b12e83a36bb0992d5465591b41d774f034ac4b52a5462a55e4b92620e7f14660a0e8d2a577170832d4a951a176b) (k 7 15 0x2161d8a60c1919acb595853838ad2d506a3107518ef1b24c4ad076095a28c3712c6958aac1472b2572346cd6117b5a4aabab47b264a32171141895a96249562d48b85a0c1a44b204ab17c633f95e458ab41c8c85952a324e0ebb)) (br 81 (k 4 6 0x5aa2f1324a849ac5ac1c84a1683) (k 6 15 0x3345aabd0f10747d132bc930d698a4e86a0e463c923153135a9134b91382aec44d771b123435065a92f0b0fe8d9138791346c9e41d7644d2eab)))
(br 65
(br 137 (k 6 14 0xa633a0e3ea2e5596a1f56b14d172d55aa30a145d46af15a9715e93111a7aeaa6ae69ea0e41c83d749ba0f4f20aa5c5d5abb1570f) (br 133 (k 7 12 0xaf29e8f8974de5655d81214cd52c7983a8c446569e84f16a93cac630ce8b83aec839465baac50d378792741ce62acb510e4bc8c2f56e298f6286aea5cdc138c695c7c2d6561d8c7075d8a189d2b4fc244fa84af546ad) (br 93 (br 149 (br 80 (br 165 (k 3 6 0x22f075d54d444a3) (k 7 15 0x16e23a2e57d895460e7f2bc51a5c96a4660d7383923416eab5a4a88dbc41cfe5792e4b505b7f0c4b64a515514d60e88edc8390257907b792fab20b9f0a3485052c56e9a8cda8e4ca8a4a88cfca0a5ac19325057324d838392d92a2327)) (k 5 8 0x10517a40adca2a5b3557c48d055ba6e4c6bf3f2be51d2c5aa0b27)) (k 6 14 0x13d2464eda557c2835791a23279b927a5ab49a942066e1d6b509472313c4e1d9238b91731849cce4cc8c714584995f5453513891a2b3527d9d1722e9707)) (k 6 11 0x35495a0ebd2d4a1a6ab120e95adc5c6863f92b1ad4b9aab483a223d93241d465b821cac1dd6ea1d8c7352c8b8ee5ba6f0f28d5aab16356a968795e93))))
(br 59
(k 6 14 0x1fc50c6d0f11341d2b46889a574319d073f88d8d91b5b8828f258c8c93126a1d8d4b12324cb195c3c2655e87c4c6696289c6d42ab0530cc6344d430b1074dd5e4dc53559268b)
(br 137
(br 62 (k 6 12 0x20e7f46c9729eb5a2e549175d95e5aa8c7b22e5aa4c4caac414a625c87518a38589721d2625d5628c7b21caf24cab838a343c7b24cab45cbead) (br 56 (k 6 14 0x29e5aa852320e11a2f8461da849715a9fc162e22f2343ca64c96aa31425ac2c304bb50aba4ca1e93) (k 7 15 0x57956499224bad5172650714617a5aa8d323d8538b92e16d5e8594f2d51746d765583190e3dd2cab2bc5e91a5aa9e8baee0ea10b51bd76318bb3d90e4b95e5591c4b90e4997624d32b5885cad070bd2c4995195625d1b41d774f5ad4214b5ea8c51cfc1fca95092eaf1528895abb24e2e6b)))
(br 131 (br 80 (br 35 (k 3 5 0x993f8c6bb17693) (br 41 (k 5 8 0x2762156f858426c723958b58da8c5ba1651a36ab2164ad0b46d4646d26bb) (k 7 15 0x2865ba169b91b52d3795885a6aa896f46d6e6b0915ee3696d0d7315148509b1a9660cac42c9935a86b985c5cf0eb89822f91a8c2d8fe4595e93aac35a968583187149ca935a2cb72bc19916bd8a0d44a94d5275ecd62826b319fe462347b0faa8932693340f72b13d325f51aeca58b78d95622d7693))) (k 5 12 0x48cb50e61f44ca1caf9192651a0a2f89da4d2328d6abb11b0b0e64c86b49a965d946ab)) (br 143 (k 6 15 0x1432b4532dc2846b22e36bb0d61ad4b51cac498e625652d2d4255aa32dcaf21c7324cd6458b755ca72312b519160b74ad463da84d70b) (k 7 15 0xc12dcaf318b72b546ab0fe5782bc5f51a856e4b90e9bc8c6097a57a4c91a2c9b88d2a41ed6b9b96ea120aa5e0c84a4b733182dc973499aa15188495ab73052535646bb0b751851a855e939170b21e5b8c12b6462854b12550c8d764984ba8c7b859c42855628e364385ba6e1b92ea3858f610e6328c6ac8d76459267d))))))))))))
(br 131
(br 83
(br 141 (k 7 14 0x2a6958a9c7c8bead3ba595357d7b18f0e2d505326e62dd3542c8be7c319178719cb62871718d2b2a63d8968b8d9b98476f0c78737a8c39873379162a5274845ac24b6b301b8ce5b51966930bd1cc43153c3a4e5b6493d2b52782a6c26d62484c396d0b2668b608b12d54b8486728592ab) (br 137 (k 7 14 0x267871662564989631d2c9b51dbc25631a8e96199563712b2570b5192763064a8cb326ede1b90c0de66c9af6c383714787a596c45d2b18d465599c9a8c6296cd96d3b1ed1aa189891292b24a5b0f054d937859635bd662d526af) (k 7 13 0x304630b7998c12c6868b16cbd8e62a25ba4f3720d1628b2726eb9906af16ccfade57a8e5655911a192728c5b95e93cce76b326c52d6347d5f4ae5a5a8a34cd4b49cb3146a5ad62221ca32d49b60899a964cef695a8c57946b3648428ee7352c5b22d570b)))
(br 80
(br 89
(br 132
(k 6 10 0x2ad92a4935526829bccca0a6f53192bfa922ed6349c9ad26824cd479b9572b056d5498c37221c6fe49d6326b3347d51a4898d466e23b514d4b792c8c5aa4648e9248e4b1b)
(br 136 (k 7 15 0x504436825a8bb26e0a96a4a2a4b5af6529165dc9cb75466e1fd57330fe57ad64dc83459052c4a34d87f55d0c9c89520c419fd254dcab999654cd375252593cac49caf28cbbc49332ecaf2ae99a8d5a163335ec66aeee628cd70b056a633715ebc9765ac166624aa957c3dd0ec713) (br 100 (k 7 12 0x4aa4a28685999fc1f5253fc9c0fa92a66853f94c9ca4229a82af07f428d641aec12266c943493643923333f80fccc3e9954157861504690ae429f5767b0618dadc8da1621c5b21631a266f99890a3a6fa08692451d505312a28596e532a242d519ca1a6f92a8c21d5e21d4628d7699) (br 84 (k 0 0 0x0) (br 144 (br 141 (k 5 10 0x1c51651976504b525513494ff5f05721c774589e66cfe5dc2c92cd4b7) (br 137 (k 3 4 0xbb13596a6f33) (br 133 (k 5 8 0x18967c5aab4a0c9c91a4e3593ca093396abc2b666a32be2d55abb) (k 7 15 0x13318b99aed9b1874dd2399dec99916ab1495fd372be66ab9762eea24dda34964eaf96f6b2f651845c9e66247275dabe5bd8cbd9464d88b66c5bdac92a6e6753096aaa8348cab4dea219a4daed7baf96e293412ad370a096b659bc164f2b)))) (k 4 6 0x4590b3323b1b1258da66a309b92916bb))))))
(br 93 (br 139 (k 5 7 0x6391a6649adc88a7a98a4b3526e38ac651a277b) (br 49 (k 5 11 0x1b2833346b53c20a5199b3342e22469b27d26e8da470919b25) (br 39 (k 4 6 0x30656b3cd45192b41a2644ecf5f126b7) (k 6 15 0x672364d732474b30f6342ca344c52c93a169accd93418849b283b98d6242589b284a0c6bb189aa0c9b16e9a9ad4b0af41867639187d2d546494b58990528d272b14628c9b99a277b)))) (k 7 14 0x22624a8b8c691ccd135590b419267f13c31aa648e4a09eb1a086f54c4f9986e1b290c8cab24b1b23647952378b911364fa2ae1223d6aa313350d2355a364989f271323588aa0b33494998991342d46af)))
(br 89
(br 132 (br 85 (k 4 8 0xb1c1b3e45ccc496673b2f6b7cad1b) (k 7 15 0x2dd272449919a58a3456a1b41132549623d1225499a5891c448fa928cd2a61a511225499a5b24e2c4cd46994589322c5526f11298af63b932549227911b908f2baa7a22546489374f552b509dc353d9997b4eea6495319589da6f0d1f52591a36c9)) (br 136 (k 7 15 0x12726489aa42bcb9abb2785ac6a19212bc5899a2d95e90c9e562ea9099b0d1f496a6e9512196a6f25163319993389b2422c5ac8f26d2b3786f4dd165aaa44aa62c92466626ecd91695ae641cce8615a98ccd4f2d6270530e5ba82cf90b2c5413f8589fc1f21899a76259bd4320c47256bdad69da864dd9f506667f938b64588b19f504ff3316eaeab) (br 73 (k 0 0 0x0) (br 144 (k 7 14 0x2250d2544690a5e8ef2309a9bc4720e669397625a5dccd4f9188b8dc143f916aba4eab2664c8bd2a2b6a1693a245251550616b6a4e4d25a669664a46d479e8b52668dc96622bcbb23f2b48e1a1bcb5264379328547d2ac9) (br 100 (k 7 15 0x149504952beab955938b89c44aac67211f91a6eaace6a21629e8b69da3f1b54539a0c9422658ccd1b49e4b31093a44b11133150428962bea564b2d26689939565514c5412824d1664a4cc519bc994ac5427a7d163399996346e9e177315ac145852760515388a32ed62147334ad272bcbb9884c66696cf457d66830d) (k 5 9 0x5053592a1a8ea34790fe45a4eab12d47cbd9997705))))))
(br 85 (k 6 13 0xa31469a88bc854a565215060a12d2d54199a96939770b88b04495130ecbbb38bb28d259588d26e2e0c2731fc6f3bac42ee229925631a76ab926888ef09) (br 130 (k 5 7 0x9c9318baec3089cc6cde5ab0446d15a0aa44196a28cbb2d62711) (br 90 (k 5 7 0x121435b22ab4b44e22bb2230b2229a902444814d506a3) (k 7 15 0x92a1ac122491264a907d2c4995da1ad9133505176c9226086caed332108320489244931946cc5c11a86b6576579269930642282c1928588d9a084c9032117ab1468b1364a932aec8fa8e12212398c63585e2f91ea32128324cde1214ca2e3ea0c1328d5dc24848363ea8cf323)))))))
(br 165
(k 0 0 0x0)
(br 134
(br 83
(k 7 15 0x25c24d524690625d0f4153655c4c414b1938e24696e54c0c4189740d565ac2c0af16ce228a8d9212a46b24a55b84a4e2a0b24a54c847e72a32dd424948f4a5310952856e4ca7e51a0739588a31924cc954d2de422a5aa14514d473f1463716c28cb74ecab9993385e1c5b9528b13254abc3893b4ad536312d8599b61d525bc0ca1882d6e0640e572788854a1ea32dd4d354a0c0e12b3)
(br 80
(br 89 (br 132 (k 5 9 0xa514f584fe51a06b74ac648a34869b250a3cce6f39) (br 100 (k 6 13 0x54916a09367b50c458acb296249152579763f12740d0bc887ea194c888da49d769928691899ce525445315cd059b943a389b1366f22c9943a8c254a64c952368feb7) (k 7 15 0x5dab443a8cd52dc2bd5a565415364a22d272aeaf43daa55c92cdc43d1d465bc84a924e4ed0b4ada365d7f2074f50d139688b55851a4e5899a90ccd434ec28d5ab9c2c4c6669f895ccd5f1310bc8aeebb9b93952428cd554a92cd14781a764c687592165bc86822dc5ba8d430a999a2c99b0e5aabc2a4af99c9cbb24e5bc0c2563ea9f3761d4721e665ac4e0b11))) (k 7 14 0x113146ab40c5baec267272dca94ed7626692a8cb585858a8c932acbb89858d0cb4cad1381c442dd275d9469192b26d5b47e162ac9b42e272111a8299ab28829a48d449412a62ac113240daa1aa994cd1758b6458ab309))
(br 89 (br 100 (k 7 13 0x6916c7747c4f4e2a093b21693c949590a642555244d3617645a54af2a49b3d89b49c93a2cbb2674342d134791348533112062d90350d31afa462269dc4495a77251374342c88a1e279b9234df0ea388d11b2544492a229b222a943a8c234a6849164248b4d91e558fa10f34a2281a2d251fc7d4a9114c8691cc38a3ea0a227d4249954840d16928fa952c59ab7) (k 7 14 0x8e90e2b61638ad4949325188b2656e2244ae1e43d5729929aa13181a93059c8d5495399092726c50d2726cb799949a090316c832ad170588ac41bdaa928c22b45596b2511a5594382ade52256a792b9b9332ed2b2b90e3b83d91e5dcce4e6f06f9997695a2c44e6e3560aa0ad44b74ac5aae2543962d5722e6e4164e5baae22a91062656ea68b13364a2b4b75595b4ed374ae1e49d511469eaa56b09)) (br 133 (k 6 11 0x12ebb505032ae9b92ea328283226223375056244a42505826caaca1889ca4a0d2582ac932548c16c8c190c8c06323d4711485b254982b5) (br 93 (k 5 8 0x9741440d624b5376cadc899178291f4dd135aaa42bd3b9b898cad1f40e5a2d60a4de4727) (k 7 15 0x58a6c4daa4609626cd0c588b792927304993668658c9bc9c92c3cb1a5ca395aac2f91e5185323c2f8a6a3af8a34ee86419054cc60c3d361624c9b27f0fe3915450c4158a3499a6d571304aa0a4399b2b3ba26478b525c96358cd44e7616eb1246d9425062a5435188d1fc366868324b272dd4f0fe46c4d5703))))))
(br 136 (br 155 (k 6 12 0x105a484387f1b95f4ac9e51a84b52ad5a2a53926cc3aae63331335693329e633f0a95449b42e665aa9ebb) (br 150 (k 5 8 0x9291d971bc832ac18d514d50bc39068712554a16a7) (k 6 15 0x10b2642c6a4a074746d31afb5e41afac390baab2453aac40d3fa78988ee6f15d8721e665a84e99ab6aa54f05))) (k 7 12 0x29c92c3d1d2ad3748c53c142c5318da9a9c9051f4b5569320f651a370f21f2392ca4236a1539392ed6a559250b18da9a6aa9cb587a464d4b6ce66f210a18ea4209522672a710b53a664c95c44a1d46478579ec870f687d1ca72c681dacbba8f4312b42d0f5388743e8ea31768f92890d7d430a15490f2ae86a715f54a86570a14853129ebecbaf64da1e36c9)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, false), (98, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, false), (97, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2.main
