import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x10400060000000000000000000000000000, 0x9fff80000000000000000000000000000) := by
  exact (br 137
(br 107
(br 140 (k 5 10 0x15d33c37cc33466237ed267d1448ccfa2a5f510bf5154ab499f1b1aa669b339) (br 105 (k 6 11 0x13116323163170a3589767b1225fa1c568ad589123ea648d8bf2584b5a2b1244bf23cf645a7c2bd09689474ed2f45d76ab292989b2bd) (br 154 (k 6 11 0xa6a65551625e94d50d2445d3246d4e2aa46ac5492ae1261ab4d9112a68b131cbb30e36678ab30ccf8494d96b4458cdf84a0731) (br 168 (k 6 10 0x2c57d2aaa116d575034692b4943494a069ca5a97ab4639be8199e6321250af29c9374e51f4252940e926ca1a71) (br 156 (k 0 0 0x0) (br 70 (k 7 15 0x5a4d90c72ee629193795c249ba5697c6c98a3695c0c2af799d9b297a6f2d09bd1576578bf22caf2ecbd6f945ab9374b5178189345d232649f36e135f0b797681cc5374a6121bf3b5365a4b637b3212aeaae5363696e9452499365594a68a2ed2b4a6128192d8de5c48d5b4a68a96884a534598a93891099894d9da5681a364de5b7b) (k 4 6 0x36c4c68abd15f03424cf)))))))
(br 143
(br 132 (k 7 14 0xcd5897661a6c2eebe61a345166299e24c2abaa692a5095aa495d536aac4aa42355752d692d29b1fe621b664cc4cf5a68a52d6951c56993459194d55d4b53c67d24dd99abb6d2aa2edba375619da964ee92a396154d49a28c2a76dd5266630aad334dd94d442c4df31e2e4c4b1263454f9326a992678d137652276a8c5d5731e66d3) (br 141 (k 6 9 0x52d471126895a57cd3678c34bcb6cced34918e15b3b4b94731cd367d14afa8a49a8e234a99d9a74d1423e95a31cdf33da251dbb35) (br 165 (k 5 7 0xd15a4699be61cc4b4a9b3b4dc33ed631d879dabf33) (br 168 (k 6 11 0x67ab4aaa8453e46b4d25615350d2d2cc88936ccf3661a17aa926542bc9922f29966466a6a5db24d96e886a955d18e9bb3e9333) (k 7 14 0x59cc726cd32c6b7b2e638c769d3431dba68a92b3cd4a6ac73716d634b6da69ab3cec67d7c9ad749aa9b4f2daa493b4a6aa869473d856ced294b86997e63c5cdb26edf30c59ebf33988af31d7b26d5f28ed39186f91e51a6dab62c99b2cdb67886b72a922468b24b6a1b69a6d144c537bdb166da9a574d3624979a74953e6757)))))
(br 111
(br 155
(br 145 (k 4 7 0x232a4a62636ab45292a2d44aa9525463339) (br 103 (k 6 13 0xc3272968c32c4af57e669b2abbb6ac515394d945555094b6da2c4d54bebe9aa324b4d76b15e5e986cb0b150935aaaf31b0a9bdb2e5ae32a8a6b4b) (k 7 15 0x2c577354515574cd2d4ee6254498d7e9a425396e9334c53bbba7cbbdac4e66296d4c2a49b4d6624a953565a28c9194d5bb1716d545356ea922c491252a94d6624c632c32a2aba7296a8a515194e53b4a6632f)))
(br 139 (k 7 14 0x68a9b2d0cfa29ba8ccbc162a934c9b46565a2a77311534ee6297c0c534d34ee62a8c244c50d69952a8951514a2cecabc8e333928aad8dd4c676a891f35262acab6ae8c318c7f2fca957c5897ed3a69598c94d59e6a4649ad35599c8b4ab70d59c67c64b2ae2a68b1afcc68a56ccf19f0d2c6a333) (br 151 (br 99 (k 3 5 0x13524667a5b5119f19) (br 83 (k 5 8 0x2fd533dd6c5092a869a2a517a5895ecf058aa4d34d68aada7331) (k 7 15 0x15f5b481b4d195441dc9f34d46b48a4abea89dc639986e91698afc6781a37770a2a7d7a6792627d6221cb16188b578c32bccf670bf34cc32bc6bb58a159d319d8bfad88727d7617f5b2ec2e34d5f138bb56c6e17e318d6579876b6ac98ced5b2393940d2d5b5454ed5f2aa81acf51464ef57))) (br 167 (k 5 7 0x4a5454e53517e6194b66d9eafccc8693b4d5a32d25b23) (br 179 (k 6 12 0xd3438961fcec9da4c7b1a69f63d832daa8d4c4b6964c5796858d12dcf97a81d6e76145989babd2c4af9998b21d4b40ea65ac5797a58d2d9f5f) (br 171 (k 7 15 0x52ea73102ed524dd4d6b98ab74530c98aa2a2cec4fa7669aa33914da99319d9872d276a4a8a2aaa2cee731914b9885f6935515269a3331a2aa22b7459d857c64a496598aa48c9bad39c869cc50d5465b2307b5767627d8f4ed8733) (k 6 13 0x13125a91a633b2a2aaa3294a9226677236aaa077f2fe7652e62a984fa074b46d9e91ddc4f99e65997579235fa5c989533d95346d26266848fe48ddca5aa7974f9354b53346d9ea7)))))))
(br 139
(br 153
(br 103
(k 6 11 0x6895b868c793b6558d7198d15371314356d54a6a69d34aca3228cc74d92b69a6b470adb68fab3b0abc850aa61b51)
(br 99 (k 4 6 0x5095a68a948ca6add28aa3a9a27ccb6993731) (br 95 (k 6 14 0x5e6a2c5a6aa28bf5b142a50a11c47fb6b4acb95bbd9571febe4e5458c8b169cc4528d32c662c2ab49594798c3469a329ca6add) (br 71 (k 5 7 0x1352ae3fd7c9aabfaf0a5a2aaea6e3d2f1194d6de9789b32ebe9f) (br 67 (k 4 9 0xbb69986658d3bf8cbafa7c6f2b72f) (br 63 (k 4 7 0xcd374d336cd525e4bd3ec3142989babd) (br 151 (k 2 3 0x15156cdd) (br 79 (k 7 15 0x9bd34b1acf45544b3ae757137b6937bd8bb8c94d9a8a3aaf3162d7329b794356769dbcb694e55e62b3ab7cf196ab947bf28e9bace14268a1aa91313748e53a1aa2aced31931929b35b7ebc698e77f17651afe4d97b65aaf5f) (k 3 4 0x55c5d959536de6f)))))))))
(br 129 (k 7 11 0x2a53598cbc5e9fd4f142a692f6eab6324d328ecb26b2f98a7c659b24f9aa8f0b1595799889daa69acc6b6a68d332d4a4d5376eafc545459b9359d9199ca5a196bf1bc7f23cd198a5c32e5eada324d68ecf) (br 132 (k 6 12 0x2fc2a59223c9f5dd8c3f9536f1313466a4d935a8b1c57d7b31e629c8c795d5c2ae9f31c7f57c58afccf98ac24d52b689bad3) (br 150 (k 6 11 0xc9364d533cad334bd0c9344c34bd5c4d9314353e2a49b539355faec4daa29ab1c4ee1aa684f8fec197eacced459893b4bda2d3) (k 7 15 0x4649c93963dec9ba469791e4d6724d5394b8a2c658f6f2469d8a3d15559aabe5554d958cf4e65ed314723cc763e6267ab6a78c733e5e9b93528f1934e736326a918a9a8b192f355436735d04797ea9325d96e4afe66629783657e978c7b7a8eb2c648caa45bd6551d3e5f96597b4e735715baaa3214a9199f192aa5299ea10fa52ab54d9ca1b51)))))
(br 103
(br 151 (k 6 13 0x8196b61da640d465798ea72068d98f4f15159c7f4d4d3a49a359e3253dba51d5f34e1a63ccc515526394556d4f5266a8cb448d98ec3) (br 155 (k 6 14 0x12b09ab2cab36e8ac692251ac6af147a296b51d2c2c42b4d9961ec3f14c1f552cb3f97f186cb5783ddec54cac9f51ccc26d194d542d78d657d35aa8bf26ab1bcc6c51a6aa8a32c7) (br 175 (k 6 9 0x4d499a47872377759ca72ce98a5666c9b58868936b13489b32d314d5234f93126cd3465aa232a8ccd230cb99cc6cb47) (k 7 15 0x4cd234b4bba6c4baaa4a533bb899c35555454ea90338ff33bb8d163cd452e6618f3352d368da5691884cc5551f4a2a3691a569c8fa99ab4dd698a5acaa2ccc59666a495f5d346320cb52d3e8198f332aa86ca523a88bf1362fc963d92655a7c40cab515315deded89525fac66b4726695a464ad234cda6297334e523a88c78c8b11ed779a93526c7f4ccc75ac96c0e9f67))))
(br 99 (k 7 15 0x4ed6b0b2aaa62c313346dba98b6c26ccba88cba2ad72314a29cd1424d3244c94f898cd55134d620994fb75315e93526c98c6551499393450991d1c54d3b48eda4ce324eea24649b2475113ed3a3d5c9aaa29194548d514d68f4f13364c958c899569a286942464d14345095a4aa1b3926b1bbb9292cf511a7396e8d32a269d152d918d34e6632f) (br 151 (br 83 (k 4 8 0x2ab5b2ae3fa9422cbb3654ac9942af27331) (br 79 (k 5 10 0x4cc99a07771bc8b4dd4f30d3113340dba91a62af) (k 6 15 0x35498a468b2068dd3c86943331378da1a98b0c58834cde55d1c559dc6ca1d3764d4a50869ce4d14cdba55cd316bab9a7454b6464e4c398abc45986d386eccd4fa3845cceee25b234c55e8f))) (k 5 11 0xdd524ad152b6aa29ad544cd79324cd2acb1a697752a46a121236c99b0d524cebe4e5458ca6b31))))))))
(br 135
(br 152
(br 105
(br 104
(k 5 8 0x1632324658cbd172f62c6b64595e65a7c58d9643966578af58aacc9)
(br 110 (k 5 12 0x184bd0adda56148d65a3aaaa693329e9294ac509) (br 62 (k 4 7 0x15e529565eaa4268c24ea442cd12bc93ac9) (br 86 (k 5 9 0x9493a9128eab97e639ae8b89b53ac451d3345ca76791a5997aa9) (br 50 (k 5 13 0x145668da96ac48d2749f152bd354c92444895e6ba1289) (br 44 (k 5 9 0x134a4a8b9d6346d2352d2749691a6b8c2bca1289) (br 38 (k 5 11 0x52453c256252b34d532cc72f45eb2445c4529cb3649aa58a1289) (br 32 (k 4 11 0x2c43506d4d55ea45792350944a2b6d21355) (k 6 15 0xa929241ac4c929a4188d19284b369210944aa4c9658cb2ad4f8506f94a1eaf54d1b48d42512bcaca8adb45e9aa58a13550a90e448a24c95e8baa68da588b12459a35)))))))))
(br 154
(br 129
(k 5 11 0x1f4ad6693652aa48b9b64d9666ba2415b69524a94a59a6797e6bac46e942669b651d7736d36c9)
(br 149 (k 6 12 0xc199eab16244b42cbb1a8acbcdb1566dabc2c59e6d91755c24225a25e92f2ad622259219653d5466da48adb54953552c3162b686dc2542335a2d7) (br 161 (k 6 9 0x1935ed4b55c376d2b0c54abac6a6e341bb17b1abea5de432d6bb1963bdaaf470c4dad2f51e9255f1635ebf6f) (br 181 (br 95 (k 0 0 0x0) (br 165 (k 5 11 0x63b0c2a58669186a094cb7d155f51c58a82cf0b9a9ea929d6731d86a3dc4a096261aaca4b2f2f) (br 151 (k 0 0 0x0) (k 5 15 0x6f571144a95b692a2aaeaaa2f3757ca4ada6e99747346a389e6d98e8bd3d1f)))) (br 185 (k 5 9 0xc335d8b18657cf77b32cdb19ed3926c198324e8e6d8df97d2cbf) (k 7 14 0x4be6ea7b2c57d2f3194133d2f499474bd565dccbcbd86a7d2cdb1864dd4955a5e51d4f57d2f659b629d5733b4715eab36c55eeec34be979b336c7b5651e965594bafa5e8b94b45d1f6de4ca3a2e53cddaba3e9794f2eeb3dbc68e346dca5475e4c7a5e2c51cc765ada6e8bb986ab98f8b555796bd3765cafd3e97832aaa4abea68a097adf69ca0b2d57a3a9e8f8a7dc4afe746daae977b))))))
(br 161
(br 84 (k 7 13 0x455a54b456d94752754d0a1344ea309125353a57e2a9b08a99acf25ca74d964a695a2b53b092e2acadaa6d2c618b1c5d57212a7c5852b3cb5b0e665ac329426323ca53455f8d30a5394d3286a4b5a2b1) (br 100 (k 7 15 0x8497c65d3c9baae4fa2ec312252912589865e9c46188952ad662d4f30cc60f2126187495996c59092f8dd32e9eb1891295152c5865e8ac538d248966558716197a5f99e3919a84b16424beb1a9e25d156191c5f9565e954b1a9e52533619fc4cd493455625d6625d156197a9b) (k 7 13 0x1ba6ad9522591c4568a56e9ae6a97e2fd42690ad274a56197a32cbd509e41e542811aa30cbd355228904f99e792cb5922b49568af355425654952912d11ba4b585514f22d299b34bd0ddb4d94b2d154da48ada93691e49144ac42c5851623ed956d669aa689ba65844ab4d5294cd3449bac58709)))
(br 84
(br 182 (k 7 13 0x7d2352d0caa6a5a5e8c324c9f235a7292bd568ad6f41868aded252d38e84468a5937695ea5a17b455348d4252dd0a242342d6250956866ab48f37cca33ca568852e24e252c4de25694b4ad425123441d28489234eb8d1453eab2648ada488fd171365195a588d1f6668b999325179ba5b15) (br 175 (k 6 10 0x3eb0aa2aaabd2345e966ad0adb2a2a614add29475673aa5a8acd0b1ad8b2a6d972d14a6f9b6659934d) (br 203 (k 5 8 0xc8a0d5b29ea752cced2455471537225554d4cd4b9b85ee74b2b34b7d369229bbb29f5764eb77b) (br 210 (k 4 7 0x1d30a3894296a9a3535ab49a2c091ead) (br 217 (k 6 11 0x15b53cdb4ccb8a074533b4919632d3756cad94b4d53e6630c871ec9327cab48d064cd2347d4f6d8cd536937b) (k 7 13 0xb29655055996d3d550d6b6f4f645558b955b8d146359daaa8b4b1776673b4929a2ee8b9bf4f5354b41896a9b5764cdfad94f61c7745cd0b165ae6657d1d9614bd4ae2d8b0284d5499b0acc9934d9b8ad234552f4ceb34ccd36937b2ca5c68aacaaaa0945a594559555a4941302ab98db7d542b612ccd3559526f7c1))))))
(br 77
(br 182 (k 6 14 0x3caac810c2a4b42b2a2a1ca12ad2125994657956a12923ca9466a448914a5087d53512c9061a4512a0902bd) (br 196 (k 4 7 0xbb98f4b22f4f1456695a3257a6ea5b5f) (br 203 (k 6 11 0x36d1748d5b26691a976b246a3d5c6b99e4b98e7b0d733d625998e61b7c679b68bae6b5aae8fa6691a975f) (br 210 (k 5 7 0x13336ccb62d2352cab93755cf6324c7112c32adbe28489325977b) (br 217 (k 6 11 0xb5c5d5747c58ccd231571de8e4b66e56e9e8f94753d1fb596b2159337e6637c975dcd736e064ce477b) (br 224 (k 5 8 0x149649a2ac9e43491264a4464b33812aa8fa52c6b0a99a8b09) (k 7 14 0x28b4735d7756d172836b55d1f19a1b9be8a90b332caabc8ca2a9b4b0579c6ae55c921c47e344ba1ba91344b12b2a4a1357292c8ab63f5685e9c4536926eb22ad56cce40d3347d2317a61d5cb1a468fdacf633cb1344d7324c7162c307d1558566b1aa6aadbe2bc892f4c965dec5e95a17b7567565556f62f484ad24497a64dee2e48c7dc29335ad5b48c66eeaaaa9b4b338589425292279224afb265bcf)))))))
(br 70 (br 189 (k 4 6 0x10957c84a848916652912afb44b1) (k 7 15 0x31cb3354bd19a6eac4891aad132c31ad159515acaf2a48923461222a48acabc9a5092f54244db4294d1226da58e942bc9f669b66b9aa1ed8e689655e449424a1226db9717a669ba969695e449424a1226db89)) (k 4 6 0xcf2bcdb32c3752265af4c9)))))))
(br 143
(br 110 (k 6 10 0xcb36c4cc3ed8e6a4d54bc4935546daa1b0cd31639a937a19a6234d35752119335b6b349ba8e94a56c4abea19a709) (br 104 (k 5 11 0xc92126b8a961ab4849348494a5d1a66d28b8d0c32ccfb5d1aa6b9868d1495164650d86cd) (br 86 (k 7 14 0xa2b7acd28ab5935a7a137d29eb2d34266923cb12b4912334c3548cf356136d26a53d33286c32db09a4e7430d334254fa4a42a896da0a53852125e889426db7918e19f374ad234a61229509a7833e863fcad294dd3534dae5068b55186b6a824d529a7a8a30cd533e1361) (k 7 15 0xc9264af2c48494351c90d0537515294ad548494526f09aa8d74270a14a21522bcaf46db68cd35d095b4668ea5e93bb5555420d75ea846a4256d0cd426daaaa84825356d274bd3244d59aa6a849a30cd7424849092776aaaa84b25150914566a12a1328a2af4992750913aa92c4c90691fd7758d9a849b56ba8aa13886d234b12849d1626199ea916d61b252b49))))
(br 149
(br 107 (k 7 14 0x2cca72f4a68b2d25415352db69493474a455295352d4bf2e5271245d5f48ef68d084db55a33d23455a23478e15b211c5414b76a57cb2db55942693430ab454cf688a7536aa224d1535294569266467c25433515a2c8ca388fa2c5a2d3) (br 132 (k 6 14 0x50d3734c918619568db6abe69957a1d242b6aa2b6926b52b412aa9bac269ca42deabe4541605932cd695b467de55a33da219acf294b35a453cce9335) (br 102 (k 6 8 0x1e5590992a6daad1594c9624cc9929ea750d24af8e253549a194f5b66a69b7429c8a92e91abd56252a4cd48ad0ca96194334d62d1) (k 7 14 0x48c3651a9a952db1965f97aab1ba324fa295122c48956a92344dd2f4ad132449b248a36da08d2b6aa506dad115daad25522fe53b44a6b7453e2c4c95e99ac76d2af49a1b0c36cab5ed1a0b4db5a26c9228d03d5ed1a471a26e955861a2364d1a1b0cfe2aa55692525a2c329552afd64d3))))
(br 164 (br 161 (br 151 (k 3 7 0x59ace9ba474535d5b) (k 6 15 0x5b414b6761c5fa42a8d1d578496565cb6d455b6b8a3d755752eb235d8755d51a2c8c35e471517951e471b1535454790a2aa2cdcb1adea39ae51cc384a8b350c38aa8b33)) (k 6 13 0xbc9af4f58d0929e52cb2d4e42a3a3697db48da5297aa4142e0966cd8aa9e6ba1251e36a2a5f3525297a6751)) (br 167 (k 7 14 0x1414a52d2f2375b26491b848c336c8e3448ab74aa15f793250931db4689ba710c33262e5acdf25a99db6a67f1294255aaa97752da24a51545dbb352aa68aa45e55aaa9336ed4452ca599755344aba2edd91a36b08dd1bb159a8bc952ad2a69193ea3abed196a6743) (br 170 (k 6 11 0x11755e12a295d455af230b3536126bcd46b99348e8aa3cbc588996b9774495e35db2548a8d8e522a2a1c85350cf9aa871b4a61252cc199eb1d0ca94a6b25668b37) (br 110 (k 6 10 0x52d57595292f35126ab2a9a94b3458e42a6aa3430a8c866ea3a6694d645666e296a299a526dc2490a5e9497b5b) (br 104 (k 7 13 0x109242a2aee5059e8adb451559506daa914b5994552d9e54d5752cd78acd48b85e6db354859a4b51746d3748d211865899f356b921ac8acb3cb2adb69196b7c8e8a4d61343084b2cc9b69522136d7072e16355962cd16667962d7426875b) (k 7 12 0x335969956466b249bc24618d26b8f244ab22255184959122891865ea6466aa4448c2a69374cea309a188925e9956466ab244cdd2911b4a66f09b0884db4a91af51161669ae84d0eb6ad03cdb44dd9a6d97a992bc8a96691b0c8926ea6a669aa53092c55b79)))))))))
(br 129
(br 107
(br 139 (k 6 13 0x15a52cdc212a7db49956cd52d4e4425599b8a6cde729ad542b26cadc99294cd2c66e9699ed10b13ca722c61256539508bf2ed1229e6d36d5a1a6b133cb72eda3312d217ea5354cd346ee9899f19) (br 155 (br 109 (k 2 2 0x53c99) (br 91 (k 7 15 0x37c3f93e5edbebf9ec4b52ba6a2a98ab6632364d97e57a57b311b56dbe46d5b4aedebf9763f95e5fe6c51f36d9e9c13f1bbbe3c28cbbbb9194a5bec7afe5797f8313955e5694a5a8cd7c52499366f629c993653f3b) (k 5 10 0x9929cd13545eb7cb106fafade872fcaf0993657a57835536cd588b1276bd57d664a97e9f))) (k 7 13 0x98b6ccf262b797f3b2529da72869574e53b9884a539a1abda14365b472765fc67d0e8eb3ab64e53ba4a1b1b06f0df6f1a64babccfa3cac5b676a3a1aa68b6d0e5a5b5814ec67c254d4b468916849335756e575f068a734396a9298a362fcd52f45b4a7a1a6acf95d3c4d5395992e4b55b17a5b97f5753e624aa1adf)))
(br 139
(br 140 (k 6 11 0x276669ca6e274dd9dac6a55649da44142892757a6e844af48d274dd528df4dcc45e9b6324db988bf23c9f3454a2fdba284c94d59ecd) (br 152 (br 77 (k 5 7 0x3d9965ba7c4d54e4792f4f0d134d622c5566596edf) (br 102 (k 5 9 0x1793444d543509a3095643e8b23289d509a21c56256aa4388b1549a6c9) (k 7 15 0x9d3748d12fa19a65488d50cd367cb7258d32dcbbb18d3374d19d8dd2a543a7a9416d44aa4d15297c3f9a64696e548cf36ccb3246dade12732725b5ad2352d27552688d31c4a96485daa4ad3249d376127d192448bf6991a5b8c93455234464adccb34e1287152569621c464aa57a33cdb3256e468b2db4a7375a691))) (k 6 14 0x4ed545295a689ba53d2f2fe8648cec1531f5926ad545d97ead14550e9a8ab4464b766e29a6ea8b379c82fd92dd344cf99a6b09212549334bc324992fe87356e9a2cd)))
(br 111 (br 134 (k 5 10 0x3352d55d290c933e8e5bcc54f091122af16657a9f5f548bf2ccaf6991a5bcbc2dcbfa2a5f1b) (br 140 (k 6 9 0x16e57ced5706ed1d57998b39ab344ed7e5b936167b6a8ab2cce8f310c94f898b34af60d562bd6f3719b1b) (k 7 14 0x5f2da5496ebb8d36726b5b0bd34746ad9bb5753c1f4bd375a61858d0faa91fd65456da2c58d2bd159a96f2f1362ac4ddcc55e5e8e5b947a7ccc669aa6497a2c4af2ccd526232a926eb34cb4f8cd514af26b3197898a5a94b2e9b2a5511426ecd5830a9164a7989319a91aa8a5347152988af9acbd56192a1524bf14d45612d110968a94af2f4a693a9697a5fcc56f37))) (br 103 (k 7 14 0x97a56a8a5b0d46499aaa2a4d32dcb3d0e5f4519aa4a576319b590a1cbe8aaf0af2acb3aca5595f192de66156b9cce862ce2454f6b16d32d52a4d04d19784d6d6a09a32f1573350eaf31097a5a9cd0c7f093352aaa95250d57886aa5355442bd4eab8cf436693351d2f14e5954d4e5ba65d0c97a8ea195f3598d3c2dd4fa38d357c57add350cd54898ac5419ad3e5709) (k 7 13 0x264912a4d1122d31a269aac9314a6e9665d9a69f1a25d9a6b12f4d513e0fed132d4a35545578ad1498ab4456e144ea94364cb27e3699d34b3848af0ad57b44bd09f1f49d84936c936e621a2659b2a5196649a33197adc13e58b24d59db064ecafa994f0be59ced5619709294d95b8af6d8d32bc50a2a6eb34529669bd14a19574e6d6caa82a7cc65ebf)))))
(br 139
(br 140
(br 153
(br 102 (br 104 (k 3 5 0xa12a4a531c3089ac3) (br 84 (k 4 7 0x11f235a4a88ea4eab2cf0ea4ecc4a5) (k 6 15 0x9d2a2a51465384a14edd1947d4e8a529ea213a388fabf3aa443a9e41be8a2ce86b5e16485d0b26ada946d1565dc8ccfa88a50e4baa7212cc4cfbc8cf4ea849194a31dba99))) (k 7 12 0x11f10da8ad251d519ca6a1126cdb44ed75515d68a516c6aca9454992374448724eaf522112a2c345d1b48d2f4dd2754b310a556d0da8a729a86faee8926f23176a533e8a2f4992eca52465299ea9346b2272dd16e63a946fa26c63424eacaa928ac934662c3))
(br 168 (k 5 8 0x13b48ccf11f65d5b50e46a08df19eb0afec758e6f45) (br 171 (br 172 (k 0 0 0x0) (br 162 (br 157 (k 3 4 0x15b2aaa1c8d39) (k 6 15 0x2cac1acf3117760d4151ca32ed6598d6c4d6b76b54d4316d64662a0a8667c7c2eeb6c895ba1c8d39)) (k 3 5 0xa518652ceccd2cb31))) (k 7 13 0x2eaaacc45f575b7aaaa1a8f3b1865f9ae334d7b792350d350cdb4a473b69861cdc61c8cadcedbe4dcb2d4d3b63d14165a3db5532dab3ac2b2cdc595539150e624c565b4ab619aa53224ada4c8cc466a62dd9cd8cb18a3ce68b5d))))
(br 134
(br 153 (k 7 15 0xa90a943bb64c55b50e8acab3e2dc55e62d350f16286add1551bb838aa47922499162c95e6dab1a949c93919656aa45b98edf2ee629b1395454a4dcec6f99e6395b1fc9b2dd512a25b98f7f0bfa9ac71f19f670b65fd0e8a545399d865aa4b750e62c30b148c53b3ca56e5a954858aa4f22c551bc9454c9795a5855d5455752d649454ed3154672cd) (br 141 (k 6 15 0x2aea3a7291a86c6ab62fc9f2736f4be76b1ab2a7a94a7a8aac8d9b6891dbd8356d524ed394d93ba1b0ca0a5e2a4d396a72cd0d9b68e23fb4a9c8adbdb124ed394d92b48da6d7) (br 156 (k 5 9 0x2a4669aed326c53676b9adc35cd96996f792bf4750d51) (k 7 15 0xc4af654dbc565239d92347d2f137434ee8ad32829da8ac7057e6353a2aaaa692da0a5e8f82be5bcc6b68fd155553646df16d6446fd6e628fa76276a3a9ec8cc4cf56e5b6325e51d2f30d3b53e5b5d2bec5ac6aca82a792356e7620cc9224990c966ab69d913895668a6cd5c2b26cd165aa08adcb6762473b5063f51))))
(br 152
(br 153
(br 84 (k 7 14 0x3091250af4848bd388bd1a8cd4b54d234b25088329da39d312ac99a1ea9a4697a2f54223452ab2bd44db42c59a2e93a274615e84e57a9b0c63cb0c91448bd29d4268994428a9c548922ba1596da5b565ceb5a468c33259a31264a721ce85155e8bae75ad5153a7d186488bd2dccf8ab4233c7229b732f448936668cf84e3458eb3153094d16f8d69d594e8cb976c324512ad) (br 105 (k 5 11 0x5b54a5390e4d99a335bab11626f97637d565bb445e93a3ea1266b24428dd6f99a91) (br 91 (k 6 13 0x2aca530c374a5509aa2155a4e8d54899d58c2437d625bd15214df48da468d646e97a5298739186c9) (br 161 (k 6 12 0x5d8ce518bb39a7c6597c1ed76568bd3254e559fc8f30ca2abf8f07f0dd9f0c648ecce6c58be61afc3262a2c4c9668a52c4c937672cf) (k 7 13 0x5accb45461976df31c6fa7d1f1593259a324915a599565be8adb4a9a82a6ab25a559424c9b6e9464461a245d4e5be1763790655b7d1f4f94f972b6334bb456db89112688bb6a8a7649b64f89f23cc719a6598edf4d8ad0df55cad5d94e9b318ad2fcb138d7c48909508c72fc595890930d894487f47c48a7cbfbd8c729d368d)))))
(br 132
(br 105 (k 6 15 0xb1224c9256a18bf31cb7324e215a4393644ac437d62d1162cd244c926db4a9a569da0ca1a76a715264b2cdd) (br 111 (br 91 (k 3 7 0x14d274dd62cab2ed3b) (k 6 15 0x669b49d58996639865db4a165ab67f2ec48b155cc7afa6c4e4a1669063e9451fd3aa913a51d9a58e9a1625f9875baba7735)) (br 99 (k 5 12 0x3d35d5712e5dd15624f9866da34419766d9965054795a76b716e29eae9b0a7cdec735) (k 7 14 0x5491f27d9a335ae6aac4cf3244eadc2dcd7b48bfa289f9c91f35c8f27c4fa3e6ee7cb69bb8fb1aec2a4b7a28b75acff6f13550d5fd594357c91b1b263249dadcda2c4ab354db33cc9286afafcb7518bf67d4f2b64bb3d1f57cb616d9313e6796ea3338a1abe5b19bab1876316ea33f8bf1835ad639a91aa1abe36a5d1757))))
(br 156 (k 6 15 0xa51ba9d05d54dc8b4ce24b49d5b94e9ba8653d6555d55535bab11913894e9b96ea1a044d9a6a1a242ee6e419ba538bb1769db7c6e957574d8ab294d75b86ed5e86a11062cadf50e6e26d9634d4ea9) (br 162 (br 100 (k 4 6 0x6d45ea9a891138d2da9699ab1112328fa9d) (k 7 15 0x4da84b10c46fa4457d356f9a633455136a309b3890665b7ca1b4cbbc498d28fb22aadf2c6a1b4f92a9146659766998e79163b931a4e9639915a176b11d5653c8fa162df2ed12162791f434c8d105622cab4a51d4896888d334ad2745893abd1555369)) (k 7 14 0x5d4a19695ddec506d387244acb1c56e76afa6aa0aa6df18e549a76f0b72a6de2d69ba76a7aa67915f68d64c9638a92dc9b6f86594f4750428eacdb4cbb797e6fceda72d26e2d3474ed892f254d06da5b57bad8a12a45b8c95ea8caf8e25ba6adf34e2b631562a7225c54e0e253d1ca3abf53596da147b4db6b65e461579a1b24a10f2349135914e5191664ab25daa62b57)))))
(br 143
(br 110 (k 6 11 0xa6b354126b3b19b1529e66c849b869ccd474ec99ac743a6acaae8aba8461ada6d99e91366825564309) (br 104 (k 5 10 0x614a2a1290a345d1452ecc3a69b57d26626f4d55612a2ab49b9094cd45be91a7d322ceb0acd) (br 170 (k 6 11 0x15258d5b3b53cd72bab6a9a55d6f2a55a3e82ed5b374ad13090ad91b422ba56ced2fb499f4548451d434ad4133d4d84909625ae424d7294cfa2a42a1) (k 7 15 0x42413345485151e46b98689b4b125494d4854f515472a2a6b3290cdd414ae1213b58e8b696251527695c26c228ac6a2a90ac369624a6ac3092a73a4259922b612c28ad0444a8eb0d370a225572c5332c290c26f2ad))))
(br 149
(k 7 15 0x424a6ab230ccd284912a65a4d54dab8ac932d753ccd8d8cd9994f50561566129cab4639ae56abaab8d79c94f9d96d1395892254ab47d1394555a898486598e46c248aa7263b5d435525e34cc76ba9e1572d668c76185da86c3336ae53d5928669b5c20d86a52b2cd8da66147b693bb4969aacd5655855984b446799a30d15ac915a7a76132488cf50d043256e4c9124ce8669ce612dd)
(br 167
(br 161 (k 5 12 0x1219da729ad5cb4b12acac2aeaae55e46a0a8a2ab799097951e731b) (k 6 15 0xd1554344dd55676c9a46b1b1c5897a14d5f4bdbdac7552b4d13756ed2899224555630917945612b76a559366da2f755345522aabcab709336bf1b))
(br 170
(br 155 (br 107 (k 5 7 0x1815445ec546a96f56c24afd645455a45551224b15ea9b39) (br 157 (k 5 10 0x58d7517932581bd88dac779b695258e871515284d4545) (br 97 (k 5 8 0xdb26aa1adaa2ab31b2dec793e97aec5496ea8a6adf) (k 6 15 0x13919e6598e1fca7162df33cbf31eee5dd6f258be17f5b54d0e46c37cf62d946459565f21d5350f3e27cc733ccfb7d361bb77454a0adf5bb1c245b55350e1359)))) (k 6 13 0xd7424dd2fe6e8dd5357f3b1bac797e5dd6d17eaececd7535458d8cb375a60c33452e69c245fceeaf2328a84c848495d6ba429ccd52f))
(br 110
(br 132 (br 156 (k 4 6 0x1935f2ca4797eafabb43) (br 160 (k 3 5 0x5b66690a7743) (br 174 (k 0 0 0x0) (br 138 (k 0 0 0x0) (br 176 (k 2 3 0x90cdd57) (k 5 15 0x2cf4d0b8ab2b6af24299b4d99a3691aaf434ec4cd79a6da565)))))) (k 6 13 0x50d3363ca6ab21773355d2319f6325d3946d3ba1b0ca19434eeb29ca94b1a2a90ab29ca6a0f264ccd414552119eafce490a735917e97cee86575571932146eb6cd))
(br 104 (br 161 (k 6 15 0x11b0c335d322ef169f0cd48541565454f9455bcccc5a67af09962d454fb5e6f2678f26a99a468f15758e6a9ba46a0ab22ed9a6bd7c99a8b2f1aecf) (k 6 11 0x284a50a1a6ab29ac242b61252d144d6f2cd30c5654584986669f43fa5e2a55916309335beaf94599d9c968894255933d36264a6a8b095656e29b095849922ad99a963456bed7)) (k 7 13 0x212aca848494a9d9877915f849124cab2d703cd1515b4ab22951525d32514c34489ab34c3548c5afc5faec91a3d6b84d0c5154a47ad65aca55bd6325e6f67142bc96b25ece6b899afc7f27c54b3d5f4be875b026e96a5e58b268aa15654a4bc4c97744ab337365ae26ebb31d8614a4e91b2ecc756cdc9bc861361))))))))))
(br 141
(br 107
(br 140 (k 6 11 0x27ca50895ea84d518d2cd7950b3486824a72895e99a991669192e6698e5d9866a99ed116d529a2d9) (br 134 (k 5 9 0x1231622c4b36c969364e36d2da7f1623f9b3891329c9b2b71b26fa3ed3) (br 104 (k 7 13 0x12f26ccf2126c9c44f99e7f149535594b50a6c91551976b70c333e124c94da49b3350fe4793e4de7655e4655d775756f62d9e097588995996f5ba7c8f33e8e264a75b69f4328e67a5e69cac5355d2b47d6199e30c9f51ccfa1b1233ef64dd6e4ed2f2dda71f) (br 164 (br 74 (k 5 8 0x2dd5a912945d97e20cbb5b93631d1ab115a9911aa1) (k 7 14 0x1a69108d1b563094e52918684a9e6922ab792e5eafa669a69488d2dcd3589e43094aa299aa68d29497a9925e2dd2f25e56424489465dade6e19f373f86aab3374d824a134d2771556d399a89dd0499276a742686a114e6191629ab1456124c842946b726e9b4d491a76a2a1343509c4529aa5e88fadeb3aaec31337957509a19434d9794266a2f5a689)) (k 7 13 0x11ab136427337bda3ec485ed5686425399a850d33990fa6ade509b6a84d301d2347f5c5214aca0a9e84d86862149ba456e4dd1f9a9a6099a3d0c36e874f4bc34b524891211ba16dc9984ab33712b84c7edaad)))))
(br 132
(br 161
(k 7 14 0x524994cdaf1baa4a676f0a14f9bab3d7c2dac3354cd37692afa66bf169a3aae1465da55715156e284ee0d33992252986b761cbb94d9dabf3755cfe2dc7719d47478a3cacb31865767694a7d2e53c59cecc336d7f1f)
(br 143
(br 105 (k 4 7 0x1b499a529dab47d292d119edd) (br 84 (k 5 7 0x5052b29a4495a50d54469426695b4915a66a9ad1) (br 91 (k 6 15 0x2b457d49585414854d9d94d9b94195a6651e529526e95a6694937526767f0b333d69aaadaa4d149ba9290a5371) (k 4 7 0xdb13ea3abebd9be8d28eafb1261ada9b))))
(br 155 (br 154 (k 5 7 0x186aaaf2ad15a8916e6399ed1282618cf6891349) (br 175 (k 6 13 0x2dc9b2a42dd2b526aa590dd226aa4719b5bcbf2a6f6db97952732c79595245bd070a2de56a113bbb9aa5897e4edbe2dcbf4fd9c5da8aac9559ca827d) (br 182 (k 5 9 0x14f37eeeb7048adeee9f33631d62566ee6ac8d6b1a26689b5891254b3c548bf33d6637c8ec3) (br 84 (k 4 6 0xb3d24a6a2a4e9625276755) (k 7 15 0x31c5beaab9ac648eaeb0945254ad14fa6afb4917958585a6a4253692a2b4446986a0b76f65ed6f53cbf63ccf2cf2351f9e2543eb44a6afb492ceab97e67b77821a3a11a2be9bb491be4fa6533d98bcd84a0d8d5929aa3d9f4ab7))))) (k 4 6 0x29ab634868aa4b7a7b3cc3))))
(br 102
(br 111 (k 6 9 0x9b234dd09b1533750d244a57a618dd5f89d27c94a45660ca3eca49d54c648fa32d11865f96507729e6624ab29d549a70d) (k 7 12 0x8ca8535204c92a4464ad4353e4649bd7d0d3791e5f89ba7b1c9da9ea2859a47194d58f2f26a4d8b336e322cd4d4553e21a8c9869f4b94f30cb3535153757f1f152286c234ca913754a865155b4da869226cc9147a2aae2495799946a934e1a29f434d4d35b5ba5e41d71a912a448edab09298f98d5266f4526e50d6632cf))
(br 97
(br 111 (k 5 7 0x4dcb696d8fa547d0b1b69362666add0a9c48a9b6af70d2ce2a53b59af22a4dd354c98fa5f19) (br 143 (br 167 (k 4 7 0x12ea926cc706f3f8e66383fced2eb712f43) (br 162 (k 5 8 0x296a1da44dc8f528a95990d4bddc8ca6aa1b3c50e1b4d) (br 182 (k 4 7 0x4bc4647f5b92e50d6b5f98f3b) (k 6 15 0xa18b725cbf31e76a51a48ca8691287b32329a8b4cee87a90915b99e5fe7c25f6355d6e639195f99f9528631e778b29a4d5199de04a6a6e50cbb26eb713e979d99f77)))) (k 7 11 0x345192b49dab36f1b62cd79556dad2859ddcdbbdd3c8a955a2945c0945b6ab22a69ebf0b2d556da79554fb1ca4af29ca3250eb22c49baa543a7adeabb3c53ca2adb0d5b86c912a4db66e21ab733d3754a6a4a53316f6333e332f)))
(br 82 (br 167 (k 5 10 0x14756d3b0a997a82948bd45486d0529536771f0d9564b7d26773727691d0d2b) (br 172 (k 3 5 0x9dcdcbf33cdf) (br 177 (k 5 9 0x1b26eadc5b91f2f23e27cb7cd937c292696b1c689ba28b37a4a1adf29286a86cf) (br 182 (k 6 11 0x47e33a11346fa3e89286b1634d9097b44bd32cbf9b98e31cbfa3854b2c99364589b24cb1e3e47cbca96b7a8a2263e8ad25bf3b) (br 187 (br 157 (k 5 15 0x4659f5bc7f5b8ee4392f1f51d5726f2f29c5e66ec726edf) (k 4 7 0x23f0d56d614dc9bc6543)) (k 7 13 0xdf4cc9bace6fa3e979ccadaaa47e929ba32872ae9bb064668eb5a469b0b386896b1d2f28254afe6e17ec7a386cd053315a5bb448a9a2c725e5ba663e2a54d4d4d306e9a23cd24995b9529acddbf3b25e1bec712a97add472d2a6d163e5163247e8695e2c344ad1352de3edd9d8a0b755d4be324ed1f86a5781)))))) (k 5 9 0x10ea3a6e5bc7c8fa9e9729c9ba3ec72926ea32df))))))
(br 149
(br 143 (br 153 (k 5 9 0x30d5f2122bd86870db66d5eaf9dc67212619a6c70ce43ace63b3c4666284986b7) (br 144 (k 6 11 0xc336c5dac73b3350912e30d2f35ccfb1aaea5d0d7b2de33e12b1a762ed5752d866badc498d75b99ed3) (br 165 (k 4 7 0x3353110e6d986244a33645d946955b99f09) (k 7 15 0x1630c733ef66985bb4ede19f5f19f6b54eae57d835dd6b30d53b1d2434cc72de92b0863decd3aaac73b1525b98e30f49698b69bb49abd1caf95258d57a4949a9a760cf325a65496f57a3cc4b78b7639a7412122deabc26925dd6bb199a2af6361949a99495ed5731e9e9797b2a6d358c699a36f2f630e935d9d8b5d248b30d5754c5babf4f989311a2cd18ec335e6a58c54e935734e9b15)))) (k 7 13 0x2bcdba1d5ca1abe5bd2cc71a657c84b4d1963a9690d1c6992d2eec7d5daf59d5e0b784d5cc35f91967884a7296d5ebe2db432dcabb26c7a7b5c426aec38afb78aadbc5bdee4215784add592a6728ccdc6ba329ca632f))
(br 151
(br 143 (br 153 (k 7 14 0x14b32cb38b4a969252515ae8aed2452c645bb76a33b16721e922eda2488d1436774527654535434d14659769d0e5aeceab85da7d672cd6e4557361d235bd4b63b0c5d8659177748cb3454cf438a4ced6b32ece2ed6b4ed4b08752b2d8e2976d53eaecd) (br 144 (k 6 11 0x2dcc72ec62551a5aa6a1d3c525512926cd04916ea2b3b514374a134692949924ca2a34d9ecd19ed7) (k 7 15 0x1610df34e766bd546bcd49dd049dcc491a8658c2926bc8dbea0e6d7362c6f986aed4caed0d762dcc72c687334c318f5350d9616edf34d63435670b6b7e92569a3691be63ace7745131546e24eebaa0957246b4a6267db467a6257712b734c67d7c9bd0e8b4b))) (br 152 (k 4 8 0xdf30c2a4b76f98e69957a4d1451e8b4b) (k 6 15 0xaba8e6396e5aebe2ef2e5fd49698d32bd2345043db59731cb7a2b0c5154b4b55269b34d705dccb57ea2df55e92334d790a2a9ccdc16eaf334cfa59a66ba9f4318759d5731ea2ae9af19)))
(br 153
(br 143
(br 91 (k 7 14 0x524a93649199e17665ddd9b63c68d7ccf52d1433e8b6332e318dd48cfa68a8a264d92c468aa4bf5286ca95224647d355373b1525096229b3b4654b36d220aa5eaa51957937311761a27f16663ace95465459d83f96cdf31c4faec9bc783d9fd9f5bcdf2bc4faec9bbb9966db0cb6b1aa694d197315e55a515424a8a15f43798ed3ab6921966399ea1364c96e856d2521514afd35a309) (br 99 (k 7 15 0x16b14c7b37c2c692b49b2536be53d3b426a23453604acd2933b4c63269e1427ccf5293b5155e0e3191e481344993259a8488d1e471364c93449dc658628ac358d4f4ec689a709cd94414acb66cbb52ebe37e764ed9b54cf6b594d34d1991909465356d93569d876f136578db8499c588f654d3b4f9b6bf) (br 155 (k 7 15 0x68abc2637ba9b56cdddc98d8cbd89b466a6cd5144c55eb2a12afaaea6aa2a2c8c5d996a588caa2cb50d5ec32322bd199894da2b6c91ad65dcafa98a1dad45618b5977316dafcb2ac6aba42a5a82a69493468a516be50545a1949a895151632cf163b5aa64655151646df) (br 171 (k 6 11 0x2d64daef23296b5b3c15e71524dd98b6c2a467a6ca9c6662c32be67ad7630af325b65f99e43c242fc876db16a5d3c4f9b62bd7e67a9e67) (br 67 (br 195 (k 6 10 0x354bb3449532c689972330c919b661951af923a595f30c669f0cb9d9b661afc868db17c9554a32cf) (k 7 15 0xcb30ed668abc8f2d65291ebf2be57936cf37c23ae6418ce14a5d9a2cb23ca3578cb23c98b1b6b5f8672bd9e4eccb59da35ec98a1a68d4cbdc8ccf6fddc32ca35797732d7e67935465a31dd676ff5c3f86e459065d8ce2d631976db30d5e26d776792330ccf68d676ff1c6d9862bcdf9d9499895184e9c6bd4b578579966720c9f2ed7e30dbf97)) (k 7 13 0x9f37caf5aca8c8c4c54557b6ca795ecf2763d8cd4c53bb59be28c7b4ed230f647a869f0ce57b3c26cb3618a530d319199edfbb97748ccf2eedf149519b66facf3bdb9311b6619bf3bd381fc67bba7cc30bd6d986af37f2e5ac4fa8c7b59c4fa3c61afc3db3f0e77))))))
(br 111 (k 7 12 0x712da5f374cba3852d0e61e5d73abcc45bab266a76abd6c5b94b56e1b4f0b753e622da5dcaf69cc6af491314eeae19635556cd0b32fa92afa3c64524d1668a6adaafaa44895e55adcaba8ebdc66626651934549a2a9f37) (br 155 (k 7 15 0x15f53c6d861ad67b16eab32cfe278c3424ce18cb6abf6b45976bf1165d8849cc6b36c9b32c61aed6e9f1566d976658a12bea7cc5675babc244d12c66236cbb26d4236ca4ded6bb3966c70db5451957eae6951957ed653cdbbf95f465516596ecf) (k 5 10 0x5b434cb7b69ba6585bdb4dd32d9f3115f2af0d67d3c21a68d3d9f49276a2a626496e3359f19))))
(br 155
(br 150
(k 0 0 0x0)
(br 145 (br 111 (br 140 (k 3 6 0xb295f56d955aef745) (k 7 15 0x28abd2eca2acc8aade334d19088fd268a8d2bed589cb5caf30c68d149ccc6f61866baecd6515219d8d137531ad8b355adc2354217b6d3369205be16ee19375684afd688dd1891334c9b8a92a9c2466c8431d578499b396ed449496d5548facb49a28a6b33315b4d1616de17a66d26a2554a6cc672a9)) (br 99 (k 6 12 0x294c32445be428aa8b6d0b7a28b78aa737b17ba2a2a9cd7c2926e9ecbb32e1242516524dd618cba7d448f8fe67a9eaf91f2bd4f33931aca6d19) (br 93 (k 5 8 0x45484986688c3ab9b6b70b1354ab84915485a261b5c364529fca984aaebf) (br 69 (k 5 10 0x29ebf2aed3b26a18bd6a9214299632d935ed7eaf16b36eaea8a2b1f) (k 7 15 0x2a757196d5ad65ac7b26dbb66eaf931b6d596b1ed3b56cdb1b7ab212e19a24fab96b1b6b5d5d396acce5accbc990c57abe56cab6acdb67a3e5b0cf6193230c6197e66adf092ae90b455f7b356c9af62bc57c256b2654fab9fc359b673))))) (br 132 (k 7 12 0x6f98e31cbf43cec9da8e32cbb51ec613658ced8e2ed7b2bcc7a9aae54d8f4ed43a5a7cb1a9655e862deb198f3b52ea2c32de6386ededbe27c9b1be63deca4e44cbb1963b98bddbd63a1aae1ab47a5adc63936658c3a595f31ed6cf) (k 7 13 0x6b93b90a637b64d8714d57e2ab0dbcb79219dd0c525314d676afaa659561556864ed6b26a2eccb33d6ba1b0e43632c698d5ca9b02584dd2826fc567630cdfb1d44668a8b362aa6b02292aaa9ab59a3154667698d2c678db61a962aab0b454d9d8cf52ca5b0c6194a5ba9b3b6fa8345))))
(br 157
(br 143 (br 132 (k 7 15 0x4eafaa694d50d247d0a932c589aa5289a2ed26ba50d51a6a54bdaa62d2cce754d544bba9b7da486396f49c2af2ad17f32d5aa49436119a56945535492f856a9b492682b54d588ea44a2b49388ad1f57d33549da8a9d18df1a6b731d96575155352ad118d3354d658cd5369331155524950dfc29472987a4a9c6a215d5262aa0a54649339d5b96f58e862fc9731c29adda6dd) (br 162 (k 7 15 0x525192b4d116e196df2ed86524beb45192b6d230d412923ea326895b69de94130cdfd78df2dcc92965db0f42970976b9867b14b31d86a09a22547d344a16f868d25190ada4a332915a68da541de8b1986bb52cd337f5e34499296c350468942dfd0a94a0986093a4a25611f519285be13e44d25a2b329252d6f6896f618466d34952cd15cc5b692a5d556f187a4ae6b6d75bf23282aeac26f9a34d) (br 165 (k 5 8 0x16edd2c34d0a95792eb3899344c3638955bc5519) (br 168 (k 5 11 0x435496845255a4ada54d1861e92add15daa8df30d5d1749d186ad2f46f986cda4987255bb15) (k 7 13 0x6fe1c638d7699555a4349ab314d54116e9ad3d536fdeca7abea195fa08669bb855d461db6921866fdb69b6f1475cd6b584dfbd8df505a6638a4ac25b491a6adca7ac2a6cd45b9ae5fae743b794d50d7b34f0f210cd68b0eb595331d8661d955ac5796e6bb0c5ba629aa9aa9b7e2b630a565692b68fa52542689bb5d))))) (k 5 10 0x18e344c346531ab898d5d15a7b5cb68ababf458cab690abaa4a9edf))
(br 161
(k 7 14 0x19e5f8ab36d5e2d8fe60cbd15f572fd7636ebe17f7b0e3931a35769b5d4b12ecb96e15f4b36eae6ba8f4f0d75d8cf69aae53cb1aae66c2652a58cb645195268a8a8516136d1456b9ecbd16f6f109bdb76d59b65dd5c2aead1f4d13761266858c24bd976d16bb4cabb2ec38b761d5737612c5ada55d9aa7d2c1a6b761c9755d4d849ae54e9f15918d7115abd3caeadaa7d166b1f)
(br 143
(br 154 (k 6 12 0x2c6c31a2cd35c526aea7855cfee4b3b3158d4fa9c5455549b1d44b18a0abb572bb635bf1631cdf5bd965d9b651ca7abb53bd96d5fc6fd4ee745) (br 160 (k 5 8 0x1574654b153596dadab2265d14a396d1ba6cd44d3a9ad721) (br 152 (br 138 (k 4 7 0x14f17b58d57a4d4ca9abe6399d4d9a630d6f4b) (br 165 (k 5 9 0xb8b86cead36d292b8dd54d18631d5359d96312b4aeb9d336920c358992dac258737edb45) (br 145 (k 5 8 0x1492f6a9869d4dbe61d154f28b6f1bea79a226d6b36e1357) (br 181 (k 3 5 0x1536256f5a55f) (k 6 15 0x10968d7953cc309b32d2661b7c36e126f986bca9f6f09d334dd5554d2f74728e6bd4e124248b33f0e51d53bc865a4ccf2ddbe618bda6cdd32e9f630d153ef6212caaf261db5b5525365d9b757))))) (k 6 12 0xd70b726cd3bcac22ed6b52eaabac2432ebabe8dac889a3885babe65d752a296c39877f1348332d5a28e5fd77abd757358d672bb538c99b60cdb30cabaeab897bbbabe57e9f2319b6354e9345))))
(br 140 (k 5 8 0x94d5586b7d145be8b3106faa7455e663471479cace28ec8d1662d7) (br 152 (br 167 (k 4 4 0x4254b29696adc6fa975f) (k 7 15 0x16e6998f0930c439ae10f870bf2ed0e25b6657d5c96a72d76989c8c3ad90994d5d522ac96d6d4b5b8556b694d14a2d5d4b06ed7eb6cbaf339bb89cddc971065795b69977afd5c7f31c35956b7b7b7c23cb71365db1e122134956dae2b6b752c2dd53ad997454b42a68aaba9696db55f0dd9c996c5a9656cb69c57132e8a96b4dbf47)) (k 3 5 0x28eb3957a7a972d)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2.main
