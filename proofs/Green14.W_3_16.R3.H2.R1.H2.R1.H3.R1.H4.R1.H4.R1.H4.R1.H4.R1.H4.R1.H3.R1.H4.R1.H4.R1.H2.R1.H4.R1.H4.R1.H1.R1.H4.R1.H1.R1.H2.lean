import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x420040000002000000000000000000000, 0x209ffb2402080000000000000000000000) ∧
    ClosedState 115 238 (0x80000020040010000000000000000000000000, 0x48249ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x20040010000000000000000000000000, 0x8048249ffb2400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 111
(br 151
(br 128 (k 6 11 0x1ae9b98e8646a6b2121a9895329252c4a72998991e499ca499ce643270c12859a15acd344c12d52225d5e6bc64a284cdcd83939af1b) (br 93 (k 6 9 0x9320d331824a662a524694a428c84f99c5793abc1f5a24492a5f94f1d0be5f85e3466e53c24344c69a91a4851d4a5fa48e32d7) (br 88 (k 6 15 0x3f47f4752714990a5b5b46c8da3b334a42fc254b5434dd6f91a528ea36410cd3055a688c94a83468982669d43fa6a7ea4e8db7449d7e66966a9) (br 78 (k 6 10 0xa1b063196719152529ba6b96a5e848943192a4fd64cf432cbd848fd64953290cd4763228672a0a5333) (k 7 15 0x5153b2bc54a1c67282b389e319672705e425453768e9994721d2735d262fcbd324c12189a1bb27464fd2b86e99654af4c92fc5295ac1308cb374ad2fcd7358b5374c9304d72fcea32cb5324bf304ff2917a6e92a5296665942489321962fd27274d4fd4659224ca140c4ee32cd29582a7)))))
(br 145
(br 138 (k 6 12 0x3f9091964e9ab7490982ad28450962608a164db41fe869ad253d0a4a5a65d0cc65452993b44688fa60922579ae5dd9b19) (br 93 (k 7 14 0x934b4bd155436a29c921a4a329e85fc9e52af15327d5f3109324e9ba7aaf6892d2bc9ca7aa3d257f1d1929495260a94638a9a8493524bda3ade4a67e9bc241ba4aac4d13185518e6a468abd948d47632d7) (br 88 (br 148 (k 3 4 0x424d12b4dd) (br 158 (k 3 6 0x23a579af314e549) (k 7 15 0x15a6e9fca7b1693927cc93fa9a4c49e62a4a5a526734727284e5c98a5a9aa124de438d10962cc7664a195337a8e0c938954dc4997a5f29287849274d48d6b95357de42a59a488d1556136f25a9ca9290a13650c72f612488d12b59a6bd6c49d5e284d12b59a48a3b33))) (k 6 12 0x19719caf21d0717b3491a8ec9c49cae138c12fc8e4268e4392e6b8d72b646c9d47498ff290a910a569fa46a84818ca7224ea1a6ac92a66215e52aa652376129d))))
(br 157
(br 138 (br 140 (k 5 11 0x24f3315d5b0d2b28ae46a4c9cd1c669825edf4a3e6499a736f0fe538e63189d59946c729329) (k 7 15 0x4c501137aba4263947534a9d5d3741cff512aa52501b6a344d91b890a32468e4866e4deae83858b34c9244a5424fe55d3741c2c59a52a127f1c94755d4f41c659fc8e55d212443e9fcaa40d5327d36405094a51b431629ea929ca52526120a527cb15acfea16486593ec49fc6b2c49368a03351554dd4384982aca82908d137652225594ce0327)) (br 128 (k 5 9 0x9fce453acf214dc53a8f334c49bcb529166c78b358e7e29d7360cada4d434ce4327) (k 7 15 0x9ec7541292d11629e9fa53e6731162162a19273d63d474fe4e9aa63094b47ea6e93849d9689112dd3461329292245315043390e26caf8396793a4c659828999849e862656633607471363068accafab7ccd4e1aea727f4932d5b2b69fc9d4f94c64938954dcdd524a4ccd6252498a32a4a4f3353824d926086958b749ba9e9ade49fa6ed15265321)))
(br 169
(br 141 (k 6 15 0x94d1d774fd071364e52d5a4b52468e9fa0f4362441d47a1a3447507a1b12849fc58a0290a136d12e43a7e66a1283aa46ba1335) (k 7 15 0x31c404bb90a5226acd4c62a45457ca61226ca93f63b375bc4d62a86a42263214f50d13159d0da89fb1d99d5c1fb338ea529a9355462a84d1c54539a495e658d73365a436caabd0c26a7ecce4294a2a84cfc5447f4d6625793f26d354a61286898ace1cc9b5de87472874f8ec0ca7926ad94e2dacd5642c4c14dcc62a6ba1aa2931504c1345214de3b07))
(br 187
(br 163 (k 7 14 0x8b2d5672124b6369f865d0d8b9392d46e0e46d2741f066324e9fdcc8aa1a213434d5198d865d0e4e9f92d8382fd4234a3a9697a65c9ee673115988a1c652d4351b6692d2f63a1ce4e232cd2951d49c8623b2d55d492f4c7331965393a46d6249d374a493c6d1980acc4ce3a84a329f91983a8c324a130509538a2c652d4a666424752262a474a94a5094e91b4256303) (br 129 (k 2 3 0x13f46d57) (br 141 (k 2 3 0x6320d63) (br 131 (k 4 9 0x31acf4356d5753d3764cb3) (k 6 15 0x2fe2c5014566e5dd8d6f152a35cc939076724ed19475b06309cbd97613e3d5b9385dc9d7bb3d0c939275d8b353adf3f55d4f)))))
(br 193
(br 163 (k 6 11 0x8ca36cd424d749c2964e464d1669ae4dd2984a34939ae9f11966a526ba123764f4112984ac483a369b89ccde92465513357a334d765a0617694b465b1d) (br 129 (k 0 0 0x0) (br 141 (k 3 5 0x4dd6356d732ce93) (br 161 (k 3 7 0x1875ec6353d3728c4f) (k 6 15 0x5ec9d8b26d666387531947375bc20c5ecdeb393d9c2ce4ec7d6c20c6393d5c2cf1f4f15b53d67419374f56707)))))
(br 199
(br 163 (k 7 13 0x27d01244b14a51526a96a628682ce83334e5318cb34a50738db5c4a6370908b0fa969ccc593293b9a3617a6593e1998cb3b19314554d72db7264254cbc6aae7e89ca6dec8b04e4ca7e8629b154366727) (br 141 (k 4 7 0x24c6320cb368c5da92b7d8d03) (k 6 15 0xd753c31f56cb9764197f71d8b6fe7e1965ea5a8398c4f4fc3189f99436861fc3359843756639674f29d67c9849aed93b9c9d03)))
(br 205
(br 163 (k 7 13 0x4a4488d14d94a66a134309ca86cd8ca524c54f8a94353c59c663b3309acc56d53c2f6070935e2a8692d2f4cb8ecdc8c9ae86a5a5ed672ce3b071354659a4d53f4a61214db18e6a7d0d6d8e9434d5196bc6c8caae6597a10d50dcd2d2f4cb3997b4fd1d4988aa9a98a537b17a65a7e86594a12f4c727e6727) (br 67 (k 4 8 0x13f24e9320da358d0740ca3) (br 211 (k 2 2 0x11b2e727) (k 5 15 0x35926270ed3f18d7ba198eb1c9c59c1d1b40c9a9fa4fd9331e4e8d8b383a0657))))
(br 211 (k 7 13 0x196b3b1c9d6f59c49d66b3d3d57049a5b27c9b46b1cfc29d6759cdca340c207374cd0d4752d4d9334c52d54866c1d1b09cd059b3347632405314b499c666a7e8a15cd2d2f4cb142286e65e91965acc5997345a7e931016393e59cce4f47) (br 163 (br 142 (k 7 13 0x49997394f450da260cb486af64990db994da1c9c5b4fdb18a4c55394b509a1967370b6d24cb2f52d318a61965ed0d6d49ce65984896b435ad271b1672cd264c5196597aaba5b3329e8c8c145453b754da192d5b63703) (k 7 13 0x93c652925309127489274d903848bd6ba7c4a445c6662464d1405314b49bc559a4a46093959a7f1946e4e6b89346d4355d494dd0384d042cc934cd4321e4e20264c550d46d9a46dae2e6b1a872746e1365152beac6a1a52425034fc46a6b332faa1ac280a53278a93928654c24a1c9c2d686d78d93135e0eb1)) (br 67 (k 5 14 0x29e4e8ccfc4f31c938fd1fce61d9761cc9ebda4c24e7e27af663c6da320c63a7f6340ca3) (k 7 15 0x5998e9fa376324ca368cd1d0d0320eb1ab68d97b1659f8c62baf74327f632ce4eab8d710d6328cb315e6fbf17320cc9ae6b32022ed7b1d89e20f6531d0c59d8e4eb7a368180ae93d59772725cc75bcb7c1e7e1cc8ea0c6598d930e611b1657a8c524cb3fadeb39b93740eae6f))))))))))))
(br 107
(br 126
(br 108 (k 6 11 0xaf4fc5061297a7727272a8cb52b27e23cbf27d3fa393fb58bd5065f1b25a9aa7a6e8d1a08a1205419c8d1a8c5ca0ac2a49225e891294955cca42e67e52ad319) (k 7 12 0x236b92d4cb31c5c9a251c44ae444b4484907a39bb6597893cbd171a22857347479471425cb45095f95e45d39097c75a25aa72994644751397a6f09a8aec0815d95e65b7519509224c9194c5a33d121204914c49329cbb5c85aabc4c48344972bd32e1329))
(br 77
(k 5 10 0xa394ec707b6392e339324794f1b18ead1628c93307)
(br 140
(br 131 (k 4 6 0x99224a12e53d139a3a7715) (k 7 15 0x2464e68e203394f4bb8b8bbaba8c319154a572b694ead1160b5364a39fa3abb228992b53a176a323d0e2ecd98485d91f0136642242992428f93cbc0a550d1cbd59576538852856511a2e4814291ebd8094f24ea7c8c4e693478a8bd2b6521cd3f31c5c98e8514a8a99c43692ba906a310e90a3db31b0d929d15ab8ce8b8e655d2f8d88f27e4e27d8e2ee98a2b6f1122a9ad5ecb))
(br 70
(br 131 (k 3 4 0x891e5470bf5d926d1) (br 101 (k 4 8 0x264a119c7331c2ba2aaf4c529) (br 86 (k 3 5 0x2bc24994a4d1) (br 141 (k 5 10 0x295762850d5f96a5eb644894984ac45d97e5a97b014a4265b225d7680a52d1) (br 151 (k 5 15 0x12eabaecaf1135152b45d0d4a67e57adeaba8c519ec51a15270975d99a99) (k 4 5 0x2eccd17e4066a2fcb52de5faee86a3))))))
(br 147
(br 42 (k 5 11 0xd9a68f64288f2171e4a6432f0dd849721765a97ed94267268a531b1b28a92653b2c68a4307) (br 28 (k 5 11 0xbf29e1fa7e9797e8516a668a6ae4bb3349d978a18da6431a9e97a7e1f97ead0b957b2c8aa7b07) (br 21 (k 6 11 0xd929e4f95e9919c5f9ed2f0e6ad32d071475cd63286b1dbc8648ca52b83320f2f2fd7615a65d0c8315a65c4d4e63) (br 14 (k 5 11 0x1424845cd349d97a64426368523ca3aa2449264e94e1b62a16b4346e52ad17231b2c8aa7b07) (br 7 (k 5 10 0xd91269da5e992b50732c126b9a272f4c92f2fc9f5688b478bb8399663) (k 7 13 0x2eccd0d942c6c6713e5f9ec4ccbc2fc86298e619cbb1bcbf49ab44f95ecb2a28aa7b070c72d4cd2ec535765c96a66cbd323647713e8519c7b26e8f8d8b1454930de5faeca7569964f5158398c41c86658660ce6b56d472ee46334bb41cad32d2623697a647b32e264fc9f19c7b2fc45a3c5d91647a372f14e5dab4cb22a9ec1cc601))))))
(br 168 (k 5 9 0x15717a5acfc4fd4637ade4fc85978bf56a0ebb109406724fd57979964860f35) (br 154 (br 35 (k 5 9 0x55c51a0f3f196c725f1b0b15f8be37aec334bb4e54617b3f1bcbf8da5e4853d8399655) (br 28 (k 6 10 0xa72129ca3665c54659424c9a2d92133d4a4a3a7a80aae4bd3917b1b2b5079f8de18e83cfd57a78a32b57e63) (br 21 (k 6 11 0x4f458c55290bf6c8d91d67a94a0212c275889fa8d1b31cae632369f98eabd1caba72839392b5079f8de18d7e5797b55d474065ebb12fa18663992f41a26a7) (br 14 (k 6 11 0x115515414248a9973148529143519165daae6388ba7c94cfe3651c9fb653d4065e28d0131d96455474f60e63) (k 7 11 0x4c4adb64344d929e368bd1c9f9498da9a9c92183997151435352b454cb84a633d4a4a3a2e9baae1625a99aa341e7e32d07638d14849cb644b93e9fc55298d850866668fc4f25e8397c6f20e5895abf5d98c20e4cd6d7641c7b32e2a176ae924999ea522531b0cd2d5464bcfc808ae53b1c9789e2f8de5faecc60f))))) (k 7 13 0x11753c478ce45afe5fa9f5728e55c9727f1e3794e55efe26e22a9a658cb4f8df4741ede197475be9f1b049ae4b533546334754bcfc404b191aa68ba0e48d3f45c68963075f828c5d91a0f3f2f8de20294c855d5152d0992b64291a2e83cfe5ebb))))))))
(br 99
(br 126
(k 7 14 0x324990a13464684a5628f234ae328d941584c12848da12a0b44a397f199385fc4c3fabc4aa962ed904164561525196c95b2924283a12304d989b06418d930566a70fa3254a49e12439134248741d3e242a142446a4e83b44d95faec848a14a55e2bca3265a244c2fcd239c255ab1)
(br 131
(k 6 11 0x1271429892ac92729895ac1192264c99aa4ed10b39dc64142c9a98cd49ee6599315145f92d9fcee66a708e95ea1245158c88318d7348ca329c9dccd929d10d2b59a3449557ac448d176694abb)
(br 101
(k 7 14 0x4399b515ec29531474cd9cafeb0a371909f89a769899b352663190614ad9b196615e4394ad91b230a621fc8d4748350a744fa37019189f48eee19a439fc44cfebbdbc3f226b9a46af2fca7b588ed3d6f0fc6cafc9fa3c9c274a718ea213ed91429d29e4e364d19acdc2bca56c93a8094f17)
(br 141 (br 140 (k 5 11 0x2fc9f51489cfccd28f6755c9faaf771093368f4f0bb8499b232265998927d8f53d3f91aef27) (br 154 (k 4 6 0xa4946a113e5f8f6d124268ab4dd) (br 147 (br 139 (k 1 1 0x123) (br 145 (k 4 7 0x999ea5b0127f294e509) (k 5 15 0x56c0cc635ccb33f973218d6add3cc7a26b1d1c89ad73f28e89afc9f60d77))) (k 5 11 0x454d921289a9e2793e2147b5fa2ecba6c142ad1ee1254e267f22f89)))) (br 96 (k 7 13 0x1134743b97eaf2f66c8bf53853e72b0d46029b09fa669b59d5753ea389089b64a7405376d1325b4bf1955537489b457b6ca5258a3445441967613d94748ca61ba86b653129cb115eb1b062bd634196689d86d60a18094e9b474a516b4cc5350962af9c8c9142529365fb64a72c6af270b34e5b294a0214a7b53852936d913f9990689a9eaf19) (k 7 15 0x89962ac976d1133010ee49c8d26d4309049d371f941c8a852d8089d84884aae3d9fc634d48d5885395a365375117b45d37891b258a428d17f1ecfe24659dac531b27b9f947a793e26d5f271452be02a49014a4c96ecd422ea7405423b95f194cce41bb3514256c6672a3))))))
(br 95
(br 108
(br 139 (k 6 8 0x3d9cc7f11e65a1d8b14649d033985dbf4cb43c4c4554644d6d7e8b14058265abc2c64689a064fd032ecae304cbc58cb3f55eb9) (br 147 (br 141 (k 6 10 0x11324489d1d8348d2f16651491424b997b062e50132e4658d8344e8fa116689a065d8a394e7313c672ecdbb7) (k 6 15 0x2e4af0808e627a0647086552347f4886d1053340c379fd361752d1942e8cb335c8b944d5ec109f5c90e818872e4fe57b2cb58931676b8c93f898c15353fa384fe8b194e5094a646fd)) (k 6 13 0x4bd13109978cbbba768707b32d3b3065ea722684a761129198257c4cb914681c253b97d5c97d9c8d92b97ace659093b90f4f172438518bb43933398875cc4e5ea78519772f849094da7747)))
(br 101 (br 139 (k 4 8 0x13a54a8689c9c8aa02a340caf) (br 131 (k 4 7 0x9995357a3693c546495290a74a7) (k 6 15 0xee81af68769c80a477727cbb93f3b0773993e113db9cd7b18c9f9392721aae8da064055e55d472f157518998ff7b18c4327cbeaa2bd9ce4f47))) (br 104 (k 7 12 0x524b925457c065ea1a3c4ee4e45493aeeae5851b2f2b1966a6c9e8e15f012ee5e40454c562ec112fa38bb456ae172bb4062ea312d24c6692aa12bd762371d266abced278a9630712a6091e51933504449832f10e2864f471825cc5c5c95f075d962fd) (br 100 (br 131 (k 6 9 0x29d152422ee2a51e67311764e94ecd0bb90f575d95e486371d1664f93f2ce5e4f6d7271314352399a4f3b) (k 7 14 0x8cbf43f6ee87183671191fc9b6083d9832f7ea9c46ea6b5a760cda8aec2a62651cf48495140ca989a773397d5c27515ab8ceb390f4f119609358d9fa23699c644e6265c93d84a8afd267432a47f53e5f47044cc45da528a913192530d6088ea147b3063651cb1232aaccd292321961294cf5fb2718d5e53d5458f40caf5d8c15884997681b051b53a2b17)) (k 7 15 0x4e48aaa3490ad60a046918291176528ea8a91a11abb274a711b151768aa94bd508d229d151d49d48c6408b4292681942c12b54e18283946631546086a2f9fd350852bd033a8d3195d87d2b483a629ca04bd8aae40f71b28cad508d240c244eaa4524a99782964e8c93646952c19c89ba689b183192a5278d88d2a546273274655b01)))))
(br 89 (k 4 6 0x13c9723c609927f27c4ba4f07) (br 87 (br 101 (br 131 (k 4 8 0x50ccd210a98ef195b53599a4f15) (k 7 15 0x286899fc4f0ec3f9dd7b5bd030772c6a7a869fb78159069f1dcfe15c7b2351d0f6b6a2a9f9996721a072332e99ddc99b2e63c6b15c9e1d880ccc7f3bb6e1faa6ccc571fc334fcec50a8298933286329091949c7f9489695357286b9a2691c9c21a5c876c87f46491c9c9721e032f2c62669f59c999dd0391a764a65f3726217bd59ac91a4e8c9524683648c5f6f6c8a98a8939536f1ae0317)) (br 131 (k 6 14 0x505174be86c1ae63f5192a52791b444dd6168b044191ecd09f91a5edd15193a8a1dc9f24e47331435ce7e99c553d) (br 126 (k 6 15 0x6ca7a94c8c4ad555251922487649724a97a4649090f512333d68923465b32f13d918c94e4b9525414c4aead6a9a7b094ad214a51d97cdc345414e4a1464b2ae5b2284c1474d9256a317) (k 7 12 0x3345c9122a5a26c99a0da919ba449fd1910e374bd285926caa48d47cbc265926ea143b90659e860ee83c1ae649a064f5192e48e93ed19189eaaf23bb9372475729a0ca4264c9ca9226809b25c9a3192365e44c89a02d1324cd1433f9434551a45552dd2e62ec1)))) (br 131 (k 6 13 0x4551913f594c5724bc47dbe3a52b2464b0424f2f5be3a2c43fa4f2d55c9791e4ba4d72d11724bc439fc5f539234b9192ee8ca4e43a347f47b341fe2a49d334f89f53b2c9b) (k 7 15 0x931f52d1dc3ba3c6697228d0ed12f45eb745c94ad91ba1dca1688b96ca7c54c8744d2740c9f6c8d94993a0a94bc9f23e4e9728e02cb26c3f48f265b229582142a8a426ca648f3059227e4665ec146c99132ad6694340c218c6b98e681cbc7f2873f23ed6206cd11ec91725290ed98b90346cc7a8e438cda8e7321ccd2126693c3f26689a067f22627a0697978a533487478874fc9d96a7))))))))
  · exact (br 148
(br 111
(br 132 (br 110 (br 137 (k 2 2 0x49cc5) (br 161 (k 3 6 0x15e9dadd274dd47) (br 169 (k 4 8 0x2bd1f4ec57a778759ca74dd47) (k 6 15 0x344538e2579a2658aa2f8515c94aa30a55190c530c529ccb519cc2f4af518c2952a38f9968319614a5166ca95183ba1ca52bd2783)))) (k 7 12 0xa9539073d04e97aa7989f49fa9a29a5e9966213b313e907250af538af4185b9a6a781c348687198a4acb0b2d369e5fa562f4bb275750f69f94b5db09614fd2b92a1ab90b7498559fcaf2a48d4e94d64438cf48d58976d120640d5314ebb8d19ba4e8da8f5b3da864353f36a9ec5)) (k 7 15 0xcb46452d3f5355d81a930d048a253f4c4c18ca4217e629bb4932e1a32e372724a594cb4ed4f4c63290a3e466364951b4fe0686ae417e689bb2760434e4ecb2e5038690d90a3e8da9469a66575334ee7e18d408d3aec9c93cc61a4ed2753d0d7ea4a1bb4f13f305032790a3ea29252942de6299c353b81abc60b0ebb8a71dd61b3852662cf903275a50333e40ccd398693114e5fb063313))
(br 95
(br 91 (k 6 13 0x61a9ea2a125c9032fd34214a9878c354e365355d2c2a6b4aa1c344ea9b2510d4390c498fe8d97e0640d434664f311311064e4c49640cbe3e9462557f4961216c48a1a479fc58aa46761accc1) (br 147 (k 7 15 0x13f1246c8d42361a3fd353914d9893952912cb14a56c656594c21d312949f2259637974579b25e99c32e327113f579523f91606c354e5967b1b265a668c9315354959e1e89a0690a1422e6229ba922d674a972629a21b33f8ca8b1b0899f4238fe469269106b312961aa284894b0d90b0443e7a43cb1629723063284a421834912290982a72e61a534b13054350606fd) (br 163 (k 5 10 0x8cb0c7e9b22e57a8fc254523e86a33312674f233131099998743) (br 83 (k 6 14 0x1124688d315262e4ae0361aa733f232cbcc4de1262da3e3bb0d1303d46a7239912af2e4f6a3294a8a861092461a9292b3f4c5523893144d778cb2c54b0451a8a56586434b949612fd) (br 179 (k 7 15 0xa29453baeec32e42a47f519fa658c31ecce18649abc0f09206a1a333b2328dd3c57881a36676197227109465468d86d294897e996608dc6197232c7b27c938490350d1932e76a791c24e125c95c8d9454254f7e99687) (br 187 (br 51 (k 4 5 0x2ecab1ecc323240dfa30d1e87) (k 7 15 0xbf0906d2ce12559cc87976a51963d8964cd56af2b649a3ec344c62a322ed1e30d037e99687176818a544ede2ee7e21e1e1711f2ec4b5798623ccb4389c848fd52a2628c4b5791f61861bf4cb438dc898e65295e6188f32d5b439038f91c52a3298a9e898fd32d0e57)) (k 4 6 0x13b4651323290c6c8c9528f29efd)))))))
(br 91
(br 93 (br 96 (k 0 0 0x0) (br 110 (k 5 15 0x5ed4ca64187d49a66518a349d0e2bd870915e58a92fd0cb84c94a2c84519871f24f1b) (k 4 7 0xaf5143461221986578db31))) (br 105 (k 5 8 0x1734d32ca72d2a58a7938932c4a7849278ca4b310cb538b153cfe8f97ab3) (br 97 (br 129 (k 6 14 0x1275140ee93a930d4954e659a331027a1c771ec2b27d2229cb60eea733849e1a7ea44fe3c8fd54acc3e92ac1) (br 141 (k 5 10 0x28e568ca4c8c94e5b2422cd4d306b293a8a98d242d9454c4fecfadf1f1bacb) (k 6 15 0x53449aca2da765a9970d0b186bf486c84849fa92a42af13a5392157d2c24d3b2bd4918321a5a8d1f0b33064f190219462d93c8ca574b184245664fc9c6092aa94982ddec9f428b31ed9632d5f0f))) (k 6 13 0x24f4d0a7346064190f46c7f49cc498a124313181a365f2121223da9c8b0aa9092a939389649c7f4c6762f88b2367f4388b16d72b310e2751f43d5edd))))
(br 135
(br 101 (k 7 12 0x9d3153715c4e966d1af6619563149315d3f270e64893e7709f938ae3bace9b9fc8c93798a76a28ab30e4e4351989886a4ab31eca8a42dd24e9bcc6122743552a9c3166ebb92144e4e06ca330d4e4dd270f6258aea74e9a2af) (br 89 (k 6 11 0x57b5e2fa1d3751d270871ec9f6c95e3fa3c578994ecfd6ca062593ea70fe449263044adb2990c127a4d0353849cfd466e6d90fc3fa4d1e14e3fa1d1357b0c77) (br 87 (k 6 13 0x4dd2713251952a714ecbaee9b8f693a3cd131423293a2690a6458bf4a5a06a35389faa695a96a74dd7749d1e3f48914ea36286b68b0c8b) (br 85 (k 3 5 0x5392ad92148f) (br 83 (br 94 (k 0 0 0x0) (br 59 (k 0 0 0x0) (k 7 15 0x2329db0c49dfa469ba256c39d8c43158630677b9212a2a6289a4e27e45a8cfd9de747e98a306778163c18251952c349d9454d869385198254a4ec349d245195249cfd6984fd86c7a8c7b306764d07e9a69398a54cf4469949dcad1961b64619fb03))) (k 4 8 0x1726ca3c6e972689274dcdd594d13651ec3))))))
(br 87 (br 101 (k 7 15 0x2458a3f8c534d0e3146998b254f66e274bb3164e314dd4c54f090d95491a3f9766290e1b2bdd6c571b3331fcc52ee4e4e4d14f66e44d31146c315c7b21c61961aca26c88b298e149ca4f3d53c348490951606a590f1f04e98a5d9a3274dc69a4ea786a3f21053cee7e29c2ea7c572acc3133acb368744e4f19) (br 105 (k 7 14 0x5991c89a3d4f29a9f95b4fd724252140d135989968d9c849fa90a3e81a1b770d1316129ca428fa0689cdc515092e9094c90947d1944c5724d1e46531545335152147d134254b4e546a703dacc90cfd1f27) (br 97 (k 7 15 0x11e98a773f14e449ba688875551e24cb160c9c4fd8a6e9a24f4dd3451e374b34cc246e86eb147d23c9e8cac2a56a710eb386bf44fc8f53531374b384c9450c60c9c9cb161a21aa7375497ec84a5c7c629257ea1243509599a303053a3e4eb48dd28cd13161292c4caca4a436763164e49dfb19) (k 6 13 0x14a2c54186a4a90a3e81a32fd0d9599a29910e93a428fa268c8a949d268f226499bac12268c8a9479217e982a7)))) (br 143 (k 6 10 0x5bc7f0a330c59a7e1227d3946e268caec5454e629fb030a784a428cb2c44e6ea398630d4e226a74dd1ed3) (br 105 (k 4 6 0x44d0946d3b40c4390929526cb) (k 7 15 0x98a677350d031831346c892868994b194843f87f3b91213e322d9191e4ce18252c65fa908991ec9323ccb84a268d90d3f606c31197e846db249a06912a532465216091e11698a7b0d40d1346c890bd278371948596b32423f52143513465b22d8ee3f606336b5a1d96bb))))))))
(br 111
(br 143 (k 5 11 0xa4c0c55d471a2b7a2aa624ac55ca6f094cc2e268d14a2ae5375352584bf499adf19) (br 88 (k 5 11 0x53c7725443b44bfa8925a398b092729ea1292c4d1b) (br 98 (k 6 15 0x1415cc351b1774d573192869bb16a98aca830d1cca2ae58b54d1bb297755d37b7937ad88724c9f2ecbfa3c244f54d345214261aa2a37272ae4faee93a6f13) (k 6 12 0x3f5092134746c5797319212424fd4e68e8d91b8cd942fe8f6f44c147b2997454dd5384a33511394e89153d59336365153f869fa92cf4334b9c5ade55466d24d15a466c85418692581a3733))))
(br 95 (br 134 (k 6 10 0xc32bd4944ca6895186cb52513b2b64a524e60a625dd095d909629315244d615634724e66a8a8c8b4d352159d2546612a0ccca094da48a32ed96524d14c6273d) (k 7 15 0xb14d6268fa0f39504336661225299b2718b592af13b78892ed3547d7229f334fd39a986c98a5dc9cb93342f541428b34f8dc642e64e8dcc4a08bba2a6a1766cdbca39b34598a3628abb47c8dac5a25053528e5bd151b628b2adac1abe5edbd8b46d358cc2429b0930d3144ede4c513a98a32dcb896eaea8eaba9aacc24c12af13a2c94628cd426de7e8bb2c5722dea6a28bb314d954e0e4c5452de3721)) (br 97 (k 6 13 0x40d1927a92a629b8a0cf45cd4f3364f5b8689ba4ec52c4d98498b8ca0626f093f5198fabd1b12746d032076f62aa2206a6b168e425214351b588a0c35194967a424fd4663eb7) (br 91 (k 7 14 0x464bd4944ce4e219168da06c551c8ca6657a4b3d21a516428491b5ca629320e81c7c32d0386a364aca3a3e3452bbda365f6cc435073751f99d3c8da1b2723e81a6693a368784890aba93d6d3d4cc53ea299c251f21a479569bc1c62c0c86c655e4359abb) (br 131 (k 6 11 0x99c254f4c498dbc4f89e218b681c9c49e72a0a928ca4292921232535258499b3317bad9b22e3495554d99a7b2786951594af147536137b9b855abccd15edebb) (k 7 14 0x3ba9e659a2b7c2513212a7bf51928ac5ccc84a8a9394f21b19629124650d9e899c348953d0924e43c65b2425198f953434bd8a28197b370dccb19658c9c2897a7724a988994cd3f49e1281a3223d25264cb86a1c7e8ba448a1225824c91e17433a648f5c88f265a23f58aab2f66689e588b19388f43a4d76af)))))))
  · exact (br 154
(br 148
(br 126 (k 7 14 0xa4a7a6ec9d3f1715869e958b3225510cb4da494b564b16e93f276893767b0f1869dc945172228b1b546923e9ba1669fad27d3767a92c7c9ea4b23112a88b92b3712c6f2b093b92c0d210af58838d4487a8f716464a3ea42242489f67b09) (br 140 (k 6 11 0x87a7b4747c9f93f4c61e27b3117f458fc6c47d478dadc9e93148d15ce93146f6248d1546d324f55d59d0fba931b0b7c98a469e8df9fa8f4328e87a7f25) (br 138 (k 7 14 0x2eac0a4432cbd5f55d1329d48ae571302d893a4697ac691b4489d58ae2a8d2450d1b09a44dd41a8b244a157a2241d194494e91b31063b7d271bf0fce98a322cb5cc62b6349a694daeb44a1a362e5594ca72dd) (br 132 (br 146 (k 5 9 0x4dd0f51d3f09d2352238e44be986b489d28dc487a7e9bcc42e53a1c51a62ac53d) (k 7 15 0x10f0d14f491b1438962351a25398a49ceb7c4c5696fadc4c73a1c5814858a5c9a31b1474dd0b431be9897aa18e3b128e68856e7a46b4451e7ac697b3148dbe2f59637d37a1dd45ca640cb38e745919662aaa7a13acb5cda34d0cea74715754dbc98a5f54d53eab39)) (k 7 13 0x3e9530f30628f7560cbf0a681d2e1f310df98c8cb8a0637d0f33f1f98c6c30d3187a46266a9c3e061870f9bd64262a69bb470a681d2d5387a4658d51187034e63e57d1f48dbf134ecbe9ba65a6ea18dd48c551ac6ea05be27a6eb2cdf878a996f1f37d3f5646ed163721)))))
(br 143 (k 6 13 0x157292a0a32df53466a773917e66d1466a8a9bc0d1341d31067e62b1d4d8b4de0689c942ec4fd8eb3ce4d989a0efd) (br 131 (k 7 13 0x23721465250465738b5f9be426a68d9094958f3313b334bf49d314ea242b254cdd53a88fd4955346d7e5996e564bf24a90ccd8e9eac45eb02a49092e57923365ccaa29ea6212b506a30921293bf5215953d9b977335814f5274c636bb09baa2df2fe12929532e6329e8a9c2519a79379d858ae53746e4ec5) (br 111 (br 138 (k 6 10 0x29eb75dd272928ca7a6ea4e2825eae4d1226ddd3b1cbb8aed3d8e4f67eabd4c5253f4264f1b089d2521424a29e93d33a8737) (k 6 15 0x2cb272e57754d3d4dd8a8dc853340c2bd135d98a9ec644e626fd18e93a6e2e4732752754d1b4dd8a4dcc5516a309)) (k 6 11 0x1571dc334c38dd9c6c91b8a92546d455da66c718eaf27262cc746e1232cc73f4b7908c72b35718f5fc58ae268afe92a0a131b8ac9c899fa618a6a8715494fd46d095b9092aea1a371544d8f37)))))
(br 157
(br 148
(br 111
(br 140 (k 6 11 0xc128e44d4b98a747d36260860d973a52d13c9a86b0a4abd24a9f9825d513bb8acc553f3053eb2892c55754fcc1a0df4594f646a8252d419fa46fd282a3a633d) (br 126 (k 5 8 0x15b1125ca9458ab29eb744fd236294b565216e8b1928dd2c4a59ec242964703) (br 144 (k 4 7 0x17d454bd0858a9829cac2dd0d61ae1f3d) (br 146 (k 6 12 0x585412629f9316e846afd6717abed662a91d7c5062ad32d2b1a72a2a7b43115afa7e91c0d1f0a7af9a6a195fbb95fb398f13) (k 7 12 0x14b9898a9d28e52d4e4998add18abd1136ead252a7f7d5d4ce94b59ec217b3148cada1ec5ba99f374c79cd74a8a874514a5acb750e626ecf4a18b1a390244e622ea42932b92a2a9902a0b157a3151a564acac493d9d136e8556a218f37af8b934579939837515157eeaace4ebb15)))))
(br 135 (br 126 (k 7 13 0x14749c58a7abf8dd305463393d21d3ea713d53a4eaf0b329cb9a590d2e6ea304a7366b256cb33767a4f562c70a8962dd5a4c161adc2e6b2224c5588b79eb4c1ad4a6194630cb9a3aee9b8c30f29f9384fa95273b8fe1ccc328d595796ecb) (k 7 15 0x112485368992744d7f0d21add17e6ecf45dc372bd6334ca34f9275dcbf2df46c7a7e464dd18a5fa325ba8ebba4f0d14b86a433d27aa5d76c232e8cd84b095f274dd77121b0adf2651d272dd3724249cc18690d8cd86ea4fc2de1a6ed86fecb)) (br 143 (k 6 10 0x4e5250fe519315553db0afe5f4dd51465d767252cc74fcc534e4a242a5d84dd297251bb3d7ec24305517eac319) (br 95 (k 6 14 0x232c12be162a5b2f0940d0d929458caa249539545824cc8697a92c652142515545973f2dc4fd234849194b0d455969c832ec2a1a730d484aea47034558327) (br 99 (br 137 (k 2 3 0x27e8747) (br 140 (k 4 6 0x2167e93bf54314b9fa7b25) (k 7 15 0x27ea7aa2a1a4e91ce4852dc9396ea1b049e9725884f4a3538a361305412c4b9868a0c353d91bf48490952cd39f9092154b9bc947e8fd34c1ec997e9b26096f2753c7ead66ccde1b212dea58b152e7e52e6e5b9592dea34854f49e863750d1a6a8cfe7315))) (k 7 13 0x6e9195393efd50c2c61a8aa32c127e424fe2828ac84c326686a328aa1d5e4cc8b2127f2429ea96af4fb2c2bd96d31194564e52c92c0c305093fa328aa0627d0357c9d864552769893b0ccb1a777a3a9eb7))))))
(br 111 (br 73 (k 5 8 0x5dd872dd4719c83a128aacaa0962ab23e81a2745) (br 85 (k 5 8 0x66c65033f5091724deca49d373d86b226ee49c7fa093f1524e549fa83a06b1) (br 101 (k 4 6 0x4fc9f1773ba8f6f2268fd14628af8aa3f37) (br 81 (k 7 13 0x2e5454dc9b9dc9bc1c44962c70fc0d6471fe6ec3aee3ba0e63a7c4553322b213f50918a58b170347d721724899b153f50947e6ea28b163adc4851347c7634f8344ca247e8a266a2ae6b20865f4cc28c7c776395287) (k 7 13 0x50ae452972a2a7c938ce2e4cd5ba2ca29454f89fc5a1c23f37205453d9724f4b1275334f88b43abc1ecb718c6b5c9034868abf09d2c4a14593347cfd465130be4316c5f98d0e18d6e4fb1c1ed3e5f98e73))))) (br 99 (k 7 14 0x1070fd8ca62928c190a722b2fd496124fe2683b6453e0f3324e849fa4ce0e89ac45b93eafa4a2ae99d7c99a7c60a66bfa394d51e9e119b78fe60ce4a8d34b6c967e5acb750e4f1515157cb74962a988b3add2557e124255183889ce5514953d7e9392ce9ebf6331f) (k 7 15 0x18a9ec9c26e7f93b0c2dcc12cedd8663649e43b2e4eaf53d3f2de9fa665bc7c4ccaf5ca1a9baae57caf93c1caba4a4ccaf659824354d40c675ac315174321abba12cb316854e429b494661aa2b064e49c2ae931fc89366665898a9ea8f0d0b199933a3ae60e4fd6f5163ebf))))
(br 160
(br 145
(br 111
(br 102 (k 5 10 0x142938cccd21495091728498e508ab2bd272dd3d6ec545ca3298a4a8ac7c53d2b5c942b1) (br 132 (k 6 14 0x11531424e2a948c546457d0c94a4c62aa706a309d534b92f50d2862a5363e4365246d0d4a58abf1558aaa255d8b59165628bd24d4da8a532114d5c94262a62b1) (k 7 15 0xfd5baae9ba0e8193740d1fa2abc3762aa6a528ca1a3750d2f6b2496da21b59b18c547e8ab914950d8e53f169b88d5b4bd5663231d379e93d94a721baa6a7b15908c77e9373f60e162acc5424cb148ab252cf5394a6372721a9e929baab258a4b31)))
(br 99
(k 7 15 0x8da431941d31434fd4949fa9e53e6e3054d17e5ec6e4e28f4f4fc5fc9d254ec544e50746d3f4eccc4293f5797b290fd4550742883a145b1a69228d3f2fc8f1565fa7cb75085f27d3f23cdd5eaec28c43adcab5085cc5531494fd41d0a1570757ac450d393f5258ca4229a4cc9d258aa120dd90a728cc9d094c52583b6498976b39621ba2c6aa4cc25459ca522de9a609094c60e9282deaf4f4962b1f)
(br 131 (k 7 15 0x1727f24e5ca7cac9469e9b2af47cb3a564369ec78a7c249e16f46d270949cb94acab47a3e14309494b94c498a4e92c6c40e1298c353e27b0d12543a429e92b55cdc95a0649dbd5ebb07f998c557a068f8b795e81a66a8a3f094c48dc9d76b70c546ca12e4a6c3612172a9ccd5746ca3a366cc24536669ec352598847dbc90962b946e4ebf) (br 95 (br 143 (k 5 10 0x262a9a8b57304aba1266ce54d4a51516660a2b25) (br 147 (br 126 (k 4 10 0x176948e3194f4cb5b52142503) (br 132 (k 4 8 0x206b732d19284c54c465b4f6d) (br 144 (k 2 3 0x11930539) (k 6 15 0x14305898ab7b7d5d4d2338b3054519660a33294e5310a6a14cb284bd8a9625358a6c97b3667a9c8bd3645ec665298c6c6ca5303)))) (k 4 6 0x12524a6590f6722ab2a66a8d5c7ea2a8da1347))) (k 6 12 0x4ad876f2368ca7b2717661a3c9386ec9d095d92751d869f2ae454fd1770946e4f4f26684a068a85dc651540c5b5493451990ab29eb2e4eaf08765cfcaba9a424cd9c9099494f8a94527ccb4564b1f)))))
(br 97
(k 7 13 0x21281a373f53cb70b9314dd84a0616698a1e322926cc6d4332cc18a8cb305393f643272ca53692594cb8692781cdc86949515032bca7b2e9a212cbb0961608a732cd9526365a49f96660c6432caf5396249a9f0d0bf2c566c57e8af32c5fc0c8199657ea47d2e4819b2a4abea6cc54592c3ca28afa8ab734cc729e366c49e9ba5cd35611bacb30ab0ce612305618c8a2a347d2629d5f4dd4f64b1f)
(br 91
(br 147 (k 7 15 0x4c54d45498a2aa6f14579153750e4c7a36522b71182989ba5962b6b121b1b2669a6681903558b334d4347d03b5efc989826e94d42491524af8a915304dd18e5faced7b322a7ea32b8a9290a07a72be454b330526245523ea878f15da6a32989826ea2b8314d376128c9192fe2a2057390ddc2874932e2b47) (k 6 15 0x11f43c87a3286ae499881a92579974b4ac86a2b3387a9e2c30f4ad03a39254366e63569297198fcc487a8e5d6324857257d14242cb2c3039ba8e5f98e29b314f4c529690a7add8f931314a3ace1f09))
(br 85
(br 147 (br 163 (k 3 4 0x1fabf2c53d) (k 7 15 0x9ea43632cd7350d0313d486c649915b991599a075f2e6819734cd03aff2c48567b196799a06a1efc3f4c1485155fa1e6393350dbfb321e305155f9764cd43639bf9b21e639bf8f18e5997e465bf83196375fa60a3777)) (k 5 8 0x13151d6753cb3a9eaf14eb395e598a751d970f2625997737212c7))
(br 163 (br 73 (k 4 7 0xa721d2729e3f64ebf34c1fabf93aec93a12df) (br 61 (k 4 5 0xa1cc48ca067ec9c6ca3eb9a0709) (br 55 (k 5 8 0x24b3149c81c24b90fd84972a7939939259899687) (k 7 13 0x127305311be8797e614bf58927425314fdaca291f8492598d4c3f61293a62207094c459c9d3e1b262425314681e58881c24b924e40e125c9321b4f8a1cc509a989c183159397550d2598903848cc37d393f6123764e988c12cc40e1298a4e1b2625ca1233167528da609ba59dad3e3f12550e623651f40e122c54b9395c3052550e62454fd938d947d7340e1263)))) (br 79 (br 181 (k 4 7 0x10f46d4324b1f40d371038493798a8b53) (br 187 (k 5 8 0x14d5d5612431b212a2bf543494a2ac64f66240e1353) (k 7 15 0x8da07272bcb9207095154f23e47d8e9b93946cdf9398c4de62c5ac6a28df34d03939ec206bf34d0f2bcdf93b2e37d4e9318eb194e9b9038494f37d3798d4c47d0384967a2a623f4df4e51b93e6c6397e8f91f4de62b1a9e4551b40e4f8f0c78face6fa9e23f092e5319b8d337e4f83))) (k 3 4 0xb3b7d0f1098fa1ea7)))))))
(br 163
(br 148
(br 97
(br 99 (k 6 9 0x4c5130da6e91b15464fd1fa770e23e9431371b4e52a4250d43d1544dba49d5146566d913192a268ca131f) (br 95 (k 6 11 0xa4c8d3932cc0a4a84c6c26325a49fa8d8fdc088f46cfd6c9193f4b765c3ca1a728d90f545b21dc8adec8aaa33f21e9f65c9c46c9ec3a7e1671b212a2a633f3f8fd87a4f1f) (br 91 (k 6 12 0xbdc3d4348d2b0bda36b5aa69387d24a49dc3f61f0314b4f46b87b2c819973711b34c7ec0c6e2131b2ecd340cfe27aa5a7c6e9a75340cb387a4f1f) (br 135 (br 71 (k 5 8 0xa4c9449bf51b60434d1992a367eb64a5a4f1f0f24aa264fd46cb) (k 7 15 0xf6358cb399a651a9c6084f2719651a361fb0354cf659851a377734cb34f91c29d4629a36938f64f15d49e3e14c9b429b281851a7d965708aa8cae9b8a323e6cc6c22546cb5397c2a4c128c790f235946a7658cbc091328e92428fd8188dc4db26719619d4619ca340c8f86acb539bc1973d3c91b4a8a7519627f08fa06a35386ca9e3687)) (k 6 14 0x2133d0df132c4659d43f606658fdb9925511a681951c3a7e27c4f40cbb34d4e4fc5d9a627a9cde938ee59c8ccf4b13f881bf519236899772543951495092c51347c7d37)))))
(br 88
(k 6 13 0x2dcd30bf5b9670f14d304dd93a62928689372749636496262dc60c9e1b4910f9899d4e49ec954d849fb1f1094c57e31d76699bad922a7ea1b03)
(br 169
(k 6 13 0xfd1fa92886b7d370fd5e9be81c3cc7ac91543545b19154369eb90d33f63e87891c7d036f87eb651f63c2492ad6b0a869ecc4545432a34963a3e31d1b3161f13)
(br 79
(br 214
(br 137 (k 5 11 0x24a8da447d87b2cbb24ebf4dc34e4b1f23e42a1ac7) (br 132 (k 4 6 0x24461246639a71f0c734e4a7eb6503) (k 6 15 0xbd455234351940c988a590acb364bd40d2223e81a2c6fc3cb7208fd1168198e912f837d1bacb0687254aa40ce63f4fb2721a7e9ba496626fa6c939fa87a36246df2dd0f659268f90f47d272ee06b9)))
(br 205 (k 6 15 0x1729385ca8c3789c3c8d853a4c77236bd364cb878c13f4cb93afd1f09347d7eb30cb18265afcfd93a6e59d0344e3ebb0cb3f61e8fb4c69a263057a2a30949db244d0ac7206498d62950951acedf) (br 232 (k 7 14 0x1b30d182dd574fd08547d034891f89a8a1f49b9886896ecb47d7284887aa327425b25d0b94257e3c9468988fc4d3142481ae4ba451223762621e6284a345f97546c48bf4c187931244c1458df306cea5) (br 187 (br 99 (k 4 7 0x899a6539764eaf4a2a12d9) (k 7 15 0x24e8993a275723ec3d3734428cc132e1ea190f304cb93afc49d1365c7c8f9465facc499468f8bf2e45f1f596b711b93a6e8f96ebb11921d96a1a6e7ea3e5bb4c31499a9d7a49851ae5276594542606df)) (br 85 (k 4 5 0x24e65afc81b7c5e9b2c7) (br 145 (k 4 7 0x2fd3f0892757a6cb1c81c7cdf) (br 181 (k 5 9 0x84973635154f0cb59a8669a072744c9eace8997e59a1c5fa3e6f8d337e1e44ecea5) (k 7 15 0x92a866fcc44392aa58df50cd39e97f2723686a068fae434e3e81c24698bd47d8f1310d14cb34cd4334d039388ad2cbf4f6625cc7736503a291f40e1232cd3899ec34cbb2fd6649e7e17ebb1ccc72f8b912a9e97f312070910e34e964a97f27197133d86c53d7344d966c8d344e3e818c747cb32dcd340cdf103938be89b2cf633))))))))
(br 70 (k 6 10 0x14652afc599a6a737c4247ec9ec2a88c5489a234ccb98a1c1466eaf58e65a3e6fc8c2fc5fa1e4e244fa23e81c9d454d9032f612b7) (br 34 (k 6 13 0xcb5fa36379a70f24e5cb7c14eb94c50944d2747d7e2f4cb40c936f9a67b1ba6cb1c84a4e2fc15eeea34f5be8f8d947d8f23) (br 187 (br 25 (k 6 10 0x8fb2e4ebf2ecd307b5f8de599a643c3c989968f8b92950981b7c48a9e4d91f454c529d7284adc98a2650d1b1bc7b48db2c7) (br 16 (k 6 11 0x11f31d0f2fc5fa1f8317e87996819036faac659bc5f9766fa4c9397240e12b717e63c8cc0ac26896130551938fd4968a585434954d988c7848bf34e267b) (br 7 (k 6 11 0x126cdad637b7cbf43cc70a35fa6e87931425276f9a63658e7b1be59a3e2f58f2313649e4617e2ac9c7d14eb92070926cf6b7) (k 7 15 0x51a06df4dd1f31d0f166bf21e8f97e65e0c6391e5fa1e2fd96818bd32d036faac7e88e629366f0a33f4cb50d7e5d9276fa4c40dbe8f98f2306e8fa8aa78aa126b92f8fa4d8799391f40e12b70316b2df29d1f22a86a3ebf17ac75c8488e2a8a1d4b18e9521a919438aa1e8f966bf9397558481d0d4d496621b2a1afcb334cc784893a3ebf34e267b)))) (k 6 13 0x32d729890f84a268f90d2373f93afc10e51c0ccb47d235c91f8491998a4edf10e47a2693a3ed310d47e4ea2a12c7))))))))
(br 131
(br 101 (k 1 1 0x14f) (k 7 15 0xb919ccd2dea355d1b2324951b435375be1252919545494f69e2070d11f6f9890d23d9abb04f9ce668d85890ebf1dc439fd4f23c9f5daac4350e4f8bb28d1b5facc0952c6df0933576b714d4351984a9e52a7a4250d4653d98892ac4bf47d9adf))
(br 111 (k 7 14 0x465514e4d12c48ca7aa8a727ea1b2722a9e8b98caa34f0b93063292aa34529293a7a7ea4a27b2747e32a2a44284932f62a8fa062e49d47e322761acd0a122e4e66a7a9ca8a7ea9419b0d99aa29ca065da3e92963311725f892a62a158a065e8bf374d12c5262fcaaa4ab14e9032f49310a5eafc9f6282c5564fa845fa4cbd5d89be0ccd31cbb2fe3f09) (br 99 (br 134 (k 5 9 0x29a92a85195a4b2d65312365b982929433bd248da4a7e96260a62d9) (k 7 14 0x139364a4a86ac95760a4a6c8b2ae54d4f4265425bb34a891aa1c4e731529e546271f05fa7a68c9d4fa49495de4aa2a731b15d9ca9aaaa8a55e4a17f258f8bb5e9256cc242dd534ae13312868da4a4cc60c7cd94697a2249d364bd47f5a494c146c92af7422dcc150d1bca8c1236a1cf56744eca1765ec6cc149543acc6447d85364dd9c9715664a9ea36176a155cbd27b1f13692b6632fd)) (br 95 (br 143 (k 5 8 0x14757051c2519a2d8d3f29a278ce45af78b17753) (br 147 (br 126 (k 4 7 0x5967aacc654d4248ca2739) (k 6 15 0x4e9629155c509967f366365cd24624858d9715b982a1c655128b394c432c5296e66b0692688c1364cb988c18cc3498a1aa18ce5363646e7309)) (k 5 8 0x305255149cc64fd4344364a9cc248499ac0a8b1b))) (k 5 8 0x30c3f8ce4fa0653c8f12a9e9629f5dc9c464869768acf64ecb0cbb196661a7e8190355d6f1f))))))
(br 145
(br 111
(br 148
(k 7 14 0x4c47ed3d1f4fc2c60668868a8cb1486129e8fd5469e28c83149b88a660a7c7b89a6337226988fd5469e4cd494f48dd3eee4663e2950965d1b9fa1c425311629eb755e2bc57a925ed3d72425319b8bf4653d8fadc4653144d0a2fd7a3f5198fb1c989a25350d52626ba889d3cf25751b3f67a3f44253ebb8b52951a3de7c8190863a7e7b14a8d5f91b262936048aa2698d256327)
(br 178
(br 132 (k 6 9 0x55dbcc76d55324ebba9e838bd27f4554ea2bb23686a7e50d2b4fe8a90b14a68cd44e7218ebbd14cd9fc7c5dcc72a757a1a4e4e65649e7f15) (k 7 14 0x3345da7a2e58b1346c5b48db169bc9d13a4ab22e4d1909732fc8944d599cc548996e8dcc4aba0e456ee44f1a28698ae489dbd1b428bb4f51544d8e4c53d8fc6418f1313789c7d039c9594f52744e322e49ec4d1990bf418b21346ee45549ac9778c9332ee6244d332748cc54c5c68bb638accc5bb0d))
(br 172
(k 7 13 0xfd485092729b93144c9eb69315e92528aa9c2519a8aec46d0993a72839073466ea7909466a24e53fb7b148c98a58cf4a4a36909fa49d5731cbb8cccc5b913639434f6eeb7899d4d6f121606870dab88712186d5cc79f85358186a374332f3f4ce4f15)
(br 166
(k 6 12 0x4550708190c9d6326e9ea8693c4c999535262a8f88dc867b4f5149ba4ea7a8a81a42fd09e93f2751746639bb0d49444e42243334f61b31286a9a6e2a3815cccb2f5764dd394fe2a26f8344e3f09)
(br 202
(k 7 12 0x4dd3923266919baa42ae93b5117598aa29c9fa8c99a90ccca4a4a8ca1290aba9cc54525394c62644d471f2724e5314866624b31345393f5094e8bba89092e513629278a8a54254f212cd293134c63f89)
(br 208
(br 184 (k 6 11 0x4555b4ccc747c634c7939398499a8d4f4989132dd076e9458498e9f21298a42a4ac4516429291f4ce3284945a4a637713940aba8da6353) (k 7 14 0x66cf533454495453f521a8af244d8a4e551486662933f4cd398a8cb5267b5f242a8a2a9295f41d1f53e7a959279ca13830cd2debe348ae1f8b528ca9439155593227319485313a8629a49ca42989d433263531313aac45a22aab0fc992ba752289cc7d154cd1ba7))
(br 214 (k 7 12 0x263195a5214253924aa898a46d03999398a898dcc86b2e7b5f27aaaa2a86a4ab4a42a8a13832a23f53954521999272967a49e2aab060d54fd24f3d516429293d4cc89c7d1b40d214567218f2718f132e4cd47e32274b14f51f98953226c1c7cb109da8b14929539cc561371) (br 220 (br 196 (br 82 (k 4 8 0x12119a3fa7315424a947cfd) (k 7 15 0x2dc9f20ea9866ac4c625893a0e932b8c706c273d94549d6f47d6e13a58c9d3f5bd3f7113e3f0b166a26988632dc364cd153145a3147f5f27a8aaac9ea4266a6490aa2335219989144e7a3362a3355d3f53d58913628630fc63aa6872663e5d1514fd45849458c90d4f6624c5575164275)) (br 88 (k 3 6 0x2da3699b093f521) (br 169 (k 3 4 0x4e52119b0923f31) (k 7 15 0x62a1c4b2ac31d1b439565711350e3292a12a2a42989d498a42bd1faa523e8a98a46c572f5265b8cc4653148666449495d9198fa2a629145453a49d8a49e2a8498e44d3d8f8c557c632ac4490962af43157a4522aa5e89ec909152634940cba4c5095e9094554a9f)))) (br 184 (k 7 15 0x54515424c747c6ea1263a3e45509374c718e5cc7cea315153750947cc73d851952872ac8f98a7b2e91f4554b8922a5166644d378fa34989ba89913d18a2d45158498e9f14547d3d49692334b944d153151f8c862cf5555164228a9bd451f4561213b3d47e637718155d4590a4a456929c933485134f66245503849314f63f5324a4955553d3f50e122e64242662335254c692b1) (k 7 15 0x13d455331fa4c4fd486a244d8a2df3f50d398a931485519988aa277321a83b2c52d267b5f0ba485312950e485394689e931a9a1cea4cd3d4555645531243332929ca633dafe9c99ad27ea7292a123f533909215891362ade42525486a24ad3349e2a1214355f4ce92a8c9d6f41c8caa34f9e925173194263f83))))))))))
(br 131
(br 101
(k 6 11 0x10e7f27cbf28c46cb999857cdd6fa8aec42666a4a6e5269e1469097a4969b3398a749895986a922be6e9cb642e52790a1a4264aa69099cb142371948421c364e46d53436633d262a9a7b1f)
(br 99 (br 143 (k 5 8 0xcd67e4b3153c9caa64e69aa795398a5709272fd) (br 108 (k 5 7 0x2fc7f24eaf295090a24c97a9f1ba3f966525254257e63) (k 7 15 0x8f1fc5196eaf27cbf1425e8cdb2895436633d2ee4f9313f41c8cd27a852bb283f98cab27ee609e51a84ee334a52e5311430d496921fcabab89f3757abb2120da4699a93adb3155539525253f6a213a6694d86c9c8d292b7998fd4967ab1))) (br 91 (k 6 14 0xa4ccc49d264f8fe438b358ab70346d3d3151f23ea314f47d36207335451f8490923c9d24258a7b0d2ad5e4359abb) (br 89 (k 6 11 0xb94345c93d3352557d5143a3c84a624791b5c8a14961a9f47c3366e86926b7abc4993d8d9493152b4f61a212b13146755849a3e57cc6a6bf) (br 87 (k 6 11 0x98ac666e3c1eee2d3b061697b770fc9e98aab2068713e13ea6ccd2b50c4fcf61ad38871629ea429f9b813b4ebb92558aaedebb) (br 85 (k 5 10 0x212939274987346c7f58ccc3f86915d7708742982b15f91e4faec17abf93a9e98cf44257ec5) (k 7 15 0x18f49d2b2e41a4b12f869234b13f83be3d7b2e52b47a3e87066c0cc60fd69d3626ce6b91830d21a875da361723f91e6393881cc4a8a87091728d9828691f27498672e4cd2cf273dafc279729391f274ce4dc495219bc249d2944966f3124e5293150e130d0998194249a3eb95da7c4c4cd2e45c936629fc8f47d0e23eb94f84eab22eebb47c7b5c93d8698c9327d7ea3)))))))
(br 143
(br 140 (k 6 15 0xcd0cd59ebe4c89b1b2c718e66adda126707395fd6b28aa993d60cbd63b044e57e9eb2c2fcc753f06b38c39ebf49c9837e99ab3e549fa925be729ea637113d7ea6329) (br 138 (k 6 10 0xc132d2536492aaeaaaca4969a534cb9b94d99a570913a314a1469baa68c730cbf6696f4dec62fc4db1e2739) (br 132 (k 7 13 0xabdbd8bb2ce462d6f4de735d2bb2905b5335b98f395f93289d144c56e31f062db39b3a264cd3427d762ed6e16251d9d133358e16f6f10e3156f4516f29146c75fc94aba7eaaa6e44c6296ebfa28d137555a68b8a26c1d155317f3f17f334de4a1f4c52cedd94bf489a9e6891e5f96ecb) (k 6 12 0x54cb94a57f3105cadd7f453345c4d952539ab9395b58e5367f1302c48730d8e515374f843b1d7f39366260a2dc5839cc4e4a51652fd))))
(br 155 (k 7 14 0x242fd30444a9e9ea26cb196c32ae8d894a2a628ee7f27e06578a4a7a68a530d48481bf47ec6c619299399b1511b81c25760cb852128ad3cd14f596b727a3f525948c1494fd6c83f542b14a4bb1fad9848b8ab6c1b65654f45bcce36284579425e9b3090d14f6372716ec7a9a8dd3e2a09f519827e9b36f2727eaee26c7) (br 147 (br 99 (k 7 14 0x2869ea66b5c548ad5d0915f1fc9f5dc641422fe874955e2a58a5298943364b14c529868a1b6632c116e58a5284ce44fd3da489d2f4bb366329ca62292a19b3152f6524544cb661a84c6c2be7a58939425b213f86a32af1bad92f652fd) (br 95 (br 126 (k 6 14 0x3649d46d0d9e8d94cc4d97b655668aa1a7f195344296281ce49cc2453666a1a7e2750d9ec8458a06608c18c9434ce1a4367b29) (k 7 15 0x5150d4fc5da1b3d252a2a6281859868d94ce134d266a2d5ca49a22e2acacb3d516321a3492e268c6652988989eccb868a6a533f84c6c1f88b24cbbbb8674f89f69e37431968496294a4339252a198a315298c9294ce1a4f445d0d578a88aa527f8d9192530d818469864fa74ceb72524a64246d298a8bb29b33292d90ab6ccc455c645bca61ac1)) (br 79 (k 6 12 0xc13f421642cb13c65c4c2735b4ccbb65a1c32e269090ec32c4275332ed154a8b293b0d263092671590824d971943465c54bb22aaf1769b3767a2bd62b7) (k 7 13 0x4988b4393d4e52951586fd0a155886b7586c122a232849ecc390845a075b2b33311a34aed0e22cab2ee26cb10e59d3a1fcaf53d8a53cd18a8af9e977114b119a7f05f3b8c645d3c8695694a8ad183baff0dbd87745a06af06595c7f4584390cee8f5d8671dc3bafe22ab359e9e7f091264eebda06af1665da3d86b7)))) (br 87 (k 6 11 0x1672cec324c99976b3996a6a728716586b4e2ee8b572128a828e7260a4b151465fca486a12b122a9ca26d9b7a66c7) (k 7 14 0x3656f4ccbb0929fa65ddc7b8485757d7761a26771fa6597632eee8732ed59625d913628a2c2539b28acc6d539985dd16a35708dc56ae455396c886a12d94a48da9e8499b153f88497e24626d922a589b2a113a6caf6de2528aa1a4e6325fa8c8ca1451a3c6c94258c948aaae5ec6d76424424d98cabf1b30666c7081c24c344cee177774386cdbc5e90992a36bb10a7f4cd8e9f)))))))
(br 97
(br 147
(br 193
(k 7 15 0x131454dd2bc5789e97f0d486928f90d81a8b4d0d98691f3917f53c8f27cb743c932bd0386a2a8cb0481881cc4c18ca2b1b14b5153d10343a4566529ba6094b50d620a748962389734d5f886abc8547e42fd)
(br 187
(k 7 13 0x22698aaa9fc351918786a2a17f0d43d1f515094556f4d16e57a265fd0c8a9822fcd11a2a8c2515a68bf44efe15e9143cb5516ea44d19b08a72dcafa1b2c2fe1a436428f88fd8d735ad4b5161e5354581891205614fca530632fd0b3b658113ecb47d035391f5b89eb658f1b)
(br 205
(k 6 11 0x21ecb4546ea9ea69199fa8a24a1efd2a33917e4f98f1b07b664a745596a1853a1f0d485196090343d197e8a7262bf31e376b)
(br 211
(k 7 12 0x7eb1ca5a7a89962af1fa9cafc60a265891b4557e3f58e7511b40cf646d4d4c4c14891b464ca699494dcaf8aadca6996a294b2c5fb0f2862bcbf2dd0f329032bc5bafcc743cf621a87b2d4330486a1efd18f1b28b034891b8a9a76b)
(br 217 (k 7 14 0xcb15d7f47d4f23c6fe2658abd0f2fc53dfa8d8fd23ccb5f98e87a1c53972529666e91943caf6091e8d9bc24c77b290f658bb8f95e81adc10d58d0fa4a3e81ade9a29c7721c6eadc90abcbf5fd752268ca0761658bf3052121a8fa3287cf5453273f7e8fd4851f40e725eca747cbdafd0317f3f31e375f) (br 223 (k 7 15 0xbf89bc5509434af47d035bd35752f63c97e8990f40d13a6b2c9f91f64cbfa5ac681bf4b1a428fa073927e8c8bf2c5fa8ac6c9f8c12dd5e46d393f48ca367ea9c53a7caf43cbf6c889abc44d5e9f232a795eb72fd0f6593f818a92fe3f6b) (br 229 (k 7 14 0xc710f5ecaf40d965fa869ca367ea7c43d4f2fc77b297f53d0f2fd964c63e57a06b71197ea36819bc206b7a68792fc5fab74d40c2bd4e8fa0713658516e6b5a9658c3d1940dfa4352147d0334e72163932fd0344e375f) (br 181 (br 91 (k 5 11 0x40cc721a81d348ca368fa0663accc121add2065d4c1b8af73134d15) (br 135 (k 2 3 0x131514fd) (br 95 (k 4 7 0x14e5c93dadbf48f27e4fb2ca8a8731) (k 6 15 0x12144d15465516c8b6b98c11ecfd3b90d4644fc4d968f91981a9c48596a1962609197eabc7ea36c7)))) (k 7 12 0x1bb2146489a1a8a8b1d251f40d6f4d10da6a0687a268f8adcf5553034d5d6428cb2c5f99337484d6e7aa7903a6a96a28cb64d1940e7efd0b12fe1a7e8d990a3e2fe073909b2251934d6353865a3f9334d035b97e47d8f1b)))))))))
(br 135
(br 155
(k 5 11 0x5ad6e54aa2cb0d36c9615c57d5753f5355954e065463f25)
(br 99
(k 6 11 0x15f3f6df496057324a29dfa8db643f54e599a2af14bc2aba428763f4fa57d7f3f561b796f217363f7063f6d71f)
(br 91 (k 7 15 0xb340c32eafc954d98a924954da288fcc55f4276e40c4f2de8fa7ccba137b04f27d5f98a13b7b5915314a69970329247decb3bbd2ca5c6c52efe20657d2eeec3ade4f5594c509af898d255142545b5cac435ba989828a97332d8347c19d268fddd674f28a28a93a482a4b74558d4f34e3e57a0753) (br 67 (k 6 9 0x8ca4cd947d675dc514e23154da497252dba1bb1f60ece52d3f5ad4efd183bb94569d318f88f18351d9d4f25) (br 187 (k 2 3 0xaf60cbf) (br 195 (k 3 4 0x11f8d9faa7) (br 203 (k 5 13 0x14b46d3f0b9b0284a8acb262c1a4c51962af44d1b15f2bafad6a7) (br 83 (br 169 (k 3 3 0x19c8f2cf1b) (k 6 15 0x4ac95a3647c8cc6e8aaca275f27ea693aa2a6229679254b127e57a8dbb1467e95e9daf865b02b29b257d7e2657e364c5135cd6b4fe3e47d5f95e9c2cf5f6de7e95e6c8facf83)) (k 3 4 0x52cbf5bd83)))))))))
(br 155 (k 5 9 0x9cc54a1a730d4946cc242be2a9099692a062deaf95f0332e12b713932e1260e6290a271f) (br 143 (k 7 14 0x14565cb731c8da7e9eddccbaee63cc4bb98f131455b952628b769aa211b312ccdd4f53f9286ed7e72314b765c24306bbadf2e53d395f5555debe2735f3168a8991b2dda6a8a13210c7a486394b539ea7ebb9712fc913068a1539fa72a2b153d0c79f96725242dd8492531606fd16660aee9f860a7efd9e95d5953d98848b42a8bf4c132c7edfe8b19) (k 6 10 0x9ca4ab58e2a721c65963515fb032beb795b43b2e29265d7d4e496a71b1827ea4a909258aa32455253f50aa486ea32d952636c7)))))
(br 91
(br 169
(k 6 9 0x53d454c5092131b40c2e519a2a7a52d83206bf46662374a59a663accb0a9a9e9633184c7c23edd454b3848af32cbd4269e21286a2b4b56663371595c94d374b33068a37cd32ce130f)
(br 181
(br 178 (k 5 12 0x2128ca4286a2b2740c2e49b2be4f434ac426631f2130f1318a9fa8fa1b37) (k 7 15 0x2bc7d26cb30cb2bd032fe4e958819a657879253f5214350f9ba3e27aa2c9d2b1828a98b0f4dd1f10857ae68197f274dd2b0d32b92b498d662c3d1f19ddc8f8c2358fe539272fd4346d2b31cdf18a53cdd1fbb9ec2ef31488fa4da1257a348fa0653c9ba491f3f50f40d5eb1))
(br 193
(br 187 (br 147 (k 5 7 0x8aaeadf166609bafd28aa48aa40d0f47e634d0af86a422fe2a8cd0c8fa071b) (k 6 15 0x2fcaf92a9b31425454f55b4ad1b26232d0384cdca69967ea874f212a7c7c47d72b1a8a47d0345612df)) (k 7 13 0x1271be9b2bc8ac244c5363e8bf5c8cb40d158492128d5eac9092bc57a344897257977a29f0912e49b2bd3e5711584a624249ecc4bf56463a1e6fa6fd14f9ec4c53649d4f37d3727d72484a3579312627b43d9446d6340d72aca622bd03154515757317c8da873126e81c5612b1))
(br 199
(k 7 15 0x4c50924c81a3e4c509468b106cafad18cab26229b094c527589ec34d5e3d849ae48ac24af2122f6624c7a27bd6a7c1bb275c93d9893d236a1cc56927add456136512556d6198a7a95a364ae1218e5d95f4314f4b29a7ecce4e4cece46c49a67276f86e9670926cb0c9c8acc66e8f91946d3747e9f77)
(br 211
(br 187 (k 7 14 0x28a911a65dc9c9b18a53962b90d358a42af16618b3356d1f1846b2eca71992753cdf43ca7c7d63b30a35facea790f49dbe53d5b49e3e931369390923eb94f89b21cb9177271090f49c662448fae48fa07095898c56c5724c6fcce4eb3a5624ca2ccd1b4ae1e4266e4de3e7b) (k 6 11 0x93ae49b2bc40e4e639318f8af87a6e7b15e424af3d9094c7662bd268d127425225c93617d2726cf62e5212fca3498935789b2beca9f11593937214df4551b47e6223f3145612b1))
(br 217 (br 88 (k 5 8 0x10d2068da2b2723e81ae49ba3e9b29eaf15e818a25951f40e628a96709) (k 7 15 0x98ae49b2bc8fa8aa788fb74b3246121be93c545f47c6d374b35c9363055f7715e4d90f49d694561298890a1281a2b2750d1b31d2b2633717f1f1214e89b2bd270fbb9ec5dd6587a3e375151237784869a062eeee8724c5f90e90a464e28d5e8d)) (br 223 (k 7 13 0x1725fa7caf21257a3493a12b121e8fa6e4cd03939ec515222464e4d8b15c841ac521578818aa8dc9d2b213371ba58a2b0f47cf62668f94e5dcc44dc6c6b5cc4c45546e4e8f96f47d151ae1e7b19ddc5c93693837d3a35a3e32d4e62ddcf61670917c48c9c375763598a9b23eb94f88540c4dc7d62630bf4f66235a364dcf6ab) (br 187 (br 61 (k 5 9 0x874564ecb266a1a5651afc4e962c721e84a364ccd393b7c8a9159893329e13371a66597f1f) (br 70 (k 5 10 0x19641a129126caf1211e4951564ea78fa8495e93) (k 7 15 0x4ea449b2bc4891f5c91f4da4e29d15184b91ac9b3144daed3e26e8fa9d152ecc51098c998d68f91f5397626c6597e6fa3ea71acc52ecc6332e68dab69585fa7e4eb38bfafa9e2bc51a7dbe425318fa4c3061e4864eab10d31522a7859c0d4f0cd1f4d91f5c91f848d3578bf2ed4f212df47d26b1))) (k 7 15 0x4c5092066371498a127b24c212cb2f52229d724d95e40d6226260a2b2743cdf499032bc5c9365fa4cb106c4d962632b956255212fc37d263f94f5921298f4481ac4f7ad0af15e93d6891424375158491f98eb4f68d093a3e9bcc5362631f4dc6ec9d72212b1484a324cab5790913d989ec98a350f65)))))))))
(br 85
(br 169 (k 5 10 0x4fd1b4ad1353d672ce89a9cc71316fa27370fd639bf0f) (br 187 (k 6 12 0x1ccaf43c43d1960a36519fac724ea7aec3f612a2a625accb93a9e53e1ebf2b649946a7a7ea1a1e8d8a2d9666818b1c9d4f43d1b40ed6df) (br 88 (k 4 9 0x1832759d4f43c57a06df2cc6faec6892ac7) (br 79 (k 7 14 0x44caf24ec737d4f27f0f227371464de7ab3a265fd7c215036f844d966fc9d5e2ce1e21533424af5cca344d8e49d7fbf13340dbe878af6397fad0dd9394e49d7e59860c9d375d868abd136393340dbf9b0d92158e59996878cb214af40dbe5fe3c37d032ee4e9ba1e119609467ea36c740cb32fccb27a51a06df43ebf83) (k 7 12 0xc737d4f43d3721e639bc5397e6f93f87a6e5711b63a1e27f0f5f8b198ca340dbe7b07eafe4eb394e63a9e2c699c9cc759dbe32cdf879139b844e4eaf65d3729c93a62c7127448fe4e94edf11b32e4e6fafcf75f)))))
(br 79
(br 181
(k 7 13 0x4c4b94245398e5d182599ba2d21a7ea1ea50cb3650393865c9d4e9ba1e4de3e364af47d8e31d7fbf26e8f92750d134dd0347c924dcc747f2644d1fa8a4a4fe1f9b1678f8c734e1e59d251fb1f43e6f53)
(br 187
(br 169 (k 5 9 0x13f40c5daccaf34cb3a9e40e6edf43c9fa1ebf10f5eae66c95ec7) (br 73 (k 5 9 0xb30b13bb7caf47cbf1fa2c5be8dc9c524b16f92a599968f97ea7) (br 61 (k 4 9 0x1036f98e5fccc266bd6f9b25f96665a9d1f) (br 49 (k 5 14 0xd30a74ccbb6ad7ac08bb65925a4a06df47c93a3ea7afd0f13a5d9b2a490ac7) (k 6 15 0x8994681b7cc72fd1f43c8f9666995e32e1e17aa49971358d3334c7340dbe6397e2269fa6632e3681b7e864b21e8f8fd4945fa1ecb22699a06df2671b0a76fd0c979b)))))
(br 193
(k 6 11 0x9b91363c7cbf14f44e6eaea36df17e6fc3c59dbe5f91f2fd4e47d434cd8e2bcb313db3a62cb14ec787884902df47e6e1fabf09358d034e57f1b106b9a66c734c1e52646d7a57b7e4f5f)
(br 199
(k 7 13 0x14346c37cd39398e9bd94b38cb46cdf34e4e9b8af424a36397f9b0cb34e3e9f88547d8e32ecb879af40dbe5f98c47c8dc9d8e5990f29d964cd6f1fca76f97e7b0bf538df34e4e9311343cdf63ace47d0f5391f43e6f53)
(br 205 (k 7 13 0x1138f9bec71be5fe3ea71fa898a2c7ea2cb9bea1d9c659136fcdc0936f8af1b4fece162df53858a9d2165c89d9e3e5f91b3f441a0689b2caf1fabb34c58d33a793668a32df93889a0692b7cb347e6e24ed952469c7c68936af2158f5f) (br 211 (k 7 15 0x15e65c7d3f43c32e2699a06df10393a86b3a7ebf31c899335bc7f6fa1e53a3e5998743d27699331fca747d8e5f9ec34e4e9f9be87b2e27e99b7d1f2fd4e2ecd92151f63892b7d1f9b98c25489966d1a06bf938ee2fd4e9311944d0f37ece19649a7e99a06df1be8c9665fc3c5f9a68cc7d4e4cd1326289c7cdf638fd226df43e6f53) (br 169 (k 6 10 0xdf14f8da269991b3f61e6fb1c63a66a79092be1f872368ca262fe1ea191350d3346dbf6710314e5dc4dbe4f521534fd305138fa1f37) (br 73 (k 5 9 0x47c46d7e579a62fd962c5bf2721e6f99c2c5be8f92a598792559647d7ea7) (br 49 (k 6 12 0xbf37c40d965f9a6879bf270cb34cb19397e237279fa1e32dbea765c425036fa3f3714e4e9762fdb2a49622376356d7334e3e26d0ac7) (br 61 (br 95 (k 2 2 0x29d1f) (k 6 15 0x1f62d6f1fc81c7d968d963274dd3f0d911c7f65c7765c3ca711340eb659503998fe2f4cb53b7c366663f8a38f94ec7)) (k 5 12 0x47e4ecbb2d3753d3f2bc49d6765a370f0a756d974de2629d5b46d37a192799a06df27ea1afcc7)))))))))))
(k 6 10 0xf2df13344dbe57ace2be3e2fd672bcb337e1e8713d262a2d0d334fd676f9032e531465098f884b7cb32fe1ea7))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 0 := hmem (86, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, false), (151, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 0 := hmem (152, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, false), (151, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 1 := hmem (152, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2.main
