import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0x420040010000000000000000000000000, 0x209ffb2402082000000000000000000000) ∧
    ClosedState 115 238 (0x420040000000080000000000000000000, 0x209ffb2412482000000000000000000000) ∧
    ClosedState 115 238 (0x420040000000000000000000000000000, 0x209ffb2412482080000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 111
(br 145
(br 95 (k 6 12 0x1425787ea74a9294af5da1c294a143b2c63a52a31465d9624395c8a8c74a51b589ec23a57c7e8a2bea686899d15294364e1428728c57a3a0e93) (k 7 14 0xa9916819ec4e9629f107578ee9304141cfa4189d24d12bb13e2ed1241a8cc7152275152c55e4993e638a5424af5da8414a54a857663946952d44a56254927454b124e83a4d5e26e8dac529454894f8af21c54a4c43a12635d8c2ac58ed117a2ec892754a4a51f2962626e52aee12116bb274a3284a526a8fa06b5439291075da2a4ea7c2a4fd4e9ed5ecb))
(br 151
(br 79
(k 6 11 0x93a244dd5e5a93746d625db444ea6e832544e8fe0fe775d926cb07f5d90e46d62a10c122626848511f43b2a50e24cd3488698fe7e8833d13a772254aa7)
(br 55
(k 6 15 0x274b114a3faec930a6c74cd4c53ba490db692789afc44d4241a8cd31124dd6222576d108b5f9469513a399622757655c7751d2625546dd0a1448fecb)
(br 61
(k 7 14 0x11957a75291fcb122c93087588fe49b449512715c775885749afc2a4472d53a3f926cb34c47ccb99906499336ac5b26e4093ba33b866a773324c39c4c4e28d7311b4367b13253339f8731fb1328d16081a89c43297ea91fea65cd6122606a7)
(br 155
(k 0 0 0x0)
(br 43
(k 7 12 0x1763e8ce5f92c5197e3f97633147519065d9a76b0fe69d4c4667a5da528f85da05331a69d436ae21b573b8ce4351b23240a1aaf1cc2535150ce28c9fb132527ee2d4e62e8e1faa7344cb34c53abe4e93)
(br 37 (k 6 12 0x17e419a26e996772bc8689932cca408713049939a9c2051f5397629da66714e8f9769985497665c4c534cd0315268b4c42294a92fcd13763a29cbb34d6287) (br 31 (k 6 10 0x37420465538cc53a3e5f9625ddac338e6a2cec44d274868a44cafb7945398cb2fcdd0ca6ea9e522728ca933351c44d4e659ba5fca439a2657aee1a29c94c9e3693) (br 25 (k 5 9 0x9d0a55faec989ba52a9c2f8fe2fcdd4395e49c6e13abf28cee2bcd3338bf4643b2046e9954e93) (br 19 (k 6 11 0xa317632da75323f3b196278fe69946274bb49c43d1d7e5784eafcaba8cee0eebb2bcce1cc466528fa66abe6c389fa698fa6694a2f33ec5d1d4e93) (br 13 (k 6 12 0x264be358b64182e16c83178c127a9c20465539a65d99c28d22669dc6596152c8ca371f176b1448a7254cb19cda28cbb32dba87) (br 73 (br 83 (k 6 10 0x232730ec650e6329d444a04488fa2fd3d19d5e6691434d2739a36328c13748a3745a375031d146b1) (k 6 15 0x2957e3e9124185893a8cafcd3264b52a52a2eca36e9423755b65a1c4e9761a4456584ed5d467708949d5e67)) (k 5 11 0xa920c731acd332caf2fcbb14e5f976659a7530a756c6b4cf368f8cf3b))))))))))))
(br 79
(br 157
(k 6 11 0x20ea2a6e9490244d332858ea71274866e4dd07a9a5263ac44f521a28dd32cd19489ea9ea683a4c999265894e529825ea24449ba4a9629d)
(br 163
(k 5 13 0x869a24e529454fd40e928c916a8c7441d37456a250cc46597a24d432726e8197b09)
(br 187 (br 169 (k 4 7 0x29d6f31d6726681cdc4ed3d07) (k 6 15 0x9d29c1f4a521d764593629c9d418a7698e68192c5893f46d431cca35d898d950399ecc1cca35d93a34d035887353a679b176998cb40ea2292a72ed03458926313a32d4e7b)) (br 193 (k 5 14 0x21289cdd1b41c8d8998c651aecb12755b9bb0e595731a649906af2f64e2449b5394963a0f5f) (br 199 (k 6 11 0x4cc83d0cd340c4fe52b7ab6a8a679b27a8aadead9033f8cb53ecc4c51564d3f9388f53a0e9335e83aa24598c5391d46e0f53) (br 205 (k 6 10 0x31d6724257cdd072264dc9d46d6f31e2a5248b17a4940e5222a90cdcb9c9d03a889326ecbabcbd15fab40e675f) (br 211 (k 5 9 0x13334d031624e8feb787326d4e7b13db2a3bb31932848b9394e83a4c89a0699a7e2be6e4760f53) (br 217 (k 5 9 0x9bd4493a8649e269bcf44997a57c542736731ecb3340c8aa1a90a3a8da7a5da6753) (k 7 15 0x999a6bd284af32d49093d6d9789e0503162b793a49cfe4cc83539ec9994e8db0e266ada2b730fb652bcbd32e4e83a0693252998cb249274dd3340d07a88c749c7b4598c89adea7a6663933b38bd32d0309d99976af9b91d46e0f5313ab78fe538c9a672729d074993f6bd0717a819248b3198731d6f59c819973741ea7bf)))))))))
(br 157
(br 73 (k 6 11 0x4746eac44cece8f93d69d6747d4eab93347e0f5328e9ea421963f4512a509ba9d0ee9388ca3ea759d278e8a749eca51ca749d6227aa719ea729) (br 55 (k 5 9 0x5f98eb117e890a15797a3f9165198e9d0d234ca331d6287) (br 49 (k 7 14 0x40c294cd539a229d36639a65f839a9cd328cc745997771135cca3538fe49e675f03f97fa34fcc751b061fcbf32ec6476666988ca2aa74dcd381d1c58ac22247f2c65247d331ac891fc69a289fa7aaba0ea74cd1fa998e87) (br 37 (k 6 12 0x7332cd32c43984e9033360c3993a40c4d4e09d2d4eea74d9a61dca71fd961cd7e1ba399a243ccd8e7b) (br 31 (k 5 7 0x1291947331d451a494881a2a6e5153732cca2c47f3998e7b) (br 25 (k 6 14 0x81876518e663a9c50a740e6a722ca331cbf158c72d4734d996939a7772c6518a6999a681d1c465614e95b44d2147ea61968ec64d13765251d3347c7fa298e87) (br 19 (k 6 10 0x11514e8fa2a2553a63c742247f94a3e2bc5f26ca323283936731154de068989b1fcc1399954e28d8e204b0904612853a7b) (k 7 13 0x2954e459031cd5e6397e2b0ba205125a98e39a6c99c9c33b4c31cfe31e6631cd332eb627e63ccc8ea435327ea991611c4c274ee1d98e45a8d4f5f24eb193f31d46998a623a8aa9e0669d1c245314eac2344bf13abd596522068c8ff295144aa763a6393356c41e3aa70af21996458a71fa98fd34c5fa04a91bb2927451b1d6223f5331c4ed14d287))))))))
(br 155 (k 0 0 0x0) (br 163 (br 61 (k 5 8 0x839cd8b14e83a6d271194366241d1b8e8b166a1234e4e87) (br 55 (k 5 6 0x41d270cd426a62f4a928e3a2547eb44a13756287) (k 7 13 0x13347d1520e8f903b5c7447c85cdb0a5497eb121a84a368fd4c25286cc4cd426a63355334898c7d1b4cc9ca3e98c1d278e91f4cd1b49d0758a4c31d6247d0720683dae3a2668fa4e83c745263694ac5263f1a699a060d8d3a998b53d274995c2368fa671d2c54e2b91d939318392729509334bf54c8fa068da4e99c744497a549465a99a6923693a1266ac50e63))) (k 7 13 0x13365d8f5fd6f1a64dc7c09ea2aa798cfe268dade44e9f871294e6264a63e46c94c7d1343889d7d4f670a13750247a1a4d48eab33340d3f22a8fc4d0e4cc4263e8aa1b3f50d030e22aa3e7ec4caf5711598a1a13b318fa362729ed0d4b47e3b07)))))))
(br 99
(br 139
(k 6 13 0x23a4faecd90d35893ea30bb4f4a99a7159891f2ee322ed1f56d2323ea8cd53790869c54bb4f6726cc1c544bd5d85dc65218f91d539514e56214aa1375b2fd1225794a5191518d36c12431b)
(br 67
(k 6 13 0xbb0b322691a746b1d63e1ba69a7475948a16c84ec8cdd2cca527d7610ab95553d34562fd1b2589769b84faedfaa314669889c7ea6bb850a74d9102bb1425fac68e1367ea747f4a4d9242bb2c6471b)
(br 145 (br 79 (k 5 10 0x5893a3397647946fd26e5da7e3d91e51ce46c8652f51d295312e5762ee3f071425e9b31b) (br 43 (k 5 8 0x28d1b177071775720f4920ed947c16727424bf6c95e41e3e7b) (br 37 (k 6 11 0x3f4c134d7c4e9336508dd7d771d182b10bb8e9622723a3f2665dddcad927b7a0e9f8c146d07999078f8d91faee7b) (k 7 14 0xa33047e9828d91b3f4c134d7c4e9462723660d1c41d3a6c9777713a6c9775311b2fd768fa2a3089d3fc7428e0e7ea3660ac420f5f588b926d3a15e5fc9d3f6c8fd41e3e2c4d92751fa39073f51bbb9eca7a3e41ede5f8a33051ba39072eeee4cd0747c47a3f475dcf63322a15e7b6c88b265763f)))) (br 157 (br 55 (k 5 7 0x49c2e4b1344f6fd1153653d4ccf7070f62854ac1) (br 49 (k 5 9 0x41ca324e0fe9f09c53ab68fd7d7783871545212c4d17e891375827b) (k 7 15 0x9b2e50639c1ca32522c68e939313449990651a7c5cd5358cfe21ab68fd7c93a67778390d273193758214f1923258acca393a58ae490b74d17e9ec9388fa6c7f4643d8e727608b17e8731b25894eb3838fc172831ce0e6983996699c1c69966589a2fd2329892a6eaae8fb04f64b))) (k 7 14 0x2ec9b318f76320c3191f4fcf6a334c9cccc47d134754f8d91f44dfa9c8fd4e66e13652d3d314760f53146237634cca334cc64ccd3258c147cfd46c4dc1ea78f2366994699933a791b8f8832ed7328e0e29e89bf53946c2be662bd0707a9e0c8d9fa938735cca354e0f771534cc4dc4cd38d946142a5375fa1cd1328d8347)))))
(br 105
(br 131 (br 139 (k 5 10 0x1155453d1264763e65a9cd9153409313354e659a24ea1a5c9b2af) (br 151 (br 61 (k 2 3 0x127474cd) (k 6 15 0x19d5e6ca9cd132cb328ca79fc8f10d5da66a994e589276ca1c434b9438fc659663650e4b0cda1e4e570539733f59e4e59e9e93)) (k 6 12 0x4c52b46c66aa31d153594b15656b5c84f45721cbe47f26a8d4e625451f51e3a2a73153d59afa4d27))) (br 139 (k 6 13 0x2957654b2c9b113295399ea425ca1a8c8a896a54b2e62a709cd14a524512ac93f8c91513a5da3e8ab2e624d91f455a229cd113a6cb2e1a45572af) (k 7 13 0x9f24e5eaba3c97a8eaba071b0939793b2a53ecb2c432d3e4991e2ecb11311f50e93b2c9393e0a999b650e3f9675dacc2525d962891ecb343aaeb90b94ca6265946232449725107f598da409f4a9438892953149a9e5eaf1960e26592c2597d531973b24c579793b44c65d1c572369b1fa8d936a71dc8dc9d3e1fa9f14f5355c931724aeae32ca314a9353cbd5f1f)))
(br 101
(br 131 (k 7 13 0x5853743577394851546c48c93438bb29f1ebbad697a7639c9c4dd7651a36a50f6979278f9278a92f5d93b54d2f1ecfe37893a2abb2629d4fae447493cbd0e1dc4551f9dd4cf647d7b52d2724f2f2ed3e21cd92ed1f9188727e2eaf) (br 95 (br 139 (k 5 8 0x11310e2e54645d5c539b28fa2aaf2a2a39b28a95f272a24663e8a9b30327268a431b) (k 7 13 0x2668d99d0e9f5ad3b10ea6c8c5393e3fa464987f3d87f40d1b43cbc4c535919355ed6754d032a65f572469d926ab93346d5797d3c8aa365bd5746e5f470fe99ab6918d948cf648d7ba394348c4b9d91d44c5095252c8c91ac73b319314541390ea12946089e6ca9d261eca54c4c116d4557649c8c91ddc4557615a365c9162dd1c29d16819b25dcbc45ced3f27)) (br 87 (br 139 (k 6 11 0x14352d3549ca93f45485293ea99eaec9d08cbf491c9cae5450e1764f49d6d4fb642251d689034be322a66290c7c98a6a54a4e5c93b15) (br 147 (k 6 13 0x19b14e4e977535b27b2ee8ea5e3f89d365153dc8c0fe53acc4f14e8b1dcf65dd4d50e5e91cec08e54a5ebb1fd3b2751f32854a746c9fcb0aef1f3d8d9b6a2a9f) (k 7 13 0xe289538ab9fc89cd498c650f2f13352d0e538a9a265991681a9c4e9dc3fa1e5e7b0a9a8a94a1e3f231335ec91a76877eac20fe8ca1e5e9f1833fa6a60c7b54dfa549771fa90ad68ad8d4b9d8d14f44a5fa9f918b7aae819fd434d43daa65f37))) (br 139 (k 5 10 0x939465da8e6ca3f1324e8723ea98bb40d1f97a9429cbb5291f8984564ebb364a74391f455729f) (k 7 12 0x13346c2e51dbb96146ec621291bf5352a6269dcdc52a629da262ec9d5c8ff471851f70e40d335351b338a34ecb93fa1ca691340d4763ec242636664bd5b47b16689d1eee586772707d89a629da122ed035288f10e8fcec4cd163b87d16d66818fe66d0f2f0a90fe5e27a3e478ce930b324d2f4ed4a13a97a9626848b343a7e4ea7)))))
(br 89
(br 95 (k 7 12 0xaf22cbb2a47f25e4f8cd4bc2bc7e8e25f093351db38979ec4291e931769f0b13d91f2393c6c53d4749e3739049cbc9f4ee4e2b84f99c4715e8e23d29434eec128a21c6f49e36948b12ed3e252c1c9d6b4994559d1b4a64625f675dea6fd1764bc9fa3a8c51ede2673b4746cabea61b2955261a49e3707) (k 7 14 0x9f1421cc8b24c871217ecdca94c8774285724d8247cbc2e47723e5e4998226e438ee93887a9bf484aeea9c6c59c870ac777ea323fcbd3f1f0d923d1f4fd0e49886a6e879790d46c86a5f27142b94f886a4c9f57c1c97a36478c1a38995788f1fc9f8fa0e3189941d1b3f4a34c50ea7))
(br 87
(br 90 (k 0 0 0x0) (br 93 (k 7 14 0x173171425c9191fd4e548930ac8747cbc5156926f5314e872d29f22e93a4d1224cbe484b128a9bb44bf23e8bae42e4854f91ea1918872a4a71748f48c97a4e9f24d176e84fa84b152bf4869ba4dc81434435424497e6ecbcde22e6f1f8dd45c9691842a8493a2e9b4f88937526c112f49a2e1272f12750e6e86c8d3f07) (k 7 15 0x2448541c99a26ab8ce83a4e28d4e7b0a74cd273da2c44d2b9788fa1a4db04fd53ace3048f93899a3e47f4f314bc8fc752783a4c146a714f57214773da3e938299ee0e258409724ea1b0721ac149cecb3aae93a0e252fd30493c1d2613f28d2b1de5f5759caf231264ec5348c47a4e0e17a937e9168713a434609fa51a9c9d9e897c6460a0f314863e41ca36ca2b17)))
(br 95
(br 131 (k 7 13 0x9da5f330f64ee666c9cc4f50d21b3398adeab93355e768ea4c4ce7697a462749f4bd2349c9c4f5218e99a1396c9632393c6c45e62978b9435619d9154356f46e3a1ed9aa322e13f4745d1f4f52b4be3a5850d5be620c64fc8d6b4be4e45d2f21d9abb) (br 96 (k 7 12 0x1527ea9d1739c4ca2a667e9b2818931ed23270939626d1748548c74869a4869fa4a54509f6ca0649a2f0d4a91f40c692e9172629f2a4a142a6ca287319ca3479218d89dcf531948a1143395a561465214a61aa528a47ec26c6aa22a8fa3d1b8c840d4e89ccd652ee1acd) (br 126 (k 7 12 0x4bd4f56c458f64bd0e21e9f771091ee5ea7d9c22c3ba4c7b97d5c1ec892965ea71138d889a471b1135ddbc91ccd5797d1c39873498934bcfe24e0614a5cd1ca751cfc1dd2b3d94abba7e4fd3e46539267214a65e1b31914258ce55913b214a6472711989a4e8ea3647d7317) (br 81 (br 143 (k 4 9 0x27d4745ca9a7a269dcbc9b) (k 6 15 0x1b25dcbccdaca8d854e2c4fda322c9f8ca6aa1953132674f97d1c364bb1ee5f7709b9daee1cc5f0e67b081c4e6a8ca4e5ea71399ea36908bba893946e8e8a9b317)) (br 141 (br 61 (k 5 10 0x424cd13f132332f19b29b4358e8ec1ad697929364b191c9c89a4f1f) (k 7 15 0x43a2e9b1fca912327e8e143191fca926d0e47445cbc6f0da9f939218ba1460e4eb5a4623ca997a2e3f13fa38a99786d176a545442c8e4e2ba2e4908593a3e8b94c8b97449d3e97a466722e1613454a4a91d5892745d3e854988ba3d1671)) (k 4 7 0x8bc9c6b117499cc6722cbb))))))
(br 83 (k 6 13 0x23e4e39ad62d69923ca34391f258af2f2670725f5318c89a4e225271b5154c89b295821cd1e18d3383a7c23cbd40d1f8e87312c81a1e5e4f8bd3651f4bd1b23ea717) (br 131 (k 6 13 0x11d56526b949ccd1625ce3a2e5a71fd1b4345ca3d1f9191d8b9274ce5e8707d23d4223691a2f394f4a497b3717ba3e3d1f4be3a17b3727561436622e47324cb68ca4e9728d97b230ca5ecbe4e9f) (br 143 (k 6 15 0x11349dba368b9918b9d7ada5297afd12f91ab6a6ac29f8da99454295faa312989a4f1b1192551b4d9bac1) (k 4 8 0x13156d215451522a98a33031366eaf4d9)))))))))))
  · exact (br 82
(br 105
(br 108 (k 5 10 0xd1464952248fa2e232814a55e5998ecb1625496a59a8c639528f162fd) (br 84 (k 4 9 0x17e8bc6c8f37ccb11f45596af2d4659bebb) (br 104 (k 6 9 0x15a5996a7f0cb5f96a57a4c9390e28c915f90d57a248494320cb3518969664dca48146dbe23f294255ab1) (k 6 15 0x204a751c872ecaf146bf49c44863ab4891fa953750d9486eca50d1e682a490d3744ea1a5a8f244cc6724e5491e4899084aca4a4c6cc784ac46e88d91e2ea24dd84a444498f19))))
(br 111
(br 104 (k 6 12 0x9b58d25592a50913b524af2ccb1a08f648ca44ecaf32e521fc1e85ab12be9231ccb2be13150919493b2beb2a49530122a6595e548f64891a89) (br 99 (k 5 9 0xbb1d6125a94ea1142b1162c11479aada93abf01) (br 107 (k 4 7 0x1622048f8a89214ead4f50143652c1) (k 6 15 0x28490a72034c555a93948ea565394a6020e24d8fe7920ca153b04a910154a1250a2a60926af04ba4d5a4794e4aac450accb5152142791a5292a582bb))))
(br 107
(br 128 (k 5 10 0x2fc22caf2b853c9d6d8697263b044598e8f286214c78ca6aa32365194e49d8e1ad5ecb) (br 108 (k 6 15 0xa1a324663697a4e465278391e285fab911ea720e5184653ad4af09b486f22092726da28c83d9371b23d424b4fd5cb0440d2725d725395ecb07b32c9b3187d2554626e46c7) (br 138 (k 6 11 0x12d5853994a3647b0452d1ba493f49e7649e5a2b48f46cc181942b90b9305464d8a326e069392ebf14689b1c28d726394e57982cb) (k 7 15 0x45ab63fb0489b1c9122449ae5210a35c8b9225a260a42b116290a74584f61fe820f6b908c3dab4af2fccb4990240c9332cc7539031fca36bca7449221825a97f4315a8dc9d3526d6224e58cbc8946da329))))
(br 95 (k 7 15 0x2c46b404a7464fd14e80a6c9d202a320e51aec63a062a49d40493a081c64e9aa322aae489424808825c8faa98a840972bb2a454c0493b68a131cc15384bc9d6331cf6cb1615360224e838c67324e972329a91a31a8c9b498a3245274489731d62d1) (br 93 (k 7 14 0x2054ea084da83452336d2bc91c9e0e6722e83a148fa12a30d9838d92a501b688ca1aa12048cae4a9a085cc5d078a88bc0509102d953b2c538ba2bd4745d1f65824e9199d72d983946dd067175fa54d734cd1323323659634cd238386b3749523546c7053d155346d42174fd5c96d1425cd051510a40a9d96c1) (br 89 (k 4 7 0x10a6741c33a0e9d40c83a8c4ea1aaf) (br 87 (k 6 12 0x569ec8c9522327e9534110263db47b6c880aa5093653a4051f0a91c4f69d15d1211ac74a49d8ab2cb5) (br 99 (br 81 (k 4 6 0x4e8e27eae4ad1fa479a2b1) (br 101 (k 5 8 0x31a4648d335cb648cc047ea74ad266304a142626a7) (k 7 13 0x23d1b0fe569154d94c6093b9c9fa137478dc4c4ee724e48544e3626d2314e0f330a78d87f29e0e364a74d98c999073f6a611845537532991f4b549899138b9139d9ac20233b048f29d3626ca79c8b1a469b2c60e136a77e9cc4d91f16c8fc6c588fe4ed8c2b4853c96a2b52e2de0c364853c8b66edccc624ec14e46cbf48faa7071b3633991b3f50715a83c7e46344ad4e493a470746e667b))) (k 6 12 0x2e48daa43f57250d7554a068dc5c3651f5ccdc80ab68da7a818a98fcbc5c9414553b8fc9c6ca2a147872668d99d271b2975cc1c9994625ca34987b44ab4117330dd1b40c6f16d82a7)))))))))
(br 105 (br 73 (k 4 8 0x254ad098ada84b5d5abf2d4bb) (br 154 (k 4 10 0x1530ad625756fa727eca49d31c424fd6895b1b) (br 163 (k 5 11 0x97a86519be7eca46bd4c56a74c7089e056d245274251dbe8ad4077e15b095b54f44ecf1b) (k 7 13 0x1311e4892a4d94248d8d7c192747f363190d31e76bb85f1af830bf94a1b3b18e5e37cada98a323f8324e8fe6c2fb072f1af5313e3c8d8ad3f4df25f1bc792c6f8d7c191f3d8c63745f15e6be0c7b18e5e2865996a5f9fb29434c79d8d747509a991f06c6be0c6b8f684b072f21353139433f4df23b1b23f531b284cbc977d)))) (br 99 (k 7 13 0x73236832ec5691e518712b5826f89183d4457923204fe4720e519828d9543f98c57883409071071b37c7b2ee4620d239d9238b97f37c89c6cbba3c9c84841946d7245134263615ab94267213ab9172af2460e35d31424916fcd412ad129cbf23e50ab6128e8a7898955789529c8fa5a83ab572fd) (br 111 (k 6 13 0x99cdd270958e9fa56c24519264aabc48e5247aa68712a9b1532774712a934d92226c9557b0426da2b50a95793684982bb24e4a5271fd2654d1b4d8948fe9315aa326da2136d15ab5c9d) (br 93 (k 4 7 0x2e5fa4c90751b44c121257972d9) (k 7 15 0x489372713d7e973094ec2163697a0ed12b44d8e2c112e8d93646cfe4d47f212ad519294e449d0c244e72724e971b24d906498934b9fc4b4d94dc6c204d924ce224cfea36088f28c86ac29e92a80902c15a9072648f24c40d3b4bab448c56a5a26cd497a3729364e2318933fa8d7218c1b248c9ce6bd8b69340c5bce62dc6c81a6d7ed7115838732042712cc1c8c4492a42a4d825a8204fea341d72af1b2b3))))))
  · exact (br 76
(br 88
(br 99 (k 7 13 0x34cfd292d11fb293645c95b091af010d33d8c64a4a4ce425253855bd2da3860a0e4b0a895304d76cc5ca13a151c6f9ae3fa1cde37c689ec25272151bd2d9acec47d0e37cae3d96d3450d288ad129074e4fd2722e5fa3bc28d94a5094e42504a7bb787ea9b5126a7ea7f2130529365399682e673274d603230c1c1a76404c1a38d948501b5921544d94e5019a95146cc1365394064717) (br 111 (k 7 15 0x404474d744d091a259996a619a59c263651c55245099493a9316a6099a688d1166bb2d4c1948cd9b93b2f19a60824e3ad135cb530652334d72d4c19b93b3b26e47ad28da429ca52849ba599225a8d1374ad6698323) (br 105 (k 6 10 0x12f0939c95a2e49d9786ccbe36d703f652b92765e93abc25d35978b353c7c6b849ae51f3668e14ba3a3eb93649d97c1c80a8e1619cd1d1f0a78fc85015c921406362e4774f4dd2b53b17) (k 7 15 0x1a2af11766c1cc1212d90733d9355191e4992f28d5e4d8af91e872466f14683a4c9aa4e46cbc41f02b68828ec5d76285015a9224bc908bb2bc8580c8cb5a471711d244da2a90a9360917504a9ac2a0a6e8693b514e4c115b092129c92260d1d9a09731cbc8745c29ca39c9a34712e5d95e489468da5f2921a9a93b015cb5cb3))))
(br 139
(br 105 (k 5 9 0x11514e8f9229ec64a9344274c72e4d18fc8431c95579525d96ad9) (k 7 15 0x8f1bca91d60249a3e4e9b2972828a87f8093a6cb1c6087b54d1363a9c39a46899462027122a38c9c5393a80c6437aa59649abc232c132cc753972ad9a2908b531c51926af80850a5a7eb04b56cb5c5395e485016b880b5d820dea132d2d47d8e3059a1faa1254891352b843011a5b2bb))
(br 145 (br 111 (k 2 2 0x304d1) (br 99 (k 7 15 0x14f2bc3f9b24e890a1d762ec9617d1f32caf2bd4c1fcfda99bc578fd26ea6210be1f91e3f93f35d0753d1f1fcaea38fd1c47f3788f1fc5d8fe6f0ff8f51c404c6219b23f9763f0aa388fe4fc2f53d1f1fcc657df87f23d47cd8d93f49d2eeee69127808fd6c9014e8afcd901366ee7b1215d93b1d) (k 5 10 0x23e1dc7124e9ba3e839ec6f57b2c5d91eb31215d8cb2d497aecaf80857cdd1b275b24e652d7))) (br 151 (br 111 (k 5 12 0x9393a6b01424a935c2a596b52125ab4c499123fb44cd0c6238f63f952c1) (k 7 14 0xd930421d7230596a7071154a934c38a3240da68714e809b26f6599aaf0549ecd33455e4050e499722bd1b40c90922d32e54eb310944c576c99a32c4492ad3304cd57926464c1364cd83aec365a64187ea33294348f2747149849aeca334cd132ccd14e80ae4ad3196a1a260ca45cc0457a9cd93d86ca02bb29ccd142b52b50ed7)) (br 73 (k 6 12 0x1725695e66b5d1f41cb332c306524eb7c5d9ae37cbb35cae37cd7348df18268b5e3b470b52a4c12ec60a9cb36f8c12d4b32ed5e11f4cca75c95ed32ccd91becb838ad2bccd2edaf53) (k 7 15 0x569fb3f41c8f37d1f1a6599766592e538bb8f9be83d4c598df32ece2ed2725cd71fd1f37d162cd4266d04599a6658fd41e3e6f9ec2e6526f952849a31d1ae8f9be838cb34cd7406a634cd72e4c72ce8231e3a2e4d12b4cd2d416c775393a6ca3e5ab1caf2426c92268acc539ae4b84b8de71154a957b2c3f63e6bb4c34ca9659a26b99a6396a60b7cf73b))))))
(br 73
(br 88
(br 111
(br 169
(br 107 (k 5 10 0x25e96a53132d253cfeab92323151989a294a9696a131d41c4a65e9da0f21) (br 93 (k 4 11 0x1578994ab695e69a3a87425670d343a1347) (k 7 15 0x21d073887254abc9b123455395252998ada29d6755d1f41e7611e4e8cb310fd98ada954f529252d18e8afa7f8713a4792e68d5c9ca52a789afc3f55e4db744baae8390e4d91f41d155b54f46c989a31d5f9314ed1d29d6ad31a2479362b49b69966022a6ce2428894cd5a7315a8f53b341125f8cd0e55b43071374ad39a6ca95392e15b314ee0ec1)))
(br 157 (k 6 13 0x894e427a89ab5494044fd3356a3b315f9ba21c3715c578a9d3a5c84d1d276888eb45ae2b50137583291014a57e579466e9ae6996a9d) (br 145 (k 5 9 0xee8392f6f1315257e5a9826e93168ca4669771b) (br 175 (k 5 12 0x41d33425272671b4a423a90b0298a1365525039491d34d3a29c94c9e372f) (br 181 (k 6 12 0x9ca4f612136f2071b2cf290699fb7d1a767292aad448094f932a4dd948bf2ecdd304d1284cd8d8b39bb29276c32f) (br 193 (k 4 7 0x244cd2530935c49cd715b099493a49e372f) (br 199 (k 5 10 0x24f6126684dbc81ca493c6c344b52ec93b5c9394ed323a89afe5234d3a3351349e372f) (k 7 15 0x69a6a4064f1b1ae69a746ba4e2d6e249d09beca447d27b086ba3c9d426de425278d8699671f40e5347127b092db79278d927424d794f2c4e91d4251f4792744e37bf0871dc9729cd71af932a4dd9491d4e836c9d1d4ce362d3612131b4a68fb31278dac24c51349cd7949615bd29212a7a4e99c6e8fa7236b086be4ca93765220699ca56f23f6121293c6e8f9b))))))))
(br 107
(br 96 (k 6 13 0x4e5213645688ea3d2144a026cd84224dd504abce6a2a3a7a8093d6c8af40cd947d4c4c595335794495725f7b28d219c869245b30d29e979213664f29) (br 131 (k 6 9 0x2bc4325c7349c989b2bb21a909b25db4c47a1a1b32151ea6d122e4c53b49e2a50cd3a393b49db2b9) (br 86 (k 7 14 0x246451dcd155c69cbc8aade9fa42a59695ed2128e7224339ab8d14269a2ecd397d7c9cad26895f22ed34bd7284e84af91e57e5f8b2421fca36865ac0909225422fe765703893731294cd9c9a2848bb4e6526d) (k 7 12 0x1b2aba6a9391aaf2ec40cd3a3a469fa2e4352926ab92ee5e45c53e07470cd9fabaa8a9696cbec221289d1d2f1435cc8d0dab88f2745bd3fa1ae50da6961434204373f89d9aae445d2b5c9123bb4c46aee72a3))))
(br 95 (k 7 14 0x47497c2457d3312f9d95d7225331529434bd1b84ab44765ea3a7e8bbf42e50d4ccfd1ee624c64256886cc4adb6a4f0710d9391e424a1252b97e89118cb348d3b83b64236554352a34922c110a1fcbb2351b4793149d1d8388f09b84a831b040d0a8b98ae5fad1) (br 89 (k 0 0 0x0) (br 83 (k 4 7 0x1fa4bd1741d5a51c56c5d0751ae4b5) (br 87 (k 5 7 0xd126cdd365071b2c10718385cc1d0a4bc1ad7244c5d46d3) (k 6 15 0x17235832ae4e251b4c262b949c7b839177e9120b938c1dba20eb9245095682b8daad668ad15b075d9820b91dc892b62ed351a5c8f)))))))
(br 111
(br 78
(k 2 3 0xa94247d)
(br 157 (k 6 15 0x16b01345092723cb056f202a3d8412e6ba8e93afcb52bcb3688f2262bf11d1b48d5f95e5995ad1488bf2d4d724e3cb2e024c4ad136496095329) (br 145 (k 4 7 0x27a8aa3d1b2930d12721cd7c488b46aa729) (br 151 (k 6 12 0x1aed12a4c110e938c125ca92ecb329cd31dc6c939a624ed11e491404c19495c49c8d2bf295a5824494269896a0729688b354c3466a02488bf2d4dd2eccd50856ca437ce58273) (br 175 (k 5 8 0x425314552910360a131d13344ece53aae6ba0f53) (br 181 (k 5 7 0x28a86d05292ce66a3460c7423e3e25ca78da0f53) (br 193 (k 5 10 0xaf4728f1b127a3c34a086bb44a1304a9a9a06598ee8f) (br 199 (k 6 9 0x24e84c6d7d5bd0d4a46895284c748da0e1245734e1a1aed1424a1304a94788395a57b44bb136c1424e753) (k 7 12 0x101426362cd1e8696794d044c58284c743994f55cd71af072b88d8776755c68c1cd7378d14a501424d7a38698fe4db4509404a94750f53099c6d6f5848f4a50da096d252488f280a13352a4455a284b4cfda9e9c25cd741f4e41d572b8a94750e0b394a2ad1285392728aa52c12368ac045dc268f9b)))))))))
(br 107
(br 78 (k 4 8 0x7eca5152ca02b92bcd9) (br 134 (k 4 7 0x8ccf460a33292249134449c8d26d825199701) (k 7 15 0xd395b4069e9ca46c12ec80b2c6882fce523609424059a65a3c519238385e5691221d4da391d1a72f2ed3f40d2725e3051668c651348e525386325493ada9a85b2d146659f4dd142fd6c84ed2d568faaea9b41247891a283a4e49d8265c762a4b602b9)))
(br 95 (br 105 (k 6 14 0x1294243ba091d18459b09939892712e93c7ca72ed33456421a459288978f7091443f6528ac84c9cc462184a31452ab922e49d1e49d17659175188ec7d1549e0ed1236819a291) (k 7 13 0xa32248da1a47a8443472ac8322490d47cd2c12364ec2457839d1c971dd2745c8f8d88fa8e99a02b92668ac648bd6493ca58223f571dd4745d464bc9da3a93c7d4724f1583b443ba2e2528aa3ec12149d938afa8f6720f531de664a41d4c62a92ab917301424890be378aea15d87eae519405091faa13446d1dd2e5ec971dd072025dc5d46cb)) (br 93 (k 4 6 0x2e4d9142669826ca5caf) (br 89 (k 0 0 0x0) (br 87 (k 3 4 0xa368ad495) (br 83 (k 5 12 0x2824ee62908a21d8570cc6245ae4d9244cd2126c81fcbc6f47c8f6095acb) (k 6 15 0x2a71f56d6b4bd4745499a1e0eb92b4cd23e37a5e56855c9d46e3ea79b297d4d8f2a691a7637a5e8b11da79013665e2a454b4c9d8fc5d2e3bb2c11d53c9ba9c7d151454c6a73351d7251d5a8f)))))))))
(br 70
(br 82
(br 139
(k 7 15 0x139224a91828c8a9adaec9d29c4e479609531511915957a2479284a9658cb26c7f2c5826e9a2146af6b856abd770110127632448bb34d531f12a47e328098232c7d5a962688a11f495374d163858adaa116465ada519f4892429540463c6576345a6d9)
(br 145
(br 61 (k 5 8 0x65b5d1f10365abcb322a949a24059a65afc2b50d345626c93ac70c14252958a3e8a93adf) (br 49 (k 6 13 0x1628a8c2659364e9b2c70b163aec970c128d8e659a2bf18e3354665906284cd5db5c5490d609a2df) (br 43 (k 5 7 0xc732c5f92e63aec609a2df0c78aada95922d717e6b9966c97687) (br 37 (k 5 10 0xb331c4d9064598f571628f8d780db4659bf154ac910c7459662a57687) (br 31 (k 4 8 0x10ec7334d722443aec6bc04639a26096ad9) (k 7 15 0xa934448b64549a26ce24689ae5f9beb1203594a4549a26c8a1344d9c490d58901aca520f22a809b22a4d12856d246e22ec9d36501c4ab29486c4256248a325095268a026c884868e66393a391a25d1a2658bf25d762c47f2ec9d638c1345be106bb6b9bc5d89d2ed8e838bb275be6b85db1c68afd0735c4eb7d0e33))))))
(br 151
(br 61 (k 6 11 0x1012a5090a94a5096fafc5f91e59a0ed10a92c57ec1089808d62bd074e8af23c812850353b2c548af5893ad312958a3246d198093a53b5c0eeaf659a258982d9) (br 49 (k 4 7 0x7723c9729d072526cb5c32d7e345be405ae87) (br 43 (k 5 10 0x344c12fca732cbb12268b4cd7364659ae345a66c97687) (br 37 (k 5 8 0x32cb323ca741c5391e59afcd70cb86892364d3398cb4e91e87) (br 31 (k 6 12 0xbb37cd70a7224b18688334ca322d0235c9247e0c5f94e89a9e579af530af35e028f865d9c49949b36b1a66c9af3b0d947a369ba1a23d719489be4c59d9ca123ecdb5880c34699cc8fa99374367687) (br 25 (k 4 11 0x699fccb35c6b2246baeca7274d9142689b287) (br 19 (k 6 10 0x6bc051f17e6b94f293645f8836bd4c344071b249b3b26508a747d9b6b14e4e9b33b1ae5f9966899a508d13644e91eb1266808d3a3dc453a5729a98d13667687) (k 7 12 0x1cc3b2748f9966c924cd2844e9892a6026c90d2748f588bf35e535318235e022763e6c8d7167676fd9322c4911624e3e5232cb323c438cebf29d07106d7a984e89d0e91f36493671a26ce4c809b2a117653a3ecdb59bc9ba1a3465232cd7364df3b))))))))
(br 157 (br 55 (k 6 13 0xd1304cb1822bcd337c7722d9681197371be699075f9cd0d27458a32609a26cb1c34ce69ba1a6393a87) (br 49 (k 5 9 0x1fc9729cb318283946bf34ccb202225a260b7c83a3e5f901112d12a5be87) (br 43 (k 5 9 0x2fcd332c44b44d918e2c4d12bd666986098e6ba6eaf6594332d075f8912850941cd1305be7b) (br 37 (k 6 13 0xdf34cc735cbf14e6b85e29cbe83a3e3f97f5f0bf40a6e398d32cd8e868fc6f8d38f91f1aca75fddc6f8fe34d7f470d16587329c9d31dbe7ea0e87) (br 31 (k 5 10 0xa35f88b659a6814dc599a65f9cc659a70d10d345626c94ec72529ba1a3f4d932d8e87) (k 6 15 0x182df31cd335cbf18e31d624e8862feb6538df808fd37e666ca0e32cfd41e3f5f1ae838b317a7e5f8d38f8c7275bf771a641ccb5f8d1305016fd1c659a694a6e4ea1a2c49d3658e87)))))) (k 5 9 0xcb2cc68a026c99767152659b2490fe8f9be8b15268b3426d7e59996639b2a1)))))
(br 139 (k 6 14 0x35c9899a24f31486f2891ae5a9ba5458e5f8adb584dab507a38bf91851b5c9710d6b9baaf2fcc7608dd908c134cbf80ce4a90d12a922d9) (br 145 (br 61 (k 5 9 0x7f6b9b2bf28caf2cc46d0e6b9226695ec70a94a5a2509badf) (br 67 (k 5 11 0x5d96a68b5d272cd1f2bcbf15a2ae712b48f28dfa8db1c579ba31c9d46d295d8c72a546df) (k 7 13 0x1065db5d1f37cb30836ba1266922afb1c4dafc304af245be6c97e2bccd2458e11e56aec836b9bc305be578cd2bd8e5f82fa8c7726c830c736576359bdae271466f9164d9665d97e2fcbb15e48b1cd7378cc2458e4d95e5f84a5828395a47aec836b84bb349135caf2edbe4b050a8c7723c8326dae2458e5f8df36457b1cbf35cde57))) (br 67 (br 163 (k 7 15 0x63cc4d11aec0a632914e6f97e54c2493a12d90639ecbb2163631cdd3455a29cdd7ea0e34d3340dbe4b1522fe7235d814c65237cbf2a612809096c8539bafd1aead41c99a06df2580c345ae53966639a66f8dfe38d95fa5a54a03350d93457e6998e6f8e46f9ae5d98e6f) (k 6 8 0x37cd71ae6f9a643537544736b20e37cc7379371ccec838bf4b4a94046b9a76b97d4c31dbe569fa839532751b4de5f35)) (k 7 14 0x9b98edf1aead3f5071ae5794e5f8fd698d163a049c912549b2848df4dcd741d1fb59bcaf8d331c5f9a663efd024242bcfe3594e8fdacdfb30a36b9165994e2b57e698913358f470ad6997e63cd4698af28ca76b83352e5194ed7a391b4de6a2ecd9305093442cc8b28dbe5794e47976cd0ad5f99a9115e4790653b5cde34cb329cbf4d45fa0e539ae489bcc72f)))))
(br 67
(br 88
(br 111
(br 145 (k 6 11 0x11f39a524a5168dafccd15a9ca42949a2344f6c719aaf2629495a689ba6baec25aaf9c58e4e9fa3f952a3) (br 151 (k 5 10 0x3193117c97459293dafcdd11b449764a9bad311fa993a8db3434d272a652d1) (br 169 (k 5 10 0x458e63dafccd35c94a128eb4cc7063c7e3a81a0e8d8d33449731d9a6ba1347) (br 157 (k 5 8 0x24280a25392746b95a6e89aa5ca92b456aea9b68ca43d87717ca135d46c7) (k 5 15 0x4a942236bf3d9ba6899a6b9764dd8c399ae4d94c8fa8c8ecccd31a303)))))
(br 99 (br 141 (k 6 11 0x18d66899394264727127598e2459234ccf67f3f45cb4c2fd6651a6669a4634e035f1a7530429072734e0317) (br 126 (br 139 (k 2 2 0xd9272b9) (k 6 15 0x11f4fd3723aa32af1334c139a39b2a8d5d7ea7a6e579094a63e5b67f231a617256e14b6a56bd927aba7ebf91d7c1431d44d09a3d4c28f361a27b2b61ea8f0a2be5b3b)) (k 5 8 0x13534c426724c5092aa80873399a93945d3b58484a724ad5e4e2cc5322c349ec689165dd5cfead))) (br 105 (k 7 12 0x2fd5325c80b5c80c5c869724e8d95462e45ea62e4d146cd9a3c1c93a5e6b8974be2e579ed3b05fa15854b65e9d94e839218bbf49fa562aea78ef3b4ad1b57c96cbdae46d2f8388aa8e80ae49d4346cc6e2ea3) (k 7 15 0x3644d91d49da26e9b307106404d151d5f2d497a2e80ae5461729ca8c48d470746cfe15a631467f5d909404bb2d4d14db5c818fe4d96aa711eaf1a2a39b2b326a4d952284b93891e252b97e838cee0e46cbb26dae0da86c1c5cbf5a2bf))))
(br 151
(k 7 14 0x51b64449b22cd423452913a86a531911c539c55e4b93349e0ecb0b33351e659474f4d98392e2a4bb274d91a3335785ab64d18bb4c599760e28ca24318e2b912e818c6a1658cb3f48f14ea3a66b9244a9699a2bf19a0b2948f3275b535809225085d9a6bf33495548cb2bd0147da2df0fd465761a68c9fa96aecd9197295c922509a2177191c602d7)
(br 142
(k 6 12 0xdecb5d8c724ecb8a91b94a6631cbf29d073763eb924429d21455965c9ba6b98ea119aa9252518bf31ca93fa0ed1)
(br 160
(br 139
(k 6 10 0x4dd4c6320d0317657a8c5c92268b4c4d976b1886819474f51b3f5a62b4af2ed4621146418a3698cb3f6a640cd328f6634cfd018bf2ecd33183c6591f29d7e365a67b)
(br 169
(k 5 9 0x63b7c6fc1ca7a6e6fb2cfd0d32fcd78d8d734d9634cbb6f8d9839fb47)
(br 175
(k 5 11 0x8d95a659fac747ca71a70735c81b7c6f9fa83a3f3b)
(br 181 (k 5 10 0xcb37d073f46994641ca332d3959a0640ece668b340d4347) (br 187 (k 5 12 0x5dc6d5749cad29d1f2fcdf23e6fc1cfd20e6f9fb3b) (br 199 (br 157 (k 3 4 0x32d0737cfd) (br 49 (k 3 6 0x2fcb322ccd2845d) (br 37 (k 3 5 0x6fb4d032cc8196657) (k 6 15 0x2fc97334a159c1a71b32cfd63a6e93a3e539ae2edbe8387eb1d1f35ca737d07e58cc4252769a0657)))) (br 157 (k 3 6 0x699aecb41c54b7cfd) (k 6 15 0x34cdd2fc971967ed9ccd28431cd335e3647d4635d962edbe344d9839fa19653a0eb31b2d340d33e58cc37da68195c37da699a06598ae4b20e658a75fa3e2fdbe7b17e59916669035088b3d8ba63))))))))
(br 61
(br 196 (k 6 14 0x11f32d0737c83b5c35ccb2fd1f5c98e2453a868df28cad3f53994cec6998e6ba7e6fa3e122fd9491b37e477723e37d1f41e776b1be8fa0e4fd0735cdf91d7c29dbe4ee0e32cc737e3f53) (br 169 (k 6 14 0x6bc64a93f4d3136549fa69c5c485014e5093666a41d1b8c952699fa1af193f4a934c8d9fb17b88e46fa02539b27ed646f8fd34c6fd9c8ba3853b7d1f4de7729) (br 214 (k 7 14 0xc74dc8f9bf4724280d34669436b20e37e8e42521b5901a6ddc5f9ae6fc8c639965797e8fc5c63a6e8691f37e8e4e501486fa31d3723e6fd1e6a3653921b214069a344d9405212126ca4280cd6ee2fd1f37c6fa3f3b536d635cdf34c9ca0e6fceebe32caf2fcc734e2fa111f37e8e47c8f9bf47bb901a686997e6694347aff44639a647eee365019191f37e8f71) (br 145 (k 5 10 0xc72bd072028fafc5fabed737c579665f9ae6f8845f9ae6ff44809b26fd646ba369c9bf29) (k 7 13 0x32c53afd1f37c2f8cb29d7e8f9be390df32e02539b3591526c9a32919653a0e41d7e8f8c76fddc938af2fd969c94635cd331dfa2fcd78389d31dbe2bd1f2fcdf1bf770af65a72518c77ea0e6fe877e36515ac8bf19663b7ca32b46c95248bf53994cec23d965798e455476991334d7e18e178fed72fcd31cab317)))))
(br 196 (k 5 10 0x41d1b37c35d967e9be83cec6fa0e41cd737e475f0afadacb3f63e6f9ae838fd37c6cc1e7753) (br 169 (br 16 (k 6 12 0xbf37d0735c2b4fd63a6e8f9ae538d7839bf470a96f9fa838a237cfdaccec8fa6e839be6b97632c8f1a2bf1fb1f1af0737e8e3f47f26cbb34e2e3f50737c515667657) (k 7 14 0x31ccb0fd8fafcdf35d07069b2cfd63a6e32e3e6b94e2a4bb6f8a73660f4709b5b4d32a5be4cdfa35cdf83cec5d8cb8fa6e6ba0e6f8ad1a6cb23ca74dc5691e65b5c7ec7c6bc1cdfa38fd1a6df1bf079d865c650746c9b34cfd8b95c3f51b23d8e6597e6b9be8391b14e6b9a6cb23e5fbf454b7c6cc1e8e41d1b26cfd34e2e0f)) (k 6 13 0x13f41c8f196bf47cdf206599a64b17e8f9be6323e6fdac8f97e6b92783a366fc8c7ea36839ae6fd7c47cbf35d967e9be83cec8097632e3f17))))))))
(br 61
(br 82
(br 139
(br 105 (k 5 10 0x22ab9564b09ba8a95257a7b394843463f190b94b98e344dd31d5ed9) (k 7 14 0x10316ccd0fd17e7eb7a5e3fa8c8b1162d99a8f26c1fc8f47cc63f51b219154051f3646ce4c6ca03633992d47cd9918971bd46c71827e99a63952af20650d7f40d1f4b92f93849edebfa068fa5d1e839ae306b785b54c041ce02a71fa4e952d926a7ec7d155795363b2c2e4a93f8d64492746cd731ccb80901ad850a7665c068e4067a35cc7588cb2e4c75388c9fac732e3ebf))
(br 145
(k 7 14 0x275153646b93a6e8fa0eaf20e2c4d9274de1f8ad2cc9726cfe524cb4b51e46cc12b4fd9f907578c132c60a123a9b258bf5078fb1c8fa0e0af7eac501639012259649c638c793c059abf11e65946af8571475f5dc4b9ac93d1e7e4c521237151278d947014a57e1b2972fca3979831fd5ed71a26b89ea52bf374d731c54b44c1588fd4263e8a93adf)
(br 163
(k 7 15 0x50cc128c8aa3edf3f50718e3f5ae658be838d328ccb41cb35f9078f91541d2d3f4b69fb1f49dbf9b101435ae2f9968397e8f9be4e5433f50737cc1344d94250158eb450ccb5fa0e8f91549dbf771828f99635dfa83909344c16fc741b32741d4e344cb5f889a4ebf698d34d5273f5be3f49aa4e45c4c8c9faa31b2d350daf2f)
(br 169
(k 7 13 0x538ae6b98e5853d31eaedf0c15358e599a66b9be7ecfc9499663a2aada03370a934dbea694d56982162c737dfb1f0d9244d12c58e18e5cc548929cb15f9ae6fc1c464a9579be8395725d0729ccb3357e15e9dd5d0769865ca4d9232a1c05af2f)
(br 175
(k 7 14 0x455011335f96669859a9cbf658c77ec9c809b2538c7609fb3f197370c718e5397e89d8596146c734dfb1f09eacd7358d8e56dae65c1c1fe529994e8a93a45602df1468399a2ce45967270d1304a13882da74d94dd1f54abc57afd076590928450a125894ebf374cd3043fb45be49d670dc6737d076989d15ed91435797f0129daf2f)
(br 181
(k 7 14 0x2de57b1c93b7cbf47d071beb3a7e9ba3e83e9c6b96f6fa0e8f9bc93a6e838c735e7e6f9015f9198f90737cbf47cae4fd3737d0747cdf410df8aab6948c78f869c552947cdf1d1be83a3e2fccb37d3f41d1f378bf2b73f41c4ec7c4e1a73f55cbf37c6f98f1f287072be245f8fd9fa6e838a76fab6374d932e3f770b357a068f92e334c16fa0e146df50ccd32d7e29c9d28701365ae1ae3fca49d365a72f)
(br 187
(k 7 15 0xb7b2d5f2734cb7acebfb5d0724e83afc609a67ecfc2cc63659a71f05d32e6a548b34ce4e7e9a6df0a36889aa323646b4dd52af40c9747d072fd96162af25cbf69935213273f44eb4dbe08b699faa1ca4a1c05af2f)
(br 193
(k 7 11 0x41d1f4dc8932d0d1beb38d32fccb8f8bf37e0e9be9c32c4bb4e3e35d7e49d076f9370df8faae83a6f351be8fa5247f1247f5bc5df95c5f8c13f64e6f8cb9b8df838d332e3e6f1334d5032a55e4d4cd305273f5be83859abd0769883877a31a6a1d9cb34ad7e32ca72fc69a2c5894e9e9b26314b49e86774adaf2f)
(br 205
(br 151 (k 5 8 0xd108b93aae81b2c40cb35793f2cd7ed31a260a023f65299b7c2c501366de366b628cd33594ed7) (br 43 (k 6 13 0x3f67e2f95ec732cd74dd0718e3f5a71f1ae83afc839fa69a4edf1fa55cd33f5be6b86b4fcdf938df83a6e56d6f59e3fa7) (k 7 15 0xcb4a56f4dc5fae45196665b1c9b9cc83c3463a6e5ca1a43493a87290490d2c280a8a39a6e868bf47e5209be8b943463a8a39a6e86df7ae23f1d2bc834cd07408df59d3f41d37ac93717f1f41e6a2fd6717f3f41d371a65fc7c4fa7)))
(br 151 (br 107 (k 5 9 0xb127494a9c6994689b6449d358994627e2ba6aaf52d274668701) (k 6 15 0xa1a5d07202cd0b31dc5e8189613a715b4d94d5192ae35a6ea95794b44c8340d2e8fa0e5fb2c4e8a9243334252993ada3366a7eb7c579078f93a49c9794841d669fabdb2d3)) (br 55 (k 7 12 0x555435247ee844a672de9133518e6ba0618edf2b507304fdd0e9c34cfd938c13f67e6f8d94f60e2763f890d75c93a364a72758e4061a2753731d0d58eb44e64ea19fa1bf294550147f2a1fb3f37c9ec1c65c7f123f4699cc699fa5d20f39434cbd093743501acd04839be94a6634e3f1d) (br 43 (k 7 14 0x14324e699fba11b280a137d15741d43de90737e7237d1f634d765a1a0fd9c99686e875a3649d40435e326fa4e699fba1d38d31729cc9cfd50e9a456b3410af2ccd369e7e1a6af18e7f938d33f5276f8df1966f97e539679ae9e3e50e0f8923e839be275b91a67ee869a59d5741f131d) (br 31 (k 7 13 0x4dd0d26f4d26e638df47d3741f665bcb94dd0dd0efc41e7265a1a1b27343457a3e9990620e0e8120286eb74e1fba720f3932d0dd0915436b3410b129c57b658e37cd747e5247d4920d075c93f41e1b8925299a3f1d) (k 6 12 0x13f37cbf47c939a6a19fb4d0bf938cb8c9a67ee84809b35909d6f9ae838c734cbf8fe24b7a7e6f97e34e3eac8a5c9d6f59d574fd0756713bf1015ca1a50cfda0eb4ada52998bf34e3f1d))))))))))))))
(br 145
(k 7 11 0x46c83a36d112ac12b48d91b41cc12be4e41d3946e6a2b46cae44ee1290a72a8c74af7eb1c9fabe13f3fc6c49e8ebba5d7e23c8325d8e1fc3fd7d462369728e5e4bd0750c83982939ac9b18e7f57b5c28527579226e8bf6b8d135c9ba8c50a5d9a254dd608953458edf)
(br 139 (k 7 12 0x9393656cd14049c96a5f9a351366d6d712e4595e5f851abc9721a8dead6fb5b4c3f8ad46da6939fac720e8d880ae51b4ddae5f8b9365014e58f3503fa6aa1a8c8f26c8dafdae3f51b41ca335da62b51b24ec13f58f47) (br 163 (k 6 14 0x2fc9cb5c63b0469d0c5bd2b58cfe9f98e599a68fa8cfd41c26c91426529b93a63b7c849a26f8bba2693afcb328d07699350e72750c5fb4daf2f) (br 169 (k 5 9 0xbf34c69a8631b5c6ba048da3f3518e5b4d32a5be47d5a31dfa838638a15ab7d3950cfd41e6b3b) (br 154 (k 5 8 0x26e63b7c6b9129cab5433f5071ae598b36986bc6c56ae57f2f) (br 181 (k 7 13 0x47c63b7d3950c63b04fd106a1c1c2be93dbd0150dae50d135f8bf638ad3f5a6811075f9a66f8df28689afcd32de9697ec7408e428cc16397e31dbe31e6e4dcdf6ba0e8f9bc89966344cd6f9076992734daf2f) (br 175 (br 151 (k 3 4 0x1a2df34ca19a6d7) (k 6 15 0x35c99b7d0747c0fe3b9bea36b9165794e41d435f9a65bcbf63a0463a0ecb94e99a3e2bca72fcd331d03b31433f6decb94e99a3e29c6fafcd316a9c97ec7408e47e9be838ad50cfd41d024b)) (k 7 14 0x2135149ca91be93b4cfd0df9ca02848d731f4e2da54b7cc13f54341eee182df41c83afca724e7e9a6c71be83b5cdf7d1be5f8fd639072b4a88ad93a86d73f4d337c3996a9cb1d02390c76fa72a19fa60a0e2fcd31a6c74092c639a631d272a4d33f46b9be9ba0e8fdf4de584c14e4fd41f7fb316641d7e539ae3446f952a19a2bf15ed322641946a189769b5d032f)))))))))
(br 139
(br 64
(br 88
(br 49 (k 6 11 0xcda1aa29aa8c539b22728dcd4fd51906c726c1b2d751906172448eea88eaa34b94ed308530503365ae35c8363aec5698247936bf) (br 31 (k 6 12 0x29e0e7e8a71b54656b4c4b95ebb15a47b5c6095abf09b6b88d9fc9b519163652e26cbb5794e0fe3ba8c712b41c572a72bda61c4c128d8e26d7e57) (br 25 (k 5 11 0x8f6ba8c8b29c9b1076babc1fd2726dae57aeca90a326d4e28dae28d5ed318235d5abf) (br 19 (k 6 11 0x1826ca5c3987e9bd4641b1c60abca711e538e29388e4db5ca90538383786d467e95a28d1bd9853a8d073f4adb59073f4ada9b4c4d916bf) (br 13 (k 6 15 0x6c87a2396a7f5191e285034db5c971aeaf29c4b91e41946c70a731d468d9fa176b9254a74295ad30ad69936bf) (k 7 14 0xc12bc519163f976c708f4db5ca92fc7e95a518a32b6d62b4fd9d9073f4ada9b4c1825a9fd2f23d464d8279faa322c7f63811ec13453697b5d5e1536b8e68995e7f49cfd1729b5d850ed6a346c853f4ad286978a64295b3b54da615ad326d7e5708f11c5a9fd464d8831cc364e27ea8d8e25cc72bc639bc6095a7e953235d97e19a24dacad3f4568a67eceda60f))))))
(br 49
(k 6 11 0x47c80afc34e7ea79015f91e8f95c4792e5f8c732cbf34cbb2bd4c6ca3e4e8d92769a31ccb34c4eafc3f916bb2bd0432d4e5191e5f9a62ed016bcbc2a57644a7a68863ae4a9304d18a8d18f93b1d)
(br 37
(k 6 10 0xd92ec9d4042a5a6406863660641d0429ebe8395e365152750134d4c23cc16c9198f88380cbc8aa3e4ec745f8ee479135384a9fd762ed1635cbb4d9061768aae491365a657)
(br 31
(k 7 12 0x60b650147c5da02454d9406a7d114641853d7d072bc83a991f3640635cbf404a747e77412028fcbc3462a8fc748f91f908b922632489826892346521176578c19dd0469d4c8fcbdb232d1b0a7659765fcbc9dd0441d4e0257)
(br 19
(br 43 (br 169 (k 4 8 0x3faec2bd2140e327eb2cbf1b2d3) (br 181 (k 4 8 0x69abc8f2fd1f0bf80a3f2f23e47e5f9b1a31d) (br 157 (k 4 6 0x40480a3f4117e2fd1fa0e6d1d17f2f) (k 6 15 0x3651947d011464e606419a634c434111e5f8bf2bc5d95e5f8bfc9b52b38925099a1ba0880a628c98f51e821b34e6c8f972908bb1fd1f4558268c745f9a72f)))) (k 6 13 0x47d015ad3b1b28a93a80d4c80a3e455012035951ea7d120253a3e4051f15e989ae6688480d6547a99a917ccd2854d0d90147e77411762fe3e35cbf80cbc3462a4ea3f1d))
(br 13 (k 7 15 0x9d2ec4191e4dd4c80a3e304fd91901274d9a9f444e8d36c97646e022ec8332cd3a9880afcaf47c8f1065dd4f365713a6c8cb26c42334a113651887064051f9d8831b23c8cb40d727517e5de4da959c6c924a133480a3f3b1967e8d3a3d4caf411ae5c9225498268a431d) (br 7 (k 7 15 0xc120253a3f410e629886699154051f51cd35323e80cbc4ea3f1d1b2808d92750147e821c4fd34e5e3463a10314d9641977191fc9b1b244a3e4ebf456b4ea626cd311e3889256a727ecd480a724de5fc52037d2323f9fa4d9a64de8f53cd95c47ceab389b5099a14e29b2c9b20cd3a985f9467559c4da84cdcd8af23ca72fc6cb5cd397919345218edac6b99632cfd1fb770fda9e6caf23) (br 142 (k 4 7 0x2ec5dd1c5c952609a3152751f) (br 43 (k 7 15 0xd1276d94648dc04485b280e0c8d95a609fb232422e4bb276324891f45582688af1fc8f6c8cb80d4c8fa02274bb1a6d945501203591078ca867e9a747a98cb3f4389827edde47d117e8f9019d8cb41d1b3f6461ae9b20cbb32c5dbf4d3a9efc57a3e4057e47919484d136501a9e6c465216c93aad8af2ecbf80a3f2f146658a6a190669860b655b275154051f9d8bb32cd33f469a867ed1ea741) (k 6 10 0x182d94049d47cbb0af305b28a93a80d4c80a3e2b4c13f646454d927501a9f4480a3e14f5f41cafa99154051f51c8f9b24e80cd2182d9275154051f9dd04365762fcbb8f8bb35e032f))))))))))
(br 82
(br 49
(k 7 13 0x5d9a73f53c80afc8f47c4b91e8f9015f9a468a026c8cb2ec65afc7225c8f2fcbb288bb366b21fc8f176971a6bf34d4c4d92e638ad698d13057e1fc2f2fd76182c732cd32ecbf172609765fd34d34106ca325d95a60a9d962edae4051f5f91f4f5a72f0c7244d12a463b062a46521304a95d93a46489244a9504d18fc742b4a36389720c8b1223f916c729da62365ca1ad731d762ecd134d7eb1)
(br 37
(k 7 15 0x3651f2ec196b9244d12a5a681907411b24ea0232c9b2fc60aecd3530bb6c89d23e3e20e032f0c13462a3463f1d09d4ba0e639ae5f8ee40d134788dd0d13538bf254731dca72bc9d5d857aec89b1d16226c729cd72ed364191528290b6491345a657)
(br 31
(k 7 13 0x11f18ebb1b280a3f531768f8d94051fa9f445d8d9406a7ad11e6395f41caf2026c9a6a636406364a74051f9dd04538d780a3f2f17e4798e2fcc735d47a98c72fcd3b58d72fe76b10d148562b794d4f576484c13462a8fc746597f231fa4d94e0fe8b28d8e28d5e0fa38abc8f2251547c81a9d9648d5310d6b98e2d9fca98ff2f2bd762ec63a6d7e48519244d123651b65a657)
(br 19
(br 43 (br 157 (k 4 6 0xd71fcaf146c72fc689b2d3) (br 181 (k 4 8 0x35caf2329a9fa93b2c65afc89946c71b2d3) (k 7 13 0xd915e478d3d0dc45d97e699a4a19a741182909a31d11e5fac46894320cd3a0941cd8d347eee2fcc734d6213669ddc69a3b59272809b2b1e28d9404669a4608f25ca0268d0453f42e28bf1e547a0e6d1d2e889a5cd726ca72bc57aec8dafc26d4629b1c6cb4c07831078c8fe7ea86365a619731484c13445098268c6465c0489b678a304d93446cc848f99701be8d33f6b353))) (k 7 14 0x4044e9b28094f412026cac480cbc449764e94f1d47c659362a5a6365014551f203592eac5a0f47348bb4f51f8e91f2266bb650120269978c72fcd717e6bd1d63531b28f90147cd9a090114341d69013651f51ea6304c723ca30d969d4d6231ccb2ec68d1d1f8e86c344d948501588d731cd31a67eac6a6484d11a33d2334747e3a4051f97dac196d929d154051fa091f406a647e5e4549d47e3b3b))
(br 13
(k 7 12 0x3646caed1f1064dd4c6ca3e3651f9188326ea7d123e5d89d404d9a9eb43651f69a8681906274d951c6591e4d886a64051f9dd0468a42808a3305b28fac48a9124e94e65ade5d8d1a3a3f1d1466c91e5395e28ca76b95f4fc2f2fcaf5d8bb4185d98e81c653549c60972fd658af1224db1c591b5a657)
(br 7
(br 145 (k 5 8 0x237014551f3646395e4d97e5d8cb6bd4c5d97eb1) (br 181 (k 6 9 0x639a6b1196639a753242688d19ea8e8fc749ea6290a028fcbc29d765797e243194d4fd49d9628c91638591b5a657) (k 7 15 0x4044e9b253a03412026cac52f17653c751f13669847982d94051f34869c549d2ed3d47e3a47d012026997d4c4b9ae5395e4d8af5d8cb14d1350d7e136a314d8e365a64f5151b28ace48fc045d97e699a2638da46539404d91c9433f4d328939404d9a0f145d9a74713665a32699fb59a98af53d1f0eebf23c4dd4f50eeedc9379793958f149ba3b7d11590a72808fd2026c94541e2937a3d4f3657)))
(br 43 (br 145 (k 6 11 0x11f35cbb22c8332c46e028a9b28f9777722a6c8d72bc8fddc723f45f977772889b3f45fa3f7734efc35d36a19fa406efad23e5d9b226cfda9e6c578a36397eb1) (br 157 (k 5 10 0x49c4d996d714349d96af09b51b1c50d4665afc8aa3e9e91248a428c9a218e5a95ecb28db2d3) (br 181 (k 5 9 0xfebb2bc68afc4bd218ca6a7e88f93b2ca9b1c638dad3) (br 205 (k 6 11 0x6b97caf0eebf23c4dd4f50eeedc9379793958f149ba3b7d202388329b8b95a5391e4d90be26d7e3655e392327e9a6512068f95e6cac78a364d122b21406fb53) (k 7 15 0x206a1b1689a5c77146d729c7ea4eaf26c57aec7e93689a86bf09b518a6c71722bdb2d31ae65865afd7658da617244a6c68b4cfd27a449764ea031907f23dae3995eb1a26d9e28c1364d122b2119701be880a6ccb34d193f6b353))))) (k 7 14 0x10147c4e94e6ca028fd0480a3f2f2026ca3eb117653a3f1d17665936344d9698d927463c5465c0447c7c4e6eac5a0f47349012026997868c551f8e93d1771f365010d969d1d63531a66b8d355d0d658a72c51d4554763cec6ca028f8bb47eee284d94ef5a47e5e0a3a3cc5152e51f3450148437672d9589393453d2334747e3b6b18e6b96f2ed1fbb91f3651520377d68d72fd6323))))))))
(br 55 (k 6 11 0x2e4dd304d92bc579162728dcd4c13f5462e4cd5db1c6c9a24dafc4797646d0723d36d70d1484d9839fa2376919b392244550a968bf8fae55a11d41d2e57ae51b27425d7248b1d46d3) (br 145 (k 5 8 0x25c23d7228d9a48b1caf07f5187f23d761fd3657b5c4d916bf) (br 28 (k 7 14 0xa33f51b2b463a6f3b146539366b9765f98c6993653982518a326cbf6b8a36387f2fd1f5d863cec1e2ecbf35c4e1365f94ed72ec51b1c66136d72fc51b1c31aa6bb09b6b97e691447f471724e58e9ba3617e63cc4b9344d94068f6b) (k 7 14 0xbf35d0317f614dd1b31c5c93a63a6e8d8cc5f98e9bcec26dae4b94e579a66397e4dd1b16ac70d8b9334d726c6bb4cbb2fcc631d0729c63b4cbf13f23d4669936d7a38c72ecbf1f89c6b94e6397e6986b97eb923d3746c41922c71364e59aa898e6b6b))))))
(br 64
(br 145 (br 88 (br 43 (k 5 11 0x4d9b29da06d725caf47c518a396b3628f0a80b1c334d72d4c75195e5db7cbf) (k 7 15 0x27ea3a18adc2a02d747caf0bb28ede3456d4d55196a02c70d145936bf17e578d118d76252d12ecc735ca1519badf1016b95e63952224c1254a325caf2a48f5d9062fd361b051dbd2d4058e5786c95f430ed016b8cd35caf6f89b5f89c28c8363880a8dae5d97e4d83058e8b26ca32bc51b7c1fd8ebb202d7378cc41d1b304fd6392e6f95e3043f8eead23ca95d8bf4d9064b)) (k 7 12 0x23d1f182bf37c3649d2ed8e2ec9b6b97e65d4c7e9821ae4baec8326c406aecba99bc5f9ae6fcbc4e519424a93053d5da2a4ec7426dae32d7e4b88b32ca35dd8e6f83faeccb20c9b24e568df7e8e24dddc6f9af2f474de57)) (k 6 12 0x6593aaf23cb93046995e60906a70cb3054e4baec6ca02d719a68982df176658ee41d4647848b4d4ebf0d3579825d91e22c7723d7e538d320daeb1))
(br 55
(br 157 (k 7 14 0x1b280e246fca46f9ae639a4275013491f404a3ad4746898241c3fb7c3f4d29a982a363860a2c9b5f9aeb10d1305be83856b4cb35f9ae0a720c8b2cc972bd5a51b4c4dd5e5fa0ecb0cb948e64eb7c80b5d4b2f) (br 163 (k 7 14 0x41cdf35c6f98e6b8b328a53532021b3574549116651a9eb46fa0e6b8df31cd7a99011be6bd4f5a6913b1d0939fb1b14c7e8fe29a3660d5ca363a3e18f0949c9392e63b34916f8bf28c9b838365036095a83a6daeb11666099612254b4cc134453b2d7e304cb4b87362d276f8bf838ad29c60aecbf6b82bafc3fb4cbb1dca323c699829729d0735d632f) (br 169 (k 6 11 0x15ad31665fb7cbb1a6d71a629d964b91e34d5725dbe29d7e1b2d332e0e1fa8cca5016ba94839075f8bb639014a5ae166ab976df41c37edec2a5a80b1c9b09b83afc23c9b5db5d6323) (br 88 (k 7 14 0xad28d4e29cb322d7e28d5ed32ec25e528d8cd2bcbb3066edf106d707ea3ca325b1b30493a92a8a7a6cc1d8e1165db1c9b304d95f8b31cc91374c126e4ea3693b349719a39922c72bc688e64ea523f58ea314a57aedbe12e4e91ebb1376095a83a6daf23) (br 151 (k 7 11 0x635c922a732c938e6538ee3facc15c7343596af15a609964e8c12755e4baec2e4912a5a66088f658cb28d0168afc1232944a666083faa53549e0255c8934d764eb7c5d93a29cbb2bd23305b22ee02d7) (k 7 13 0x4046bc6527166419c46cbf49b0a95da024e9b231cb32fccb47cdf41c3fb5f1235d3f13adf47d0720e6b9be555632df57c7ddf7e691766ca022ecd9404a2365011ae6fa0e37e3f8934eb43462a37e3f1d))))))
(br 58 (br 88 (k 5 10 0x50c7f6ba8c8b26c83a36609fab31ae60aec60afc689badf) (br 151 (k 2 2 0x37cd7) (k 7 15 0x2fd0735c6c9574549118377b892747cdfc492b9495c8f97e6f88f47c6bafcdf2b90735c5f9bf891968fa0e6f97f8f1f83f91ec720ebf35cdfaf8c735e8e0fe47b1c972fcd737c63a3e4b97e839af53df8bf35cdf30436906838fc47d8e4797e455ae6f95c639015f9ae6fd7c639af47d684d9fac725cbf11e5fb5cdf0a36392e23dae5f9156fe3c7ed1f3623d07202bf47cdfbb9a46fa2a8f93b1d))) (br 88 (k 7 12 0x19a52922244a54790739848a3c7f47d1657c4f47d3f5d880a633507227bf546c70be3f93527f431fd4613551d1e9fabea36382babe7f13c8397d7619a8f4db5c41d8e4d9823f49b305b26bafc13a8da4ecd14abf3056626ead3458e6b9374a4cd26a7eb1d4635d76df) (br 151 (k 4 5 0x1a2bf25cdf0b95d9b2d7) (br 142 (k 4 8 0x11514290a126f95260aec9d) (br 52 (k 7 15 0x13741cd707f6392e6f97e37d2753d076be2483a3e6f97e2ed2747cbf31d073647fbf20e6f88f2f91f66915509162ed1f404d91feb42ec7f6391e23dae35d7e6f95c17c7f23d8e41d7e26c8f6b9bf5f18e8fa0e6f9af4707f23d8e5999641d275f8bf23dae2249d6f83f91ed72aebf1a2dfc790737cd7a3e6c2a4c15da0241cdf2453a47db377) (k 5 10 0x9741c83afc8f47cdf0bb3658e65a6e32e3e839be365af53))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, false), (79, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 80 = 0 := hmem (80, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, false), (79, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1.main
