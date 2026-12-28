import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x80000042000000000000000000000000000, 0x26fffb0000000000000000000000000000) := by
  exact (br 110
(br 88
(br 76
(k 7 11 0xa1a4626d825b9a64ec915eabc9d09b1dc5b47d6e05a0c9228f579434dc8f4b87f46c9711e9153b0c2a4c18d90d5151b3fa1e508a2922c133ca2add5e4eb5c698d3a2aae244ab4dd57275459f8b69a648abcc33166713)
(br 131
(k 6 11 0x14528b3d50a768fa22cd24c24cbfa291f66a949f8ce3997e458a55d9456999f13156b7ac691a9637a36d7)
(br 91
(k 7 15 0x26690cdd8b5150d0c198a7a90a8a55e8246d37556222b511306b2c4af269276268d2454cd8f94223f31456ca9a89b35d0f4fd155553588911cc89ba1ab09833b1a44dd6199a2b11286b279256a18d75153a4788fa23334866e2629da2333868d72bec229d11286373909ca66acb0ca694ec6aca86b34d78888f4acd70ea4aa6d5e4c63f2919a1fc8b23d5ea9)
(br 86
(k 6 9 0xbd4d92252a5c4894a256972ac8f668972447343d36cf044b4c9b669865ea9c27586235222454abf)
(br 96
(k 7 13 0x113619764ed0f4da5c47d0d44889388891c44c4e3351128d29e44ac2a9478712548d3b89c8d33111a66a1e45a3d0d4dabc578e24682a8d2af5498a4ed361e46962446da48948afc2a48330c9326c9594ac25951f4ee8a1529aa86af30d0f2ee6e4a4c586a36d7)
(br 136
(br 56
(k 5 10 0xbd262af4ec5f91e57a9699a1ec3129435379ca67131763cb5c9b9579c850e73372049db48d2cd)
(br 51 (k 3 4 0xd744c4496dc2ac28f) (br 46 (k 4 6 0xcd35d13186899ae1a479669228f) (br 41 (k 4 7 0xc33351335c9c8732ee7ea593199a368f) (br 36 (k 5 11 0xa7334d744c899130af6697b3330d3646961a1a6a2458a8f) (br 31 (k 4 5 0xd744c9d28655ca14d98a8f) (br 26 (k 3 7 0x53d1f4315535314d3) (br 21 (k 5 9 0x4a56f5851b27450cc54d4d22fcf250cb2449768f) (k 6 15 0x30ca72bc53b3487b5c4de731327426d35314d21ae67986b6a6d434d48d3c88d4d5432c8551a49144a3c9ca52448345f9ae5385f9a4a78ee5f9645da251e1709b4d4d33c8321e4521c91221)))))))))
(k 5 11 0x152a18ee4994262e3cada9687d9489d5ca1a9699c7c2fca7619ae334a5508a735c915ea771b)))))))
(br 97
(br 96 (k 6 12 0x8630a644d05f1c49589846cd5294451e2648d1d4ee2244d15c7565abc1fd1e3baf41128f24c95579066baec9b08d57a3626d8ead) (br 72 (k 5 10 0x8f14e6391e8da949b2fcbd22265abc899198face8d8672be86566624649b46d1ead) (br 76 (br 86 (k 5 12 0xa191e46abc578ce398f287a36698724eadc8d94aa717a579454cd134563ec7) (k 7 15 0xaf06b1fd5e8f9268f08f5b89723d1a6e66acb08f21d968fb5c8323e8889c9fcd34455e65a9cc091b23eb7af8b7bd831d6f395c57956541b682d90691a6f3925d4ba18670e79f4de6a18f398c936a512e3f847e668b19c7f22a3fc3c975bb1413638ce51b6392e2667f539a64a47331c7d0e28f43d5ebd)) (br 60 (k 5 11 0x9b5b94f114ea044e9132908aa33114088ca9a8194ab53515a658ad40a94c5) (br 56 (k 6 15 0x234a5334bd2b54b43ed2909a44e95a4914a594641ae9d65c246692e4e8cd2f5968d89d8891f50d5a89) (k 7 13 0x2228fadcbb4e97a2dc7f0e49b5295b292231913a5b89d334bd65c245e94a4e82355ea50a5468c69d2f596274d38d846a749588852cd4bd34c0ce3b8928f50d5e8d56a2411b45622baadd3a1764eadcc72fd5a5e8ad5282a8c6ab9a646a86ad32d1b1365d08d5692a4dc451269))))))
(br 160
(br 76
(br 107 (k 6 12 0x9d57a36458a92849d29d6e23c9329d7b3308b99a7ec518b450a78d9112f48f24c9b9991133d5e7f01cc7d3f8c2a15e8a118d4e5588dade7f2454a18450a9cab6293ac7) (br 132 (k 7 15 0x5591e3999ea918d1926d5ecb11622d3a4b94e67adc5bb4c43a9a4a88cce56f25d4a4eb1c4388fb1c972156e11a43add3a0fec729c8526d42548a132d3b17c9b55b1415f234cd1e46e7e4654a2874d574a1cf652bd) (k 5 11 0x4e426d196393320d6e679a745314246cb55d43579a62bd6e5e98a4cc912f54b3b)))
(br 72 (k 6 11 0xaf50d331434b9166386957b2c54a32ad1ae9dc1c32cc5335525285498e55b5ca55e8bf35ca734c52b3cc70a5548e2cb316131b13b284d7334c534a3311) (br 84 (br 82 (k 5 11 0x266a2aaeb71335ea7649c6c0faab1ec8b26c8f24e6627e6bccc93a2b2d07) (br 94 (k 5 8 0x27e8d8fe47e66d723665a66a69373115aaf0b711f1b32ef641ccbc691b4feae2c34d4f66709) (br 148 (k 5 9 0x92cb47c8514f515659c93dc495a4250a691964d9ae5d) (k 7 15 0xd71f48715acd26c2b68a438fa2b6624e5612bcbf10e2da16125353966a348499abe9451f45797f093351a21196568cb2b51a2d19a4c4871f442c24cd468e42a8d335e8a43a623e8d32bcbf8499a1cc7d06e248fea2b5c9b33502450cb24dae3e91f24d0e669365d20e125964297d0ff1bc495a1455b8cf3946d07272cb174852b51a691076ba6335)))) (br 64 (k 7 14 0x13351453d3b4c49b21aa5516d2309a49d92966924b48c22496452933514d35913b4ad5725286d0c4ed856e1ae8513a4914c5d19c6b98e5f9c45f9eca1aae8f8d891af495274a58382dce29d334a5286b6af597091ae52a1319) (k 7 13 0xaab699a8d1454c51a592f418eb71fc9b0ff5f277434d672a52668d8276dad72953b15a52b367219b3946f125944918535bc8a5a28669ae9dce49bccd45ac9a457d6e2ae864d869adccd20e4ce76bb09b33d6eaf46847dd463acb395357b09)))))
(br 151
(br 137 (k 6 14 0xacded6929eaa98a8cb1cb498d5ed69b7b4e4093a4658e6a53bb0cfc21b6d9c98e62abf570a99cab2629323165247e6b4528aab9575798e2f48f5dc2461c56d7d730d6ab578af5ccab11d8e2b57f33) (br 153 (k 6 13 0x2bd1f13231d96579351835916e8d9836323660ddee65163e88b5d5716e4ca725498a8ccec09d5b9528cb2cc7315325354a535155e94594c245169a5554594a22cd) (br 161 (k 6 8 0x232a2a2a2bd3b47e42bb0a1b18bba2a428ab1c32d1fa2a2a84d2c32d73447162cb09b09651af3d94a8b3f) (br 177 (k 7 13 0x4ca6aa12524cabc669af111773b0ee478af31d4e838c72edae9327623ca741cd74984c4d542578cd88a762bcc54d5194988c6b93b579292de124a511668cc35e229d8bf41d264319a6b8d75e8d741d4229f65578d74dd2b41ee635e222a5199d9cc262b0a42bd534abca6122dc53afccf528c746dae83) (br 65 (k 4 8 0xbd4a54d849099d94b53d3b529af73) (br 185 (br 49 (k 3 3 0x7f47c95a3693) (k 6 15 0x2dcee2f9ae8397ecf18e5f8bc9590935e366b47c8d9fc9f89731cafa5a569da369316e315194d52623236ada9ea5a76669ae4ed5e3327695a968d8d72bd2653)) (k 4 8 0x53d1941d1f1af5b0bf2b21b3b2771b)))))))
(br 70
(br 136 (k 6 13 0x2ad1b9ca9a9aa32c49233b2724653566e6687a36d7099a2b69348f2304711e673310b729cf2348cb0d2c11c4799ca32cd2deb19a62d2ab2749acdd619f93fab94d435355de6713) (br 154 (k 7 12 0x1311222264299aac98e6444cd753d577d2265295e6b9132951f6113912596388f64793221e50b5c9b2956e98a749d996839322be8cc7d57cd9576053bdf887de469a1d63b2d14296c1a196e8790fa6a0f37) (k 7 15 0x26f394351945456856cc55546444ad2ab8feacce6caa513743434ccd44982512663c9835919aace24abab2999c82891335d32acacb39a28a2a3646c72a9624dc957c4ce559988c4a247913a44afa8da8a388f260ce64207726d423c952b741c9984d344c4acce5563293939902a689ca12abbe939b088aacb3941d4d9b9395353148636bd)))
(br 61
(br 196 (k 6 10 0x31cd3244a5a3687b5c609324893a50a62af1394c57a27495196a918a8da66530910994b34213291cd0d9c856ca64313) (br 187 (k 6 8 0x5f976a51094cd349b91b84881535599893389af42ed075290f6ba262a54598cd49ca3243d1b5a539989ae4ce2711) (br 214 (k 6 10 0x12926a94cc4cd24226b39b19a6ae8c12651199c4ca6b2ab8a530922a98a362959a46498af5715654d26529848b49a7394362765) (br 223 (k 6 12 0xd74c4568abac2af2151f6090944d968dca444d319aaf44e6626ba27111395bdae87a968d91166863ce5554f53128729848a1a94d34d529a29395162765) (k 7 13 0x1792a539113658ad1d5828dca432cc158d5e899ae58d1335d4a990909329cd359584865c265234c57cce264a662bd1634cc99a94d7a28bb58cd34ce2698cd44a539989ae13756d5f3389c444e4a1d154a21e69cc53613224d4b454555e5156f28ea2d2d0f4545bc6dae2528aa049cc459a17b3114254873395649ea734d18e62a64315968d96f29848d355c5293265d1465c262765)))))
(br 52
(br 187
(k 7 15 0xa1314c12b42668a86919ac955ca8abce50f4250d5151923359beae2a515a8115d55eca4267a8aa3214a57a77394f6aa90939306622f284cc5194872a2273d57555c493941ca1b0463a668ca2a9920f37acaf444c99ce545658a2ce582304ad28acba1945ab8d383cd44d58262943465355697e1fcc54d57711)
(br 205
(k 7 14 0x11927aaaa1b29226992baaa9134c55594af443d214e69e35ec6352c75ecb7cfcadc862698cd48a84490b099c89cc6d3798884a27394653116e56d150d5288d9569bcc50d45519515024e54544cd705295ec71247346d379caf53220f454550f55c5558ebda8b399a8abb2ca2ce4669aec114a669af1b948d73349cc4e2365)
(br 214
(k 7 14 0x913149d36a4e93952d0fbe935b7a1a8dc44a913b44e6a86a36b8a6498a7247955be93db7a36bd181335099c9313363688ca423e95ce5192473d2268acd49a94b316384ad8eb7ce54b133094fd5622666a62acce54b4550f9b9394249ca9499446368689fd0d4b4257f43d1146e5365)
(br 223
(br 178 (br 136 (k 4 6 0x1233121e8da2ad733455e7313) (k 7 15 0x9fb1d15435454dd1907f55e724de8a2b491988a2ce54343e3286a948ca8a81063957134dd3b9ca1e8d84aca52258eabce6128a8c48a7a7b7584c6c8dd5c304ad16ce66218e9bce50f8caf49caaea1a969fa1ea2a6f350a29ae992de7260996334d742489ce54b5168611e65c24cd5145eb5e3729)) (k 6 10 0x1394c5191954c6aa1d67a86ca4bea335922a86a3235d1394a645593941d8e8d91b50d3155652bd2de0a12ecad9ca23134c58e35d134c65335))
(br 178
(br 136
(k 5 9 0x1426292a408ad48cc49fa1e8da2ad727248a2acd2622667313)
(br 148 (k 6 10 0xaba26cb304669ae264c1a2a96294a9296b1a648984d0c5692b44d4535d3215669a6495334ad449833915734cb1af4c5848a52b4c19890e669af1b) (br 154 (k 5 14 0x5297e5da0e56c4e728aa1ec7272839cc31c7f9ca7eab16352d1537) (br 94 (br 140 (k 3 4 0x18eb4ce50f) (br 152 (k 5 6 0x50d372d2dcb131b0a95b8a1dd597090c12b45b39) (br 138 (k 0 0 0x0) (br 132 (k 4 9 0x2569ea84752948963aaf39) (k 5 15 0x4ad8f7d1234d95a2d2b24915ca91ccab4de269dce50f2731b))))) (k 6 13 0xab4dd0d514c10ab2de7286b15192b4acaaa1365bb1d691fc95d14a2d5e722a48f174712b4919883f8a9a2ce50f8ca1aa50719895a86a322b68a81)))))
(k 7 13 0x448bb394c5191ae84a265f4759e9316557daaa1b2910d98a728cd649eaaa8aa1a8c95d58cd744d794355594ae22ea6498a329093d57555be85f626c1cf55db7a36286d4cf5134c57955652bd21eb796f4a495ce52143e9e5cd1155ec613ad75beb22f4a94a5119896f9d9555652158d5d092da91eb7cfe2735))))))
(br 178 (br 25 (k 6 13 0x4163a1ed7253450e63ecc4559525da7e6b8faaba8b1308da657aac8ea408bf31cc52ee530913747d329aa52888eaaf0eacd0ea445024249b2bc831ccd344d7a57) (br 16 (k 6 12 0x81212988e669a26bd152a5062d654d2b5320d71f54260a64ea2e854943091f56d4c57a226a2ada991766a5144da6a5ba32c71235ba6a4e6325b2330f52a2245) (br 34 (br 136 (k 3 4 0x35caf26513) (br 64 (k 4 8 0x48e7a868ad98a32a518a4c8cd56ca515) (br 82 (k 6 15 0x28b395e49cad256a32892a455d0f5b95a43d9607da18e6b1d154f44c4dc2519638abce5195ea642329aa66c646d0fb990989e8426d351e4712251965a3656ca4164794c8994495b59) (k 6 11 0x1ae3690a3e95235d0944d8a515825655a992125d1591047d6b9395784648f5ba6447956a9286121594c8b4a9054a33394c997094fe261c4ad1b47528662bd)))) (k 6 12 0x11bc18e64ed314dd594a6866993f89af465a0e81057d150f659a1566724e60e1523fd0d6d8da94304ea1c90311)))) (k 6 10 0x177432a5191099ea72aeaaa425314e69a306b2bd0ab1ccc74dd7a41d4b352724e4d34d5123ca3311)))))))))
(br 105
(br 95
(br 137
(br 131 (k 5 10 0xb2ac5356046faba37d2ba2b549ca12bd17b572329ca12851aad9137355619fa8b11) (k 7 14 0x1394cd3f1624697b935d57f5aca2d5d612ae9da6e1ed319993726e7b9f93f69d934ed6b55e8b11112918da2e69baab3117d231f8ad14755d4d30916a13d8a12d2d3aab311b488a73230bb47e7eb9a6e15b93a3a667b298891b4ae8e69ccc6d6d52124351f615932437744886a24be4cd57007d37b9b1f33a6aaea2c7cf6624aad949baab4d565354a5119884e92a731ec9b20c5cb16b0a1e7e1fd2edf))
(br 97 (k 7 15 0x9889726caf3dc444ccf6bf92948eae4c50d8dab4204915397220ca75695ed51122244e09f0ad7b262e4a9218ad2bca22a4bebb8af46cf62233358d3b46e6223695ac4d52a52e2e62adf0fe5892a3b89d254ad29ca22f8953d9118a92eb7) (br 132 (k 7 15 0x8a49ae47321c69235292f47b1c4509b22145d5c81ee36a15eadc4f5623491b5851a9a8b946cc75ec1c4ac9dc6d629aa52df14e5b95e2bcb74a88f9374d634a6a569ca2a98a830d12a4d10a8f8dac6975622248d2457ad5) (br 87 (k 6 11 0x13148d112b42355a25dab57095a66d52b66244dac445259894ba29ec2256b4fe8ab192e95a2a2228925d3f456762226accca0cae62df) (br 92 (br 106 (k 5 8 0x17a42a6c47d62952dc4aab46c9228f8894550742a9c1fc8b26e462f50d9892309b3f9da8aa1) (br 94 (k 4 6 0x2a6368541c4893ab7122ad) (br 148 (k 3 4 0x27e8524d1f) (k 6 15 0x2b46d16e09daa87986ced0a37d072de3e18cb7509074989b3dac447ca109156a4d62511360f67724c9da15625d0ad43562691428390a3d9d4455316f96e8395b35)))) (k 6 14 0xd52569ba3e25d1562952df08d9cd8116e5093a86b7c2f636a8a42972a4d264ca125c6116262942df3f9294a8d955d2b58d33a2829ad6d51ed0727654b7d362dca72a46fa6d0f31))))))
(br 98
(br 75 (k 6 12 0x2543c8a319cdf9da6c98a3255d3b2c48d3668a90842a6e73130878d8ab839bf091024a4a9466221de761e50a29c814981fcf284ac49d20542cd146338f62c49d2a54724dbec3) (br 103 (k 6 12 0x5cd41a1a46205372ad0d9da6c4ed367d0ab408ea236791a44dce4a9588ad2aca329e52103391a47946b3466a0e17c7729e366fc244845b18c7b20e6e3fa52868a72c58e4455713) (br 111 (br 131 (k 4 7 0x4c50926eb08995c93a9b2ec93) (k 6 15 0x5890e40ae494a6a2a4bb8882865f1bc77408869b28c93588a331262b5ac65f55f4dcbb466268d9ec141408f64697d364997643cfc4263e49a2315)) (k 7 13 0xb92a43f8dea308a848ae932ecab1b25c83895acd102b9272abc4e7e06d5886d468a2a311a36ab6624c88d4d446c44570a966a268492228572b10b15ca13418385195a42ac4811729918666c462aa743c9f90720e99a78b924662132b92468a2b4992c62626612c7))))
(br 92
(br 131
(k 7 12 0x47c3a9424ca6c53e3ea329e3987f4da4c2c86a3ea6228c36a6542499b22ec8cd2d2b8fa9c1a57a9aa9a285314d49faf6822b89b2ecf614e39a84952649b14e4a956bb6aa1c1f49d5085f53d3f5e84eaf4d56c9434ae3eb709b5089b216aeb98cd4c5734ae3e2151f51956df)
(br 111
(br 138 (k 5 7 0x2bd371434cd3626e573b20c2b4aaa6e76999335a6571f) (br 159 (k 5 8 0xa1a6d3b14d50e8a98a9626e771f23e4290e2b94214d5f13) (br 152 (k 6 13 0xad11fa691fce86a535659ca4a56ac458974589a43b8a326d5e44d424cd134ae3ed526ea2a1ea0cd529) (k 6 15 0x57ac4d52ae9d89b20c8b106a303a9b42710cee1fb0cb78f88720458a255e50861b16bba271f0ef3b112af284a24eca114b4ccda84c7cbf4d2ae5366e5350951ca6d2e3e7b))))
(br 91 (k 6 12 0x50a9cb28ad4667699c7c2f8d917e561fd06284d95392b8f850a9c6a4dca747c8731256539614ae3f150359445f95a7e22a771464897e3f2313148e3e7b) (br 99 (k 6 11 0x14d48d151ec8f836ac4c353906a317a58932bfad6456c2ab84d214af364bd2669aad0a7a1a6e8fa5691c943654f1b) (br 135 (k 2 3 0x6acac9b) (br 67 (k 5 8 0x1156acad4f06d4fdab13048b64af0fa3aa85aa354811b51542932a7) (br 63 (k 6 12 0x1dc44d3c485aa4c8774845f51c7c53546455332b13f6ac4c589861128a9dcd92bca16a850b564a2849d8d88d9b43ac54892750a22442c5532a7) (br 83 (k 6 13 0x853543669e366be5095e0995055a6ad142715a92dc63e4951b18637926a312640a14bf4d2365689b285aa4c88f95eb1355133f049ab562204891bcc32adab310d526535ce95715) (k 7 13 0x6ad9d4f4dc929154c489959332ec98a7291b5eafcde86a79dc15c2f4ccee5f2662b52536a7e9892b8a824686d52b4a32f9122846f195195ccf69b2864c5152253627f454c4f61cc2e118d51ec5e355251d87b2429b8faa32f848b5499494d71f0489b4489ec9ca43234fdaa594d526d5b13)))))))))
(br 86
(br 97 (k 6 12 0x4c91298a264548924d4e4c5153bc7c2794f4f23e29cbeb7046aecee47d2b358894554e10d3dd353148e26af43c2271f4ec6724c4cabd1235451226622bc98c7e2adf) (br 102 (k 7 15 0x1dc3ca6c37ca9a096e2dcf644d1f48d3f34ca424c4e5193da829b678694a5192a55e5b94f1110a24941435252db451024eade444a15b68b696a498e6449545a682a14f114ed0d2872a516cb590f64293a5d9165b94e4bce4f211183a5689a5c932dcd21133bd5c6924c3c8d31128b1f9482b92634a8a3990369644a144ac4162a14ed2e5b8894654e1a5194a55ed5) (br 137 (k 7 13 0x204993124c9a486a3434aee595774088f94f655dd322adaac711f434a14d94e1cd8eb11024c8a7469aa44535354fa2086f47ccf37c9643529354aa5883b92eaf349071ecdf0d537ca63babce6bb27a98a329081ad324292e4d91a8fa62af9ca66bd) (br 87 (k 7 15 0x5153721f4f0a28e76b6789a31a521b47b224974ed765e8449bd350df4398887cad43a79dc31c95b3d3fa292b48e6218d3f2ee761f5952458b5b5454c47b298a1a67452474f35c7c988b5a04734a50d678a29ec9963a6c409264c91a6a98ea7) (k 5 11 0x1452851f434bd11f29d6e25c73638ab5e94526e91ce529156c72a494952bd4d8913e97731)))))
(br 77
(br 80 (k 7 15 0x578ee1ec894252e25c8a4e489424aeb109d1ae7244a0e3ba128d24c132650923d8e28143562cf04695edf2159aab03893b1121502928d2a921c132cf9b92e6a956bd1316a89ca226aaf53242946a29418495ec7) (k 5 12 0x57a223ba0e4cac4ab046abd1141d62549564990acd22249b0cc7))
(br 74 (k 6 12 0x2641ac7725d5e5bb54214d52655eb10bb0be448af4bb0cb76a830d1257b55411e4a11125b8f28d6695230d62a7) (br 68 (k 7 13 0x354994248991a6a8f6bd334a309366ac4a92ec0f655ac5116f90a4c946af0bb6a81ea1a46abd62077578fea326491274d52a58608fca50d518e22163647ca16a88547e0eb108d8fa525090abb16246abd9aa7) (br 65 (k 5 9 0x2a4a70b72ecb12a48daf5430918e679765494e6fc4cc3) (br 62 (k 5 9 0x2bccf2dcc327457aa4cd16e354a95797a12363b54df8991b28cdf26471216122f59aa1) (br 59 (k 6 14 0x30cb7244873649d2ec22c93245623c8713551a4eb3437d5e0f69721c8b0f643a8c9329cab6682160e3d94ecd1cc88abcdf5d92233d7a0f643662af2f45ec256ea1) (br 83 (k 6 11 0x13ac72dc8a888ac4992a59e22a99284a95dabc871aa1171111b1f212948f2851aaa124d622c48d274a957976cd0cd368b12a4be1fd2e1b27f5c62ac3) (k 7 15 0x266af1becd0bd67ad298a470900a65f6a90a4c9fca31ed19578bd848af33c8b24ca92f4bb66c7c959323347f2a48722cbb6f8af2f48b2adab13058952738492243851ac42147b4256251952972ed9b07))))))))))))
(br 135
(br 155
(br 153 (k 5 9 0x88b5c5e94d579b262a22a8cc4a0aa28cd64464c55462345) (br 97 (k 4 8 0x5bc431ac218d65b51ccbadea3af4d917eaf) (br 81 (k 6 12 0x13b10662952224c5a8a335b2329a8af37f2e5713b2bccd4c5366bb3c4ed3647d1c5bd3bb1b7ed595131519ad89b35d9e8decc6290651d1e46daf8315e6b898a6c6296257b5d9e4ee8f73) (k 7 14 0x294a5a36d70b15b98eb916e639ae53d7b52ca8a3273ad92b6ad1b3584d95e669ae736788caf75b1adab0e6cf1993b52e8e15e8d66c7b4bc5f9ae67a0ca635c679ae8331dcc28702b99b2978c733cd78893b445be8d8a2a775b172a2a779760cd707356cdf5f92e4d95cc1ade6b14a6bb3d0626cd733c5799a5c9ae73198b92766ca2283219454ec4bc879d9b24bd5ebf262c52b68db5cc763))))
(br 107
(br 157 (br 140 (k 3 3 0x4bd112fb61) (br 154 (k 4 6 0x53561304a6ac2d544545) (br 98 (k 4 6 0xb124660a6589182a917ab9) (k 7 15 0x2247926460860d65115ad793492345450a94c15c8cbb165fd557353d5b5856d3c84ce7a88a42851855d4cadc6a97a6094d5852f5cd44529625e8ca5085fa9ea548ccfa093da294d516224f62a0de58c6c9d2e662a90ab43545a6ac260961516229b)))) (br 141 (k 6 12 0xbf30c6192f65b7eb7a663599ea91864bd3f2e74f54dec29499aa57e519867f2c64fe462f5116ad73252a0dbc6ba789f94a60dce66b714123596508cf5ea22c5) (br 153 (k 7 15 0xb7c4b3e61cbca694597986455194353d2329edfcbdafe9ff1c9faf6b5eec466daacaee98ebda311b5b22a9ed9f3acb182234c365886a534d212bbd2c84aef3d4fe5e11a5fabcbd232a16adcc9fa8a4fd5153529516b6546dab9aceb0a3311) (br 145 (k 6 9 0x57b567f15c6b56c32caf94941bea1b4d08d18ea1c090a3567f56ccf5e9674c55f4fcd5d3d97250d5a098ea6a524a67f11) (k 7 15 0xa2a1b315053f4f52108328d6e62973afca4c98a8afd85586c618eb7d345bcf6e72f2b6a79414f5214bf262f56505741b16d5ab6d516dadcbec60c16599e57ac651c95755af0615290a332f4a53d25f3525e2f60cd55bccfb9846b2d7325e6ab5646886bd60c46dbd874b)))))
(br 101
(br 97 (k 7 13 0x15e9695a0c549468d182224815193228c993c8ca236a52e5068f2324d86b26635a2c9b54afc8a92b3d91e4d906b72324cd1aaf0d95296e5555223535464c52dc5bdbc8da47ab218a8af6a927695a473527695a6cc5465d327691a37bf2b94b4d4b9b16abceca7c6e8e252a9304bd1524698a3ea74bf17e8ca952697) (br 153 (k 7 12 0x4bd4159c23536cd13d66ddc88951316ee5351b36511a091a15eb7545ab3108f31cbfbb911399514d5192dd5e5dc4c69abaa22b0d05374503898a8fbb8ee2a45f5fb3e5b8b0aa4b75787b2c3414dc243b9265fd3626d1621aa54fd312b68dc8d735b9465dd6f0f2aa94b7f68d736f8d9a349b2c2a9464b725e65cb76adcd5f3b) (br 145 (k 7 13 0x2826a86b56d4757d3c545352969ec58a331cbfbb85ba5d5d2a55e15ea95c95733ca091a8b19ea3a8d373129ead89733ede2df5b4aeae2acb926ca3bf89b2bcd5888a5314b98dcec2db4b28d36252afabd5211f4f4ec9b5b834ca48d62b3460d6f56ccfab8a8d04574d4d51ee9a3155f2de3709) (br 185 (k 7 15 0x4ecbba775b1accf09b236b64c54f2c33b52e8e09e3292eb72df1b3590d2131b679cc2fcb7ad8d66795b1ad4733ce63315e378ee6f97e4dade5b8af46cd66785f8bccf4194cadade5b99e4ed0663136a7a124359a6397293034a5d26b798e5799ea389d469aaa3) (br 81 (k 6 12 0x5bccf24d4729e53e9783256a7dac4ad2fbb95e23c5f1dc972be9f5b086e8d9e3b93a579be65f873b18a54c6c2beb6bfa9e55d7f59f06b5a768decca796f24ccf95ad618f4f2beb637ccf2be7793) (k 7 15 0x67ca5ad6afa7eabddc335092952e4798f4f12e5f9bf3b2762de12314b75c97714a5c91e63ad695d3c5cced262944eafcb929eb721849afcc733cb72994f4ed09334c6237314ec5bc245bae4cd3995f83))))))
(br 95
(br 97 (k 6 13 0x14b4cc2de6697aae55e464ce977362c16f339da4a978df496c6b3aae55e468ddfc6ad9751e46b1a36a5d3c57a763591b37cfe2b51b498d92be672b) (br 132 (k 6 13 0x297634cc48d63a6aeab5ac2958a999a5eb70833d92332e41dcd334ad6e2a4b92f6da2f58b1b1333f8aa574e22bd1a2bcab2e6da29abaaaf231574ee477f4ad335ba32d50a3b073b398a641926df) (br 92 (br 73 (k 3 5 0x2332521ac12b51b) (k 7 15 0xb9d6d2b16f3b37d1b0df3f85e2becda307b5ba326fe4c6fa37830bd2bcd93988d96e4d9cd5b9da8b331b257aae430d599a968d97f5ce76a2a9e5313123eb6359733648fcbb068307b2de4aa695a6089daae98a4ab76aa3723)) (k 7 15 0xb73050d16ea88a6ab351314a9bb8c52a5624ed239a98e4448896ebd4d951153774d4c726d0f310a6a366f95a60ceeb22dc9b54535349124c55294a322848ca4d33a2a94b9893a595b1cd5952ec63051135646998ab232d5436764bcd530460a4c88a7695cce8aaf))))
(br 77
(br 167 (k 6 12 0x5cd572953b25c2c6619268f2beaec15ad612aed9a4661ae7250399273148cc34798e2f55f1105ea38d624aabc8c86618c3528b130d82b7) (br 185 (k 5 8 0x98d342869b3355d3d2134b4ec988c741909629725091b5b) (br 191 (k 6 14 0x304c537c431cc678aea311e63a4cc3276b7aaf234ccab88645a766393b39898b16bbab3412e53d4253b9194510c7331cdf4ed26314b928523519452f5094ee675b) (br 197 (k 4 6 0x4ad4b1be7330d3b2b723) (br 203 (k 5 12 0xb297a8892b2191156cc7630a12f52544656a5a0cb59be934ec5156188a773327688aea92c8cc3) (br 209 (k 6 12 0xae919269998684ebc5bad6398575192699a467721258d4731af6a5879298e64a52b52d266185be62e1aef5b52d0991a668f) (k 7 15 0x7371c6298e39a3c5f19e276848f67724a88a3c5fadc8c5b9bee38be832aeb59be930c3d8eb60f24bd6ceed995b1fd474795be3a8c4c6229dcccc3126479574ed119187999eec4eeb62775b5b93b60a22444df99987af)))))))
(br 65 (k 7 12 0x61926abc6c5eb8eabc8d110c70becf988cf9da12618a919e91c24871be8db0d8a0c33fb0635adcdf31d732b2de3f92667dcc848fe6f8c537d864992e5599f671635dc63d3c8798a762a58a06728d6e6f98f2b5ca135b) (br 71 (br 173 (k 5 9 0xc12f4c714246a9463d145591931d42cd4242a51966a12c5181a7b3aab8f2b9) (br 179 (k 4 6 0x56b34bd156b912ec5172c3) (br 191 (k 5 8 0xb731c5ca367312b55a4c60d6f1fe56a312e5cb0c62a125c94661c8c88a8b33) (k 7 15 0x91dbd7724673062d955791e4ca324c62973835ec358619ae46d1d8d6b346b7d2c31e621433152a8a4659a84986334c34258a2aea11bcab5ccacc1986b19654464648d6bdd857cc4a5514cd424c3186c512fc0b56b995e5c95a961998a5c91b2626395f11919878b)))) (k 6 12 0x2c423926c7334c31b25897a8499a24d9e7719e3598e61a248c8d6951196692384986c5232548c31823d9dd6e6f98eb90c12c4bd33cee4a9725f))))))))
(br 140
(br 153
(br 145 (k 4 7 0xb6b5c9c9b3632725ec242feaab7ced5925311) (br 96 (k 6 11 0x5645e99a9dab3555d46196e364c3be99a15e6398711564a54a55b4511a61aee8fd745ea6a9da8aac9873d) (br 82 (k 6 12 0x2de54d5559272cd1f4b0a82aca52ad142bd06ca3eada28ab66dd45a65eb5a724e56b5868b6d161566dabe879234bfad97a24297db4bd9fcd456545a185b95e6baad8757c7116e5e556724e57f3d) (br 159 (k 6 11 0x58444cb9569295059b4514766e1466dd45856ba2db4565435eada2f59b551be44ec244d4556622a1d74d4ada84a8a4beb33d) (br 68 (k 6 15 0x129222aca534517b5d4f4509366597a5c9563c98e59d1f5557f5b2229493b5667a9aebca2a7a9ae844449956529a2a7a21d434866b9313d6a932b8ab294a2385063c44995668a9ea6b77) (k 4 7 0x9ba345d95e5ba842bcb9a2ac689a12bf))))))
(br 132
(br 106 (k 5 9 0x11b7d1235c8b93e85a2691b6d15150539b2935b6af4cd) (k 7 15 0x10ac52e4d92ed756d1b53d27a2e4c54ccd44c9122458a6ca3415647a64852451b593345cac218eb7d949cdf5415667a4699aa520e9c96e659234bccb4e6de2ecafbe8994e4a34fcaf5c89ecbc5953343147b2a862e4892966a9ece58e25741139a598eb7aa290d96c2bd))
(br 144
(br 106 (br 102 (k 4 9 0x57db95467abe83f9a571aaa8aa12e2b9) (br 94 (k 4 7 0x12e509b3816a4284c1aaafa92e549fa0eb9) (br 86 (k 5 8 0x2fe76b1a94b930cbaad29cac22ecdfb2c4cada7f45) (k 6 15 0x15eb923c9b2ded729c6b9862ecdf89a766868b3d0b923cd726c4ca9cfbad14a3e8b42845cb04fa42e742fd425c9824d634609746d0bb37efa8d)))) (br 94 (k 6 12 0x4bc58e6eb0c94a1a478d24b6d2b249507348f6468d7978c72e587352c25656d66497a736f2da9dd866b894f425cc133d5b9799635d13839134ee73650afb19375bd7648d135bd8f7d) (k 7 12 0x1233edf4b2a4aad2769fdb466ada13b58e5e9cab4bea349da8a9183491b4b556736d1138394544e733db2a9425e3edb54a277590f69798699569656247b30e7a288a52e8c32e42e55ade8ad556fa2e8b93ea7aa53486cdb460cf4ea2449b15abea26c1364c52faa530d1b35)))
(br 159
(br 157 (k 6 10 0x6a99b55282ac95ab9226b1a4ace95b612d2c5b4eacac36d5bc5bf12bb96d2f4ad6a8d5b08ad1aabd5ccd4d6a3eb6b4252963a0ab2565635de6b45) (br 137 (k 6 13 0xbd5b5513353915f53d5b554a15657a64da928475b68ace4da9c6cd45c5aa5566a17a4094ac72d2ab08a439bf6f48d37accf43666a9c9724e58e18f35b0a6f5d0ad5b66aa3ab26aa7b45) (k 7 12 0x48c949aa55682252889a4b0ade9ba34a1a46d52daaad055f4f0ad2f53da7a94ac91150529ae91150529929295667a50559b6b346395e4dd1f5196d5dee62f4cd4f55d25359a18c72bca31255e99aaed0ec62e4a0adabaa6a9eb86d527b374a646d730657929499114d5594a686366c745)))
(br 165
(br 162 (k 7 15 0x30cd7326c181b8a2af2e686294c16186097eaf182b930f1aad2b214a94ab288da49725288b044a54a57b3d0756e749aa2294a835d11a2c7394ad4a505aa33cdf56d0758e6a30e236d08d30e226a8c394a82cd1079ba76286619becb2be533d) (k 6 13 0x9aaf6d74edad53c584b9365699d9793554131ca35a5ae61db4348d55bd61b6a342e56d4d676a7ab4a094a88b346ba9f3d))
(br 168
(k 7 13 0x13b26eb097313bdaec89986d928c83911505650dd5e24911594da6c90748d4763123b1adaa7a56594156a5b2a5e61a6466c4626c737cb78cdaee61c4488d94a53566ea09655654195a7a58d6b57d474ad595064b45)
(br 174
(k 5 11 0x177173350b95ea7abbd94a1c44b1a874104cb04cf56d079a90256cdf47e2294a8345)
(br 177 (br 162 (br 102 (k 2 2 0x1112833b) (br 182 (k 2 2 0x61569) (br 198 (k 3 5 0x177684b2a235b61507) (br 70 (k 4 12 0x1114d42726f92365a1ab6a0a769294195a6b7d) (k 6 15 0xd5565114d42bd8e30536304de3066a0f75b222aca53691aac12949dc1cfa15ec74d46f0d56094a839f43a168972249ca9492c1c7b7d1824d2229d9be5d15e2736550542506762b4d5306226d))))) (k 6 11 0x195604a5286a7863976aa92af45e965a1a8ebaa4a50d479aa239d282baa9e92ab4a3abe17b234beaaa7ad36d14f4ec8d296aaa1a8ea0a22cd)) (br 111 (k 5 12 0x1ab3b60d935190625d86b584b99ea32b6c39586aced5f26a88cde26187353546aca68745) (k 7 15 0x28ebbc4d5528689a57452da15e91ae6b5acf55898d5584b99d8aca522daf29bd0c9bc4d6b26f3b0b6b5a76a328663abe8b7b2aab2a221873763d6125288b1e8b690bbd3d234dc0f24bb1eca9ad1e2653e5659676111364a79bab695a765792e5952951d5b63c4c95a76c1a8e8b6f))))))))))
(br 95
(br 145
(br 141 (br 98 (k 4 6 0x1625ea530913a509565db5cc3) (br 91 (br 75 (k 3 5 0x3f92290c24c3) (k 6 15 0xcf0dca3a673f05493a52dcda314a6b399ab55c860677355cf610d561539755d06619fc35d3b29f09212a557ce66193c9d8e64387f5c9868b)) (k 6 12 0x2ed394cd470d5306634f106ab9b2c34fc4e53f84986284bb25cb130c4291e65a94adb6a34294c3af9c49f92e11ebd19f429833b285113f89d9867fab8ab9975559d3d4de664c4b9249b2a9))) (br 153 (k 7 14 0x2533130d3b262639765343fc98c9af4a14e51f478286e67f63d3b2ecd9bf8a5c25314eeaed5129989ae9db045cce65346e3653b27a7e47d3b3f8b3a52372766c93c9da3e949fe7226d3babadc4782f51d5e63b2caca624367711) (br 159 (k 7 14 0x23ed5a8e65d1f6ada73f85c91284b4e7f3990944d8e4b93b5d91f44d7f4953de1b5464daa3551e27a8f9fd6e6586ca767fbf913baa238b1352dcc5a7ab284ca49ca22928a6ab2b1c4d4fd38a6bf96f37) (k 7 12 0x28eb486e3f9b339273210b1c4d3b64e724ee2a41d3984aec14d98ab35f2b3479c9478493941d09b1b1ccca8ebea7694861a26d5176b94a4354b189a62c79ca1a14ad54a50d26a6a996c71934e5aaaf8489db54b9434bb31e2b572122a5865c8d94e49cc25215799323d0739850b5529434cf4b93b4257653d8f4b))))
(br 165
(br 97 (k 7 14 0x1266d10c5117cabb3e891527b1454a50d659aa2951e971066592e5b0b12a52e730d532c9b458b7330d532cad1128f22297a4b9762447ded1a2f2b38b286a36be505559a8cb1ecad54abc578af3d894aa512224b91e49115ea95289b4349d354c52ce62aa52edf14e35d522a6be25d8b1b) (br 153 (k 6 12 0x585554dc296da23eb3e8ebe5c91f445369ad14c516b4bd5737c5eb3a8e14d773b044a353526daa136549ccaf65c249791ed7) (br 177 (k 7 13 0x15e6ba3497ad7352e6a911e83a6d5f26a2bd3b35d1a35d8a37d36930d72e5265e9b29d84c9aaa2af91b5ad075493615e6ba34c526d262313f25ecac797a6c8d55ad5e6f90c2e477b29095e91b9d9b28329e6c8d9a28df84a7663) (br 185 (k 6 14 0x314a747d3b35ccf11b84936578af22d1b5c8af6ba4c37c4f84a766ba9e2da7e8d98e26d5e531726394f5798c424d74690953d3b35c6be0d4733e6a35d09548d544467b2d3673) (br 57 (k 5 7 0x116579ae8d11eb3cd4849ae5c93628a6bcd48d18e4ea6d2783) (k 7 15 0x47d254ad5e6ba3438cd46bb145153b424d74698a182af37d36276a53148fa1a62c248db5c4dae5064d425d069b3145e95aa90193b2370935c54ae426424b935c35d1a6293693118a920e8da3f0953c54ae46fabcd72188d3144edbe9b0a52e4c535d764d9092e5be4598e8329e0c4698a1be63a949f9766f952b911e6fabc83c270663))))))
(br 160
(br 153 (k 7 15 0x1452730915ba293d5851f56e12ac9ec9dab215e8dcecd76dd0a1fcc726c398feb721aaad467251447d5b5b955a8cedbe47c8dced575d84ad34a6d553d54a6aa505498ab6abb3b564a6adb09b091f56e8a5ce3694a6f3f0d52dd1b1529ab2e12bb9ae35d1bac855a1ab746c55636a931677150cb47d3b6f86ccdd0d4a69a14249dccd932cbfcee364dd6d5154d4362257eaf31) (br 149 (k 5 8 0x26b45145b1b1c4c49da9509b1aecb189d9076330e8a58d739cb7c5cc8d3152651d871b) (br 141 (k 7 12 0x25f973fb0621d4e6ac9da5eafe5d8313b65d4a6baf29bb3ce7730d66ca761aecfb997320e9bced57365062eccf51c662a55f20cd963d5721d8c55d4f2b94e20cd73fa8ec317252b2661850a94c346861d7ce210f0930d8a93) (k 7 13 0x84abd4f17cd718b3b1be8493762e7e9de0c5d92e579be24d8e7315e2f9ae9d8bb37d3f4ef064ece7b318fa32ae9f8496c25c8736acfe7773109456b6b98abb269dd15396f95b4553957b0c94a6e59557a2aa24c5378a94d37d078496113f9ca2b25435314de7763))))
(br 155
(br 153 (k 6 14 0x5ac57a7e279768f5fd1b37c2f51f2bdaa47dbe88a6c4e53661aee6bac67125288aa4a697ab09aa1774588911bf9116fd4426c8798972619aeb1ab2b71226b986c5) (k 7 13 0x5cd3b4ac5eee6af98b1b2764fd454ed2b46ce618b1b2bd3f118b935caf198a12bcd92192b4ecc76317b5d9beb186ccd483aa453d7cc59f86f8bd3053dc1a0f3f58ea2354df908cf314514d9bdaa46c98f519cc4c4ed5b4ad636f85729e36c3))
(br 180
(br 175 (k 7 13 0xa7aa284d8c6fb0c498a7a0d2bb1898af557364cb262712dca961c6c6fa7e61d6cad9892f5114a66251586455292ee124c567acac62dca6c451f6bccc8fa52959332a67a2633325d3da3a9ea88548d54bd76aeccc9758c99b7e8a4f53190945484a6a438b5867f13) (k 7 15 0x56d3b2ba8a9bf3311b45586b1ab689a664ce52a2aa44cd5397050b551a2cf4d529395357a236b246cbd8888dd35536d27eab96d65d3b60ccf14e830cd4710e364ec63b18a3c6d575cd6356d8632cd768d6756d1f17a8f997975b666b71aab2a2351))
(br 185
(br 170 (k 7 14 0x84a27575455d29e97d8c546ae97ce5152a2adcfc545396f884d84b9135445395b9966fa5f8b9fcecada7e1296ad34b7305319c9314feba305528a93b27290e54a6a2b635b5594c489c35bf331ae12fd5b2ec187b9999eb7122c18d6cfa6645aa484a9ec1d7ce60d799aaea957cc5298ab92fcb9fd8329d061735f315271b) (br 141 (k 5 10 0x32f4d2b2a53987f2a5732f0a521cc7988b0d3613332675716598a4b3f262d594f4f) (br 173 (k 4 9 0xbaafac6af6cca52a8ccc949433f) (br 167 (k 0 0 0x0) (k 7 15 0x4c53d5771635ec33f06a953132db1f4f4acd8529a688f9516c59fb0d36ee129a6a8e9ec4d5958d8258e2a0b76b98b614a67e2c48d2f5112230d09c96e6cc354246b552998ccc30d6d1bf135dd099985b0d2608febb98f33ab899a2b4d546c72b)))))
(br 190
(br 175 (k 6 15 0x18337cc32528888ab55574e454b2cb784888d6eb24451f6bccc99a9f6b58c58e1226757272c2a9b6361a9f2b2ae6f8df908aba22bb222df576671312b84a9e29f4d455871b) (k 6 14 0x4d676a7d8c5153bab8d557ac6c313b2af2f9ca8a5453551e4313126455871b17626abd98a5dc4d9735d1fa6aba252df2ed5dad98233b4d2f62b33))
(br 195 (k 7 14 0x15489a568da66b19867f2dcc528a6bac6516264555b6199435e6661a36b1a568990935d13d29e4619094354599ac647d2f28a90ccd0d89a562570930e368d054a734599a126bac6544b6a3f4543626a1276b5a5235e3623697a6b3b56ec64ed6329a8ac6d864bca8ac29cac735273214a62627fa5236abaed3917aacc566755) (br 200 (k 7 14 0x27a94a43570bb60eaedf28ac1b16bcadab0cfc44d09b098e47cd94468a4461a94ccc536669fdac4fd334852989a9e92d8c6f98e515834a67e213615152999d6c25339456c64352999cacc1a6660d332a57225ca9455871b15756ec658c9c94f98b0a8ac6d86236bd32d5747e6618e5c9aaa2a1aa115fabaf6b1a668b5462755) (br 205 (k 7 14 0x11f56e6284ccd6327f130d79995b61ac6899e428a90b0e36b5ab656cd723ebfab74599897d3d254cec61b284d146fe2d0d89a349f8c74249cd150d99a364cd25b1a845155bb188ad5c4e57a65a231b6188dc2563516664cc26a62b1e7e90a1286a8a99a849988d314a92f5115092488d462755) (br 210 (br 170 (k 6 11 0x4ed6b15142515436776312f31d57b18c549c6c4c515294b92a6364eec6adb0c55d2f4ee72a88b6d5d51908c72e4d5585519fc4c4c515cca9a61539456c2536362953194a1b33) (k 7 14 0xe74d2f73d2668dce4cb53c8aa370d236295154e8659b34d6356d368c344d5a44e1a791574469a23f4d4d57a4cd3fae911b6a7a2c4c13661a1b29d1b4ad2270d3c8f44fd3d4e54f434fe44481319093896e628d94447121335314f25115bc5b3244ec22233344e1a262c3426368d133cc89fc4d5bc5852ccd09869834ce36a1)) (br 170 (br 137 (k 6 14 0x51c21299cd49b639724e4b96a911a2a1aa109cb664c7129b314a95092498a7a9aac6978d52352f5b68a3156d47d354be724bcabb055b99a2c4c533bd8d52730d2a545b698a4e5339aced51) (k 7 14 0x1570bb2beae6fced6b22a9fa8a14d84a72d55850d51677632ae53d5751441ceec6234c549c6ca28aba9f31535158d91b37cafb186ad5d6351521456b6c31594d54d9d8a6cc53b5657a2129fa777f2ffaf6f50d68eae29a9da12a2dfd964ecaf6b9091716aa9b315163e56529516b733)) (k 7 13 0x1111b2659b4a6e349a94a889749d18689ab451e6689c34365095668a5592f35d1fb0a1a4c488b5ca2c7d67998c1cfca2cceb658d574ce5630699c24a52628ab0e368d236958b6b542e4cb98ab69ed145c66288a130d46e6653d092571b262cba8a6bccec61973f242ccae458a229ed149ea9a908d9a2b546cab284c3626a1)))))))))))))
(br 145
(br 80
(br 132
(k 7 11 0x4dc7cd711a5ba573909b4ad6f570c79ca9aa30a0b1c9d2e6ae2a341187b7d969acb056eaec3e658ec5d0ca5aae2ed2e51890a6abd15c9093a9aac54d29b4163c1caa996b6a8653ccb41c55e9ebfd0e82908a7ac469294a6a72bd6845b563893134198c6ca199629e8f32e370d)
(br 153
(k 6 12 0x8f9366589b47c5ccdcbb5791f23d5b32cbb63cc49bacf6314d55d11adafeb3a6e26c4497254abd778fb34272b78f8a6aae88abd973b0b728d7f4fee68fa76658b1b557d4de9a88a36d7)
(br 141 (k 7 13 0x2ba4b95229b435ed5f5b54a398fa43cc45b87f2ed8eb908f6792e438c563996cd0c718e7f4796e1533d225739f851aba639fdab1469098ebb18f47a78314c12a459298faa31dc1ba3c519fc11aed9ed7) (br 159 (k 7 15 0x69226b111323ea7a3ca7b2d5e27b3926488a24b96b89cb5d6e4b9134ed63e1b545a4993655e2d9964e4793654f5b87f558b71139eb0a4da9eb1abd720feb72ace611160d1ed75cd1f44c8fb074328ecb29eb76392f8b143acac62bcbb286c789951a7cdc29b4f4d8a6d3d1e89a3e10d4b25ca35fd962a2c4a6a6ac4d3758c9bd648fcee7244ca7abacd4ee236f) (br 165 (k 4 7 0x13551d3d4ec50c8fdb59ab19074f5ae41e7739) (br 168 (k 6 11 0x13b58d46bd9136cabc9ea0e3f89b9577b2d9466caec4c495db6ca59563cd943bb8ae35e822573158cd76ab1c44d3a5c8a1d959b5dd416393b6ad5c31cd5a685c9ab3151d3baba8721) (br 171 (k 6 10 0x2de6ad34a7aab3551d3b50c898cd4c5134e8af2dd723336566c57ddcb15058e15b312e53b58d136ace50d) (br 174 (k 5 8 0x13751d8cd91419b8feb49466caeca3ab2bbac626ea3d0e2651cbb47dae3156d50e62c7) (br 177 (k 5 9 0x41c63d7fbd9525bcbb629134aeda5566a4dd7f41cbb4aebf39) (k 6 15 0xab15eb9434a6867d69b6a2747555595dcbdd7d2b13144ef7379ca9ec715f51d354ecbba6afe4f53726b4f51e0e2569bb34a32ed7728e9e883d7d6d59eaa5dcc5130bba6a82a3cee736f))))))))))
(br 75
(br 101 (k 7 15 0x2bcc72f48dadcad31571304ab1aa63a7e8dae26094f1bcaf4fede2bd3fd590c8d8de2ad1e1b36f5795c44d1e52d5e9f91b0fd512be9f470b8d3eae4a67e2a6366b136868bd84a6257a26cf12145b0e2bf565198e28709a58889476f55cc75fe2b5b) (k 6 9 0x41d2243c245496248c4c47b0c89a0e41e229db345788895e8f41d9a55cc713b3f89ab4488790a48b5895210248af43c9828515294c458a9b))
(br 70
(br 107 (k 6 10 0x3f9473941cc29379caec5d95f090a35da1b4b084c3537a68b99ab1f23eb9cde733311247c6b2ed339b87fc5cfc1dccb2f59e41d1e16f73615374967e276b999741445314969f1b) (br 98 (k 5 9 0x28d869f99a50d0d46e124fd36b723c8499a4da26cf) (br 77 (k 3 4 0x33cc314699916cb) (k 6 15 0xa533c8f0a68691eaf0bb57b0c5799e2bcd52ae7f131162a4449224c9b254b169d266ab1b29c932d527698a270d579312bd1367a0ecb15e61a2695))))
(br 60
(k 6 13 0xc710963a2aa5c7c47d1363cfc4f1fc65a3c4d997070be3fabe1fcc74fe3e47b5c6295a35cad58b3c4858a5493629eb74fccf19e99a7ed79d89b1fe220dec74cc23d526aa8d963147f33db2ab)
(br 55
(k 6 14 0x7f47d6e15c7f63976b921d3b33c6399e65c2443a6c6399e4dc4c5d99663936d71aa22962172659a45dd94451b23597660b556e35c51b2d524cc99a2cbb6293626cfeab)
(br 50
(k 7 14 0xa32c4be3145e27b1c771fc61a3c47d7261936b70a39fa9623c7f26d8e47d3b5d87f1ad832ee36d7212cf1b24c9114a46ccd4478fe67d0488ab2a0a6a3a97bad349352052915e6ca525ed048a2bc2b4d228c45351d4ae15f4111e990d207cd457bb89b2b53b2e4af5888f1b260adc9b1fdaaab)
(br 45
(k 6 12 0xc730cab17623ccfa5a7e3f9838d98e11e83912a913a489aab755b5c95226618cd44d5657ab414d2b1dccf84a26619ae364cd2c4d744d56c5)
(br 40 (k 6 11 0x639471f10e5f13c2e4cb63a3c5b9fc2dd7265c1c4fcfe2f94b8fabe47b5c62996cf15e4792a56972173410d7a091460b556e31d772c58a2e4feab) (br 30 (k 7 13 0x5f23eaf9139f89ec70be5ba1c7716e4d9fc32d8e8f1724d9970714b8f91ea793762d295067e0ff4f8db5c94a6e8698ecf0a92e47f316cabb8ae589aa17a88a2accd94575dcb10bd1772b5c9b260b56d24d52917a6c99657a23651215e8af9addcbb95c5e9b260b56fa19e57a8d7b18a6d15e9fcccc71727f15a62b6682ab) (br 160 (k 7 15 0x31c569226c972b71b33514f6ba5683996a919e63b1450ccb5782963a6c479367f18e5b8d99a95231d8a23cfe1f1ae08f30a7239b1cbb848d731e9628cbb31e2a53c6169e7f5be364dccb29ed70fe9b2b67e19f39176a5ade67c24b7a529b95b3f07fa7ade9fc6c2a830d78f8d752e9e26d3b2b67e2b4d9678cc55e3e46e9e26cad9f8c7678629964db3c65a668f1fd5647) (br 35 (k 5 12 0x13a54956d72b467b2c4fd1b6b91b8390e5b91e1dd8a65886b5ccb678bd35cb932d5755) (br 25 (k 4 8 0xcb35ccf1723b99647a0e46d4b47d5b6b99f55) (br 20 (br 190 (k 5 8 0x31c772dc47a9e8db5ccf09b44488d56ca2b8bd2653515eee2dd3526daaab) (k 7 15 0xb727e8da96d726c67b2c29936c50c552ecabb8ae2e5622ddaaab1ae6188b2448f2a4b15b98e4d996568cb678304cb5798e9b0adb28c16aadca91fd57692262dd062a48da4263a0dae2bc7f31c834d99653c9b06d5749d299368341d8a30cb731ccf26c54b2cad16e549ae182af1fcc74d8a96595aabb4e94445ae659976158a243655dc572c45bb5556156b72a42bc7f31d569b152cb2b6d391)) (k 5 10 0x14328cb71228aa225eb5c9994663b2c4e97ac518e33ebb31c67d2d3f46dae2f49d6299683))))))))))))))
(br 85
(br 155
(br 137 (k 5 10 0xa2a86c388e54aed3928ab1a72a8a864db1cafae662e8650d395fec73f2ee50dab33) (br 153 (k 5 8 0xd55dd5907729e624f6b37315e398a9299462bca35df1ebd046a834d989396668a506b31115ed9) (br 161 (k 6 12 0x244284bd48cc498a9c2ed4a8d9bf3b3145b9beb913b838ee56b343babc468af4ed5db0a8e27ecf51ee6d715e33965355416393b18c2b20c436f8d729e969b) (k 7 13 0x2e4a926cd708f508ee57a222ecc71ccc52e4af6c8df9d98c6b94e430b935d4231d7a889b23ba76831ae2b51a346d7548b95b8a92853b2e48335d8a18a5710c62b3f66a32366f89b16e45a366fa0eb935ce65652b4ed4b35d1b298c737d060af6ba5683b3d4773))))
(br 137
(k 0 0 0x0)
(br 170
(k 7 14 0x11b27e84abaa885496ecb41c28d9e53b5e377356c6b9364469f632728a8cf41d65446374313ba69731dd3d98a2ab392fad8356628adcdaea1ccca7ab66b9512a483254c52e446d5262b5c6fa6c8d98e4da9ee64252917a455294e6ca8144453dcc8495e9719e6fb0f1b57686314775cd6756c54aa29a91562b5c31a9c6fa6ec61af59425451aeb39be53cee674b)
(br 175
(br 165 (k 7 15 0x63b5caf09b2e4af2ba65b5d2635c472a57635c9b5386395e6ba4ca7198a726cdf2bcd721d0c25cdf31caf18f5b2ee86632120debb31dae831cc5390621976cb9099584bda4c1a794f6bd8c50d61acaee50d5ba2a1232daf33) (k 6 11 0xaf37d732e683c6da3236a8adf2b08dcc6566bd8c456c6aea7229453a0e6fae4cd8dd0c4ad430a99491ecb988a2cc6b632d7311ed90a965abd4a9f88695f4356c9b8a915295af33))
(br 180
(br 165 (k 7 15 0x53996cd424b909347996af15e66a768492a3354e2872f4ed254cdae5691b4fd334972e33509c49214946fccef68d2ca8890d4951b511be2b6b9abb43578e64b8df23ec656cd750e669b1452665092647b35969d9722732f495294cdaea9) (k 7 14 0x99b5ca72669fb2cad27229ec65353f4566651adc849b228d335be2419eb76b89993a67906b76594f7b14e5699658ca34cd6e632675132646d5b4aee6b191523d2b99aa423e5683933539fc9592b56cd799a6c6f9966ca762bcdf4f4b29973b21b258aabaa89299c85d9529c92f4f23c529aecf37e361bf734466743))
(br 185
(br 160 (k 7 13 0x28694ce4ada775d10995a4b512f66c8a31aec7366734b125a58fe5798e32dbf150cf172dfa192b41ca750c8328d6e24c83254a12e458a8cd95492f1aecf62843b14a73fc6c94a4a988b2d3d254c636b193149529adcfc848a71fc2dd3550ca928d96af37d4a1fca1abc65b7e6235c8731c9b1fcaf37e2a1156baf3614c67f33) (k 6 12 0x27eadcd4bd17d9a9025ea2294e24639b29089b2a542314a93cd942e58a2853654ac44ce86142d7334b9628913653354cbc37d36a1b546690d3354a848a7b2c955790d4e51b4cdae8d))
(br 190
(br 160 (k 7 14 0x25c7f2bcc746cdf1aea7af69d93b37d099590735e3652d3b46f66a3146639be8da0c47909314b94194e4d9aeb389acad67bb888d16b68ad8c838d7444cd58d3b4e5358a96319ea6a2acd35e37432b629cd79d9b2d5a224f56150e2b33) (k 6 13 0x14f20c519ae35ce641a344ad2146d44839ae41aa4439ae5c906c526c31656538c56b937631964795229ccf669be2a52237d3632d5e37ca75c8af4bdae5dccf41e9f4312fa288d4beb28492f6ba7733))
(br 195
(k 7 11 0x41d5b59c46a6ad74ac6ba57b326c3149b95ace46daf6315e4d4d5658bb4bcaf5e8af24509314b96ca23430cb26d5e6bccc6b92b41c9da36d75192bd98d73653b4468629a84ab64bcac4db5ec656cd71af154fe6741)
(br 200
(br 165 (br 153 (k 3 6 0xb909ba2abccd424d7) (k 7 15 0xaf2126b866b2d072b4a735eda41a3446d445ca0e28dae41aa46b867e4d9a5c8c641b149b1524e5214a4a9668a948936136a737e1237d7226cad99ecb578bd32d656055d2cf1b6bd0c569065c94e6baa235d8a35d5237d3763)) (k 6 11 0x20f93111c9d6c49b672b2521b345625514e51195854cad7f35e376311b6c8c7abb1b64d96129b1c6d5d45551b293988d0c988a6a2b4356d6729b2bc786ccc5154fe2225f5b59f5733))
(br 205 (k 7 14 0x4fd7b152629af4b13957636425316f9095b5453354f6fc6f95ebb29e6b936a70af669aecfa5d0c53d4750e36bd8a79ae57a8c53e86631cc519be63a0e97a310620c734d89b59d4e2f4af26dae27284d0c83222b3a9cb2b5c9ba0d8c6f936bf9119594e505af33) (br 210 (br 160 (k 7 15 0x2534b4ed2b2f71b2de35e9635ef641e768d91b95a8c8d9365dd4d4c656adace28c9131c9b6bd8c9d97b6bd9f19a6bb3cdf5fe3614db297adc9b31bba91bae90944696a89114ecdf263652a2cb4362a41e734314d43535529112b74d4f488c366250cd78aa7f33) (k 6 10 0x92a6a8d16f4351b510b9519226caa49d9ae5c906c526c4852966891484d9848b2a051b575af4307753cd75191bc69b263d8c6ba7733)) (br 160 (br 153 (k 6 9 0x1430cb578cb6f865abcdf218db310bd2bf1ed59ae2a2d729c9b9da9454a6a4d94ea19af1509b6b8d74beb73f) (k 7 13 0xbb1fcc72bcdf296579bf3b4ac6289ddb6febdc6c4a52f9f9be41cd7a5888b5ef632da341e768d90937c5bc6e56a315a498ee4a97262856a8cad95e889b2634785decac7a229dcad0637d7f53c8f4d91b4ed67539612234f26daf631b29d9672c3638a9094ed2baeaa22f66cc2511a58a5455074a67229a98a0f4f2229debd9f14a23c7729d3b669aecf37cb2b5ebb965baa72aedfe3743)) (k 7 12 0x62cd49b222a928aaca76669351032f46d336b9331cc9758d364a8cb2ed33538d721ccd26d8a2955a8d1b292a4231caf24a90a368624343bdaa22bca731c6b94a56a366a28707304cf31d8a23469205112f55250ca1abc734d895d34a530666a1)))))))))))))
(br 80
(br 165
(br 155
(br 153 (k 3 3 0x18b4518b59) (br 161 (k 5 9 0x4bcaca42cd054abccd448cf31c974d863976af3355a83d14d7) (br 177 (k 3 3 0x19727f3527351) (k 6 15 0xcd0f6b926aaf35c334d74ed594d8e22f511629524ed459a951314a94d4878326a5494f4eea2531455794a9d98c4d8af4695260e6a730b935d8a4d952cb93b9aaf6298c647ce773))))
(br 153 (k 4 7 0x5150927b3b11a4da9456ca5a2a12ac94e7b) (br 161 (k 3 3 0x35c83ce486a3709) (br 177 (k 5 9 0xa2cad3f1b26bc9456cd7b6b12afaa32f2126bcd53b) (br 185 (k 3 3 0x4e4b7cfc629531b) (k 6 15 0xa531cb935c83936e184ddb535a28a6d150d8496d8d90725f669fa8c849729d9ae4d8df31d1b4190946c0655d0746c264ad1b1195741d1b21863c1ca641d1b3190746ce633c9741d1b4fd4783))))))
(br 170
(k 7 15 0x6bc6c41e4a98a37830a7a8c7320d3d1dd0725e39b5e3773131a7a0e41e77631075361244507a2d6c2bb3b8daa229f7741e734328aac90958d3b35e9a1eca5ad9092a559989092377326e7f3313fc18838d90757551514b2b3a88c6ec63155d4d5519d93d5155120eba9826ac8429a5e98f7b4d952a8ce6265653b2429ca6c4e5453554d66a7707a1889e3ca6a26cbc7e6737)
(br 175
(br 160 (k 7 12 0x213635cc93137c192b1dd7f29d074dec64254f336e71b1beb7a7eb9d6caba1a5355d4dd258da734311b4353758c4d94eb6996add169a6b88d1be8d9cc31354a6ae69edec26d2b478f2cb436624c4b9425594d54535d4a56e7f33) (k 6 14 0x20ea7a2d8d21176c1cfc4199a334b9a18a7b9c6cb9a875b29f2b0549b34d5c6622c6b2b1a8a179cdd34d55f6229086ccc54586a7b3317241d435d96941ec650e7e2edbe1626aabcd729e6650e4313))
(br 180
(br 155 (br 161 (k 6 12 0x4851b0b14697a54a244967e9ca4299a6c5793952a262a59a595c56673a5e9b2444b1295138fa76ad266a8a7e8d9ae9da43731be4791b67a5f07) (k 6 15 0x14558d4f276c1ac699941575212c7330579ec91a6ac6aea9f132bb3b4d95d4e479364e37b1825e9975ba344ce82348ea19b4553525889335eaa4b1a26909139f9413566751)) (k 7 11 0x1394fcade0c4fd519da1a9cdcd6309b2a4cddb68a5b6732b0cbaaf7308639d8c83a56a35b8b954c6c92a1a29ed78d94d27aaea9b1b29a3491b0d84aa3431ae27f5d5345b436e617c6d1ed3f378af136a54ff0f33))
(br 185
(br 155 (k 6 15 0x131495415353d44cbd9b24fe8695ce41a5b79bf4d5c662aca8288a1a9eccc53d634cef633563cba871b2fa546ca9ec846f9631b31350e7f35) (k 6 11 0x135434a792bb7892d3eeb1b29a4f52b8dd748d94b5726b5132ed6a1a3c8da21b313d86dad8cd5bd4b3312e67a0e4ccb2ded434d54b3924a99ab6c5a373f))
(br 190
(k 7 13 0x17b20f831874265763256839ae52c6c25f264d509b1b075b0d7295079cd0ca1b0ead94b332b292a7a56d7b60d6b4ac95a6b630bb83a9b130dfbdb0eb1d0e8a29e62965366a3132ee83d0e720e6cd29636222af37c89c7e6737)
(br 195
(k 7 13 0x16320ea6cad5b17741cd7b192b4d49ad8d83add146ba0e97a571b16fc1a373f0b652a7f3317b60d6b6ce8a8d8506a29fd6eb25bd1b9d8b928aaf2eecd4ecd7a1841e76ada874546c9ac86c650d4515f212f73f8989cd150d4f66737)
(br 155
(br 153 (k 5 11 0x6ceb59d139696d6ad9772c56f4e6b34d13935d453669ab8ab2a0d745067247d726cc353d) (br 141 (k 5 8 0x58cb760c669ae41b1414d9a9d8cd2f50d5354a5c9af43) (br 159 (k 6 15 0x595715dd3da8a9aa793dacabac5c4c83a8c8893589d8d6b2422b68fa8ddb5ed634d85b9be63a6f2e2bca5273133355a33575274bd4d55d5360f43) (k 7 11 0xadd155d2de9dd4428345ad888d1706b5dec2a55125f3536511a2d8c25e589aac7159b7ad6b396f59f3edf1b283d8e8b132b241c32b06df0d9bdb1c53a0eadd8e8b43041e9aa7a7b7b222639b3518981bf6551d1198aef7b58caec1e8739))))
(br 153 (k 4 8 0xabe6c50d2bcd9b4cd9eca54fd5b) (br 215 (k 4 8 0x55d6f4ad5b0d741d2b51a8651f071b2b73f) (br 205 (k 5 10 0x1834fcaba8ec1b2653d07b1c6c8dcacab8ccaeaababb314ae36a8a7343) (br 55 (k 4 5 0x1c34ec9de8c4bc6c8daaea8a7343) (k 7 15 0x2768327e4252ea304dd6d6729d074ba129cd8c2bcc74b883d8e1220dbf2b2769f8c52a52f1b10d55d2e19a55e12978daa29cd0c25d4695a3635d071078493b4d99a57a5ec646d514e68633097c9a568d92b09acaca741e8adab1686a3697b184bc6d5754539a191c4bac621270e369737e5646d514e6865b)))))))))))))
(k 7 14 0xb72868da23310cf28c7352cec870ee19a86af334388c62ed1a54c4c4bce2af84f19a9d6cc4edec89d7d1a9a91330caf364915493b52ca94551bb89132c283d0c46d446798f3519aa9a2a9c2b686af8ad468ad5496e9517a578b14e5291e4a956a6c36487989454e46ccfe26236af97c3f23c3ba8edf6189c95294c44774ed9ac5)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1.main
