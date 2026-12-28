import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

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
    ClosedState 115 238 (0x2000400c0000000000000000000000000, 0xfffb2002000000000000000000000000) ∧
    ClosedState 115 238 (0x20200040080000000000000000000000000, 0x10fffb2842008400000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 128
(br 148
(br 95
(br 96 (k 4 8 0x1272969fa3293a7b1718a54abe889aa8cc94a7) (br 84 (k 6 11 0x11735c458e65995692adc459672f1665151655c6d110a762ca0dd549c48a7bd91b8c98aa31465390e424a344566ad) (br 68 (k 4 6 0x2149523296ab4a529ca3) (br 60 (k 3 5 0xad234c522c4594e91) (br 52 (k 5 10 0x24e62ab4a528c53525234c251925378b72351915cc528cd38b91691) (k 6 11 0x16e51c5d2522c2949f56947090a52acde464b7314a334e2e28d16234a553a442dca58b88d444a353a12591aa5e94a8c8594684515c9f12a52a350261))))))
(br 107
(k 5 8 0x30444a4a9ec8c624c135525468a51e48941c6429d176093b5b8f6494d5225664951714d470f)
(br 89 (br 84 (k 5 10 0x3490e4892ad31264a87222aac890f247956b12945557d596c2a28539f4df2ea9a4c64a8d) (br 68 (k 5 7 0x1aa92c65091be45a4a53b4c92c8c5392324e4b0f) (br 60 (k 4 8 0x4445d1ec8f2b427da6a0a5a9186f8791ab1) (k 6 11 0x1a687a5a8529462a122ca4a8d17a52869282b12f5a696a4637c7d29c5b14e3b8789595a514652d28e939a4a52c55624b191dc6fa82411be928eeb09f51a91)))) (br 83 (br 105 (k 5 9 0x548f2b723cab2bc890852255a5664a6f92b21c8522c8d5bac45895e5b8c2568ad434f24795311) (k 6 10 0x2448914a5e9894951b191272be1644cdf446762c4a9234d6398f62c4bd1128d51c3c488c15291a3148d49d0f50562ab)) (br 74 (k 4 6 0x2831f23eadc5d2b233130d246902c5) (k 6 15 0x8e81355264fb4c7956c7c7d09121d5a8f88cc7e86770d38b9be84c4c28d1f55c8712240926b749d5a47d5749e8689a0c41a46354a58ca5a3ca2469a320be93a5689b4cb1a4e89aad5a8f))))))
(br 136
(br 140
(k 6 14 0x49d2250aad7d584a4c6c7310b55a3723156b0a372d5d40b4c12a45d558abb0c945dc9f93a5a122ad1c4959294f156a591e9f295434505169e9193ea15864ad5)
(br 84
(br 135 (k 3 6 0x45ce62b9034517eab) (br 85 (k 5 6 0x4951720e3bacc504b6a6966bf069168fa45efa42e9aa1) (br 80 (k 5 7 0xa4d146e599a2a04624d31b06929c5a50549bec34bd) (k 6 12 0x117416457d28a86da43d2835f2821ea4ab32d219722be8bf29cada087ad31465984392645d145b2457b69cb45157b5a5a63fa5a499e48d92723))))
(br 164
(br 96 (k 3 6 0x22c7d29d4b37d0f) (k 6 15 0xa121a1d4952ec8529516298e2505134551b378d53e9be690d20fa7555a8a1c88a5354237daa2e9241754e3e9be5345595ad52954279166479aea79272dc95b4d0f5396914e6e9e5162ddbeb1))
(br 60 (br 188 (k 5 8 0x12b44d1545c434fe5ba172d25abaac2aea1aacc9c2dd568da1b31) (br 204 (k 4 6 0x86a373145445d3bb4d14a1a172d) (k 6 11 0x142ab46d0d143aea1a8ad044c5562fe36b0d345064e97d14918b750d0b96ab24ad61a692f4ed1345cd3a294521ad350e63692828a91ba6969a28555165bc911737d6e515a685a4fb9))) (br 52 (br 188 (k 3 7 0x9da57695f50d3551b) (br 196 (k 4 7 0x14146d2f595151aa8690da0c945ed0b3061b2d) (br 212 (k 5 9 0x14153545494dd24a53d132aedebe92f494c1869436a92f4b68b69) (k 6 10 0x246a5a1ea128b9125ea2df4654a55092258d0453556c0a1add1ba698df42d1320e5ba2f8b5596d73585be92d44d234bccac94c186850eb2a8c95aa53cbf4ed1345c8797ea5cbe8b69)))) (k 4 5 0x43c8dcc4b0a365fd34304a155a1b51))))))
(br 133
(k 6 13 0x225594242dd23548832dc95374d7408eb4125a2a68284a32a521a204abb4b322cb1229cc535d526250d44891c950d506b24f4ab84ac440af42b519426568f93d4648fc9509599aed5)
(br 139
(br 106 (k 5 7 0x24a3ca5f691a687a8a8911f50983191ae44a3309) (br 94 (k 4 7 0x464a743c458d639926bf34c5fa96919a71b) (br 88 (k 5 9 0x2ac46d4b83a268fb4c8aa82dd18a83a3e6bc8d0f) (br 82 (k 5 8 0x10f47d232d2accf4b49ba87cc545143b4ab2848bf54d0519) (k 6 12 0x15ea91a479263595a498c24a9a37255145194e5796e56956204f2146bf284d7234572bd528c893a5e9291abf50ca288d1cd1f1f236d7348eb41)))))
(br 106
(br 145 (br 132 (k 4 8 0x51ab4bd1465d97a56a245e912d72acb1) (k 6 13 0x115631854d1275fa0ec39668b1895667aa8a9b5d27653d3b35e9ad08a135cb3acb324ff1256599624d32488d5455955d1256633250b122e92a8824a35ab1e63341)) (k 4 6 0xacd0509224a0a4a2054b84afc92a830f))
(br 157 (k 6 10 0x29c8b4246ea5aa5a1f4d052a9dba29e1eb10bf87a2a92a1aa2a37412f483a4a24aaec1d4120ea3d3cd78d8c14961b23) (br 160 (br 151 (k 6 14 0x585254695aa91c42fd1a7911aac8f291144469423c95a1be45a95226908d549d43cab22b4d2849526eac4b1a8a548f221a8f59d2b47e12376b281236b0a1ebd) (k 5 11 0x5b9574d2b655d47a78a32edaf1b1532ad1b4355235d5724b322df12aca3325)) (br 94 (k 5 10 0x2fd0f084a4aa12ccd747c8c9794a4bd42a39ae810a32fcb335e471b17f61) (br 82 (k 5 6 0xab08d55a9c2aebea5c248b2aea68a6accdd45859a2b655361323) (br 166 (k 6 9 0x16eacb2aa7a9c4990fac9525bc943751b0911b2ac61a7aba16eab14b4b6d35346e4a54d7d46d492ad4723655cfe1323) (k 5 9 0x29250cb4aca4b0f17d53a8e40ab2dd27a98ab2ae8a49af655755945612257594f64b23)))))))))))
(br 132
(br 100
(br 110 (k 6 13 0x5d9465294e28d7e549331fede9d2cc92a622cd522149941e4e4acb385a32ab113559775324a93a328ec3449c8d4650b2d8922cabcaa5194450b518db1b) (k 6 8 0x41c8d90271464126a91f4a559c342151b5993a86902a111f1364a38907236a31c54246e322de1abf))
(br 88
(br 130 (k 4 7 0xd756a53132851f1568faa731) (k 6 11 0x62c1c6291a54c4c2b456aac59a84c583a3e16e62a0cbe8f2ad2861a2cc892528691262a0cad285af23055aa6a1236a7839254a55346d8a224ad284a786b4c6995653942235af41))
(br 84
(br 81 (k 6 13 0x4450b222aaa8291a326ec6c5697a4696f531430d155235415fca444e3694c14d522285888c1d7e8b96eab) (br 153 (k 6 13 0x4a4ad20ad523c8885fc8c8d4156e4c9aa8b2222fcd75b9aa6315b2da164154b17e46a0a6e8dcaf459cc829ec828ad495ba932221ba8f2e9aa4c96eab) (br 63 (k 6 11 0x8ca1abf315053745b95a86a5244d056a91eb308d9d8d6859cc414dd599ec469ba82a4c43513375665098a444b75fa16ab) (br 171 (br 18 (k 6 11 0xc5374bf25e889325b9aa8b156df081355291d5a66109f2858a11635a3d7e5696e3d8b7498dd2fd11285662ccb72fd565b) (br 9 (k 5 8 0x2dc6e942b337c83a0a7b2a66a9072ccbd2dc47afcb6d320e6e97eab) (br 0 (k 6 12 0x991aeb735494a1a6ab4c4c96e6a8f449956df18a434d54a5a6610bf48ca1234dd415163d8dd2350549883c6d532050d355292526ae35a62ccb72fd565b) (k 6 15 0x4c90d5b9aa8b1ec6aa4c6eaac2ccbd8390d629ba5fb4c5b96649956df1ba46942538aaa32bf504a12352337505458dd414f6234dd415262cca129cbf1664397e5ec1cdd21ac56986eaccb72fd565b)))) (k 6 13 0xdd1ba5e96f052fc235667318a839ec8fa0e46e2a47d0751eea42ea2435072dd1135483a2f1b3391f51d7519f9ecf9113546e2dcb36fb4c6297eab)))))
(br 76 (k 6 9 0x12907146491a2ea14455b0720e8990747e4629cab698a14d632c51065051a88942d721a8893a44d564bd1742c5591e8d93a8ac455a08aa129292a27111c58add) (br 64 (k 6 12 0x48c8350c1c17f0750c9445c27e2282a2ea15fc4d0d04fab57e5e8ca46942a08a14c60ad7056d050522a2693a8dc44a527aab50b74b7) (br 80 (br 134 (k 4 6 0x51c947111e6fa94ad14b41) (br 141 (k 5 8 0x2f4a5444478f63752655dec45e0e6e8b32fcad6b91162d5c24c893151a11ad73760a8897aa3) (br 85 (k 5 11 0x519bf2b0a56e95a53c1c3754b3d0b329e232524a53afd190a588c4c919263495a44c899a622c5) (k 6 11 0x444839be8d2f42fcad3f8ad998bf294a737483aec82a6a52ab4c547dbc98a824448f8290735d7a24d1b611765698b53)))) (br 152 (k 4 6 0x11b235544354a5eb4d19226569be6ba3305) (k 6 11 0x105354c52b4bd11a69a32829ba4a50d1aed528d445c63a9aa0a294ad6a856b551d414d246d0d354a24d49aa6692dc72211a5295b1b43456b5702356c271))))))))
(br 100
(br 110
(br 136 (br 141 (k 3 5 0xab2ec85a32b32fd13) (br 134 (k 5 8 0xa19fc55107a19c44b5493d8e24cc9c4e8fa4a9331924a96a4f0b) (br 176 (k 6 10 0x49d191fd0b2662ccbf3f87d274958c88ec1d2729cc6254b11d4aa49e16ab1225891942d3a389940c707558e273) (br 183 (k 6 12 0x2ed0b0c6264a38c8852664e20c772fcfe85aac5da160d63e92b072267729cbf5592445a1612b83c9caf24f135595c37d565194e579626508b8ab1918c7f55a1673) (k 6 13 0x49c7f42d1944c4a9515950b4295d44c6b4c9be5196749c93c1c9aa171944efa4655d127466a28ea6a98e2f6a24e85a149937ca3d3831a3293d451524f0bccaad47))))) (br 140 (k 5 8 0xfaab0b259855d5d47a1a8d1b13a54a3612a8ea0aa745d56df0ab434bb8ea2f07) (br 152 (k 5 7 0xa18a797a8c9790a93a468bc6c548fe588a745d56df) (k 6 13 0x30249d622ad431d4d48ecb5151630d1be42c142c5a15e5174bd2342c4ea371f9285997f258a8df4956d50c53c2d2386d042a691c968289849557491cd138ea0b51))))
(br 95 (br 131 (k 5 12 0x92cc52d4541428c9f46f5594e92a1b1121a99c8c4ea3ea89122ad4e37c74989768da2317) (br 134 (k 5 8 0x4ec4488883412042051659aa48c9574cd0f9396e0b68b54b041fc633388e5382ccbd0f47d6ea3) (k 6 11 0x28d3a2de8a58e532546c98a53052371514e2864a1ccab609278d829d2a50a8e22123a08ae3491a7d08e91a556e2231b38c64205823063645d0a16d1b2531719d4713))) (br 131 (br 64 (k 0 0 0x0) (br 80 (k 4 7 0x4443ea6642aad1b063154d35591186a36a7) (k 6 11 0x4947d4894aab4349da2e888ab46e324bc4ec451b3e8e24451d86a9c86a3269a2e2330d59a243e8de8d886cc4208a31d1c4c15451945c2dd5686c454e95))) (br 134 (k 6 12 0x119126528612c5424a837a541bcc2a12c4f62e695c9d4f2984a9c4ce2a4a527cbb1147c378ae4390b464a95388ba3a8c4594643961105194ad2a2568c8de8fa54fa28d251fca922d62b7) (k 4 5 0x11b38c4485129538a74ce8ea3)))))
(br 136
(br 110
(br 140 (k 6 12 0xa308fbe8491449db087b42e36b3156b0a364eab4c509d568ab28d1b62a64116b34e8d25295a4c9c42cca74e94a56932869e4bb) (br 76 (k 6 13 0xa703d9230747a568b24c4350650a3653a8c23c6d284fe15872698539076b6053f23c2760e95c4d8a50e16ab2941fd1342d5644c594e92734d13479135e636ad1278687725556af) (br 72 (k 5 10 0x1622b47b47dbc858bfac87f18cd30e469a4913beaac17451204f3610c5a48d289a171b) (br 164 (k 6 10 0xa5314938639a89d3f9a623d8a11e752848b14872b11a69283da8465958b12fe1a8d9a4539665697e79) (k 6 14 0x5449d2948f10d3a93a36942b113a5598a5fa045293a1ec8f4354207b2b542ab5f50db49a51b08f46d0d5090a498bb4e92a5294e2750d46d695991b5697e79)))))
(br 107
(br 130 (k 4 6 0x14928a94cc4545294898d5e55150c64588fb0d) (br 135 (k 4 6 0x1ed0b4ec812572924a838a145e32d5) (br 95 (k 6 12 0x52a5b294645696e5194a4a51b3552269232711e494891348f2a0a0427695b548f205268d9765191945a848b8a63e91b20443c351622ce622b1b4a566a9) (k 6 11 0x19492c1d314a415a268ea913c82ca163898a834c8b31d553191251523cd05aa40898a0ebb4ac9f479138d8c508313579a793ed521662c6c8f8c90b23295a16d546e46a1))))
(br 131
(br 95 (br 96 (k 4 5 0xa1c34d50d5596f244cb6ab) (k 6 12 0xd543450d2427d23192925be3211c3f8fa43c8c9f435426911d8c9aa32923509c44a95a8c89d45542869e4284d23ca045dd2545cd22a32545486ccca745e5e28cab4f9254563aa9)) (br 98 (br 105 (k 4 7 0x2444794516d1648aa4489431915699) (k 6 16 0x10d20416d4d275526096234af2113968534d2753263d4b5344cde6d22a499afaac2c9322a49955c8c4c84594ea1264c155c645494eb3099559670f)) (br 89 (br 72 (k 5 7 0x5095a8c875174b1b0aacc5a743a8794e962c6919a8acb45) (k 6 13 0x939a414ad5a8b064eaf244e8f19045a548f1f556455a621d9744d42a91a68aa665845ea748c9a70d509c4508a94e8eabc8ad8a9e5650791a5422a4d3869334955ab1)) (br 80 (k 5 9 0x264a9247494c4bbc644e9630d156d511555a7c5593a2c61aa7) (k 6 12 0xf28c89f4bd3258982ab232bb1521ed2b132ab48b4c698992c5562a53a86a9c4ea1a21a99464c156a0c48d2d2a55a2b63214e40932ad2ecbd69a3c4c9825494e95)))))
(br 134
(br 95 (k 6 9 0x85295192544588f3055622da651aa45b91e609e444d528131a4e98a24b5759c8729ca2c9ea22758f21edea1) (br 89 (k 6 12 0xc68d3a49a569052d46eedc853d44deb08690be538e71a4ec64791414b5563554131a4d2752d5098d10f771568d9be0a2fe6f9188f294a122c95a1da6a908391a5a4a4a98288b29da624e69d2542b1) (k 6 12 0x26454919629a68f254938b12748c9a6c521d1ea11192ad052c4a934d5a4a8a95a454a3269a46c550cac3b9a6a3a0b13142559a609d3cc64a34b5052c4a934d5aa7)))
(br 137 (br 95 (k 5 8 0x4bd290fa99a4a549832725e9494254a9c5dcd58c976508ab34d5317) (k 6 10 0x3c907194b42b522d3053a463256c145e49d5469ec8af65453ea11695095ab10a95256957d5613260aac47932a18c897a9d2711953d1c8cc5da6c5)) (br 140 (br 89 (k 5 12 0xa8d051d0bbab47127c593094127cfa45a448ea1629cbf1948348b14bb13a55a36a1) (br 95 (br 84 (k 3 5 0x1170e68da2c38a8cab) (br 96 (k 3 5 0x12ad50b6ab46d29) (k 6 10 0x1fd264592ad513a2c92a43a3c348faa315629d175187311d4e90f235b893a1ea7a2e6901752651a74d37756a441a51d4e850d051d479418d88b6a9c4348d52ad1bbc8724e89d0e522948ea79))) (k 5 10 0xb713e275328d84eb4d4f5498213a9955942a7073a18a11a589a7a3c2ae3b2b))) (k 5 10 0x4ad4f55d772dc4a5224098214eab34d2b48d32510f45f93e13555d2e9e91a8458545a688b2d)))))))
(br 140
(br 96
(br 86 (k 4 6 0x4a5171c50b41445d0b35d4b41) (br 98 (k 6 12 0x6fcd455c2c558caa9c5d0d0992351e264a12350b5582d9be85a661b1d08311437d264596e790ba3ea16ab4c844d1f1bd464f9565b1150b37d1b29) (br 107 (br 141 (k 4 6 0xbf10bab96c9114282a8cbb) (br 134 (k 3 6 0x20ea51f48926505) (br 148 (k 5 11 0x5494e1de9c5723c859cd232fe8987920d052654ea4a244494a4d15e5395265) (k 6 15 0x1074963abea0a91a3c570a8a4a8f8ea7685d84415234799499a9e92899b5899626be1aeb227b35a99332654f4768e1c51d19682099c49433551e7624caf27c7320ca391a2e5060a2dca922616d5)))) (k 6 13 0x37d571d10745d1f43c868b24529e22e6648a1e19c78d545d2929e8bc14b622c832ed0e3552911305bc84694a8f12782c6c5296ed538afd0b))))
(br 76
(br 110 (k 5 8 0x45c934754e910ab8ed448ea2eaf22e29c8727d7135e16ad) (br 98 (k 6 10 0xab2dcc2489431d15955c5cacae250c2c4ea8a47a36b885b91651a3655c2ec20f28da16ab2b543351be20c93116b728c47ab49f2a52329) (k 6 10 0x4a45e8354bb50cd42acbb50c5c41d449156c1c2ec8b468bb2448b3c8a329c2ca1a38add062b4d521d0b46d42d7)))
(br 72
(k 6 14 0xb737d0720e6fa367108d37e525ed842462888a4aafcb78ea6a374bf468bf5ec943ab14a0a6aad1666b91b17a8f295055f8696290541d5aa1)
(br 68
(k 6 11 0x42d666e97e8d2b46bb5483a4a6a95b510dfbaac256cc42fe3a5297a82834d0b59dc469ab5aa712c28d88f929be0df8992342e4ab311649946bf6a8166469da168bb54495176acd4a55698aa1)
(br 60
(k 6 12 0x15ad511b41c512eac256cc415ad52f4a5b88a27111e355618694e5f95b4120e47845b5d0d13559a470745c41e6a91a2e45cd68dafdaa20ab36f891b554109f1ec72a0cd4a55698aa1)
(br 56
(br 80 (br 134 (k 3 4 0x35505474a7) (br 145 (k 4 6 0x354a32b4569672508d6ac1cdf) (k 6 13 0x51d3b4741ec9322daa5d94647b5c354a56bab482a768ba3abf166929168e85ea74d522c8f8bc1c8ea0a2fdaa31082a8e56b5c45afdaa5183f94a54b551e8d9be45e0f4f))) (k 5 11 0x8e94a85a6a1ab0d46e0ab30a559a54ad35c3494add16e56a0e928a0c1636bf))
(br 52 (k 6 13 0x2e65ec945d166d520aad1ba2fcd34155b4114647a0e6f84ce1a6fa0e89acc35a36bf6a849c750b0d528c8f21d7e6b9bf2327e4a08391b546fa862cc155a4958aa1) (br 80 (br 82 (k 3 4 0x1665fb54ad) (br 86 (k 5 12 0x14944c8346cdf0c224ca32bc72548395c461134510c418cfa12d3d234e923328b2d5) (k 6 9 0x13542d612f4124518f72546c741a91e6fc144594654883495492924a9070d24641a3b0709f9aa0b13598a320a9d10e591664e90e8d2557ed5))) (k 6 11 0x17e8d1d45995ad50b3315be83ac2928956a95b511615196e6f88d928d7135aa56d048385f9aeb737d070df94c6cba3146a2f435b095b31)))))))))
(br 148
(br 88 (k 6 11 0xad4954749c459469286f265134955a49499448ab47c3415ad32ae1aa7097c3d2334e1a2de830a2ab2341bc4b565352888946b4d2392b1421a629128328e1e48d2d2251a29e0ad7) (br 76 (k 4 9 0x47c92b5c0ab28e1ec15452362c34ad) (br 72 (k 5 14 0x2be8eaa51392a0a8aafc04592a3ec94a551966bf5486a9822cc951a96a0ad711ac5) (br 68 (k 5 7 0x14f0d20429d4656afcd73145f94e568812358ac1) (br 64 (k 5 10 0x1275fc3417f2586aa51325492887a472560b1449c18b2543516a95f83e98ac1468c187a0ad7) (br 60 (k 4 7 0x10d4c4d72fcad0a58692a434d756b04c5) (br 52 (k 5 6 0x15a629446bd0444e4a1f4858690b568a924a20a358ac1) (k 6 12 0x4792a51c9513226829f423d3a3e92a53c3482ab44949291e91cc5491647d46b5c8990a2a61a4950d3e892a268d4a94e13131a569aa3e6ba16a52a55ac1092924510e51a548b2c5))))))))
(br 152 (br 84 (k 6 15 0x1054552f47a36091d3d1f5751c8751b7437c8d1e5056e8e2a72245ba4a4494f0d24a8a8e286c1c374d32ae4a8aa1ac535c4686baf50d50a1e828c51647d28556c1) (br 80 (k 6 12 0x21aa5234bd21a4351524acec749ac148ae6487e0551a4949b49415251d435053c8b34750d41512b1) (br 68 (k 4 5 0x1232fc87c7460c14415630d) (k 6 11 0x37dbb0548d0d0d7434c5375631d0c18ea0a91153434796e98a60d64928b286845c8ca69831d4d491c95152568fa266bc1420c774adba599ae569656247458c946bc152349)))) (k 5 9 0x86a0abf29c8ea932b17e53c95592642fd0f9288dc963a86a0ad7))))))))
  · exact (br 72
(br 136
(br 106
(k 6 9 0x16a5e90e49946ad41493a0e8b87f21d27498ad254b141882a5a2ac9d5651afc5491741c7721d6a41d4310e4f9572745d4b5f9335e5654a65acb)
(br 148
(br 163 (k 5 8 0xb1ae97a5469ab30b559ab4a8acecb15aa696ac5) (k 6 12 0x96a9cb528aa8c95331a75d1192a2a6a9ed609298a6aa6dad6a5553153549bc9494c53553551ae8a4a8b19416672715a107192d4c934d8a1274b34cab5f94b13262d0c98ccd2f65c5c59d6653a2edf))
(br 141
(br 111 (k 3 4 0xc537453b2cb3) (br 167 (k 5 9 0x14b5254550d3f1673b23aa2d1c2b93e58c9cb2a8f2f) (br 151 (k 5 10 0x16f5ae929da8aa3a02a7202a293f516caa3ad4b7a8f5d) (k 6 10 0x12710e4ba8a93ad453480cfda3bba76a72eec7a775d2aa69e8b6b097515275a8b293327aead75f11d5396b574629bb3b4c84fa3aa10b329c9738ced6b47))))
(br 162
(br 101 (k 6 11 0x5ab36ab25c8f21c5999236ae2c5d94275926297a9f1be27e6627e4a10e4e690c9af8bf586aa324bf96cbc99a8f1d) (br 95 (k 5 8 0x45ca121cb122f4b1338394eb7a7e8bcec2c60e8b94eab) (k 6 13 0x14eb5284bd28ecd869abf2759d47ad9479d96551cd641d4729c5685db968d352c55651e96b31be4bd6a58c04588b1ad91737d470e65ba594741e7615c811ccf6c5)))
(br 85
(br 197
(k 6 11 0x1325098256a02659335fc9ca195197a7646666a5c1c939a6a71074053e41525589595554bb2a5f17)
(br 190 (k 5 11 0x34c404ad4ca4a27cfa3796b27105938c68c9a6a7101978ae2d53e3dacb1712a5694e1b60297) (br 204 (k 5 10 0x575854b56d535050de4c96ba529a82efc6e95b7125ea793ea1) (br 211 (k 5 9 0x649425496a9f17ed5b3695cbc2b47236ac51d09923cb56e94e5692f6597f6f) (br 218 (k 5 12 0x4be5aae9750512f1ba5ae24ba3aa0ab2e9464efd1d2df7113e8e8d2a1) (br 225 (k 6 12 0x2c5ad6245720ad2cbc9f5951d0aa699b456dc4a3a842a69a49c5972e49c645faa4d36484fc647f34d3b6f) (br 232 (k 6 13 0x2b32d576c25d0548124f4d099a18992c8a72b4d654501596aa47967a51a654efd1d0c9364c18c95a1f4c6699b44fa3a828d2a1) (br 176 (k 6 14 0x65d632b45ae2ea3e6c5690757dbb890dd5895ccba8e99ac645c9757d0751f36c4a7c264b5d2cbc4cd951d0b329d926c962569b4649b25495a8edc44fa3aa1) (k 5 13 0x47883264891f592dd2d4c1284ad19b3daca9793ecb1620e46d286c6a6c0437a9e3e94ebf)))))))))
(br 78
(br 183 (k 5 10 0x5f94e478c6519a72b0a35f92c569627b12f5a9465694e4f88729c9f28d7ecb) (br 197 (k 4 8 0x22e83d2d6b4bc99cec6fa0e97cac99a96cb) (br 204 (k 5 9 0x46458d2d5f4151d17b711ba8caf26c917a8ae37d2628713b34a5ea1) (br 211 (k 4 5 0x2c34b34669a0f2b25e4f97ecb) (br 218 (k 6 13 0x125414475a15b535526666caa2395c48715aa112f15a7b27cb1474722fc934394b576e21ed2f4754361) (br 225 (k 5 8 0x1e49920ad932495a77190d341eb61eca395a7649c711fd963368eacb1950e9761) (br 232 (k 5 11 0x64d44a8de4d90da43d9452d2b166a1aaa2ce94571c8b1324bd3690e15d4361) (k 6 10 0x13e7745c6593f2721ca70879394e8ba3c589426497a5397e6295c9d8d3a58f61ed9624e83acc7615a5e9ed2f27d1d2c51e2c4c9284bd146bf29caf61))))))))
(br 71 (br 190 (k 5 9 0x9aa32b39a68725c5f9662cd9727196a713e3d94717) (br 197 (k 4 8 0x359972729cdf4bd0719717) (br 204 (k 4 6 0x56d8465966519a6870f69793ea1) (br 211 (k 4 9 0x10e4b51d2c5b4acd32cc9793e8e8d2cb) (br 218 (k 5 8 0x1052323195269a1c43a2fbf2df7109f4bd7a1eca33a8d2a1) (br 225 (k 5 7 0x6b34c831a625f61659ec65e6c659a78314251a8e598a337d0e4b) (k 6 11 0x6328c31b06519ac5f92c2b5a67b1426e96a5fb2c27ca36e94e568871b5664ad7e25eb2a3b871666cdb59658d845f96a96a0a28cd316c6b1eccb438a745f7e15b6136865af4a320d051a543d1))))))) (k 3 5 0xbf254ad29ccb))))))))
(br 130
(k 6 14 0x1be731c47b2052f46cab354948d9468e22ae4e8cb0455b243448523e3629d46236d1285192c55a59ca72c5beb31aa2b44f62ec1354a755a5646453ca636bf1928d91b8c9b2dd)
(br 142
(br 140 (br 111 (k 4 8 0x59996538cb8bca47316d4d55260a3c5994e9d) (br 131 (k 5 10 0x4ec7b32c564b351d35398af45132b0ade9d296a3a3ca3992324ae3257eab) (k 6 10 0x14f57d0f51c27529388ab4a712b091e2ccab0e2c7b2d33431565094e6898ac10cb23d4e4b93b2ef3fb3855a5d67af8c515647afcdd31ecb8b85b1ac7b2acc132e1f25))) (br 148 (k 6 12 0x32462a9c29c8724d525ab44b32ac97862d2e2ebf0776594e1dc8729d47599515f94762c3c1fd17545436892a62cb451cc96297ed3) (br 108 (k 6 13 0x32cb3328b238c94879928918264a7aa124a2cd965468683a36dd1568797e60b4421eb3929125098243d9629c7d1bd7e2fd0f68d2452ea6305255593a3452f8dcc4d5) (br 152 (k 6 10 0x56ccb64da45760e8fa8f4b4b4689466598245c46a9d7eab12d58a3c649a658a7449592609a227b4b34e0e6fa5f1b) (k 6 12 0x51462c6c57274ab08792a9ebf0ab468c63f91b354ab24d5246d8aa38cb2fcb31925faac9da8b44b10c9a49566ab048f)))))
(br 140
(br 154 (k 6 10 0x929be65c3c29cad8d996a9d1c509712846584f2daac9d469292777e1564f156355b49d20fbf4f8b7a66ab2969d4a6ee264a1ab4df41c96d86cb17) (br 157 (k 4 5 0x96b256513abd0c1a3a1f29) (br 163 (k 5 9 0x4f53113165a8683b24153b0d75454f596a188d5dc68df63729) (br 148 (k 6 11 0xcb2cc14b56d153da1ac214ba1b14d132dbe2a34392c5c2a37792ad6b098265aa70f14357d53658a9b2ec26093d5156b5255f54e3727) (k 5 7 0x9d37c479024eaf441d7a6fd957126241e5a32ca5ac2a337e8ac9)))))
(br 138 (k 6 12 0x264792a56955468cb4bf80864d65b243d5598cbc5553134592968a91fc8d2a697a9a65b1535878c52febe344c9a39bf29) (br 148 (br 128 (k 6 11 0x1172a4570c58ba3ea38b3254a7316aab505fafa969dafc0e4bd4f5963457f6a8ad5753d6f9459794729e9b0f11f8d8a747d176f9aad312eb3935514b5d0e4e32e1e5ae5f2d) (k 6 11 0xbe8fa4e97ac912e53aee65afcd30cb2ad7e235432a4c5648b3314c969cbc3459269b7c498932aece2b86cb2c95996bf4b8b32fd0e2c49f4bd5353c3c32c68b1465afcc9a58c9aa9a717)) (br 106 (k 5 11 0x4d64ebf41d3b45c5a9565892a15643ad54b6585acd54d4ed7e52d698bc04c13452d) (br 154 (k 6 10 0x131065a5751525b22a76b3658b1b2cb47e632f0ab5a90f2d54ea79456f8ab5f4aad85458bc045a8f655ad72d) (k 6 13 0xab2742ad92312c92f54d5651f97cc4c11524bd92a486e9932f4cb444bcc12c4c9ac97a2c4bdbeb648ba666ca933b02cdba87ac65e98897a3d1b5e8bd5365b01)))))))))
(br 62
(br 148
(br 104
(br 147 (k 3 6 0x82905bb91a6a9944f) (br 139 (k 4 8 0x1764f1945592e46952a88df446324665a7b) (br 163 (k 5 6 0xd51829cd448899287b145f55182d0ca18bbdf53b8da2319) (k 6 11 0x972b4a928cb3105324bf4b84ca2aa918c8d3b85faa48d5450f2f15632cab2cc47b3b0e2b846a32ab2fcb33b8b343c3c6bd1a54897a198b1f))))
(br 95 (k 6 11 0x9729d0f49d1710e4b94e93a2ea90ab28d0230a248babe87c6454a5eb7abe5f64f110ca95a2a53b0425ebbc3d274cd176591742982c9) (br 89 (k 6 9 0xb52f45aa1e55896c4471828439850146aa443cab808a938a229920aa58d520d258c8d587b643890a4ca22c9) (br 98 (k 6 10 0x43e3a96a2a4951b37e32c12325592f5ac4487a5a5a896ad503012328796a4f51d55aa4be97a96a3ac9) (br 101 (k 6 13 0x50d5f1736152b52e92b4955afa3ab517a889825596b2d0a3c7c9d5493209e9729cab609b30f038ccd792d4df4f5530511d44662256afaa48bcd543928a950d274ae1ac9) (k 5 12 0x87a5ac136499102609325488d204711e4a90d2c1569192d50f5e97701254c9))))))
(br 136
(br 106
(br 96 (k 3 5 0xa128c8f254d1) (br 104 (k 5 11 0x4154b145145566669cd953a569424ac64254a18ca0b27) (k 6 12 0xad2f4cb25459a2e5f8388feb332c65afd6a2cc499a655afccb4e9be415192ccbf518ab4050aa1143aaa9627495938ad2741c946b3256322d4cb4360a21c8f2b5a6d9)))
(br 142
(br 163 (k 5 8 0xb3344c55ccdd52c6eabad31a262a8a3991eb095719) (br 131 (k 5 8 0x7eaea626c8bbb7a74a7a5e9dd1464aa2bcadeab) (k 6 12 0x2fcd132c8691934f069d8bfb7a9ca2a36544a79da5cb79a68dac286ddc9daeec7d9c544d959455e9d2e27f0d62d6f5851bbb93bb3d7c659ba598cb53b7c5450eb39514b8d34b54f2f)))
(br 187
(br 141 (k 5 7 0x4ec98a6b3f2734f2b2a7cbc9ca869fc9caa8998c98b47) (br 134 (k 6 13 0xaaa0a96c9c712867f17ea48bfa1e5d7b13a5397e60db493d7d51166609925a8fe4392e4f97e2649f5daa4979bed3) (br 183 (k 5 9 0x2d4a909f5a98a5395232d3b5f8a95da745f87b32d3a73) (br 57 (k 4 7 0x3d95a5ab64c93445697e1ec82b2d3b61) (br 197 (k 5 9 0x1532f27c5713f4bf7a13ecb20c9334cbb4ae4e9d) (k 6 12 0xd91ba5395a689961d9ec451529f15cbdac69995ab6933aeaa23248117699344978b5324f6658aed9be95d1a26cdf76a19240932689b37dd391957d051924c9a26cdf7329d))))))
(br 151
(br 163 (k 4 6 0x2d2c92e6dd2bac3ae6d32628695a6e9a305) (br 153 (k 4 6 0xa8ae6dd1562ad9286cb4a8a8b051595464f5f) (br 128 (k 3 4 0x26add0c5b4a732d) (br 168 (k 5 6 0x8f56464a0a9d0b3b48fe51aac9d92d57ec2c6a6b45) (k 6 11 0x62da599564b498b49159b0a6b45096cd485585522d592214dd68d942a4dfa49822fd926e86fb26cb8d29245e8a9d93920b492d35553ecb832628da76a79691a76fa2a72d9)))))
(br 178
(br 79 (k 4 5 0x992d45f94e5ab245697e6994ea9) (br 43 (k 5 7 0x2acc52fc649a23f98ab318aa714e414d393a7e6fa2ea9) (br 34 (k 5 11 0x2fc9734d5ad9374d106eb4d66991a64b97ea9152c9236c5) (br 25 (k 5 11 0x5f56f51454a3d0d28f1b086e4d51a394e27347b38a94cd5d29e4e6fa0e2ec732ae2e7b) (br 16 (k 4 6 0xc51e44089d434d2a90bea8b2427561434f6d1) (br 61 (k 6 14 0xaea664cf0637736a8c9c9759c5f68aa1aaaa8dac4ce4f5f21a3750dc995a10f932f95da892b4e6cf4714edf18a4c9b2375a22ac8724cbb2cd930717d14c6d6296a3757717) (k 5 9 0x8ca3696a629cdb4b798b558a7c9d478da1b2b0c94ea368693c5491e4b97ed3)))))))
(br 205 (br 52 (k 5 9 0x51cdf1971710b2741c4e96f558a3a4e6f1761d90c8ba8f4ba292737e1a51d2737e367b) (br 43 (k 4 7 0xda99aaca72cc32e2e4babe83a4e9f) (br 34 (k 5 9 0xbb32d1b0b34e8bb2f4b33268a464632a6c28694729d2737e367b) (br 25 (k 5 10 0x83aad7b56d3b06cbb32d1b12b4c533a38beb2cdd939be5153b51e2e176ab23e0e7b) (br 16 (k 4 8 0xbd0c9304d12e8d1304ea3460a46d7a7b) (br 61 (k 6 11 0x13b59c50e6650d3f8da57472369995151533a3d7c6292a539422d60210c59659bb2714edf03b34e8a1d57d4e8a35591f070df58e8a4e9564cec2465795a539366fb17) (k 4 7 0x41d4749c59aac59aec93b2d1b))))))) (k 6 11 0xa8c9c50a5cdf5fcbfc1c92a6aacafa50c5c5ae4e83e3c2ae0f3b1568da1a4e6a24cf2652e77472769f98f9394e17f45276ab8b9452ae0fbf)))))))
(br 130
(br 100 (k 5 12 0x9d2ec98ad4d13664e3189d2a3391755221cbd2849f38b2c8d9a2851a2df) (k 6 12 0x46cd50d528cdf50accdd12a568aa3891a5255954a4e2352f1c56121454ab4dfa8893976d546cdf8cb448fac295a5e2ccdd346360dea12cca7234d1102a9152bb2d5962ecbd16138acdaad9))
(br 139
(br 128 (k 5 11 0x28d562b6c211a4fafab534cdd4be8b350d3b081c672acc66a6bd0c12ec8f254d18c9a6d5) (br 146 (k 5 9 0x354354c15f98a6ec64c914564cc4648c1284dd32e3a176bf32daad9) (br 150 (k 4 7 0x98982ab5148f16f23d458393d9c9bf19) (k 6 14 0x364c106ace696a8b4428c8f5842ee729ec1cc137e3a93951284c15e8df3059214260afc5d9825fb45ab19050982bf314dd8c8389be60c6592a8cd4698479826fc75353263331))))
(br 142 (br 104 (k 6 12 0x264a9324648c92fc7149a8f492da62a862645d306a359236a4b640eaa91fc8db090fba983312a2546fa2ae9696ce44b60e514ab28e72609bf191078ca72d5) (br 96 (k 5 11 0x46c8f2aca911b35546549562ad4ebf1566aa850d25a64a726cb2c466a616d6355a36c5) (br 108 (k 6 10 0x1192361c4c95c53a34daa274d59c8d532632a10b332ca74e9526490d50d44478a72cccb4e90f86a3731) (k 6 11 0xdd2664ca8450a1a629c4a29be9cd445e9762ccbd29cb52fce23090737d92274ab28ed52fd4319065a745be4a5aa66ab43497c6d9331)))) (br 151 (k 6 13 0x4b4d30acc94d343d396ca2a68a02d510f80a8a43e6260a5a2b2beb657192af43757d57d4917a599be5a875a488f2ae732d11254a930f80a4b351695c54547e62565b2524d14c539272a934e1ac9) (br 96 (k 0 0 0x0) (k 6 16 0x28c9d59a84bf0b5215424093e1b4854c94616ab3558a35e9764782ee8a9fc648cd2d0f56997010ab23cad2eccb809029cc5525))))))))
(br 52
(br 67
(br 130 (k 6 10 0xcbb5aba49aa66f1966e98449d192359628566b51196a9825f4c997949a69272a51988b4468996df) (br 142 (k 5 14 0x24cbb1464b50f34daa2b86b3989394a1a2351e8dacc8cb743460e41eee4bafc46aa22ce32cb) (br 148 (k 5 10 0x1624ac345dc648f4048c87b87acc2374737e32cb24e8fa1e5ea56bf24a809bed3) (br 157 (k 5 8 0x202a965d7b57d5134c2fd523f9ba3549d5163237da711) (br 163 (k 4 8 0x10134c2b48dd749d8c9926e9a711) (br 166 (k 5 8 0x4c52d4550129e28b5f4b4b2d564e5bd4583c44d5) (k 6 13 0x1514e5314b4a8c55011ba28aaaafcc928b2d27edd93aa21bab532465a564f906bf2cc379babb8c85fc349d5485493eb51bc9937da71126296a728aa0353)))))))
(br 139
(br 101 (k 6 11 0x2d46f152569024ea529707e378ae324c6258ad275294bafc7711949c42902a923501b689d2649e21499ccaac568e2449ec8f) (k 6 12 0x464588c923e22dd1830116d518f620c771ac7b558c149b44223432f5192a45b5189396d06698d554d4562d434c6761aa56db45491a939944f76c1ab6d1948e37a4e27ebd56bf))
(br 130
(k 6 12 0x2ccab938c22b8ada38ee29ccc55926419925f95a589662a287d1d46d117d43e4e13ace2249520cad2fd2e5b44f34ceeb50ad4b8b12cecedf)
(br 142 (br 163 (k 4 8 0x59ad55d53c88a6286ccc8ca1ed127a29b14d3) (k 6 16 0x8f24cab166449264a91e6882e98264a22ab23d965f8bf20c8fc39dc4648d598e23b912418b14a91e608c12cd96445ba1bd5d5f91b2a288ced25236a9cc5a3071a24192a478ab2d4c12f5963457e97)) (br 148 (k 6 11 0x2cc5323ccb059b2cdf4ee1e97a3e7710f46596809a243cd15fa5c8790f569964456a2630d464bd9995143da32715d8c9a24b90d5f56a1976b5352f878c52d5a747) (br 157 (k 5 11 0x10d4040eeab24ca3b38d1374bf4b9454368e18aa3aa2a1a3254aad4583c4488a8ed5) (br 163 (k 3 5 0x4cd2fb3aa311) (br 136 (br 75 (k 4 6 0x65c34ab086588dea5d151b) (k 6 12 0x2326489f6e868aad1b32d7e09d6a2acbf2d5a72737c41ace5de7e6f9a6772961a36d60c7b34c5c58b99aa399558afaca3db1297aaede478b12cab7d2c92d7d2fa29334bdab07)) (k 4 6 0xd9545310c9306626cc946f97f01)))))))))
(br 47
(br 67
(br 136
(br 105 (k 3 5 0xb341c6f29cdf) (br 63 (k 4 8 0xf665893599775f1663316c59996bf) (br 111 (k 2 2 0x4bca9) (br 147 (k 5 12 0xb697a95aec531ac257b3afb5e5f8deb320c5d94e599067b0f78318c83a5e93) (k 6 12 0x8e8ae2a5aa3dacea303e419772f152a794f59e325b2bed7847b988e93f4753e96354de419352a51957c6e9a3471065fc1d762ec5318c6b20c876f232388bf5499c8d8813560e4d65e4f)))))
(br 142 (k 6 10 0x7154438aa22ccbf509931911b64cc45997f290b32fd4241ea246e62d917ec108d328ae32cdf868a92ed3a2a5aad1) (br 130 (k 5 11 0x1b260992b51835d04f65886499666997ea71479ca5ea6cccdf24e465aaa692b979bed1) (br 148 (k 5 11 0x344aaaca8b2d52cb0a3668a4a6fc64689255352f59c3c4f94e4a92559b24d325e65a1ebf) (k 6 12 0x17e599b319525394b5152a441d6a43d326fc04c11a2276d91934992a629684c992d930464983491933186854a6a49e9eb529cd137e032f)))))
(br 139
(br 101 (k 6 12 0xb2988de8fa9c408f69d0a955a643588e8d2144e8ee4291abf19b2f463469324050aa3202339be429b24e946539828f) (k 6 9 0x2b5011264191e2b55664b745188f9ed275a99220c64aaefe6fb4435507356cda8d56bdab650e9652c76bf))
(br 147
(br 130 (k 5 12 0x6597e59ad429cab23d96599bb7953d5d15a3d88f2ad96adccc6f196d1) (br 151 (k 6 11 0x14788a52b52655d53c88ccc262acd8da51c4b35a9454ca9f01152609921b2cb988762d8d616647b2cf725) (k 6 12 0x1012a4c14b44987b599063589f1ed9b57d5623d96a3c44306f2ae88098298ebcd32f447996a709d6a2fd0f999a329)))
(br 131 (br 151 (k 4 6 0x1a7114c45396a4ee4ac9196d929f01) (k 6 11 0x17e1c59214e52d3b929bec9988bf17eab20ccb609b2515791836727296b148d9154ee96a3cc5a31d0afa4d6a6e9924ed4b50c2b5f8a3c747b3549f558bf28d96419a711)) (br 163 (br 59 (k 3 6 0x68aac7f27c4cacc93) (br 51 (k 4 6 0x2a5192350f1a259c14598ab2cda2c9) (k 6 11 0x4451b4bc8f13264956b313d59c041953d5a8c237aba99b2c649825599646ccb2ad66d105b8cae623a80a22b5a58de314b332d2f6481bb2cd12ce0a3148dc655632d434be1ea7))) (br 83 (k 6 13 0x5dd4d4d451ced8354cc1acf052e6828c913cb610242b2c675f8633155616cabb38c9cb9a72f25e69b7c4ef0e8289932501978cb5376e415831572fb3c3ca58de879a71f) (k 6 11 0xdd2cccb16649a64d11970f37d1f046cbd56498b329e97aaccf670d132d56599be47099305565993e57)))))))
(br 42
(br 57
(br 85
(br 136 (k 5 10 0xd11a2569ba5fac46ea7c5393b83a8f1d1322dcbc19d4e239ecd5) (br 148 (k 5 8 0x25ca754d3b1964b8ee32d1b53d1d2f21a8cc9c1947b659065395b17) (k 6 12 0x11d455050956594642b2551192a92645f8ca57d556295ac114e4a96628dba56b641bca5d1c5493236b263a6a85d584c146cd582b44375924688d264c18e899304ad9a9aa28d1b3560b19)))
(br 89
(br 130 (k 4 7 0x6c97a58a9cb537c5194ed1) (k 6 13 0x10111a69992b3aa214e7b12ccb51d3b879be8f84959d5143e4f291618caa2989922f4996c9314a56228e3c9b29911241a9da31d2a22a4c9544b1948c92c4df988838eea3ad4df29e032f))
(br 101
(br 86 (k 4 8 0x1292f48ba649781e65a97464dd3dc44d5) (br 81 (k 6 13 0x4a443cbc5ea3494ddcd50c91be3aa391d9a9aa4662e544758296749653530df21e5e87abea58d5a39054bd5f37d3f23b17a9e6c2b89921e5e21cbd8e9aa4b10e63) (br 84 (k 5 9 0x992245aa32829ba8f2fc3ab3ec6b9e8d9251d68a0cc755a9054be1e97) (k 6 11 0xc54670646501b68953d8ca9723c408d9344c9448c13651e102c14a8c14b50f4298aa711e46af411a97c18f63fa0e4389e53842a9d7a99))))
(br 65 (k 6 13 0x264ad0c55191a4793e4c9535395a374c5222adb58d1374ad316765b1323153e5692c629a218a992f4855389f2355a6b) (br 105 (k 6 11 0x15a41c6762a3c315624f9525e89936a5c16d8a1626c95a5adac3335a9c24b0619a763aa4a2587623cb6bf12ec9) (br 61 (k 5 12 0x21c21d6a1a2339be978c888c1d0d345924761e82a9c3b15a46a0a6ea3c53) (br 81 (br 141 (k 5 11 0x40519344990bf4654edf924a3aee2b8ce4392f5397e83cec4b90e538de4c9d4949ab25) (br 53 (k 5 8 0x1014348ca229490f97b1487ab42b8ba3245d46b44688cedd) (br 157 (k 5 8 0x60b44c5254ad0d14b8cebf1194d6a662a5286a9c4a9ba5697e4b) (k 6 15 0xbf17e53b46998d13748394ebf28ec5a9887b46b9a9cbf0d95365f7623cc6258478ac4765d6d18d5f4648d28ec5cd89face6fa1ea74bd07c587523e97a5cdfbd8a3a5e9761d0f37ed65b)))) (k 5 7 0x4f5a982ad0b53591ec517a4b9924fafc5fa0a4b84517f1d27d2f2d8b53250f41456a5cd6a7))))))))
(br 148 (k 6 12 0x11934c4ce5e2d46f0cca3cee362c5aa47e4ab325c588bb47c8f2cd3180a1aad12b6bca746833accbb25d523fa3293b44468fe51e6a2d4c941497938a8d1d2537e32cb) (br 130 (k 5 11 0x24c832ec2d4d58c8c198a2246d0d648bb6cb2c58a625aacc6fb744455186919409aad1) (br 142 (k 6 10 0x326a2d12c26fc65110b537dba30596598cb41d7e8f21e69c34605716c9828886ecfcdf4be631b162284d94e4b159911659a2d5) (br 136 (k 6 14 0x4727cb14c458a84590bf374d397aca58a3c699764f866228ae588f6b28cb2fd1f450b56595a6e8b529d7f1b09f5a97e649ba69c34569966885156a60a857e284df2a5a6d5) (k 6 10 0xb3508a15697f191478cce4b11074e56a3090f515326fc04c11a2554dd43e02404d19889ac0559324d5968c9354d1305014c61a10dacb6486cc64b2f))))))
(br 37
(br 67
(br 142 (k 6 14 0xd132cbd304bb2fc5f9666ecd411d96508734a48f599ba5f8a135450a3d290e8992849d1589d4a47231c6449976588bb5f9fc5086f43d665faa441d665f9bed3) (br 152 (k 6 15 0x162b51bcd14ce4e699be34e0f1113388d1c88a1e83ceca3a0e93a4a948de6fcd46eaaa879926f9a32f196465a23793932e6632dbf05) (br 162 (br 131 (k 4 8 0x57e3296a965f9a7112032f) (k 6 15 0x14286cbd2947c808bd4b4c92ca37c655534e22a6a1e162b51bcd1829114cd059a86f3453394c9c8790f5aaf21ba99ae8d3a78d5378b332e6643d1968d1c808bb688a934d66405196e87f3559767)) (br 172 (br 12 (k 6 10 0x51d2f4a4415aaa3a7694c648ccd4689965193e97962631666e97ea90b5435664b90d4d5056e97ed3) (br 2 (k 6 13 0x139455010dd93aa28c9522cda7111a66ad3434e23472a23fa333b11e32daa8dcd45f9666e9a3051665f9a329) (k 6 13 0x4044648e318fe69c44889ab4d51c699528ccec65a026e9673517f2917e599ba68c1497850b4d192a56614d1918c7f6584799660ad46f5f90d51c8f274a94ed194d5056e863465a22d))) (k 6 14 0x101236869aa69c445fa1e649a72f0ad5a9be68c146fca48c8b32b48296a2aa495258982808d14948c99333196df888d14ccb54965e3446fc446aac3195460b6d)))))
(br 142
(br 89 (k 5 9 0x464710df2ad064493e479dc589b2649a7071a62ad0599a9e5a9a347) (k 6 13 0xab2a4c92f43074f16a60cbd0f47d2e20eeea38ab83b142c46f18c7b5187720d561525a89e6b1dd26d11825e8f610a654544f5591ecb058956d183858ad4533452e29655a8ccb3548f3062ebf))
(br 152
(k 6 15 0xdf47c5564e4b8ee6f94b83c4469a1f474ec929bf35127598b128da28794743d6a6fc14b289334ca33d8dd4fc5c8286edadcb2d4531ec55ead8b192cb4ee4aae9018b9bf2f)
(br 162
(br 139 (k 5 8 0xc623aac8f2021eda26ead42b4a9a1a3e47afc6eaf4c9) (br 131 (k 4 7 0x72278ca3d9a7111b29ca032f) (br 163 (k 4 7 0x58a5eb312f59c0482a1ecb21a8cb1482a1ed1) (k 6 11 0x4bc97a7f112768290558897979aa2ac972b9294ed2f3bd9c1ecb127e2217e69ae311565aa13f114e4d5a68431a2b12366f47e522c56110cdd4065e405334166b27))))
(br 172 (br 32 (k 6 11 0x12f2f48f3547b22ebf0bfa1ace2c8d62646f5590586b7454a0ab30b13062264a6a51e52c5111588f6d1) (br 2 (k 5 9 0xbd1ec8f16a37a0e8bafc255a68c9471dd52b315647905b0a1add0bd88a6a94b1419529588f6d1) (br 22 (k 6 10 0x4350122ebf1929aa3254acc808b5404df4ed62dd0a93062280a3264a6a51e52c51aa2a529588f6d1) (k 6 11 0x194bd1ed191124a91e345665f97a6eaa4689966309d255664193e4b97ed312741e22a39479da6a51e52c5)))) (br 182 (br 12 (k 5 10 0x20e3b92e939bea3c445aa4b2f233050dd415b22f6026899317) (br 2 (k 5 10 0x24e3b92e23d613560e6fa8f1116a92cbc9392ea3919b3aa287c14415b235602649a317) (k 6 13 0x2b4494d1838ee4b8d193a8e6fc446f96a92cbc5a9be68c14808d9889a264c5c1272725c7712647c1cdf51e224965e1bcdf2d4d14660a404d13262e2d))) (k 6 10 0x2b44c96a3664a6fc445a9be92cbc6595a929bf2908f5a9bf0506a93e47c657e809bb1712588a0ad1)))))))
(br 32
(br 67
(br 130 (k 6 12 0x12f2b52c6b0852354e2d52e4e93e56b2c539a27b16a9994e29da2cd8f6b31bed316a37aa63d9a2bb) (br 142 (k 6 11 0x146d1224952848f08f2d8f68d8d6689a6a711a5d8e61bca769afc9a8d14a51a2848f4c6323fb2c95a66c1a763d8d698a36b3) (br 148 (k 5 11 0x97324539a2929bf191a259c3c93a1ebf1114be8a879b24054e8697e929bed3) (br 136 (k 6 13 0x59dac7b0c16592e358e63d946a898c9392e5f9baa89c465976598cb2ed7e7f14e5098246c5aa76ee2d6ca2849d6ac644c8de929be2754ed3) (k 6 10 0x5997f192c4c11326fc046889ab64c13264a2772598a5a364c134469cc61a24ea8d6547166518f665cd6032f)))))
(br 85
(br 105 (k 5 9 0x99214d6c52547710f61d4f4c96ab3132404d942a9c539326c966ad) (br 83 (k 5 9 0x1b26096b19056ad49d4489d2c4b54a93e4b98c5693a3c96a6086d43d0ac5) (br 61 (k 4 7 0x344994ab2c41d96892b436532379a2b3) (br 182 (k 5 6 0x4b9bc6295b251826a95ab5162809ba3655b171064a9028291d2051ad1) (br 193 (k 5 8 0xac992466ce770ef472223454f8ec1c62ace988d63ba5cb3a368386f3457f27) (k 6 12 0x11b1743c379932751c344fe628c61a286a0a80aa45f9667f18c98983193147399132628fe2650a419052333563c59d1c6f20b3128e98a6b1d3275e65))))))
(br 65
(br 53 (k 5 9 0xa7374ad14e2b52e4787e25c8d1fd3f6b05734d4e1b0cc87aa22ce321588e468ff3b) (k 6 13 0x5793abe6fa0e8790d67e9e8f82b11c8da5dac479a25694f5313e07e9719d0728c271bc33acc760b646c1c271dc36538573b))
(br 101
(br 89 (k 5 7 0x4c8c9539a26f9ec539bf9b0c9828d58891f49e5257e5f6b) (br 81 (k 6 9 0x11704f2f234d51473263a464c94b62e57e5e59e53531aa88abea3a5e1931751ea79b08f53a8e2360e63) (br 71 (k 4 7 0x13246b04bd16aa9274bf) (k 6 15 0x75b686bc18cab53144356ac10cabd17a9d0de888baad10f2b827cd8c61992d2d535416a621e9918e5e8e90aa7080af44bb04c5538378ba3898a88a5d5a7b1dc4090a234752052ebf07b5697e7f))))
(br 89 (br 53 (k 4 7 0x276992a433a8ca727c5393f83) (br 141 (k 5 8 0x51581b5df4539be7b0f61db367503d91c67a382db4d2d464b553a0f3b) (k 6 13 0xdf23c3f60c41e66266d6689be3250f53947cd8d137ca7ad9ec5ac371845741cd129cf6132998ae539ef361ec271dd2c08eb3a6461344df15cf6514d5838649ed4e3b84ec1c773b))) (br 61 (k 4 6 0x8bab48941c6fa3c3250f53876a3) (br 81 (br 53 (k 5 11 0xa796a6fb148f45cd121ead10aa714e1b07f2158a6e9125694f3b) (k 6 16 0x4f0dc6709c5390751cd54bd17a98a3d4c8f58511434d54a776355294452fc584959ef651c37a9c1b5ef3615d4729ed62fca79d96c13a0e319472d85fa32a751c371b)) (k 5 13 0x16297a3a2da9c264811e54e4a9ba5f8ee9f17ea5a3c9713b2fc634b91e3b14e3f91e6b))))))))
(br 27
(br 57
(br 142
(br 89 (k 5 7 0xa721e8714e43e5c8db1e9d95f55b070714b1571934e762aea232e1f47) (br 101 (k 6 10 0x5aa5cc512ec12f4870bd4bafc54a869a88f4a6326288731a9c5493242888aa4972152a46aac8ba8e17b515f5251d6a60ea97e595345d47cd8c144556a3) (br 105 (k 3 6 0x13e5391ec5374bf) (k 6 12 0x1175fa8c2fc46676a723d46bd96c4c4c50fc8f2dd2c629ba52d730d8d1375266b17e5e9624f92d4154f1b20e232a7628766e91e299ec1dda2868d1359074a90725d8a41d175f842982c54654eab))))
(br 152
(br 130 (k 5 10 0x197170c9538c237a2e305a26fd44444df6896232d5b5f9ba75196979bf0f) (k 6 13 0x10f4ecdf47d47133969baa69273a93f52e4a9d9be595835dd3b83886cee8f111926996aae8569baab0ec5f96c7b21e6eb2d3b928d36fcbcaa927969a6948ad4ed518ca0317))
(br 162
(br 22 (k 6 13 0x44497a1e82a528f911dba9c88992ac9112aebea9a9a3455143e523254d978d9374c94166b27252978d182a1a1ab3b5462347196568d68f91f170699ec572c4d588a5e4466b07) (br 2 (k 6 14 0x13b9fa9e97a3ea701db4cab1accb248a732cd119aa232e1e92c9c8c95543676878cb4eea3470b534e2297c1c5f9ba54525658b6d0da317) (k 6 10 0x12f1a31125eb0a968fa9c94aa282a1a2ab3b5462297d1c43e0232e0a928b11be223765e43cdd4cd059ac9c16b65354b188a5f070ab5f9ba2fd1f688ab23d9717)))
(br 172 (br 2 (k 6 13 0x14940496a32be92f92aa31151c97cec658d35468e879be29cd393ca494cd4bec14659a3172869ca6692aa25450f37e5221f29a394741cd51bf299d8cb404dd192c597a6a3060a3462e2d) (br 12 (k 6 14 0xa8cb54950c69aa293a0f394cd252faa8a1e6fca45465287d1c455194ce8ea79be879aa83cec445964458a6ea032f1ab3521a599a26ec145548f659435e5a317) (br 139 (k 3 3 0x32c2c8d6d1) (br 130 (k 3 5 0x344309024fb24c1) (k 6 16 0x1565f96669ac5ad66d770f7651568d95cd50659255193a1f2910f94d1ca3a0e6a8629a26ad1cdf94cec86911629ba80cbc949ab35))))) (k 5 10 0x1aa93abe839be34e8f1122a809be364c95aa4b2f162649a31712f4b535888d1a4a3305)))))
(br 142 (k 6 11 0x1465497a649265db745db44498c669afc29cf61bd462226cb560e51d4f8d91eb310da88c63f91b23cd59a88f4a632cb) (br 152 (k 6 11 0x1655ad774ecdf51d0721f292aa5a57315dba698931ee1f2f057525a2bcad6378a11d5495a947205454a53f47e666fa1f05) (br 162 (k 6 10 0x1114a45f9a62fe7e8fa1e43f6ea72524a63286897a853b544d388d1c649a246d6b88a6a1243343d513465246cbb1ecd39787f2fca7a8eb58ae9765c9c1a6d52c5658893934469c465f07) (br 172 (br 2 (k 6 13 0x34e5f0d25e92c6c549a646a3c2a4d388b5480a2aa8d4c69a226ad3421aa188a1f4725f3b0cb6acd42f48d508d1beaa287c1443d6643d7e659a329) (k 6 14 0x8ca8551204c13441767b8691eb2902589256ac453b1aa6e9033522a32e1a809a32f17e6591968ca48aa021ba8caa24718cbd9b2d32a6224be76196d59a865b5495c351b82887acc93b44bf32e5219)) (k 5 9 0x1012a4c10df809a2648d9405653561a92cbc549a634e1a408d328daa8dc444b62287aa24ce3305))))))
(br 22
(br 67
(br 142
(k 6 11 0x13d0f0b59292a356323551b50acc87c34298655aa661a660c6d4ebf0a146a6a2d4d9304a18c8fecb26288a32dd0bb5492960d53262c921eafd1c839be6f4689d54cd54a632d1)
(br 182
(br 130 (k 5 8 0x2159656a9c869ab3315ab515adf24e6a95246a32d1) (k 6 13 0x16a6fc04a930430672a4aa29ea629aa5a17a588ad3f91a54ad41fd6b4f37cd1808d14c55192cbc50896c9c711fca95f8d5596326e8df6999311))
(br 152
(k 6 12 0xdf47c6491acb90fbdaa269cbc34e5f4725f3b2528aa333511915268cb4dd34cf659c75b2927588dd97c44658ad5a8de1928fb2d39999be32c67304ad2a48d465a305)
(br 192 (k 6 11 0x52d392228aa032f15188d1c54a333b1aa8a8d5809bb3516a6f9666e9a305125599965fca44653982a4aa6a8e9da6a46555434df34525888b55e4df4965345) (br 202 (br 162 (k 6 10 0x11b4e4688d3589192a4d36a8d12b6cb114ec868992a55134e229c85dc9c8d2a55180cbc25b0197a23351622b6022a5a329) (k 5 12 0x1154044b4dd939a654aa28cc4469aa28ccec96a669cc14465665fa0249d1968ca497a5335)) (br 212 (br 172 (k 6 13 0x6e9a26fa0e7b59454ac4546226353d86a2a80cbc34ca936622d5125468fe8ccec37d96599ba465a3051013464e2fe1e6fca44652f50a0335) (k 5 11 0x11123e87b6ea703dd7d6b5954d888d194a6b272528c8b332e23670d388a6b07)) (br 222 (k 6 11 0x20292ca468c143564e2855269a32b2c446ecd4689828aa023747f34c6ac64a9889199d911364c9344813060a4048cb46522ce6b59) (br 162 (k 6 12 0x6cc948c91968c153b1a25891934e03291aa64a0a94cd45095268893d858d2a55134d35978a9544d3589b52b50d34eca4b5ab11) (k 6 14 0x36539455011554b4dd93aa2405a654a331122a8cd1c69a02a891a3fa333b0b140566305016590f5f92768ca4305aa94cd44650d6596623519689bb05)))))))))
(br 85
(br 142 (k 5 9 0x2a4790a94f6a288a645fb64b10935487b6291ad1106c1) (br 152 (k 5 8 0x97c44589830522e304a382a238b1a2308de3925e8b8c182efd3d) (br 162 (k 4 8 0x1ecad26a888ad829478b192589b53d1a2d5) (br 192 (k 5 9 0x51ac4839ecd524b2f4d492a028cc5c60c148ba0a28e236d) (br 202 (k 5 11 0x3d9ab114bc96c1488cd48098214e69ac52f119539ee229a9194062e3060a415ab59) (br 212 (k 5 10 0x25e6ac45350dd588f66a925324c1404a797919405558ba6a3060b59) (br 222 (k 5 11 0x10537ebea4b1120229cd34bd651ecd5889254f62e9aa0b59) (k 6 13 0xc9355354146c8d5688c237c4460a023752d1b28c9b4588ae52501978e483efd8b13ad514758d36229a892d0d792028cd9d558b8d13060b59))))))))
(br 101
(br 89 (k 4 6 0x1bc6a91a97dad9b10a46a024c9a27b) (br 81 (k 5 10 0x4bc3f95c8ba34d508d23c99609a2809ab53102478ad468993898a3fe6c13e2e2d68e5e94e63) (k 6 11 0x952648510f1b58a1ad6a608a71ad7a2f48d3155a97102428814bafc54932809fc2d4774c93a544d559d528f)))
(br 141
(br 146 (k 3 6 0x1a2989b31d4a527) (br 157 (k 4 6 0x17e9723a9499797a9c8e99269d1c3763b07) (k 6 12 0x1928ca9c2715c671dd071592349f18264c75263d901325a61ec3468ac0dad677d0a59254e2b92e83efcbeb7e3d8cc809a26e97e29c991bd4651d0766d6675)))
(br 61 (k 6 12 0x1a213e0e938ae254ceb327c9325c5aa1e8ca0a43d052d566a7166499ba1b2b32b4c52c60e8b94e4ba3c53) (br 53 (k 6 14 0xbd2353511a4291ec521e7f077a588e2b52e87a4c4f51962a0e2d5ba25da2205115685e9c447234c5a58a727c7f0d86629c9f1a2979da0c2345bc3b8651e1ea5836c1acc1aa991fc8d25c8fb5866d3) (br 165 (k 5 10 0x28c10aa341d4e25d1e3b8c523d065b0ce2d85601accd3) (br 181 (k 6 10 0x28ea2ca46ac1415cd593a0ea7a8f110fe4692651c5c8b853c1d17a292f4653535517b69614a50d988bf1bd5f43cd30d8573b) (br 157 (br 21 (k 3 4 0x1dc8329cd3) (br 13 (k 4 6 0x41c1c419a6a715c7704e338ee3b) (k 6 13 0x60a5c4ba8e838ce13a8c9334c3784e33acc1f97e4fa5e53a0e0834ba0ec52fcad0ae37a9d4622264c1d4729d6629d2637da65b1661667741cbf29c9700c9334cdf14cb60b))) (k 5 10 0x2154683a9c29d268f2a65394c7711ed30a749d07a9a0cb3))))))))))
(br 142
(br 17
(br 57 (br 101 (k 6 9 0x4c464a24610852a5927110754c44648e24cd4788a64266a25a8c24666251e22d91465388d559075f966d112e549075188523556c1) (br 85 (k 5 9 0xeed1192699ac83254838c14b906c520eb31a237a2ebf18a224c527c9d2545d319a6a7) (br 65 (k 5 8 0x29683d4c83a5e2fcc52cc76158df3b1a265d8a6b) (k 6 13 0x5f94e4acec158fe6b20ec7aeeafa7e97a8f1b0d7cb08f2fcb68de6c31507539ba7b03260ea394e5b28e3b9d8a708764a1f47237073db06b3076158b6318d6d3)))) (k 6 12 0x29c8f0b54b93e2f5465391b4358225c7f5fb2c25da26e97e8319686a0e479ba5faec5d83365a36152338ed2b1aa5faee76214610ae7f19ca73db0647acc6e8bb5f966d3))
(br 12
(br 67 (br 105 (k 4 5 0x2763dacc88a32dd0a63794ebf) (br 84 (k 5 8 0x3450d3747b2ec07e96198de33a1eb30b55d92e2d8a6398c6bf) (k 6 14 0x1111a2a49b260992183591bd4713ac9a88c132494a1b51d29472cf2ec48dd2cc6f176f617f29366be8d0bb6e9335f967350f24489d648bf2cd424a58319))) (br 104 (k 6 11 0x95274b68ab278b3328b325cf68d12ea891a6328e88926711062ad1a59c642770725d3f51e962c4b22194787a3ec5) (br 96 (k 5 7 0x1124a8e2cb4348d99655afc41d6a4cd7e8ca5ac5) (k 6 15 0x46944939490d134dd6c842a9153110bd54926889be712227922238a24610d34b62294a6437c5198ac22fcc537622314dd30b248689ecc5114a58a4c5116e97eb1))))
(br 7
(br 57 (br 136 (k 6 12 0xee28c8e2b8cf771963390f671a25aa5cb392f2f37c979bea725e9dc1c2ccc532e324b992a89a747) (br 100 (k 6 12 0x4a4629ba29cb338d442fccb2cd0d46ce33124a4c9be311ba611665fac4659062546d558b52ad66d117ec1) (br 154 (k 5 8 0x7192d446e98a45d53314e45a97e309b29898b1918ac1) (br 73 (k 4 6 0x3448f374609a238b14bd1a2bf) (br 163 (k 3 5 0x23287b2c5aaccd3) (k 6 16 0x344a891a69b651930418962308f24c8a957d5150c7f18cc52ada24c4a98c8b113461345b228c832ad822c479464d93042a1835318cab13d646986284ed12c4c1366b3a1)))))) (k 6 12 0x46c20cd343d32254a15a84f53acc971426c9824bb2c1956a998a653afc465322288f2ecc2445195a9bedd0922356d464ca544a9868a92ed3a18c712a5aad1))
(br 57
(br 104
(br 85 (k 5 9 0x2544492e50d2a6308925cca8a8f6a913a4b932499fc1fe0ea3a1ec51268d) (br 65 (k 4 5 0x41d11192888df3b2766b) (br 89 (k 4 9 0x3389943887539ec46932138ae3b94e43ced83) (k 6 11 0x17e3b94f3b0b6538ef4b0b5296c5499ac1fe0e4b94f50d2d4154ea3c6c192389458ca0a9353876299ec1d47b2649d304bf4b90e2a5195388d66d46cb))))
(br 96 (k 5 9 0x4b9522546366d4655b2d0d1968d956bf1075a8b54cd7e4a65a31e2dd4cab0bd2937e32c5) (br 88 (k 6 10 0xd392acd0d14e8394b34d2d43e622acb534e2251e52c52228b8ab2cdb214d3d45e62dd23659956bf) (br 108 (k 5 11 0x2ad7e59919659bb310cb92a7a98a32868b3324bd2c9ba2cce3511ba434dda79313760e4368f11) (br 100 (k 6 10 0xb32fcdd1122158a6e8bf2cce35122e45cdfa8e045995631166629ba6112eb391baf92d3765e6fa0e2cccb5468e69c443c9126e8b54a50d1be97c6ce21c44220f2545cdf18a2331) (k 6 11 0x17b5117a53926710b56289f28cb36e97b11147a88e2988a5abeb525cab156bf4b4d388aa422f3151c211847124d5329))))))
(br 104 (k 5 10 0xc91243f8611fc9746ada8c9945a8fe8c97e87a746e97e37e0a87c3428d52d5) (br 110 (k 4 7 0x9cae2a8b65310df53e3634d1f1111f19) (k 6 13 0x2748f1114a4ca494b50ee36143194e5292c5116a8931ed1eb321f0d25c3056a46ca62ed7747d0737a6646d4ebf2a24a6be888c94b66a4fc59d3cb0d1d078c8fecb)))))))
(br 152
(br 17
(br 67 (k 6 12 0x43cdf47c53549939a66f91934e7f11223472533b27e93a8e51e53350c9aa9ba2cd3b879a72f17e599274d5196597705) (br 130 (k 5 8 0x5f9ba68b7e750cb8b9be99d4437e8a2496a3fa6767196979bf0f) (br 151 (k 5 7 0x8ab246e9031111b699ba4ee1eb116a6ea2e6fc04c1) (k 6 11 0x29665a4f0f37d1f0754964e15665c9ece6f94b5dd8383c448791934e2299d1ca39be83a1f3b28e9396541d2751e23351a6aa88332d074ce5a948d12f4dd2fccb8ca0317))))
(br 12
(br 67 (k 6 13 0x10f37d1f51c6994d515494ce4e6f94b5160e464dd34e8f112233b1652c525889296fcd42ccdf698d15cdba25280ad4dfaa83ddad8b4ac69cee1f2f19632d6a308de234a9465a244539999bf05) (br 130 (k 5 9 0x4bd4d22e9796ac92ce3ac44df17eb117ec108db38b32c4ad304dfa88ad37e1ed1) (br 139 (k 4 7 0xd319288d552d4a4689ba65c6501) (k 6 12 0x52e4a65a4f0f37d1f2ca1ec572c64e4f9be58d4352e0f1121e1d433124b127e234714737d0788cec51e226fcd46496a306ba2cc56982ab0ec5b1ec879bacb4ee4a305bf2f))))
(br 57 (br 130 (k 6 13 0x12f197171965987f464a95b50d235a26e9d4938a92347f3aefc99a3e9f899b2e2e45e5e6fd44649a260897aa54349c8d1fd97671922b55215246b2cad37da30f) (br 139 (k 5 7 0xdd34d5520e49cd388cb52917e689ba54597192ab01) (br 151 (k 6 11 0x10f444d3324aa8c987ad55d146608b3375ab358761acb61bb6b3d85396ac9444d9305969dc9480982df) (br 154 (k 4 5 0x43d4749c92a0e93a8f11) (k 6 13 0x11934c1ecab3154b928a765a4f0f37c92a1ec79a71f096c9cea25aaac9d4b928536d6a199727b39be58d432ef4b83c44878b529d332327515633124b127e234719734d1951cdf41e233b))))) (br 130 (k 5 9 0x43c5259659ad4611bc15c838693d94902d1196df11fb5b36a3aef33) (k 6 12 0x51a4b0f37d1f1a65154d52533939be52d4583c44464dd34e23472533b2de5167e93a8e43d2751e53350b337da62d441dcdba32492a5280ad4dfaa96b62d2b4ee1f2f)))))
(br 182
(br 162 (br 67 (k 5 9 0x1250d55963249c9729d7e4659269c44405aa9699229cdf88cd4a49925851b37e3229cd137e2305) (k 6 11 0x68993194b50119635a363551b3792d5891753d5f51e971108dac56188cbc5f602968ea8ca1f350ad8891b4fd3d4d63259e930514737e222026e9ad5550e2e2c4c93765f3b)) (k 6 11 0x404284d130632549a7114ec8ca026ecd4444d96aa1a8dc14316024b4dd464d388a6a445018b92d1ab334d60a73))
(br 162
(br 17
(br 67
(br 131 (k 5 10 0x296197274d52d53ebe9da8f1121e969a64464b2f) (k 6 12 0x4351f0d182a9a60c7b2c4431be22344cb94887c05053766b2725e32e4ea71962ecb332e52325971775f34e5e9d94b32e23670dd4caf2ae9114bda234d4e4accb2ee6747))
(br 2 (br 157 (k 3 4 0x59c6ad1d0717f17) (br 172 (k 4 10 0x22e82a5e9aa9c4f19455b4c9aa2f831babd) (br 202 (k 5 9 0x9cc150114745f5e539a7294d4266032f0921991792a8e2a47f464d3b3aa311) (k 6 16 0x14d4152f22e8ca0b7d22ec925f4711b58a971108f2483aa8a1f350a3c452f45d05584dd4d55626aabe58dd358839aa51aac3bd585991e7b13c64932a760cbd6591751d0528f114d69649637d1)))) (br 157 (k 3 4 0x97c1c9ad1ca18d717) (br 172 (k 4 8 0x2971151cdd17e65c5ca4c15352032f) (k 6 13 0x35562b09ba9aaac41d57cb10f58a6a6e9ac28cd555877ab0de8f9ba3266acb22ea394d41d4788a0a51e6b4b14ea3a4a83c6c94a9a80a8e868b14e60a9a90197901194ad20ea3b148cb462395)))))
(br 12 (br 67 (k 6 11 0x525394b5010bd54aa238850a7c6f594d58c8b32fda7111a249cde5894743e968fca44bcd580992948d525d298ccd436596588a75997e6e88d2a488c65a305) (br 136 (k 6 11 0x7b1ac4797ecb4ccb4a0ed91244096641e34b3a4a9d95550cd38babea79671d68f4b20262a93350d33d8ae6a9bc6898a5697ab1) (k 6 11 0x25f2525e8bcd52d11fcb8ee53a2e344a9152b1356032917a24c68a02b49bc80e3480d2e524066b19434545b26494d46cdf2b4d56896305))) (br 67 (br 148 (k 5 9 0x15d80a3292acc59ab48ca02cb2fc87a5ea3a4ebca3ed1) (k 6 13 0xc94e52d152a8c046497e5e94e698d3218bf34c43c68d3588de57d4734e971111152e02969928ccd4435555262228632176cb2ccdd6c8a74ada305)) (br 130 (k 5 7 0x6715c771ba68a33671a37d0d13d8d62b4bd65d450f) (k 6 13 0x22e68c948bcd52d15534e2e29c539be8bb4e032928ea585e91d551ae2e5866b1911e16a649ec5727d2f2c54e324bf2cc2b9aa6f585352c706404ad1526491258b14bf698c55ec441be22a3a770d)))))
(br 67 (k 6 11 0x142bf2cccb1356ca7226ad95462a80cbc40566465a2465965fca436596599ba585a3050b13756abd9b2998a1344c18c8bf305512c4c62cd521bab51b57b365a711) (k 6 12 0x446aaa191e86afc4654f0127a448c18ca1a4662280b2c868c28896280acc80a322f62282b744155220f43434c61ec57356324a51ad106e8db695eca328eb513aa3cce229a92f2674749e52c5)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, true), (102, false), (107, false), (132, false), (87, false), (82, false), (137, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 88 = 1 := hmem (88, 1) (by decide)
        simp [hcell]
      · have hcell : c 83 = 1 := hmem (83, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1.main
