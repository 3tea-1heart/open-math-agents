import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x100081400000000000000000000000000, 0xa00005c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x10100081000000000000000000000000000, 0x85c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x80000100081000000000000000000000000000, 0x401085c768601080000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 153
(br 92
(br 94
(br 81
(k 4 8 0x7d97e539ec5ba5c2983d1d47d214558ca7ab3)
(br 87 (k 5 7 0x14e4ad35314fc4793e3a83d575754aacc4692aab) (br 75 (br 83 (k 3 7 0x59d453f1ec83424fb) (br 91 (k 2 2 0x10b25f03) (br 79 (k 2 2 0x112b3) (br 86 (k 0 0 0x0) (br 61 (k 0 0 0x0) (k 5 15 0x20e95956675d5514fd8a708c685a12b3232fb2a29fa1283)))))) (k 5 7 0x8d2fcb708959a267d9b6a71562268191eab5b93e91))))
(br 129 (br 132 (k 5 9 0x56b0a9aa4292aab7d26a92a5e4d62f6d16656d7f1d) (br 159 (k 5 9 0x234ad674b89c29aab2a7cf459d594bd3d59a9e958891b57f1d) (k 7 15 0xad4951d4f49ea3a2336d232b4df5595049ad7521494465665297f1d2322d66a46cf732790b3333074e521277699e88bb0335b69599287d2b68a552fa5682d51d5957459ab73552e3a15b9aa971d5b68a3854b4d67a6155baa95d4e5615553d52c21ce1adcd46225c51cbf53e3aa28e118e7a792193548470cf4ab7515a53d2f2fca64ee2e23d374acbf2cd076f9f751))) (br 109 (k 7 14 0x13f14a67154235565b93e7916e3d93e9109528566559265f93e988ab225227310a4650b598ab2b56e2dc8d4653e13f6291a9f44cb748c3c4ed4e5985392a5598c7312ab38f85392a4998cc57f8b387a16bb13e2fca7a68a1a43391cd4f2730b2dc9f98a7e27a9cc652b45d0f4d50b59abc2628f319fe4d5f62cd3729c2cca78e95b1f12a56bee3223cb38596ea3) (br 89 (k 8 15 0x13f1128ca5735554aaa8a233458b816b4556732810b35512ba2aaaacdc46db69f41e58a7096e0f2b754495cd4428f2c5226e12e9352dc5a2bd3f11d5f22657b85512dc7a38444cd55536d744ad17b89395ed5f2dce1aea424489ac7d17257212693508f215745a42cb73847a243074ac8936d345f62e89a4a90897a770f49513484a35b82562f4544d3f48632145b8c5d2b575137091730a576b657c4e6b3d2564853d4be6a28d6b4bd054f535516324652b4f5c24ad8a5bd5f23295cfcaf858b7384aaa6b1920aa5cae3e5d53d4852b2be271d) (k 8 15 0x8394abb0bf85a3eaea7aa344c2ae9a0c6ad21e8fd366a9e93db3855aeca329b35ae8fb24c8f42ca32fd21a995d5353d42c47e9b219f83869a37d1aab156bf15649abc85a3270ab4899c33d95a5429c9723aa515eb191298a12955d89585a260bf40aecab42d471712e3ca7e57853a771706b4f6569fc3c4ad1919cc63991953c7c9f87b8f9217fafc18c734692162a33075d906498ff14d4627e62a0b252345197eb3a7f1f16d9fc648fa32a6cadf69f)))))
(br 83
(br 125
(k 6 14 0x12e6f91e979471f09516a6294a4a912b37092b47dfe98c442ccdb92c249a9229894a62c54629762fcbb4be1227ec524a9eaf42ee7ebf70c64112b531566465574bd1528d315e8bd2cdb713)
(br 109
(k 6 14 0x18a8ed3d3750c8e95f2b4146297f11425150878ea622ecbf84a764e55f172dc5b8ff16652d448e94b3f29a5ea3b095d84ea1c91295316fc7c4e85f9931518a64a953145859ce57b53d5f13)
(br 137
(br 85 (k 5 9 0x1125e9314557e2f91e45e5e8b4245e90595a130f) (br 73 (k 4 10 0x8b2be0a22d022cdc24c92b2b4d521) (k 7 15 0x4c42bc8b5ec544ad4b2d2d5cec7b16d3a2752f5a92b8788c9ad3b23e7b518399ad3b4ad0fc38df43c6f8b687caec6848c518b3b2c34b4ac9c96a7b5793b2bc5f28e9dcbd0f2de4d517978be8792d830be579ed16b3)))
(br 89
(br 135 (k 3 3 0x47d3126b09) (br 143 (k 5 9 0x1054bd6313b82a5e2f52ae12944ac245da1c43a62a3) (br 149 (k 4 6 0x111415211052555e4793f17) (br 131 (k 5 8 0x2769896aaf09d398b5534bd5792e16e5ecbcaf45b84a196f09) (br 155 (k 3 6 0x296af4fcbb22cab) (br 161 (k 4 6 0x2ba9cabc57a7e4faec97d2cab) (k 6 15 0x5848928a8ec653104f8bf9fb394a57a8a98a773d28a84ac65da77bb116a2a765d957af276af97655e8cb78e14e4b557e5c27d737098b8b)))))))
(br 81 (k 3 4 0xbd4845ebfc95) (br 73 (k 0 0 0x0) (br 93 (k 7 15 0x43d071c22354a8ea122947b25c894c5074ad37458db1723a36c84235195283126a8b7f94f5789ad36129508295656262709553b8ba42384439544387e7e3fd074591d84a7c848974c5434de2e959094763e838b594c3f0be44add2f18ab6c1dfebd) (k 2 3 0x11d45c91))))))))
(br 89
(br 132
(k 8 15 0x70a94b52641f512838da6bd8355c8fd55414a90b4c8a52dd934d0409f46d4c84497e839b56b6d11283892a2497c6490c1d6e6385ba6a732bd7e9d2865ba168ca261af518c255c5d2f2df1343e6a47e9a1b49513f7da8697a0687cd64a09f225412d47f358aab45aaa2546d298ab245c519257daa719102569137d17e26912b59a9410f420489a0a4b192d42d68292b844295b358a9691448fa2a8bd069abd2b6c293fb9a325f8a5d6ccad9c9fd0d378b93f2bcbf858612325ba8e3f1d)
(br 112
(br 143 (k 6 9 0x36d351d0de4f96e5ea74529325593e43ad45692f52d7a4156a4c56e971534c9434b91d2f53b4faeca6a3a4ea26c7) (br 137 (k 7 10 0x51d3759d5741c4d517458c52d4e64f46d3149563afc45a2e9b97c5f95a4f51db493b83ab64f5991b51d2f62b2f16e19cb72f85096a49cd52b45d7f5f23a0ceb5256b731cb3a2eaba5683ead3a15ab515cbf0f6b731c67ba92b56cfb31ec6df) (br 125 (k 5 9 0x18a5d92f4953d5ec652b4c45692b2b56a6297eb1c4492a570b) (br 133 (k 6 10 0x4c54d4752529295abc57e3c5f15a57a56a9d7ca6a3a416573f13b45976578ce22cafb58af83946bf) (br 129 (k 7 14 0x955652f16741e5e3789f17c6f20e1fcbf3e8704fa5f07cf9cc278d64dd464aa96ac90750e5e2553745cabe0d675642c87ea1cbcbe2b2a5a5f9b25f6b60c4620ea1cbc15a86ad9573f27d0e20f2f37c9f39e2c8ba3a8cddc45517b3a0f3b) (br 149 (k 5 10 0x8aa970520b115046f8bbd7cdf1067a2e89f5f93d5152a5ad8f4460b17) (br 139 (k 7 15 0x970635790e11c96a982b1324a8e4bd456d66b17e5272eaf8a30ad5fb3997838c7a196321c5fabeb659d3f50c57d6f167b15e3797e4c53d527165ae0eb388aabeaf58c97ada2c50d072fcb6b8e45d9d376a58127b1d5784b16c8b1be7b60d53c5b3e10e635acbd18a7b54c2b15e3992e5bbbd2c5a9064495e6295a5286d16a81295324b96711cbf45aec83a72b09155296164d4b4e66a0be5fa5eb7e5ed73b) (k 5 11 0xe62c2a8c965e4f9bf5304395f1545a773f5249ea92a9c645767f11))))))))
(br 87
(br 133 (k 6 10 0x11915d95a428e95f89dec50e3251d4355d5f43e565349d839cc9d92ba293b8cce4569494ad35a289acad074eee24af0eb5) (br 131 (k 5 8 0x143624a196b6d5ed1322f3b1054853e8992b44513486f639b145ea2e89a4319) (br 135 (k 4 6 0x13526ab498aa1c4c4f525a198b31) (br 137 (k 6 15 0x1ec8b5f95aa36ad3d44497dec30a2339256471179ea227112a4e9152b59228d3d5e98f190bda735b5a4a19e95a8cd0c4ea3a5e97b4e6565f95ac5) (k 6 9 0x11136c4e8df2d63b3523a4fa73191355156a2d74e16a5dd153e712c255e32adaa33b0ada1cc4255054fa22c5)))))
(br 82
(k 8 14 0x9e95b175c55f3244f46d5a845ab46d64cec1a55a4ed145a9174bd2b44e7a4ed471d29a4e95a2b5079d94d5b66241d55899692b63ac50955693a9e881cf4a336d2f4ad1f8e8a310e49956c723ac5899634fc43a2c550aa23aec4ea3ac59dc64559454753b44ebe27575b78a6a628edbcde1bc5f4c53b9fa1f0b1469e9674bd2143d1f42c97c1e7641ec623e85a433bac89e95aaf9444d53a37e7a56cec9e93aab8994d2b6622268fa5f3b5350b23e85a2690aae3ab7)
(br 67
(k 7 14 0x1350e3434dc5097a56c64c511930a2258d35465471f15b3895baface27a71a18ad214a12f633032be9bae65fc2c284aa17a558c8338f335319192384be7a7da2335af9031ccc728dab61d63a18ad628bf57e171313956963aea7a2fd3d135d393ead2649aad63b450a38fa068590328c87b568b89cec628bf85a3e2b50b50e2731)
(br 137
(br 52 (k 5 11 0x17a31175392241be45adc37af53a5587da758a648bd4a93273) (br 47 (k 5 13 0x1194acad0f25d117392d44e86f42d6e6398a5e96a275164788b2d55623b195093273) (br 42 (k 6 12 0x47c4297a5d18a5e8c464a16894e4b502dcb23ea04511c45ba253a64882a745fa431d0df3d508c542d3273) (br 37 (k 6 14 0x1ed3a33916569925eadc630ba5a9c449a72c550c31d1f0b047978b78385e324bd2dca34789d27a95a0ea12ae1e2d48923ca36fa3e73) (br 32 (k 5 7 0x4c8b73e99c264fa790624496a314bd15c9d9563aafc3eadce69d) (br 27 (k 5 7 0x22c8f917392246297e2acb7af8b7314996f8c72de1e2263e73) (br 22 (k 6 12 0x9d1e4a322c670f25d0c92f56ea1a16892d44291620eb71d53a5e8754781f8ae8b1e4c719cb5558bd4a90b5193273) (k 7 15 0x2569d4f43086f2d53a275162dd1e2d55642d464cc745e83794644a729d2f4c95b86dade862b511184fb6288b6ad8757e167d18a85a873108e91e559327328cce1888e8ba5e9cc311b6ea5a8a11f5162849917e83a7a3da57451323da2ea5c74314f6a592a7d4e864b188ca0e95a753da28baa2297a745fabe97a84998e8bd116b715a83b150b3ea6223))))))))
(k 5 12 0x17a4ea2251add5f1c4c54649fac68c98b1708b5b98a8ca770315fba8deb785f4ee7f0b)))))))
(br 95
(br 87
(k 6 13 0x13317484952a29aa728caf6a7b6c930e688aaca318e29b69234da2f836e9e70d34f64ad379fc2c6da2e36e2a18b392d663130b7a965aa2e161cd7707)
(br 112
(k 6 11 0x18e5e91551845cacdf28cc749c4d3f095a84b52f5165583daad8e51c2c2328b24c819583da8cb55e90947d1928d3efb0ad2ad16204852248d2448e8bec54f98ebb)
(br 127
(br 81 (k 3 4 0x63cc48916f15) (k 6 15 0x629124a916569325e88b5093adb2dc830db5696a13b9a98b1547d3e5ea5627c7b63bec2dd4d16b6941d170b11f6d8996392a5442ab15354f96abb))
(br 132 (br 57 (k 4 6 0x23e7dd3427d7a64c545bcc507) (k 7 15 0x98c2d2f3ed1f1565696e4f9465dcec21515448ba47d15a7d8c8ac4c28a0e1a471234b7448a32dd314569e4f8dc7d97656d31455464105d5e992499324e93e550ab81a2a4296e36d1d4f98e5d97cb521622a97a2735464c742cbb7d84ea2cbb468c287)) (br 137 (br 57 (k 4 9 0xa1554fb103484c75096a51c545b96a51cc507) (br 52 (k 3 4 0x122894c507) (br 47 (k 4 6 0x20e5853548a2cdf156c7) (k 6 15 0x47491142559125a8ad2aca128c795d451d8d231516a6d09122516519ec4e4894596e639465acc5071565b96a4e9464110e21d26418f64c54655)))) (k 6 10 0x44551222aaa4b0b216c52dc8590b45ed251a2242cc5207112073d438b4912889194d50f032230b2f836ab4bd2dc36a749928cd2244e71d))))))
(br 98 (br 87 (k 6 9 0x12131c6392b5cd3744c958e70745c2c45e564784aa945ec553189aac2546b95a9e9b8be4ad3f263211314fc5e0ebb) (br 85 (k 6 10 0x1061b73f50ca2c7d2f7d91ea523e2f5034adf6e10ad1168d5551d2754a21e9791e8b21445d8c798aa6313) (k 7 15 0x11e4ca4d4b1340c8314a89bec7d9169f07b5290a4c92a459264e8a55084893a45a953e3ec5f23d2edb0db44c8340cfb27d8ebd1165e93e14a83c4d214be0650d374aca51ac5093b136dadc14a569845293e4b444838f8839ba561ff2b4dcd620690a944fa425e95aff8384aa5ea522a85bfdf6bb))) (br 74 (k 6 11 0x425135595e119a2a62a526b0926a85bfcaf5d8bea26389e4655a54127a8995f19638a54249f21d92ad) (br 125 (k 6 14 0x109385135593e1117fa1221cbd2ae27351c5512270b22719638849fec722a85a32bd25f035d842d4ac737c931134266aaea8d924ad6aad) (br 71 (k 7 13 0x102a52758edb20ca303c94c6f6d926b72d4ab1b631a064f8a32ac5ba1691224995e8818c6db0b745531295b71322c294af4c5b63591689a8c4b94a2f497518f645c2d8e29edb45c295b689a8c23a16c72dc9f6496aad) (br 86 (k 7 15 0x2862953b9ec0d0f3fd0b2068585bb6cbd27c8322c932ac6dc2d0335cac1ac4698f2f2224688e875d843a2ebb419464f95310ebb14ab72ac9f28db71f1b64588cc548596ea54c58e31cdb6496a2bca35ec4c2f5766f96e49a268193f07) (k 6 11 0xc755cac8aa62156c740cdb5bc4c13aab8992e51c7c81a1707256216989468a93ac789a0eaf08341d5ec9146b5))))))))))
(br 135
(br 129
(k 7 12 0x575552573548525242aca5ead93d4d49aae6564551983cec09595a5e83ae6b29117664a0e5a8df36c8f41d734f27a9a99e5060e142b733cc72ccc58a867cd52f506564f46fa9f354ae324d44656667cee431305cd6483d2d13959358ca2e06b95a26ab2ee5ee1)
(br 133
(k 7 12 0x4c6436305aaf5565b98e204bd23c2bd72952b2ad2849341d0c4d52a6d8c52be421b6df45cb55c8e19292182cac5e99e5b9022acad4258e2e5096dc7c2d64a4c519579252d572277212b517464908bad0e33350afa58afa1889614ad98c9612b3)
(br 109
(br 89 (k 6 11 0xb712a5b9424f9762327d2648cc5d4b3b2bc5796f310af2747da09be4cc4c5052f4c52558d135b97354d634ed139a84ee434d495355b492af63309) (br 98 (k 5 10 0x12b1cd7358d071634fe5643a0e8fcc441aa6b1926b90418e64f926bb23e56ff14a2956e4995713) (br 80 (k 5 15 0x58d3f1ed722962698adc9322c972acad226af23e89b1cc9) (k 7 14 0x47d359d90e246c649cc447bfcaf1355b8af5e993132564895a4788524441ab56e2dc7f5587f2ec9123e98aace64acb7244adb992b41cadb183fa7cad2ad26262ab89849a3d1357ae446a3227cab2bd7295))))
(br 93
(k 7 15 0x3860a9ecac37d3d7fa2e82d9d0713e8f906838830e6a72549db14ad95dcc4ad4e838ee4ad1f41d0663095414c595a0f5b0ee2f95a83a4c295359d9722e55baca12b323e04aa0b4d64d6953bfc5395ae12a2c3aeab99593b59d4c097295febbd4e56ada9e8f8ee839262e50959d2c2be627094d4fd21a793548452d44914c4e12568ca5e5353190a6aaf24297c267743)
(br 89
(br 137 (br 140 (k 4 5 0x12b2af412aa6066b7937c2ac8b4ee6b09) (k 7 15 0x1314e51f4844ace64bd3b5790e29741276df26297c24aa2126323cd498aa6b3a428f8b522d0937e6a7113a2849322cc929cbd2429d3e94137caa274c92b4d237c9ad054a37ca75c93584adc9a9355065682aaa4860ec5)) (k 5 9 0x4ec908f2a0a4ab7315190c53592a565359dabc9d9771cc53cec53d8c90cc56e26b3b62a32b9))
(br 157 (k 5 7 0x12f5e92f56d5d86a428b05eae6b24f5139a88b1ad6e44c9ea554b2b) (br 69 (k 6 13 0xa9926e1244af1355a5314bd076289ab155e6f96a315354856e63935484af12f51e62adaf49531c90a82989212f94ac52855713) (br 137 (k 5 8 0x4c94e5796f0d192951425bb1c29c98c261a9082b66309275155e98eab) (br 87 (k 3 6 0xb70a55b64a8bb14a1) (br 152 (k 3 6 0x13d486c64999d3f) (k 5 15 0x5aa2e8d314b724a9f98a5393e6795a4e96a5b98e5eb8470a44a5)))))))))))
(br 129
(br 92
(br 159
(k 8 15 0x1f66faea9e93d8b8db52e133505197b358ca6e9eab33942c28b3d8cc450d27a8ba0e9da1286cbc156324d98a45d0d2aac52dd194d67616aaaa326dcd4a8ac25aa6b2f848b0cf56d5768b251734645bcf56642e9e17651ad4df1b74f0a3b990eb32125ad6d36136db52c6d97a5bcf46da973b1b6accbe0e0df4d9264f96a51d5451d9c929be5ac348b96a51a857f1d0b726cc58eacaa290d284fb5f862c75252fe964352a4365e26d5d4967b2b)
(br 132
(k 7 13 0x17e41c83ad74f50e771d0b39dc35132a2a297555e6b194dc59d619d8b3296862ce6e83c844a95a50e3a47642a0a6a86cbc1b6471546314a9b42cb79d890cee6a1765b9676752d21a1a6e17a4ada50733e5f25)
(br 168
(k 7 12 0x4f4bd5744f656a1a5f1d5149ba0e4bd665f93733cbf41cb31bc5c9baa685a6a979074be3aa28bb12eb328cdb2fe2e5351cbab1a4292bad95b137774b8ad4754a24a9b2fc978392b25683678acac73d5b44d2324f86b4b9471d2869092b8ec3566df24a19eb4cae1afb)
(br 177
(br 42 (k 5 8 0x3ee6aad2228cdb5212f44ae268ca433d25688a430d) (br 51 (k 5 10 0x7f4bd074649b98356ccf95a5edf4845d9b67d26e89bec979b717) (br 24 (k 5 11 0x59a6e88a568997eb537cfb23b170bf2cd6a4d5196f855977358b935465f679) (br 15 (k 6 10 0x475394dd174ac67a9e3ec85131565db6c67a0ebf2322acb35a9354ec679572b4dd2f6f8b32ecfa2cd378b9f679) (k 7 15 0xb537cb71b689cd50b4e46dced3717f172265fcac2cd6a3ec844f54f27a70d054542e565652b14b53d478ea27413ee6a34e5a5131d42e769b859ad4df5065e4d53d5147d3ee3217f354bd378b8b51f64279)))))
(br 186 (k 7 13 0x4744ae82a79f46d4634650a4bd2edf232fb21a2dd0b4f52f5145156a6fcd63a1f4fb8c90d5153d1f6427909aa7ab0ad2a59e5be476ba4d5374ad215a9197d8c41bf353c86f9f69b50cc542e568c885b7cb59090ca2a0e4bd114f61a85a321f64255) (br 60 (br 213 (br 195 (k 4 6 0x12f4f49a92b9e95992d7492da483a5721) (k 6 15 0x56cd53d434a2a6ab6ab29ec7459a0f2520e6fcbc56adb9325f8116685dec8c8ad92a1b6924a97dbc8ea828ba7a4766a45d3592d7521)) (br 222 (k 6 14 0x4f492d75a524b8126a9ea572123292a3a4766a869419e90d4f70e4d53d5e54542ef6c092fb791d436d2227354349aa2f1d496ba4364399) (br 204 (k 7 15 0x10d21a92a3ab50f44ad595b5258ea6a46a1ba52f2466da3e9859e92f86a144f63a8c8b32950792a5f6f23a8c8b592a1b6912f4d63ab69352555a4691753e7b450b8ad73b515438ea828ba7a27b1744c59c766a445174d64b5d27ac2b4321) (k 6 11 0x4951345d194f42dcc533e3a2ccdb5666a276a0cae7a4ed1750e4b5d6c49aa3a86a7b2115d928c58ea3369)))) (k 5 10 0x494fb22717257a525e92a2f3924a8be0492aaa869178eda56f25692a2f5d19e8394721)))))))
(br 137
(br 89 (k 8 15 0x28e51e13370cfa3a1aa2a728c93d4662251cb4b854b516832b17e6796f16b5f33e8f21272629c2aea6f172baa2a9237e965acdf9ea2e28b2b55d1752e8233e8650e422beb78b76f97e67e646fb565fa76771d30e3398eb79092959e276df1be2949e21b421570eb193ab52969db26ada2cfbaf95b2eeadd2c6fd0e2e51d6f9bcd4b792b2acd649a8e24d47cb91523ab52c684b3c8aaf5c205706f069d95649a6ebe37cfb4248ab84e21f46f37d090bc5ad165ad564db374724d6e4755541d156296f24c95b3e6a2df4558e872f) (br 98 (k 6 11 0x9322c264fe47aeeab2dc2b4bd5f8df5756e6383994a8b0cefb55c545756e5f95636da45b97f5b0df5b88b275567b0ad5f96f07) (br 95 (k 7 15 0x4ed394dd174ad1916e5087d9429b3c8a33384d9fc934589b3ecaa126a1434fb2f92f8489b14243a4ca32ace62648b6ad0948c549a91d9ea7226e575b0b5136b747919486aa26c8d5ed192dd43071265a95639946cf) (k 7 13 0x5b94612641adca316aab448ab2d4a337cc90fa4d88b47adc4c9464892f84b1e2a2aca326c47adcc95282f51ec5acea1adcdf8389328cab31cbd67ab48a94a11597abf410f69db7d6e0f2c7275562ad9e4589b28c3846361d6349946cf22d6a28cb729592a1))))
(br 132
(br 125 (k 5 8 0x1494dca19661b73f50d379ac946496a4ec9dcfd7e67893545354ed672f17e36d359da82a1a8f19) (br 95 (br 57 (k 5 12 0x1365bc75454652119733e76a8a9e5cd67a5a8b2525f3550492a9690a830725ea0a6b17) (br 72 (k 5 11 0x5ba173b50485cfd3526b3716792cbc44c34449895055a4cc542b7354dcd647acf17) (k 7 15 0x13712f448b71c5668399f3b26e97a4286d8c5688d4499f4f121468ee264c267966872169a93b4d6328ba42485179ba5e23d55434b342d0e4b15a649262cd3a4c8932649d439545596e4e90d5986b1649aa4a9ba4355216b311b0d4397c9785eced3f27f354dc9fcbd1520e9fc66fe4ed0b465414bf2a2f4c9256d246515132895193526eb0a8a47cbd1a41e429b))) (k 8 15 0x12f0bb9788f51a97370bb33e5ea5c1c9b93f41d37b3a0ca590b92a6e4fd474dd759a8e12dd3550c5bc950d97870a86a0acaa6cbc4de9697cd62e5151d25eaca93355b5252de2a2cea1a8d3714685a869bc95355d6325849b9dd0746642b326a92a2e9791e838baa423e93a5ec650b38566950a550c8a94652cdd0797897c952aa589aa172516e9aada60d9512c7728cbb24e4a50d4986cbc5cc4150e5e438b9cbd471d46485a769bb0a83c85669b)))
(br 112
(br 140 (k 6 12 0x3ecad9ca6e9a91d2b6eaa314159656aaa6a4d4adbaa5418edf505174e97a2f55a4a9367d8ad2dd433d) (br 142 (br 98 (k 4 5 0x31cab166509e46fa2ea7a0f2f) (br 80 (k 5 14 0x4f4674bc4f53b2772f59a56479364fad433d66a7a8c25eb3166a35aab4ab31cb7) (br 77 (k 4 7 0x17a0fa791c56a56932b3) (k 6 15 0x1bf3f10ecfc5e7a2b73d59d4b9d8cbad4ab2249d2b49913343978791ad2f95acd4f0b521d2f5999e5bc1c4e932518f243a0c0ad5a9328bcbca321d668f)))) (br 139 (k 6 11 0xc71694fd079ecbc59a549e95a9b98ea13155d16662c54292a8a833d4bd66282b34a851ad4c75098b35) (k 7 15 0x2b2a5a7b4d1ad2f34b351519ea729a9554356928695cfc56b3e5f115046296e95c1c0bba6d661aa2c2c4ad2f28d6e679566393b0bfdc44c9bfad4d4bd9e8b522499b0a1b2f4dc559125e94a0fa36ad48927aa5265673c8d62d4bd2665ea5cad6605dd3cdf41cb32f69b2f4dd39142becd58b15))))
(br 142
(br 95 (br 67 (k 6 10 0x264912f4458e66d926559fc56d5f9294f5465e9da6c56e7e8ba76a7cd44967e9a8cfa78ad2757d4d4c933e77192770b) (br 57 (k 5 11 0x9285adfd3d28e769b52c26d358ad3c2229bc18ae26d272b45ccf) (br 52 (k 5 11 0x2b455a229d264a34d43164abc88923a1a298de27491315076f86da79329b) (br 47 (k 6 12 0x4ad3510b3b1565bcbc459b655c5c15c7f2ee7eadabe1432b8393fa7a164d52537c9953e5e2d497a424b1be5ada46dcf6769b) (br 42 (k 6 10 0x2ee5dcad174d52f10292a826f9333b142869336353ccaa0e599be4d50d41e4a2be59aef2b1673fa084c9be5aa269e264da9b) (k 7 15 0x12b21b632d22aefe5199f3b2169a98b4f18a33a6f8df2aeaa8687c55a4a6fcf51113248a8d124456956c95a7f152181b24cab52d0b1933b13292cbd660bd928a6a09326f96a1f24a5a9bf3d4460e16a4c87c8336a6c3fa164bc434556e6289f37cb5116379be1d49d4ecbd5aa2462c542f64aa09be5aacc4ed6a409221c53a419b5364b)))))) (k 8 15 0x2b418e36d3d9ad0d5a831b64994a5a99e1bd7752d5b0706d946a7a56c72dc5596eb556a3c4bd2128d6e459325a9922f4bb31c52ca336e7e529254eeef4317a6396a5d96f5b0bd6d96e5dc1c35a5e31cbda5cad5a9b0b56fa4a4ef02a08a34861624ab5cf63224a97a42ab0fd6e4ed632753f25e9093b3c946b742c9fac6baa57193e8ab2644ef76c1cf45a93a3498f4b16aae9bf210b79265dc9449b7c993ccbc83a42a5a169d925264df979ac2665e6f88fa1ab6a34d8bd09e5ed0ca188e9d99badcd4a5a764954397a6c4fece9ea6aa1a77192769fc2d0eb30599574b95a2ea38ada0f4b646869f94b9aa764ad3f4eece2cc1754b2b1565dd3d07244928fa459be4c8829b9784d67ea392537e769b4bd671775346152a7f4309b2444d8b21a8c2a52f4b72ee76a1a5f076d899274264df95a769aa94459be4ca6e42c5))
(br 72
(k 6 11 0x5fa8e4acac17e5dd3cdf8acd428cab2f49dac8a35ba6b2509792c2c2768d25e519b6ad225766396e4a942a5)
(br 82
(br 167
(k 6 11 0x36cc733c26d435e5670d47d3ed5abb0815265e5352a4bd196d8b9a728cd36422ac9f25e4faecdf9db14b5)
(br 172
(k 5 11 0x5140f23598b3b958c59786d92c545164b0b29a42c535373bbec8511)
(br 177
(k 5 13 0x1176d92abaa7b3509acdd6d59e2b2f22f074ac97a6b1142c4d5376d92a9ec64598b54d98b21)
(br 182 (k 5 9 0x4ed2f18a59c5d0742c9ac4440b5ac289ceb58536a6b250811b64a9ac6497a972b) (br 187 (k 5 9 0x4fe8aa887a36d343ed8a50a345d50b465119a94592a56ad16636d8a9d) (br 192 (k 6 9 0x66575234495373d0fb4d13d2f9073990e333251ed369d24aad0b74564a9a8c58ba164f632536433b) (br 197 (k 6 13 0x5d4458623ea7e1eaa34d174beaa28d22a4565e9589592ab48bcf4599924191962a742d38752d214589aa2e8ca428b2a94b29690e1cf223290cf445a438dcc8c54e92f4d67e41ea33b) (br 202 (k 5 9 0x2cc952faa6b14ad2728aa168ca5650d2b90a6c97a1c5349d4f64a97a562332b50e433b) (br 207 (k 6 10 0x2b48d4f4468876f55a42d35a6a7a8b117a68ba9e95b7515aa6a7b3f24245d2f4ad214587ddf4ad2328ba433dcc9355367f3b06fadd664858a9d) (br 157 (k 7 15 0x1210b7a6864d34da2e890b14a146a7a2ec4cb14b76f55a8b12b4dd5b4590c16ead28516629549ead2a5a424d54b4870e79121468aa2ccb52ee7a4d54b569352348ca433d3ce6490a335126a8ca573f06fadd664658a9d) (k 5 9 0x2745696a59a1c9a96a85a228c9f61219793f4d4464a536829b)))))))))))
(br 144 (k 5 11 0x32abf8df51a7ab3286a7d34159358af875f96661e569b92bccac715) (br 140 (k 5 7 0x5ba6abf17a2f57e37c7d4956e64b6c6d96ea3a6b3d) (br 133 (k 3 4 0xac9455fa9725) (br 138 (k 6 15 0x14f0c5324db2dc813cc94314db324b76664a8b24b3f29e9fa5f3958d3751ca78db5653d6f89fd5d395acd405f5b2ed7e97935564d72b) (k 5 10 0x4f457d6fc3a72a5b329f8813245f89d5eb6cb716f3f83c949fa1b2f))))))))))))
(br 132
(br 125
(br 143 (k 6 11 0x1766f93a2b34d9f89d53515a48b9276bab314d9faba92af4574bd5195659ade6497e0fa46ae4b3325bedb2bea890b9f9515355f42e6e51d314fe4ac7) (k 8 15 0x5bd4337c33dbf5f55c2f6adad6bbd2d679a85368e52aa73f296a9b269b9672fe7e566af3527e41d7d439d8abcd45daf45197ec7286db85c944d5be2f6af9579a9c2a1c34bdb4a5b5579f90d2b54d70aa25e581565575466ab30bb28d3f4da6a70af45c97e5e92edb92cbc146639bf35898b594fabcd5899d82ce96224b3b3a27359bada92c5427ea2aaf0b216db1679fa8aabd0d759aa8229b3f55d5313f55eced69b7359d8df898df0b350d3ba6adb3f14d9fb6c428e6d292e6f976bacd65f19))
(br 137
(br 99 (k 5 8 0x16d2555d26b0d2748aaba8696307ebbc555d9aa62ad26a9093542e62bf) (k 8 15 0x26aaaa1a852635d14f47d3655a167326297d5c5e966abc54709499a91f4c6eab0a86ab9210b32feeb354593155c2ce6a8b398ab12145afcb933cff4b09dc35550dbaf96ea0c56628c85ba3315979155766a15750e625299e83dbe4226a8ba7626cab98a436fc38aaa6b6f576f62545d66b0d0cf9ac5c83c8696af16e5fa6a5989ba6ab74e93556aeab688d5b6ca26335ae93142d3546521aa84cace2a2932f4555929ea4a86a5cd5554861adf))
(br 133
(br 95 (k 6 11 0x37d3f27647a3e98d8c31c9fc84aacd531494f645cc74484daf59ea32629fa6e9315e2feafa589b2154613d8e26ead47576b3) (k 8 15 0x2f4db22e2ddb6b3a3c23db75b12a5e9434fcb76dc7c8b97b3719e18e8f4c51722ecf47c98cfd1251521496c213aa30bdb3a54a1ae68fc849ba3e90dd4db8c93f2ed1f33c5191663a1c639164b17c31e3e679cceeb3046af4819083f922df2bca323e51a14736d93b465214c4abd0d3f073518bd5d98f1f17642885abcdd669b1260ee9a91e4db1cb322cbd5185d98e59d9d2a477224dc9bc751f4c6ea0895acd53b324bd17b254c51f27e9d94d8fc5e962cc63c9463c7eb2ad))
(br 127
(k 6 10 0x4d5314bd0d2ba2dd7b86c7c5150d53a3e9b97f2112f41d76106bb8f9925795b41d1f5c97edb0b99795e9da1a64a628f98f43)
(br 131 (br 89 (k 5 9 0xb71195cb7c4ee8614a6492a5e95b3b8c88fd2536bb) (br 109 (br 95 (k 3 5 0x98a43631cc93) (br 91 (k 3 7 0xa727c9d50cbb26c97) (br 93 (k 4 5 0x50c552349f155476864ed06a7) (k 5 15 0x2349123e90a629292220cfe33a6c952949327c7316352d435391e4baf4c9)))) (k 3 4 0x58d432f49f))) (br 109 (k 7 15 0xa31468f16313caf4fd57a1a96a72429a93f48632b30e6a5966bf17e50c6329cbd92b532fc2f632b35da96398d88f2a4a2b3f086a6d435c9565d99259d2d464955b14e51cfd3112a3891a8caec26d728c94a389324eacc5ca864ed660e6b34eadcc90b346676a5afdbe63c7c2c69fd0c63539434d4a6a6b195987314cb35f87350ca5acc50d5b6fb0e2ce96a331e3f2f) (k 6 12 0x13151afc5fd8d5326ab329aa750c868958b97a4f82f6f68ea6d664863215335d2cbf70abe5b8a6c86871f17a5251d598a1a9cb9232b32fe2f2f)))))))
(br 138
(br 125
(k 8 15 0x257716646b441a68d63c8ad26d46a5ab3355245984da6e8ba58679169b1fe7e18c9f13d2b536b31b636d4a730db1746b4158a5a9f4876f8b32d45f96a5ea6d4633cbd48cec5292b4dca31462fca39fcec9bc45414d8bd0d651a6c5f1a49da3e8b9cc6fac6167575ae7636e6e8ba1c56afa9e91aa59acc455cdf14e5d96a6397b3f9a89aabf3f9885e9b7359b8c725ca352c7958e3eff26a0f2ad2fc9aa32b326b0d6f8b346422e6a8caf54614b438c6679565e8bd2ad17352a69acc49cc658f13)
(br 137
(br 99
(br 87 (k 5 7 0x4d44d92655d3c9ad74b3ab6a789b36eae27335a5d0499) (k 8 15 0x3849eb7c316966dd0451d3c37cd69591e4c869324872943ba65362ccb74983aab4bf2ddb651862a6556670dba08519f4ce5ec932f652acc5696ca36f87c36c933e8de2843392f4af329b14a2da4c5697edb6f8568fa9b2ae9e310c392f4df56cdb7c509467d55d7b4d819dbe9b20c6faccd626c8324e562b4932f4b72fdb64bd4f4ac959266de1ca7def324328251cffae8ffb58aedee9e4bd2b2a695eddbe4dd47c996bb7859cd4c54ae96122ad284bf13282acc5ba4cdb25e5baaf0e306430b3c19ac7f65d6f15695d1f9e4f462a335764d6f16b5768eb3aae5e54197a562ae9f87de92f2cd2b14a51942599ad9760c598bd2ccd76f1c28c96f471325297e509465990c5596e59a4f5628f35485314ac50545bdb0eb7cbf328b))
(br 111 (k 7 13 0x16e8b17ea31dc9da3e26c8b1172f47d5b4ee6a25ea0a629aa6d3b22ea64ed1d90acc5394a2256e5f84595f3b3225ac7450cd5195995390cac15f3147d5a5f9662348b2b4bf15ab712229265235414650545a9c5694ab362898a3ead2fc852bc4ca9d92db05091b5f2dce19ea9e314b79c8b0adf4f4dcafaf67099f535245095a67993754e66a2dcb515e6db15ff0d) (br 81 (k 6 12 0xe1464b7059cc53947edac496e70c3457af21c267d8d7b2734b59cd42fc772ce6a5ba33210beb263a96e9b56d4b2aec62fcad459352dd5ebd) (br 165 (k 6 11 0x2fc51caba9d7e9b17eb317eab08b4352b4d93d5a4cf50535315662f556af0c5598b34599e499567305797e9b2ad167f) (br 183 (k 4 8 0x978a79a98a8caccab2d6bc97e59932aeb6d4f) (br 195 (k 5 9 0x36c2cdb6b3a1b2f56c4bd07a2abea4ab72b53c5ae5625e9b465662cd262575f2ddb757) (br 201 (k 5 7 0x7936d1a59a6c4593533c9b599564bd354adb763) (k 7 15 0x3165690a2c4352b45a6cb32be5bb6c599266d9cc56e1a21b2b2b68b4d93531519598b55596b5055d2ddb7630b76d89e91baf33d7f41d3655ab64365ea7a5621ac55b519abeac4d9b62cc9ba569b2ac5bb6ec79f))))))))
(br 149 (k 7 14 0x2c661d06a9aed3f37cc70a7b1aeac38709e4b5465be9fa966392eb3187465bea598edb15e52956398912c6af294735daa62f4c518aa559811eaf58e962fdbe11657a848f3149963acdc31724c2b4bfb18a520ee64982d516508df4fe769b18ab6d144dcc43c8d662a945698aaf1265385eabe96bd8afab8a714e8b9f850afdbee12dd664c51d294732dc6294a5baedb707) (k 8 13 0x15ea756c9a992bf26a5f95a62acc6fa3a3462b4bf4674eb320aacd4e7e13f2b54ab320f0e0ad52a3270acd211370d1368e9c2bdb1c7c2fcafabec6399462bd660aea6c876f9773b1190fe9b9d89dcd66222f5b52e3b3f29659e1d758fb6c05fa0a4b9fa6cc5598b35e8c58b8b715a598a9967254dd1f4dcec911be5daea9f88b4fe9731039d8cb324d8a24c83ad96f1d6dc1c4dd1fa990621aa7b194622c9f5f8bd28d5a3149fa765e95e2f4c59ba6c20d77071471f08328d7658d9225d8a57a9c264a75d8ce3995e63afdb6ff))))
(br 144
(br 137
(br 131 (k 5 8 0x9b42cb312b8594b498734dabc2ccdb22e3aa9a2e4c616df) (br 103 (k 5 8 0xab13685a562ccab26edeaf0f24c55f4b1195994e5a857a6d72df1324d97ac7) (br 152 (k 7 15 0x10b15f4dc7d59cff45d2c670a52f6165ba6ac70c52dd16df2969ba762576326f6f37cae96b4bb5abc51d5e958c55751f4dd3545d8e6fdd442e1a628ffaaa7b3910d55464aab1d2f58a136af27b4bafd5c9eaaeb18b9234a5cf55f43) (k 7 14 0x2d49b2acb711a2bc8b1863ac52e442d7ecfade8fabe4750d6f88ea1aaf16a4ca2e53a3ea331c4d67a369758ea1adfc28c72bd1f22e8cb7f7a37cb92fd194ac5f9395755e4aec66393d1b51d435bf85d78df614bf4652bd0acc47d662eab3166671edbe22e6facd8f77))))
(br 133 (br 92 (k 6 14 0x6dabc86a8cbd11a2cdaf55e9a5e9318ec5c2559d5f46d2047fa630d21b1d4d8952bd760a5434f257a55562fc4aa5ca551b7c15eb38e91a4fd55343393433186ad453459a630d57b32a897b25) (br 95 (k 6 12 0x27e6f8bd9885ecc69ea28a333e3a9b22e83907419074fd262977368d6651abca7824d1651a3ea7ae74b31caf98a0eff) (k 8 15 0x2bcab62a0c3154a4190e7f9dc23aa55d94267818b73459cd8350c93579070718a7f9471f0ab5290e579fe51a3c11e95a0eaf0611e4a12669aa562a54204775b99e6394a5596a22cc720e98a3abb274a105128499a693a8ea944eaf41f53146abcab62a6c5cd4345e9a184a3ae93a4aca5a7e9b21e762bc2b30751d7357d2d3f988c8afa9d24a4ca7651539aca2f4d117a6a7f315284da2f435cc2be7f07173ab98e9fcae3ab3))) (br 149 (k 7 11 0x4fcaca7edf29a9f94d575bf3b29b310c3b7d4b25cc7a693aa50df2ed7252aee416c606359d0c5991649b14b71722d4df59a6e3a2bea5b0f1d29ab2a8b2f98852a3abb37db70715e2e4a731caf6f94b15e62a0c2dd1953d8c5353d52a635324c1950562a32b92a698afd76ff) (br 127 (k 6 11 0x3145e99307a9cfc4595e51cdcbf47c545895ed19a9b0651dac54e7f6311f53cdfa6946534f62ed2e2a2ccb0f5320ca398886d3e7f3b) (k 7 15 0x315632fc9b97edb0713145dc6676b314e599beb185292c6397c539669ca1c8ed8d4f1bf3b4c4539466f93f2cd76b90bb4e54e5c966af6dd0c314b35297f531439f8daa994b5993f0b9516a23399926cf25345cc34bd9faee7617692a7f3b9889d93b52cf62ed4ec1d3428db68d2754b1f0b352898b153d5445d9bf438e827e86a7494469264faec7319cdf5c8b9416a707)))))
(br 156
(br 137
(br 87 (k 6 12 0x4ac4650b55d6795a6a4f4a5cd5435a62e464c54d65eb309b2365616663a569b4d65e2ccbd31e32cf0fa4695a2accf9aaaa9ea9432a88ad44ca777937d1786aba5756d236caaaa7b31) (br 99 (br 78 (k 4 5 0x4d4265c23eacc4d53d5998aa5) (br 69 (k 4 10 0x2b4569565e9c25b98b311b44c95ab327aa5) (k 7 15 0x7316c5dd6667deca7a2f9314a398a5518b76f14920c993143e90e9aab566368b74499e26aad1f53d52e1c398b6b7935c987d20c99314a527a36a32adc3ef438519598a0acd465b95648859d754943467cd53d5686d15ab3628ad4f54a5e8b72accf142b331456a7aa52f43e1f4ad18b0d4f4bd18a9763))) (k 7 11 0x8bd250d2f49d22e9a8cf2ce1a25eb34c4248eab3b3d7b632c69aa3e989174e8b35a55b21aa4a573145d2c989b6958a533e2e21a9a9542a9cc2a9b4568c56636d1726ab33392f46459cd49aa7b2b16652c5d3a262bf28ca72948c97eb31663d94a98add16df)))
(br 125 (br 99 (k 5 10 0x11f4ad1744492a7a0b23ed345d4f4ad2768aa511f26a9ec655a5097eff) (br 134 (k 6 10 0xe643ae4446629aa5e4fd8722e569b2569aa2f630db4165697a2f4f13f92a5e95cec5d97e9aa5eff) (br 139 (k 6 11 0xbb2fc5d98a5fa1c5f0b52ecbf3994d43d1451a0a36d4aa6d8c6297f4f1469fa6a52cec97a7a52923310b336ec62aaa24bd055367eb9) (k 7 15 0x13120b1949424d7f0b0878f885afd2f2570521e7647ec641511ac88fa4ae11f487a288728aaca3f2f4ecdf28d4a10f6d414a35348fa5682d757252662b313d2ad1995a769ba624149d9294b8fa7c23298aba92a3e7f2147328d725988fcec3fae58adb)))) (br 133 (k 8 15 0x2ccbf143a2cdc2cd179d94a4d5172ccbd4ed72a285fc5cc72f5c3250a3abd516561a5e9b6ae93753c9fb6c9fa9e9bafe2f3110d4d5175c96628cff31cb3ac8d629b3fa585c9ff0d2f4c72cd7e4fd4527f313fdb71f21a599fe708316ead2b2ac2c3662b6acaaea8a9ac4459917c1b22ba8c7172bd828a6d14ff6dc642bec6107316fa7e37ea6638c74996622f6349498b7d574fdb64fcc72ccafb6c5dac8df55cd64ed451664e959a6b8486a9a5eae60b2b) (k 8 14 0x14352ca593aa1d1531052d0e8a0a7a197f4f579634fe631717e2a74f5da8650c2becea1aed6613adf0ff3f17b52f265ed6752ee62cca5e4d739fa864351752c59afec6bb8fcec515318f90d1b7179daa72f0b35f9454365e262a1b7cc74fdb6176af1635dae49ea9431e622ed7250d5edb0c5578af5457298acc5f85097eb39e859cd65e2ce0ae18bcac4dc53a6eb3cfc14aa72b576ad97f3b50e3298a1a28d6350e3e18f0d414544b74d61abb1771947e56ff))))
(k 8 15 0x56d4b2fc2868328e9e54e8a9882e53651967438ec7c14653acd171662f94e43946db8fced2f159599194944dd3da1c7427ca725d66a9cec5b58aa8a87316dc1c4bd3b8ca6215e6292663d0e3a86bfc13e2ba8e79166bf18aa1b6e3a1365792aa2a76b3928db5cc36d3b8e945316ba514e1a6a1ab358d438f813f4d47507445b68322c6da6d437fcac1c30d8fa2e8c8a320d4f41c8b9b74321a409436384dd0ca36dc7e3a30e98c7d1d45ca1c648bd2e6a9d820e9aa2a542e506bf08cd350629b6d9313626caf25db74395c2c708db2ce5e9b8a8a9a7fa8f0d5165613186cbd2b5164a9d89ba77253fe0a21aa2cad354ee165d4bf59ce114d2b5c23ea6252972b34aca998a5f96698b6c1f662c78f85f99e5d93e95b84a19464093e59ae42e53d2ecc79a92f95bfe32fb))))))))
  · exact (br 138
(br 109
(k 8 15 0x1b461a3a2e88a6491d38aa42a63a969fe810ff3ea5a98a649aa5e4d96e2a46d4d4c518e5996e62a6c95a1eaf9891f4ad238e8c925a3a95257afc7da3ec726cd112e87b15fead1fe266ff2bd035f96e43cb72ad762471d27eff30d8a8d0c58fa5691854afcd11334bcceb3a1e9bac69fb15fe8505ddec96d7c5f98e68cd4c57f87d604915155961856a5abf2ccc7324c331662950a32acbb31c555418fa5a9bafdfeac8bf344c3a295f05)
(br 145
(br 99 (k 5 10 0x1363f95a6e98a5bc754f0754b51d5990a40d8ae126f27) (k 7 15 0x27ad72bca565458e7a92a5ae127a6ed654f22f2706ea05aec089ea9a62cfd2b8ea9e5351d70a4f372b2a79c293862b5d4f474e149e6e651c2aca9e938b1caca7c0d1749e6e731c28ea2eb3aba4dd4f475a37d12768a2e819f76f0c52ccbf7085f8cae1c089eabae1ac85f8cae1a7a4f53))
(br 125
(br 98 (k 6 13 0x46a1d592549aac6599332cd8e515899fa2eac93795abc20d5352e6a25aa595eb0cd5532c33f999352a6a5a7d333466e4d5638fbfc55e6692a6e81a2e3db5cc3) (br 154 (k 6 15 0xad234152c758666b5a9695a6e146c62fc56cdd4b4168aaf0b8cde96ba9535f67b311458b8bb40e6ed7082a7aa59468fa6cd72b5764cd1f6385accd7eff09240c4951d1f5194f3fd4747cf6c3) (k 6 11 0x35c345679ba3eff0a96b92b45d864cc8d7fdec1fd394949b47e8a2569ba6c9129662345336b8c7345ff5f0af3fd5a166479aea9529ba4ad1a20a5fcad376d)))
(br 129 (br 159 (k 5 8 0x1350576ba6270cdc5167aceaba6e955565414d63a811379aa8aaf8c526dc2ab) (br 177 (k 6 9 0x955653d2969ecd5472630f474559313866e156874d853b0ccf2dd1e2ab454dd666ac5b9678b5eecf2f29aa594db0a6f2b) (k 8 15 0x1ba386ba22a6a40ad45a986d132470a548ea9452ab499a5e384d7b084badf3355d4711eb39672fa296756cbfa99a31dc835cc43986b32fd2b5589ad14c34c66e25f4554c572b25fa5e8f29eab4acc4cdf7a8b15a17e6ba6f8b26cbb5ac23e66a3a1e9bb7b5b4ad166729e31c551e47d21e6216f3156479528be98eb312fa7ace95a9dc24cc675bc55df4c78e89ad85476be1c708fa2ccd135d4a265ba5b54d2fc953758b75))) (br 97 (br 165 (k 6 12 0x45d3531c5998e9a91a8f12d665566382aa4a969175329b614dcc747cac4de2e549a2638bf18a938dc55a6e6b146569924ea3) (k 7 15 0x11f4f45763e87acc28cb79aaa447d27528a32a5274a9bad111e28d7e0a3458f2ab2ee3e23dae0ce6faaee6314e19bc5cc70939edb56645319da74bcdf5589ea8ec4d851e21e990b387a3c709be4ca2c93c94b7a9a6e20ab33758f2b)) (k 8 15 0x51bfd054bcbf47c35dfe878ad14a958fcd447e6a9f07128dae35eb63866f170e145d275f9ba9bb1c9a93726e5798ac7709372adae0c5438e71d2944fe9a3ea3ae11c36335e3e26aa9e1c9bd8caf938d787acc9392d25ab5234c5224bf7095e8e892c9e6e3858e254a912a5498e4147993a94314c749d4acca6f1d14b4ce4e87ac6af04cc152f2558a49d7ee1558e14c42ad7eac89696aab1f55982c9c58d571f4d94d4e44795e63a6f1715da594b9a8e15f8c751d532fe4aacc9c4b6a647896a546b6f48563cc49bc75672b))))))
(br 135
(br 130 (br 109 (k 5 10 0x1174cc24aa0c7d3f2cd735915b4fd734f166af09fae4c595a66ff) (k 8 15 0x1c467b44a92971713f535726798e294389b58a2a425c892952a1ed52b914aa703fb068fd8d4ad133c6898ea996e53b75872b16e0fa4ed04a1cb4a1a3f5356c4ed2ca9cd539938b712b4999e8fd8c4ad7ba9a9727619aeb30bcbfc22d322ea7e36b14dd2ea4295eb92ce56bb07fd3572628c5638a945c4a952b9256a1a3ed111e8f96edd13268a2e54a9d86062bfcc354e56a1a9c8fae4dd5d895a3ea1ab2c3151ae95e3e93a6ec9d6733)) (br 110 (k 7 14 0x4a9169b37d1749c8b92f56536b589a96b3d1163591733f7ad1a546fa732f959674d5172a663cae96c30952cca7a3e8b27a4acad6b18a9ad2d2f61ccc6896616ec36384d98a5bac6c349d3b232565a92b565666ba4e18a4f95ac798c0c0994cd664f95a5bb1e627f9af0b09eaab5949d022949b30d8ebb) (br 98 (k 7 13 0x206976d34493a7468ab44c53fa5aeb352624c53f9aa472f2627fb6c579354e91a950d1b693a9f98d5b49d9ad54256a1d9c4ad3f7fa62db2574b9ad34265315d966ad92b859ae9186bc2d23256c32cece978b92cc9196698b0c5c6629fb16b3bfdb72d) (k 8 15 0x59cf52f1725948f26dfe9a966db0b3978b92bd0e2ccc331c993c9771234d96f4f09b3686d42985c0b23599e8479b4813ea5a134a99b535a682edb65367aa58db45cd1576b2b91b636d034bd8eb79032cd1e52d2f36d3555cc48b9a2544afa5857d2d4343a0697c9ce15692d2b33d12b26c8f47d595c857922c723cb998857d2d2f4b64e70ab52a1b659ae4c92b2c30ada590e4aa5f274ec94634d15693a5f58525e59ab49d59e6a45c9dba88db28386972b0cfacd0d474fc9fcc44ad0bb393f27ee114f81a16959ff31a5cd6ba27497cd6aa2a35953ca79fe2acbb04f81d2cff18713d725b9ff2b98cd67a4d461d9c959a33d4be5ab5))))
(br 129
(br 146
(br 78 (k 7 15 0x27e4b9665287d2d45ac34c52969e25c89294b3b68b51a2a5acae44354d5458a2954da78c54352fb691729b374be8ac30bf345833a861a6c6896a6194aa723cbf12f5b53685e0d0e2fd6f53d2f4fd322877717f3f17f5baf85f90e48cfd56323a5464aea8ad11866d322aa9930da6c742cd3f5f8b321ca52875bac8bf53e5f27) (br 90 (k 7 13 0x9a92b3126ab316e8bc8ca50ab5163a26261d2d458691d5167a54d352dd5f4f6ba28b0d09bc199f1d5753d1889ac353d26aa2c742a75d85abe4c5539a96e7921dd435c98a4659ae4a53ce1c314a198a9ac344ddbc43aae3a3169e50cb73168a0555c9ae52cd49b2dcc59882996ebf4be4f3f09a98b0d514ab8e90b4dd176b9356194a8b) (k 8 15 0x14b4bc790bba29561fc51a6d55464b75c8d163c74369f48c8d7a8a8635e6a5993750d2f48d3f4d8ab5bcf49eab2368c768a6b4d2164f4db4be864fece478fa2ac9f94323ea2b9135a8b0ec78e8c1a2f5d61c8b4fe621169fd7445b468a11e5cafe4ead30e9f83ca83599e89f89fa174359c8fa7ae4c39169fcc45fc9d5a9524e2edae489865543a956795c8a1aa285a6a4fd514dc745b99e7d17d5a57e5b97691055a1d7f271a55f4f2b956c34a88b99f9165a57d23a3ed54c997955ac91d2e4c36d886a9a9aa6cc316986a4491a04ad5f94d1b43d4352ac5)))
(br 110
(br 147 (k 6 12 0xf24edf4acd448517e31cd127626752a2ace14b52bad8a7298ac64be7ea8d546296a2d672aa8aca66a30d0a3ac93f5f9555465f1d27e275631e551899634fd995465f35) (br 142 (k 7 13 0xc33149f8ce4ad134593f19c89a2edeab186628b555df442d6d98895c2d5f9fa86a6aaa079ba902bcaaab5234c52466a3155550d35a8c34c0b1ab7ad226b9952d693c8df0da9930ea230cad2ccbbb1847966a513685a66eac7) (br 107 (k 5 9 0x28c91a0498a269e8a8a54595c69a9acdc6197e62a3c98a269ca6b0d) (br 137 (k 7 13 0xfb2cd75166a52d5434c4316c62966624595266a5156a22a37d54d5b9ccd45284e8ab9952c54d8a44dd5399adb498a72a585595a5ad8ca3ce5519ad94136c7569865996b5d18a46a8616ac550e624e66a2accfa8c34a8ac64d66355) (k 7 15 0x36a6486a6a4ab142ecc9458952d462a66eab190d4d67e55a6c7d0b542d36a1ada8718a5aa662eb3526a8c9556293395348c5265223e85369f2b26a9ec5d234cf0233cdf53eee19565344a7b16da544b55556d10da6acaaab16b222c6716a48cd56d98b0c53e326292f9aaaabbada26d65234c5556b22545966418e8f2c69faaeea5acd662a5)))))
(br 134
(br 78
(k 7 11 0x56cb350d3f0bf9f9673d5342deb6644c52d5664769a2e4913867f2b0c5ac8b389843cfd7f2716ba2a6a9c8aac74b59f7452565596662b85279fcbc9ba5e315c2544c52d57228e2ce7e97d552b18e852d4c58ea4f23)
(br 90
(k 8 15 0x35c9b25e91a1c42cb74d66242d9e9195f186871af13b185bac731342279a2cf48f32246a3c395452d635657598852c9b58e634348d27aeac22ceadd0d5f2de7a4c53747527a28b3754aba4f7d2eb931563d96693a265f131beb0a7326cb79a9e44d531515363e8871f626324bb619ae8b14e5f93d4c5635648ed3d364750b4d537a2897a6e4e33cb757c97c9cfa2be5597d9328c51d9c4c6eaaeaaaa29d57257cc54d5394dd310b75fc9daf3f)
(br 98 (br 159 (k 5 9 0xc9234a7c9c951563248d4d65e29cb34ab842dd7ed725e408ca4aa44b9) (k 7 15 0x4d5392cd4d12f51d0b98a964c66ea6a729aa564c647750aa919454d55b4c45589898cbd236d92b63131584a6a6a9ca15451b51a1664da548d264ad648b79b65f8d73118670ac32332a2c16713254bf196569393752e4751)) (br 86 (k 7 14 0x26c63a44e15853d54421e3a488fa5c8d22dcb970a144c6ba2aac2a8a9a4e51d5350a750eb95042d95a522e62a8a9a951662bb633ee6245a7a57d0b9fa7229f312ccd19b96b29d6927b4f5763a53cd1574b793aa34518ea69c267931534cf2dd5126f3f538b72fd161d57d22d2b545f735) (br 66 (k 5 8 0x2dc558ab1554e25f3f56dbeb91315f89b5da64d10bf2e5353c87ab48ca95) (br 62 (k 5 8 0x13d4e4651d45b9a25cd142cc9f152a7649766197295) (br 58 (k 5 8 0x1beb93244c97e6385faa4b36497d0f55d5148d5557295) (br 54 (k 5 7 0x26ab9264d1324651554c8b32eca7648795548d30d7295) (k 7 15 0x61d636953954449e7ea6a624bd142295f2ad733507a555324584adc2939ae4dacca72fcbb3c8bb25d1a1c2bacacaea9a1864f952e1bacc5551ae2cec6a59759fa4ecccd498a7e9aa6e93d15920f6478ab27c816f9e555234c35ca5448d7e649a22622fafc6192ea72ad2a65)))))))))
(br 98
(br 142 (k 6 11 0x13548d3117255cfcaa9364fd31a1a9e26b8b95cbc979314fc68cbd55516e2c2d644eb0e2b74f37ea256cb39a89ab1d8b95854da65e22e6313266a1956a6a7e4fe5e4fe6291b6c49d2f4fd6698a46bf) (br 166 (k 4 6 0x95232a5cd5592fc8ca46db) (br 170 (k 5 6 0x49d3123293df56d25e8ca744fe5e8ca622551b35) (br 178 (k 5 7 0x13124e98df56d0e22455268ab49894ad692a25ee12945d56adb35) (k 7 15 0x4af1b515c56118bc0895acac2d293949c9fcbf1a98d14468ea529a21d552174412a2bcac3ad9aab42fd719a9132fd5a36e149aa4e0b52b6265fa97354deb625ed22329d0b927d194ed15661c23e89546d166291df4ad96652a7ea79310c94673abea768b750b3899b65fa4e978a99894532445ac64ea366b6d)))))
(br 142 (br 90 (k 7 14 0x9b56d692462fcc3b7a7456e669fa824fccf9e85fa764e53d5b9ad1426e7e398a56789b51d2761852a9d76ab286a3a4695a26a2870e1c859c29add426c454d50b9894a59a479927b453c8bf6a450d4e5997e6bd9c4d9663d8bf569bee88dfda88537f165f26a1f6eaaaa8a759f85994a3aa8c8f2b53ab9) (br 86 (k 6 10 0x12b5d97e68aac5fa3cae90a528a79a8afa32a08fb3fa289fa46a723ea2b90de308624c9a250499346c62970e1bc99a8b1c3467e59a9a23d4329e6a9d) (br 70 (k 5 8 0xbf324d12bab95f42dcc99fab6a6d14a191f350b3aa2ab5c9766496ea5) (br 66 (k 5 9 0xbb0671e5be538fab93245c8aac709b21d7e37ca75c9929d) (k 7 15 0x6d53d534164a9346de5598ebe85fcfe8a6518e68868c8efaa29542e4b72fe7ead83559cd426ca735e8a4793a346de1fc51aa45183a9b2dd7209d5496eb326c156ce5bb458ea50c711ea88f6b91af6f529b413eb319443c8d7e689235c863accb7166b7b3cd7131515556f9a2b9529d42a8b336ca32dcea16e6497745274548fe5bae54a7d))))) (k 6 13 0x1343c99495153a59b42eaba25efa8d26ed491661531be87922d3f27aa65bcf459859d6d3f28d930c327eb659df4755c96e5f9929d1c2274ab898559776317e988eb3f275722ed36ad))))))
(br 147
(br 145
(k 7 15 0x2962ccb8b454ba9cb416ac1d0c5fd3cd796cfd1709d1924c52ac2aaac754dba286c72e55b5d29ea9a7ea5965a19835aae2595852d6c216a8be0ca3c4ca7ab74ba892d645132a2c8d0d4bae89fe14a3a6f65ac85b986ad9772f2879144d4b29751566aa5952d2b297d3d534dd4718b4b98c346893fb7afa1662dd5b68d666e26cb32fc5fcdd8e31eba2b34f52d5b2aaa5d0c2d56931565556b3374be1b1d)
(br 133
(br 137
(k 7 14 0xb331d3534433d95155319aad4a526b5526ab8aba63d1463a6eb8a9668898aad955c66aaa8c7a2b149aaba958a3266b32ad8e4d5a2dd12e6e96e678dd25ccf518df344c62dca3358a339867a565b8ee9b3d8b754c771a267a8d0656c6fcc4974984a90a4e98a9909d399355792e51ad4d15986796edfb62caad45b96b5d19f4f26a96b45570d)
(br 172 (br 110 (k 5 7 0x3446896a264b5988b5276a30d256b6a9e98d7555) (br 146 (br 149 (k 3 5 0x13754d4f51d41) (br 174 (k 3 5 0xad2d4af5449d) (br 104 (k 1 1 0x10d) (k 5 15 0x23eadacc9733e8aaaaa62d6a2a78adcde96a3a630d13752d474c61ac7)))) (k 6 11 0xccaba31672aa96b37d5da28bead49559545a8c342c73f51d45869414cd66504df4cd8e17da92dda2ae8b5614a5316571d))) (br 165 (k 6 13 0x5dacd8328a5456a2cca54c4cf4d64a4d5a299cdc25c6393abf33d665466eb1dcc43537c9b06b9ac61ec8f27ea325d675b1ba67a1a689839fd3c434dd31732c3aa2b1a7f1f) (k 8 15 0xf6931a263aa6a31812748660726bd9765188735ce124acc6ea633310d497469586ecfd0d4acada8f2615a4eacc89376a61764996787276e6376679116e9295b4ad664c55b09dc895eb328f26276e616a4eacc51a98af99f242eda370d6628f2616e5dcfc9da9ae699eec8e92d2756d2630d2b4dd4772628a6fe4d734ccbebe96e2d4c533e4a24ca9a8c2b49d21b26bd87b5d946b31ba98ccf3fad05da4a5793f515bf0d0b79fa6244aa4d14186716a4e95e2b54c6e93a4327eb8dec68b1ca9aed66376664fcd10dd68a66a0a3a54e4b3727eb1c7c1bb375f61a68d3d4783))))
(br 137
(br 134 (br 85 (k 6 12 0x1511e4af2745493125c8facd722e44b17c732bd9e5bad43156a6115e4e8af4b8c72d4c69908d314992b4be3a8b35bb4419c9923ca3a889923c66c3) (k 8 15 0x5fd9350d6654cbeacd5164eb656ed65b15e6397e5b86737caf25cb712d672b15bbdad6a5897a4c9933c872dd666b064ace5611eb3a59cc5b9ae5f8ee264b519e62abf1717edf17e959cc5f912af599ec2cc4b2deb62f657acc973d8b727298a6aa3ace56830a896d93adaf60d6af166df23c4ba58b32bd992748bb4659ad7513d8436fd4b5ee564ad6ec315e32ada488b92cc245675b358c9b52beaa36b2dd9b16631e2c9a875a2a725bdecf656c975a4dd4c696a30ad2568a9a86d21cbda56a597b52c67a916a5f15a5adf45f95a958ee33d6793336d592ead946b796868992b30d125d66a7b14ad1a246ae451d1f59ad6c65f4b7262a5ab6630c78f2629ccac5a93267992b30ad4cb1d5e64c6491a5f18e59adcb88da7521d3a1ba67b7c62b0c6eab64ad9e99172a2ad6a29b)) (br 110 (k 6 12 0x12d5546195626cad598ee2ccb540cd45b99f5d04ec15554d5364d6965584da64ab2dcadaeb1c988fa6355916ec74dd5319eab59caca98b7ae8a9d060a2cd1f9ab444e66a31eba2977d64d8717) (br 130 (k 7 11 0x6b98b5b33c62cac52a57530af275725f8acd6d8b17062dc52b54e5a36875468b7aeb440ab62cb4b92754a67b1ca9afa6fd7d544beaa2b52bcb7ae899314d1172caa8ab52965a2b7174acbed4cfa2b735283172e3532d29cab2aecad3ab3) (br 98 (k 6 10 0x2fcdfa9acc95aa45292e59956c72e22dea6d1096e154a254d1ad8adcb4ad59a63351355996956ef65a5316395b2cd31a989730cb3615318bd142ce6aa29355158f55) (br 170 (k 3 4 0x11a54cd545) (k 6 15 0x2ccc7345350c5ae4e14c656ca99568845d2bad89330d9e5f4af4b566b965456a5ae119e55153aecc66ab5059cd56a9d0b31a2ad96a945691a4e8d116b355c65b45))))))
(br 149
(br 130
(br 97 (k 5 8 0xa9cd5194e5591a24e9526395b59adc4de5a314bf578a1aaeaf53cbf56d3b25) (br 93 (k 5 9 0x14a4352a4c9365f9ba5f16a52857accbf4c93f42c94b7) (br 77 (k 5 9 0x4b46d5b55d23462b749d25ab189693ab92fcce4b49d638cf2648f5792eb3) (br 73 (k 5 13 0xbf0852729ac356d18a5bcb49d5c8854892d528fa2a4712648f5792eb3) (br 65 (k 4 7 0x4cd8c714dc9d15e4fc732bf1636ae2b3) (br 61 (k 5 9 0x266b91ccdd2fc4b572316b94e9564d61a4fd2d638574cd1f31cbf398a5264bf33d5eb3) (k 6 15 0x2e4c51dc8f2fc244b71f485294b94f8c52fcee3792513ba94786f1acab638c72e52e27c9723d5eb317e16f5f1bca3a668f2bc4fe7cbf47d6673)))))))
(br 172 (k 6 12 0x11a2ee1595594954e42ad5a5a94a2d4a54ec948692ac51fea996e1324e96b514e61add15ba8a7e166b5154851a559566a50a52e567854945ba4abb30cf22ec6296ab330d7f1d) (br 74 (br 193 (k 5 9 0x4b4bf2345dab49d29496b1425b4bb2ac2297251d6ba5a55b33ea252e630d17e5461add) (br 200 (k 4 7 0x15b2d5749d294dd2bacaa4b0d) (k 6 15 0xe670acd3324abb266c305a992b4c9531ae98a4d531869ba2be67acd539682655eb34986f8f6a1aad5f26b7133d36574a8aa72d21aa9c957613b25545874b))) (k 8 15 0xb30992ad66df156c733c63a6633cc72bd667b19e4785ca6eaf31d66931be578df628df6399e9b2ae49551a1951156e639a66a9aec2764aa8b0c4c666a985493a2655a912bd66315256457155d060c557acd2609d59b7426566c5234b54d85f0b5d6d4462c957611d5999e6ed4462a6ab70b34ec9586bf0c5599a26399e4cd5309d4889957acd7e495915c557418cf2b48555c7b23c59afd264955111a6e93abf6193c2ad8e679263149d2cd7e2873f18a92afd765445aa4a4eafd865d09d2d4ad5989d2d4a50b91f56a569ba3854ab316a969ba529936fe6a156adace4a9b1565a91a52a4e964b4dd2953517f252dd762d48d294dd2dd8679))))
(k 8 15 0x15d58c8f9af3545c4768ac2adaadad282a32b08852d5053748e9baa195ec7ae9252756d574ae8fa4ea6f0520adda98ada87053762e56d87274adada92c145f5734e6b72f145add2e6ab320a6e8dd688dd4758e0d18f95b5fa4aa7c14adcbe6a1bb5b0ddadafcd78b8dd2a4d135d170772cc57a54a3868dd2958e2dda23762f59086d66fa4346ea8c33c9a4a5be442d4dda995b2ac96ac69b1dcb193aad95eb3868dd8bcbc314cf23e6795eb316d2cea25bb761a2ce2e64d252dda305a195345ca7cd4314dd25ab32be1a21b934955d68867a3cdd8bd0e96c3)))))
(br 150
(br 145
(br 99 (k 7 13 0x16e5498a0ea92ab4b731572529874f0694a8dd489724e82ae54b92455a2b54a2649d2ccad294b72e58b13095b6cb344d8a594dd30ca5494c5a185fd9e17310b3aa94a294b72edba2955a44cbb36c68952ad2dd8b1d0992dd8a3154ae1) (br 134 (k 6 15 0x33d2f1c2bba62a3a5e51ec6af2c77b26215e4baff135dd4f38686a9aa2a3d5c58d869897244d31b894fc1925555c34b03d93267a555b35e9e2a74f50e5ebb0c5709892dcc535c62b869f3f) (k 7 12 0x4cae267b0d1311a62b842fe26a7897a9e992c697a2771534e625632b15c3532b4528a5656265055d5f44cd8aba8eadb2cd3f4ae3a70a743854f9f8b5688b59585a94ad14ae3a6d96e0959faa49f12a5da4adb3455a4fcdb2dd8ab9)))
(br 125
(br 110
(k 6 13 0x4dc2ecb59aaa24d94a4bc9962d3c294812ccab6390d2cd9e5a863d0d514d586434c72cd8b1315e558a5314b3916ad6396a52d2b2bd5731d86ff35c31cb535cbb85a8731)
(br 86
(br 93 (k 5 9 0x131869726388b7fd2c5999ebf116a8a4b3d19e9f9672f) (br 99 (k 6 10 0x9728aaf097a294a67ae425db64fe965f851cfca5b39165a6faff2d24c9454dd672ad664e54b5294f4dd4b67c4c34a7549686a5aba9cada14525462389d55331) (br 103 (k 4 8 0xb944cbf2cc49936b1906436262b966af) (k 6 15 0x3222e90ea928ca5087579469f2549593eab0a94e4f636b6c2753e55a5e899b6c5051a7c952a572b52ccada9a9f96d98966bf0579ed3f25ca5075725a966d1))))
(br 98 (br 111 (k 6 13 0x4dd4b4bc5368ac196686adab1a56af29e3593f43a5eb916354c994167e27cc72ecafa694d60c994154b266874bd4aff2a686899c14bf59a56e12b631ca7528992fc9b4656713) (br 56 (k 6 9 0xa28fa1d499489451f491ad90d70a5c2fd3e4a98e6d9a34d1ae6a45da45fe4bcbfa292b2fdc33f1051dd2b2fdc261a26b3) (k 8 15 0x14a9f9675727eada9a52d0c44eb69fcbc42d2b5bd634b94b2ccb7cbd0b4ad5e32735226d14ae665bd390ea92a5c8b2c67f9f8a1bfd8e7b14a4bcdb44c6f31d2e3851330d66117574e56f2df330db22c863190659a733f2de9cb1cf63f27ea68c331d664cd2b1263f91631ac641a673f09f57916b31666d97e4a9a34d31cf64907d4b8c74ad4a384c358d66256af0b39aa566dccc6b92f3fd5e458ff3f28a25dfec73d94c528c35992f36d131bd2e5bc8b2573325e6d97e59a733f31cf667))) (br 134 (k 7 13 0x32aa89a5452453117e751be47946599459fab698ae42ce8a54cb2d0e629927e186b325d3fa286d27e519d43913e3a902166df2ec9736945720ea4a8e24cc2ca998ad46197242ca91d56a7d18e5c97e2e4c33856617255bfce19fab69d0975c94b2bd865d97e1beb928cbf2ee7e30cbb2d6628d) (br 130 (k 7 15 0x1a2811e499172449324d24a2d1459aa861a45d5496a224b34943f936549ec54a4a8f5c93295112d09945a922b69b41527b23d724c8bf35cb94956a751725992b3456a7d0d734445a6e6abd889a563994f355b4fe27d2b346861724f97c4cd9c5995e5a99e4c9d48b548a74ac51ae4d733dc2a50a36195e5f84b9ed725da3459946254b336ca35c89b544b36397e9d) (k 7 14 0xb330cc74ac54a4a146a95c8ee6797e2fd024592a2eca71b342e8ab1a633f598195725fccc6d5542ae26a2acca597e9f05f9748d5c8cf5c5a1a2a566a1ad312545d99f3d2623fafe565c4ab33c89a8b3532ac18c65599f4342da2b5))))))
(br 127
(br 109 (k 6 14 0x1f50547437e564ad612fd4f999ec568be639768289593663b7c7f2ed8b3f15a176ada2aea296ad50d2aaaa3a31c5494edf2ed8b3115a37c9fa6686a5689a9c9f2ad8a5792b28d43638c56197697) (br 137 (k 7 15 0x52cdf0649d4652556516e4da95ba5c89b50d5a8282ddbe9b2ad8ac70ab6297e568a52973195aa4618c7b4862d2d5718adf31e6230c4dafcc518ab2adca5ac6ab2d5bb0d0d754916638c718ea330eee2dcb535cc530dbb35) (k 7 13 0x12f2873331c29cdf5c88f20ca71ad8a1ac8323c6ea550520ac529699a9d8631d7e37c6f96ec34dcac29cc554a6a6385a95a62d2c29d6a5293156cf45b98a5cc16560f72b5f9aebb2964196b54d334d66eb394b4dd335f86f976c5374ad18ebf959af0b)))
(br 137
(br 99 (k 7 14 0xb92ad8a56a5c2dcab6295a26c629a26fa4cc3bba942fcdfbb8afb38df4ce5eb30b92ad8a8695a3444d8df5448b49956c52b54a449574cc4a95a9ccdd678525e25c4fb78cda6d2b42dbe2659b4acb7aae721a491ae8b3dc4a7aae96dd20a8692b2ccaf132ab6e8991bd5acf0956f95e5f8629badf256cfb394b50d57bf9331c2a1d5eee30aa9d9ede1434c9be61c356754e6f31) (br 109 (k 6 12 0x17221cb722c9986b7c4e55a5fa3aaf0b72a4a72ad8a578af29d9229d86970c32dcad4bddc4b9055789d344990a23a89d594a9af932c54144ec75beb305fa56df4cd8a8e95b31) (br 134 (k 7 12 0x35ca71664bc8f53c59afeaea312b55f26bd8cf4c74a344c3549315c6ba4be7228c8b2b6a79169b42edeaf16555cb35c459d7eb60c5afdb4b6923a96e8b5b14b551662bbd2cb4851ae45bb16b62d6624ac4da16b93459e4c47d2a2af31462adcb56e94b256a5cdd7718a5c96e70d5c45b16adcbd66df) (br 149 (k 6 14 0x4f54b5dc4c6969ed5d4f10bafaee4ccdf2cd5155d4bb3905bc977ced845ca96abaeeafe2c62e9699a9eab0b3224cf375be61a9ebda7a2ccddab8a7aeea937e665de97370bf18ab32d4c36fa9753) (br 104 (br 169 (k 3 3 0x216df2ef4b) (k 7 15 0x2db4b56d2f50d3d0c559ad34514b2ad0b216cfc996f6bca5cddba50d6f51539ad98b57d9b56d0bb4899ae50b62d614deef671be2af65646964496f2ef4b4ccdfb3e3c9ba9f8528a9e87b5ad3755d6da596f55d0b2ef4b28ecf7b152bb97e979beb7a722cf6f57d33a197d5dcb9514b3aef6fa586eaef6750cc5a794b9bcd428d1d37c8d2dcad5c8b52553b5d)) (k 6 13 0x51d2c529725b98adf2965bc975754b57851d6ca537666375be296af28c5fcccdf54c6fcbd375994525c56a9499a5e9bacd17352960df97ace2f8daa7d6c56a24629aea52be97a6eb316a56b3e6aa9))))))
(br 107 (k 2 2 0x167176bf) (br 112 (k 5 10 0xb34dc9ba6c4fcc759d9c7927e8698ea34ac4955a2ec5993ec72bd254ccdf6296abf) (br 142 (k 6 10 0xa5a6b3727eae9419a93f57723431a2638c75157d62d662a56f52e6f671a25498e4194bc18af31d5d2ed6659e66bf4ac5f859a6f355155a4692b4dd8adb) (br 177 (k 4 6 0xa5d0d67316a69b6a9acf2b) (br 182 (k 4 6 0x50c2fd8a56899324ad6e94b31) (k 7 15 0x2fe2c2cccf2ed5a469ba62a1c730bf152a336e7e6393f57553a59be9b12b2cece51931a5a946394386aba435b6959474dc9ad0e8aaf26e5997e23cbf37ca1a6e8a2fc9b4afa2de92b5155e5053337c9b9665fa564dcc766494dfd48b326c99afd2bcf85a94b31ca8a95bcbb37c3d912bfc5ae4ad95d36cae9be9fa6d2b15d4ca6692a466216656d152b5294526295c9486a6a95ad4d137d7377))))))))))
(br 156
(br 130 (k 8 15 0x53d4355c45cb331e27192eca6a32db4fc0dda5c5e265d9176dcdc7093da29594dd45a19170bf8bacc55a96c716662b6e273316914acf07d86b755b89976a5cbc26ea9d8d8652d5736e9e70833d8eacaba9eab6aba970d2af3719763a975389cac2acd7a7a8670a2663a8a2c654a268929b4f4f5859b8a7c5d5f56d5351d434fe3226b139993528b0d4fe5e4349923cbf14d576b2b92c62faceacb0ca9b8656fb18e89a869b8b931cbb2fdb618e5d95e5bae48f17661a9cdd2fe5636cbf374c79993f374c74ce5eff) (br 110 (k 7 13 0x45d334bcff13743a7a35e5e7fa6630e3e98bec0b786cbd3d2fd86436621865acf52f2fdff2b1a2958b6aac2b556c74acb333ca5a9eb7c5e6a594b54d46196b1733ebaaa82dceb7525f554d42748d5796e31caf55b14d10751142d1f70298ab2545434c532b586c4c68aba2a75d55626989af23) (br 98 (k 7 14 0x15e295954e8faa92266d8b4d9df6a98b38bb4446e14635456f53a1c25d1055a2dea2d06da0bbc4d66708baad23585becd42748d9ad548ba628f95285861b6d4b5566b4d25685a3e47d2bad91350cfb42d374aed21874750c85cdd2f4ac6dc5e624c42fd1b2ba68fb0bf98a570b9f8af18698da4bee959128a3a932b559c3523) (br 82 (k 3 6 0x33a32986449029d) (k 8 15 0x2fcb31b425cb38fa5f4534a5ca15352269f8b330c5fc4e3f5518e9f96e5f994689722ed2f2bd3716e5ccc68a12f453a895a8e85a3f4d56d3f9a86bc7d13aaa345490a3288bc4cda4fcb34e89fae51a23e9a8b333e5e98c4cbb15f97859a7f2f9a94398bec899fe6b857ae4d72ce629ac2c978af266262ed3f5fcae1a56cb3614cf26a297352dd3189a862c7314d6170da2a46b52628b85ba16510f457a3465a2b2a2357d9a99523f856342e6f2a0cd495a6b5d5945d8cf9ad156aad25e57e6232a46ad6573d)))))
(br 153
(br 110
(br 154 (br 142 (k 4 5 0x3456f2e2afb1c8594661abeff) (br 107 (k 3 6 0x899768fa54b311f17) (k 7 15 0x6483150264a748d2b6da18eaf2a8bf2dcb32b55d348288d6c758462dbd4a31cb3315231354c54d4d8f91fb784ba248bdecb58996fa7b0c3ecaf50d8e52d056296e5f986858c518ac74acb694ad189847b0cbf44ca33ee3e52cd13ee5eff))) (k 8 14 0x654566562553a4c50aa5b144ad3f54c6bd455f05fcadfe6bc2d2b752a229e85a55d1bae144adfe61b44655194a9192deea226b734a8d52951294b75acf4a8a3235c952470a35c6bc643a8ca68992b7ba9315450b5ad7445cd131d2f4ad4f618aea573d11963aba9bd04a7abb51898a198a899f69ecad532267db453f7fc142b442ecea53158e10b5298ac759815f1362b1c4f627371164fbfe56565415342dc554654b75216a0ad5a31d))
(br 130
(br 89 (k 7 14 0x314b729a9b94d50d5d2deb29eadac313a3e96a47d3512a9e93b192dd722a4b75289d2a55f451128c97e9f88ca756d1f45d916adcf62ee12faa2a7b2f11f70cac232a6a5eb92968a26ec52e4bf70bec464bf2252b4e88fae55131c3edf545ae8c55f5451f6da4bd5f2bf776167b13) (br 95 (k 5 8 0x4f47fd45751594eada46a7a8907b9595161d752763e8bd34a79c33f) (k 8 15 0x54b84af256ff1524c94ac317689adc52ad42753d27b1727b2b31d2ec282bd756d4f72b49517a68bad345daeb5b4493d1f454a2ea2d35751f69d528465f65d9fe8ba5692d748bd353d9fae4578af172c77d9465dc5cd6e262e4af3fdb64d51929aa50b74b94645a3586d12329fad2aca4a14aadad2ac96956e82929b47db68274c37fcac5cb6c7faec7f92b70972fb04ee0559506562bda3a50c3959766d891254e17dda55149517a68ada4aaca75691f4302a8cd5533463e8bd36fac5)))
(br 98
(br 142 (k 7 14 0x262db4d53f18e9a976a582acbe5fcfc6197255a7e4eacd316dc7cb4a7f2f03a95698b6cbf7fcac5994553d4d5f843b46b225d312cdb661caf4d6970b09ad16b6159505b6974aed2282d12a32b37aadb0b3559856e8ad14ad35528db98c4c6d8c2d6525535519f9a323) (br 146 (k 5 9 0x256689936d4fd3528aa7ada9d26aad15936da2be9924aa6b4d) (br 145 (k 0 0 0x0) (br 166 (k 5 7 0xdb5f54b5d45fa866b95952cbf1727fa7edb8fa6345) (k 7 15 0x15b5158571177234a54ff3b816d5bd048acd7e8c9a214519528d146a6a2266db44bb0ba3aaa42eeb5c0ae3356f55b4517e54a6a0ba3aaa4429925acd55b9507fad66b85070d44da5477ac289d59b022a2ded6d8518f691374bcaddead2c2ace8a236637d2325492a689535c41a5a3694c6fa2d51915b369677d9add444cdadeb0a5994abab02282a99a29ad6c52967850db8bddd69a2a636d)))))
(br 142 (br 90 (k 6 9 0x27d0b24685cfc9ea4a8591f4bd0b9facc5c854a9cbf7f8a99bcac15713ada7e518a95993f85a46d1) (br 82 (k 6 12 0xb30a2b908cd153d899fe91a16d1246979fe1195995a68cdd3153d4385cfc2ad5f898c37f91352e1735216a58b93462630ca8c4e7b2b) (k 8 15 0x4fd2b0cad1114550ff9f8ffad9662cf4a2acd4ae9a28ca169581aacc7fd6c7fcfe6a9d08cacd3f5346a9e843a9adb3447fa26adcd55a2ba9fab4d192885cfc56d34aa4fccb45172688e24fe6a4668a2e64a328ff2dcbf38454ae55a7516e15a4bb6cb33468a929f43fd7e21c753857264863966caa575d08ab88e3850752cce1a2aa45c9926d0ff9f96735569ae8505692edb27cd1a284ea8b5b11f6da16afcfe6a8d))) (br 90 (br 154 (k 7 15 0x2747094e458a74ea5c4e89d4bdf44a8de8a2b94ba34176b9385512c2a8d16b6ad08b952b93852f3d176152b93852e6d2ea27ab94ba8b850a895e4eaeab9ada2435d7270a8a928e14953a226b9302e19e95ab312f7d8d78f9fe85cfc2a517302e12de7a4f51aa5) (k 4 8 0xe142c385437da465bcfcd11c2a79872b)) (k 5 10 0x4acd15347d1f695cf4a29195f5595c8ae9b657c2d434fe62232b93246570ab4a294a9d))))))
(br 149 (k 5 12 0x4c442d5f5354b4bec70d25e2fcdb41c74b1cf4b19b67ddcd252626ea3eb3) (br 133 (k 6 11 0x434b5384a50fb52d67314bf86cc4a797e8fb744355d98cd49a9bb19262b3831f06a364ca5d8e3f1d) (k 6 15 0x47d054bc2cca3708c9d155e5c8bb54ca37fab26e8c5414e13763e3766e24ca347d3d4be3214b4528aaf5de4a1525a8b59ac353d494a526add98bed17))))))))))
  · exact (br 86
(br 150
(br 125 (k 6 13 0x1350bb314a95eaca424a1bfe6a938bd4d5c3191a259c8c2b66ecd66693c4c4ba964d4b35dc7c629279a85caf6ca48d3f33d1a4c85959d33ec2752c2c5514b0cd5c30d) (br 137 (br 109 (k 5 9 0x56c4554e68dbc5e9662b763578cf5715e8b22b331925cc3c4ba72549418aa46c7) (k 7 15 0x772fc18d8e6b0876396f6797e3b12c87946474518c72743d9e19e635788aa65414d44ba2b093458e9b4ec18d5e538ee4ed467b15e14a64c545ea5d8e17e68c5523224a531d468b133426de43e6ab3a765aea626b09314d12d61a4d53b4368a1ac689329b22d8e21a84abd57212c79b93ab3191599a2212c92661a931a2869354561e344bd28e4e3449922d8e16fadb426ecd4c745666ab)) (k 7 12 0x63972424e167d671f17eff06b5d86b172bb538bb1ad7e2fd5b2ecc7275164990d31cff18ea4b46a9d3c3fcb95d99e53d8f1f2753643486cd45ea6a63c9d632fadac74424ea9398ae1275672310d2cd773b266a78a5c7d19232974349bc54a1cfdfe0976393b1d91a1edb)))
(br 138
(br 109 (k 7 12 0xb34ad1f11f4dcec9aa823148d529373109b55a8a2ee6e63c7422ec638a6e5988b25c435e9336497e50462a653363c4c998c3aa6a75d92e8798e31cbb51a7eff1662665da34c95066a2ecc7346da0d186c4d0f31ebe918afa83134ee32af) (k 8 15 0x49e1a5497a52d4c8ea8cb311d4263e7f98e5f91f22eab31d912a69ac9d0f59ccc24d5331c8698ec8ace2e4c61e4ed1d26d572b0c715ebf13f4d8d64354e5faedfe14e5f93650cd541466122ec62b1e3a938295618cb1c56d3763cd591055d4b5c6b6c92866ac8c35270a9644c549d8f1d59c8cad9429d90f132265a2a09414d612c721e84946a71633250f958c963abd362bca33d8629a2af21a5a9a2a30871c4639a8bd21a8718cbd98aa0a6536c72fd162a50d19e86b452616ac92f51d1353450d579353450d51867cd47118d193158e998fc86e4463aa686c3d662cd0f28d332f4c70b53161e9998e8b1a286c2557130c526c68a8cbb10e4aafc5fa3e8a2ecbfa9ac2344c528cbf23e6e4d42f51a872949b1352f54ac555864c4c648bd2366b0908d9acc61a226a796d98dd45b536504a19ac258f03))
(br 142
(br 147 (k 5 8 0x48cab4ec2ed3b2ad7f0350c5fa3c56d7b4d66650e06276464f55151722b3) (br 132 (k 6 12 0x2cd77173fc7f9724d569535492d61a2ecbf639a24349ab1c9d59c8d3b13553ae631d354d8a2cfe8659d6627e59cd57f03) (br 159 (k 5 10 0xbf5cd231369597e2be9adcd69a29454e89aa9c990fab53461a4d49b5cc0cff) (k 8 15 0x55c5cbd29ec713a5597a45d7b59d8e64d5b9aacc5c98ea294f4ee3edb0bed44a95bd81ad8c72adba31ed3131456d889ae6bcd6d819abfc2cd8e5a5727fc8c6e859b3cdb2f4c52fd1e344599a287314a53845aa6c52af55653c6dc4c628fe7d156871a29b6394953455e6aafa869ea9b752639929a5aa7aa4da4a4ad2a6d2c5997957e9a67d161a21535514b51355d55198a46b49e57227aa4c8c5458a4295fa2d353b03))))
(br 134
(br 156 (k 5 11 0x16a50a8a5c87da074d56d3f468d33513f9ad6462aeaa2a9a9929a3a90a4fe6abd) (br 132 (k 7 13 0x11a3c93abad35494c45349958549386ea7521417a5bd923f1923cafaa750cd2a9257a364687a2e2b6af95ba1aa69eab3632a6a4c9e2735085899f681d146866244881937355153d648bacd56951561524ea56532b5) (br 143 (k 0 0 0x0) (br 147 (k 6 11 0x192c6b03656948bb148bd244cad42f4a7b24e15a6ca428c95acf4276b37d969ac859bed0370d14899132ed4b3ec68c8c7e3ed3f5159946a1f35) (k 7 15 0x15789cc41234f54e6a70c8d612473d22667d2458dc29dd3464ac2a6a93691929d8c9988559774970ac2ac868a2ebd3267a58c6d917b1cc4a9a86a4c8cb355e6a13b81a9d17a6c3c386565ca7645cb53456b87d2c919669d8b1b84b94ee073f0c933dc25c89b2d54f4d62745)))))
(br 98 (br 166 (k 4 8 0x3fd31059cd4e18fa729f89aa94a93460745) (k 6 15 0x4e527344a92631f19295a326da8681a1e938529c3174ac21c9b2d4e15598e7fc3d2747e622de4ec4ce13fc89a333952c7da7327ad8fb3fd274667e14a5eb1d372758d4e64735)) (br 94 (br 154 (br 143 (k 3 5 0x7f94a7097333) (k 7 15 0x1034cc9899e18e55d6e669cc4c8195b4c627093fc2ac9b23e26999f65dc9d2b085694dd606669fa731914349e066d90933cdd89c3c84a1e899094e5755c8a7cc54363c8c44d03b7ac2938e149d5649caeb32121bb032be2695a32aba9737)) (k 7 14 0x2639522621f4d55ac24652763a6e7f881e34a54e448d8e7fe94232951974a251fe84844c647f52a172b3d32a1558d03f9a441264b92a8daa59e8eb7d09ca14b09567fe967b6d2627f90310a95ce53f45c504c938627092127fc3e7b75063a62579ff0f2328793268a2f3921e57ac7274fe7b65)) (br 110 (k 7 15 0x46549a69592145997642d3571ca94d505a2324a4d34d1be8d1b6a945290a6488ca94993fc8cd24d12a69b751a54e4d15d48552a826490fa6d94b52069d95e40e2695a7245cd152612425398f91793d147f92649cffb68d29884da8687b1ca2aed4a40d2743d922ecc93451b35) (k 6 11 0x15eb9156d12fc40c91ccd722f93621cab7f95e8d17e8488fa46b944d09469fe5d0cf2fcb3438b355b849f91e9b93ac9))))))))
(br 81
(br 129
(br 138 (k 7 13 0x16d3448e8a59a8a72cdc2192b5296da8b0c97089a93645a9c672fcd15e8acded1d4c48ecd49adb4796e94b7526eb0aa62cd4f349a229d372e69baccbf9a8b52051d16b35346da1375e99e5d986a71614357ab3295c3091365b4abb397f3f) (br 110 (k 7 15 0x2d5652946492754454a4f45a0a629c97a137412948d2a2bd9e8bd1ec6193a5aaac5ebec9b9ac4d4d24e9c97a27f279aa9b0d085295556259226ca92347555454aa2a5a688498654dd452d35555e87da6ea2b0d3118699c9e6b211379aaa22a7519884ebed4f176bf938a8d3613231361d45517e852d4baa7f554d61a6844f3468a2fd6744d8e2fd4344d571d) (br 134 (k 7 13 0xc924433cab550cf409326519e55d4b4fe4630ca92e64261c4ccfcc34264e951394092252d3f485450f52a7517211755172329d4955e9f4708754fc32a6b0922d7a85142689351d5bd1a250a1545848f233d162fe7e8d1562cc8d8e8cf2fc8d3a93126a98c253f22d7a2fcbd4c8a72249516653a6cc364ad44aa6a5ece152d2117f27918bf9f8aa96abd265669d) (br 142 (k 5 9 0xab0d1a28b317f3f4257255ad48d27e14f4da96bf91a2609baa96abd59a744d864aa52726d66a5) (br 162 (k 0 0 0x0) (br 166 (k 3 4 0x9d31c9ac5d21) (br 170 (k 5 15 0x1614f5412669e9ca63515d646bd15991a753f0999329fc8d7b2715122d7a5293b21) (k 6 11 0x988f64b8b9585662fcb367a7ebd17aa50a8c8c24a766722d3f5ea4e27e67b4a145669baf61208b98af5bd5a6273d05e96652cd470ab375919235d67e9d))))))))
(br 109
(br 138 (k 4 6 0x1372347c3fece8b8bb8fa9c8fa2eb3) (k 7 15 0x23cb30d1478a95994d4ed36a5234528a7c8eea48d1747cb34fcff4c66a48d39464ff45eca235193243e92b2da692d29eaca63233fc919669da631faa9239e9234dc99a131f262ff8eaf429663ac7435b6ca29663ac7432156dba853c8cb355cff3ee6a192b1c8cb3968974d52d2cd31a2891a62bd24698a36424d6730d))
(br 125
(br 110 (k 7 14 0x1665796a1dd862b2a5688812ad375ec842753790c8c59485292b55554528b3593a722ea54af4c99089aaf5714ec5e9d45a9529996c342cca2a4ebb90a7299c144b539869515d5454b5399ac4c68a6b1f) (br 130 (k 6 11 0x15b2cd1927e2c29ccfcbeda55b86c9c4cd3943527ad90db4c4c9f859a6459abe4f170adcce6a8bc7c2e493afcbd9f91217b3f4b94d528af49d6721) (br 134 (k 7 15 0x135386475726b3f5154b0c9192995a85e91a70e56b227ad2a548d1d6ca42949aa8af56c50cfca3976b39a85a97a712ca992166225d315a68b27045af662286bd9f9662ab23144894c454acd9212a9b27f43a6c845856a5d561625695f57a2d228af6ca4fd5b46965254b55f532312b2a6abd235c32d11a0eb3f25cb39aa9b39) (br 150 (k 5 10 0x16652ae255cd49938491a3e525658c8a55a523536f6346ce47d235366a2774d48e424667ebd) (br 162 (k 0 0 0x0) (br 166 (k 4 8 0x4d54b0ff546aea59772147c8fa7b33) (k 6 15 0x5256745d3f119a4a7e98c2498a7e13349dfe5ca6f232c29bd6c465ff3f2969fcc57a1613fd7b3f1febe973312c2b3b69094c53f9e893a73231ff3f22449d4b5eacd3a11e4a9a24daf53d2354b35)))))))
(br 137
(br 147
(br 77 (k 6 13 0xa51a2cd95c12a4696ac94161a1535fa8659c34735457a43475545710fca121abf6395168a642e4cf3190d599356395168abc14b2d545554f57a8685aafcd14b73749) (br 85 (k 6 14 0x10d524266b18fc739aa1aa4b1c4cd4c68e3c4ea1a5ec5c23d0e4e89da394ac7f2c15b999dcc79aa2e86857a9dac2f4bf264d1a98d12fd8f8b) (br 61 (k 6 11 0x10d5f8eb7b63c15e1a771724e95b86acc59942a8aa41dd19599ba5faa2bd21a5eb36436b7170b586a8a4e94a2fd7b49) (br 37 (k 4 6 0x68e2c86923494cc525866798e33d666b) (k 7 15 0xaf4cd6663cd50d18f4920b17292b7d4c43549639058b87735d576ddaf5fc9aa932359aa617a9922eaf0d79aa2f33b59ac9997f5ceb7cb14963aa68b8bd2e4d79b1ae4782c9a29998f3543463a1b492124c9a353ade2c4eafa4548ba6a2ce937dad89c93961d6f2654d574654f272a4d6cea274b361d437b)))))
(br 153 (k 7 13 0x2ac8b1055651d2f6e28ab44aa91617a639669712d5cac263aa49eab2aadbcb0ce6b623b474f545564cdd3c584ab31ca19ea9e9cd6e2a20a2bd7a6b1fe7b272338a51d551968c75793aab6ecd418f05ad8275665fd6d7a0d1ceaea9cc16d3490b7cd49eaa2a0c151dad89d234a2c76d317) (br 132 (k 6 12 0x5d66aa29ba9ea15573262ac9bb1a5c86867af66b811195e8bd3861a625a15d66a14b3568c54c0a2aaf096d6cab4bb021377b5b5194d62ac7) (br 138 (k 7 13 0x2c2b3a7aacab7354642f5165ad9b56d6653d6b29ebdc78a0a9f35b8ace2d4b32848b62caba981248b2c94f3513653db51968d8c5e9a2344a74dab645dec4ed7a5b4a93861a4dca915340a6c91c35a3572b6b588fa6d5bbd9562f5161aeae1d48b59d6f2fb9f55e5a4d55ec7) (k 8 15 0x16722cadd5d9f61d3b31c548e64d5671170d1925f9a26115673b195eabe94a9a76545a959d3b6e86897ebade49958463b1ea9daeb6584b0d555350d3d918d1586d36f116c7ace53e1a149556eac49336f57af653d49346af930b333ca59aa7a6e93586a0a2ac5e8adad566539173526a9eb4455ab76717b82ab233cdd9aadb0d26317b194941517436ae2f43466add1530d63ce4c9993b796f5798e0dd9ad8d6d152c79c886a72ddaba6345)))))
(br 145
(br 90 (k 7 15 0x109474b94dc9d9a89e93b3550eceb31374566aa927298a7a22a84d4c9d3fd379a8a9a9c3dafcb3b3af484acaaaa7a8ea6f4923a1ae84a4f613fe2b3f1716b4874e97a2e65a4d4bd4b5ba22cbf26c7fa6f4f8e94f4de2b21212a7a625f64e22cbd1432f64e81236b210b274263a49d9233b094fd154b493a7e8aa5b890c92f6129fdd484a2a8522a96d866b0d23a425399b8bd2351d86972d1) (br 134 (k 7 13 0xff2e54335c33e6b4f264c926ae10b94a90a54d574b4a7d2e6a2969aa548570898a5a64f4a9ad2cc7a1c2450ce14d6133f27a254dd15ebd2e2a13466a4f44a9ba44cd4d1c48a126450a54751f48517ebd708bcb8442a6b4f54c544def629e9521555a1c84b987e8498631d8fa78b9ad95521509596861769912ac92e49d6b94322a2f66b09599a327) (br 138 (k 6 12 0xc73fcb7cdc9f9a33d5f47d1932d23a288ea64932dd12a459529fa343850949ca7a1293d4caca4f7d24e8edbd0242519384af9b91f26c45936bf7f89b23ebf63af4102e126b1d49d663fdaea5) (br 110 (k 6 11 0x13949c2cd4353cbf639fe7b2429fa5a9c92784a6ccb91da1a9e8fd2c4b5394c5274258ea993a9bd6c4851f426a62cd4329e9b2fd8e4266ebb) (br 94 (br 158 (k 2 3 0x1274e52d) (k 7 15 0x5cc24d1a0a324cd3f49d2d388a19672147ec24cd8d4291f5267335166b197e54a9e7084aa9c9b9723550d31212b32631f9add457a969fa4ea4831d330996a728cd942c23473adb90a9cc84a78b259ab7335251f9ad541774384aaaa79c253cd14ccb32fb092929cc651f9ad34688855c8a7a32a72cebf7f98e4866f1d)) (k 5 10 0xc32e4c72cc4ca9a9ab4426c5d6395e5c8b3a3ec72e5666ba6ea514a8d))))))
(br 89 (k 7 12 0x13d2fd1950c45612b5a822e573bfa86679ae374855fc9c8a9214d549b988aa0b352ab5352591ad9214f5495168618ea2c754d254adaea9f93f9aa9a8eaf426b27ada870515331eb6b9acf158bccc4553226d0986a924563a5c88497245ab76317645a968713ad72323751d54cee671f) (br 153 (br 147 (k 5 7 0xdd53c6eaec8a8a96eb5d4306b1bad7ad94ba78dda1a768f) (k 7 15 0x55cafadace5da7ebf29c476b6a6a7e56d732ee2ad712a56d215a97a2d4a129cd74b89a8df054769a1dc46a3c3bb5d4a11a9cd449cad7354644794e63d0dba14153d5331eb6b5cd445a5aa92a663c662a1155a90a529ba4aa9b3514a849732122b171ba5c97ec70ee53af5771f0e23191a6b8a75485edecc7526e629cbf4fc5492ad75da86ff)) (k 7 13 0xb3a3b1f23f53524a94fc58d212567ea9ab6a18a95ad416bc9c414a5254d654a871709fbfd1753936bd10d45963a9ace1c28c9ac566c6a5dcc6bd6e2e9694b4ecbb4c44ba6252c24c721a31d536e99e5151d84c7c3b90d53ca69dc63a59763758ea9cb6861bd535fc8a9ba67ab6bf23c8ea92d7156b594fa58dd294cf9dac209238d243199e63c74994d91d265313b8dd6bd0e4e47d1949dfec3))))))))
(br 66
(br 76
(br 109 (k 5 7 0x9b2a56d234918a92362abd1fe89b1450dfe89a130d) (br 89 (k 7 14 0xd131c5daae9fa863390d8185d9a30d87895c3c33aed03399563750d4151d63a6c1cc436e93a5aa1a18e5fc4e0a4844ec0c5fcce3aa91564e96a595055c509868c72763a2f42f90ebb2266bb3c3bafea8b1c9d3991d17a8e93a731284e95663cf5454844ec750d416864151587c9c4ed364364e436262ad0d49d512763ac5) (br 125 (k 6 12 0x539575953446b3c9d19e46ad4d12b298aaa4cd279e88da6af4536429c890a833f25e8aaab145358a6897a64b744fd4d5d96a5e9a305) (br 85 (br 93 (k 2 3 0x99b5ca7) (br 90 (k 0 0 0x0) (br 103 (k 0 0 0x0) (k 5 15 0x1a41ba4a98b5963c8151e0687a6c899cc2a60691294d71424d88ac4d7e998bf27606c7)))) (k 7 14 0x9b07f2f49134536a733cb510d514c7204c924d36bf09b5fa2c2566b509124a90d2d5050bd288bec54d886ad43861a8eb15050ff4588a369528d5f8386068bd5c9717a4092a5554443606a1a66919ff3f17a4ac244a91a795388ba9f5350c4f61a8ec8d336baec1035e9a29b33c974cd4e13703275335f9ae294731e49d6391713)))))
(k 8 15 0x43c8b2424c61e2767331c52a128b43c23b175ed534d4c7ad97f2799acc99a1e1415998f0f958e69d8d61f481295160934254187a4eb333cc74d993125a9285511e45a94e5ea130f22c5eccd571318e5f82a54b3b4ad66102bf31d360b329d7a679425fc245398b5112a790c2675583857a62a9cab14a70b3c55afd170321a2ccab4b8fe227355554d514a69c30d3760615f5e992b317aab262adafe4e4d5695354524305192dd99bec4b8549565392eadaf512344c73254a344a529e2a31515434999cc4da5d66db))
(br 61
(br 76
(br 99
(k 6 9 0x819b69b47c26d866da3cbb13a529279997618b6710e7747e460ee23d0d7f18b67818954845195acc2552b599765e9b6bf)
(br 127
(k 6 15 0xbf2ec8b09513c7722d861f6af49d7e17f2762831c8c8b5dc345fa1e48d77670d726e469d9317dc845dcfc48d6390a7e87cac2a5864d9ae5395e5fb444c53f44d156285f9768d254c550e1adb)
(br 85
(k 7 12 0x619a25f9769517e5992add176b521abeadaa69bac50dd2ed6a0ca2d1349fcb4dd6286eb14b54153a315051352d3752a810d7628da4e8c335caf5a92a2d4c512a26d6a62d6457d35051cd1c2549d1ae5dad4c5456b2455053169a1509d3752d628c529d666b95e5a84eb149b68976a5)
(br 134
(br 109 (k 4 10 0x50e46989951517e5dd14751769527459936c5) (br 93 (k 6 12 0x24e8f9c229d8ab31cc3594e384c559ab627a3ea7c8cc312347d174fd4e28b0945d67431c32b14e4256703) (br 129 (k 5 11 0x2a4a10c5344ae21c36498d6b326c970e1599a250b3c3590e4a8f2a7) (k 8 15 0x17a5fc9ca9384c515e8b8508ef439394b5cca19a254a96b335e1ec30a18e7271af0f61a4c8fa2c618fe9b057d2c974e4a6a7a9cc3d872b02bd4b40d6493a1e8fdf493dacc961cec5994e6b8829929e99e9b2355e3f9261529cc3d864592e0eea19362249b3990987acc9718a5fa0a9309d43ca1426f64d83bb5b0e4f1312d2de4bc85395788babc8ba5853acc6350d239f8a9284af2fc2da9630cc506d4739ace4efb))))
(br 78 (k 5 10 0xd10d161af4a91aeaf226a7112958829c482c9d7aa29a262acc6297a4b91d2cd4f0318adb) (br 162 (k 7 15 0x40c4a9a3154c4cf15edd1166de2c6d9a25492a45a3c45936819665d9b61f1ba18b0322caf478b42a5866b94e6797e579663b27a96a3a5aa0a325ba6d924459524d96681976572568ba065853d26c28cad662ecc6459b67303eace3a9e92a8296a15e7d2e2acc762a6790349dba81) (br 71 (br 190 (k 5 11 0x45d1f43c8fa1f3322c9326c90a2efb2628e91d8bc4c4d9a2b0c0c2a62a9698adb) (br 197 (k 5 10 0x22e8fb0c8b24c9b22efb11d8bc4d2b11a4a98adb) (k 7 15 0x4cc9ed0c9b22efb19e98a2f131a24d99e53c0c8aa5a62b6cad95b96aaad0a9a26cbf3462a24f156288ac5cfb44d036e92b4860b611f68993d346066d92d68489a06dd534c541462c56c3c30d14862a679ba50c9b3ed1319f0336edfb515b4eca532586459264d9177d9054751789a564f51d819154b4c56de9c8fa2e2ce66459264d9177d90547517456269584f819154b5b799))) (k 6 11 0x1278aaf49512796b1496ad44a852af56b3d12d43e7e95a268ac1454a2e95a06279a28aaaa82a5add))))))))
(br 129
(k 7 15 0x4a9663753a1f695d34354e51552b0ca908e94add2cd8653ad429cdd3456a2d49125566cf19e2d4912a4aa29cab2949b136b384868a7a9adbd61a88a7244d14588ed353abd06b4ad1361889b0d366d88b67d2b3456f5854e22d66c51a22949d2f4c5ba93d2776233c9233d69c4a72b0ae4529525cace9589b4ad66c7)
(br 125
(k 6 11 0x1132568ca5a4661290abc8b186679525c92d5eb06242b336d2b14d9cc5d5e425174b0d72acbf8b8ab2fcc63b85724c7359c9c26aaad6d3d5ea0a90ad2a69bb33)
(br 109 (k 6 15 0x5f8b330ce622c93278b7331fc529424d9a264952226a73449b5ea5c4cd151392a6b64ba2a98c4d2b5e9174e917528a57fabc5495e3157b1cd365fb1c5ea2b0f) (br 137 (br 149 (k 3 3 0xaf5449aa2b0f) (br 139 (k 5 7 0x1319cabc66d5e399614bccc16d3333d56598af2ad8727) (br 134 (k 5 8 0x3364e6f622ca7b1abc3b9665597b2bc7f2ad6b61c9c4dac230e7b0f) (br 179 (k 4 9 0x45af4a924c2bc8b43d578cacc775854f) (k 7 15 0x3794e54ded8f1dc54a2c2b73564d714ed7b26d5e14eaf426c6ab833ce735939356dca92bd632fcc555d162e61eb312743d663b9612633d5fc7745855936af22f1e2bccf43d1515eb322c9bbd88a99e491564e9c46ed86e2bd))))) (br 153 (k 7 15 0x12ea5b6f432fc586b69dc7cff49c8b9cc5c95ec714da1c3c2a686ad8562d98e2b6a5c253b8789ad6cbf9396f67cc716e3eb315b5994e18a8ca94a12fcb533e63ace3e879fe8b1662d94e5facea78e62ce1e7fa4c3bace8b95e7fa4e26ab1c7d473fd1687887a2d66ab) (k 7 14 0x10f0af5aca6decbdc5e1e6386e94a67ded6b938a19170f0cfa18976bc9d1f9d82bcc75264f43ad8af43d2722e93a1e243175794f1b4e621257a5a87b454f2790f63867a5cef43a5857af7152968b55cc722a9c98f1f3fc2f69a98868c356131e2b0f95b0c1ce4e2798e458a3b06539265798f4387a3e1270f47e56b3)))))))
(br 56
(br 76
(br 130 (k 6 12 0xbf18e8f8dea3a56b30912bd0f599ae8b24c9b099a4eb325eb617b39545ba2f4d14ae2b130b33758a578b35f8dd5ebec1cc935992e6e887afe3ba7a7ddf69a53489375fec3) (br 110 (br 85 (k 6 13 0x1514b5094c45a98a4e8b513ac531e1a435550e8b50948a24f152d4da31caf4a9a3591fe22b75676b37128e499093322e923274e515acd94869526292b4d) (k 7 15 0xbd284b52fc45d6a959365093ac309d61c0c5a98a6497a54bec2d6a24d8c76285a98a8ad853d1dc9b4ace618ac712a5a98a9183a368ba549cc9d129612773d34481a6d2ba18b0cec5b4f4d11dc5aa6d2b87acc5358e4e98a6194212a8a98b0f5997e93)) (br 98 (k 7 14 0x297315853f49d5927e59c845955191ab69f9034fe631d0b3acce42077524246e949d4e61b4d1034fe9644cde8fd54122bd91a3a709213851d43e9a27693d84d12fd662fcdb9fcb495a968f98e31cd12a4b3a6895e3486a436131e7e98d142cd769da562ccbf31d164985998ee124d1d81a266d834b855715) (br 78 (k 5 10 0xac9c2a68cb0d29b2d11f53586498bf599571d0b38e9c27527f45166167236197eb5) (br 94 (k 7 14 0x2b6a6a7e91c345c539cab12a6cb49bc746f58d4e491e961a27ea79e93f969948ea5a44cb6c351d4b6ab7521a81a7e968814dc1ad3661a2693c352d4756649d3924f1d4b5ae4b48d5fad452d3f40d27ac8d23ea625d5a5234c92d4559ea9a167951f48996a543257b166b54d91a176819b6a7549132ee4f15) (k 7 15 0x6d1a3451d45dc540dae12a5664d97e2ec4ae8a9b956b326c90a2e9fb5c9b9febf8e91a1c28eacd3f4865a28450b0c8923caf2ac98a465dacc8ea4689b5ccf0cddf51d1d415599aec986ad47d189ac9c2384a9a694d5f4ba284e13e8c946849d5e3fb0ca919e458f250acc1b4f23291a30d09a18a193952bb08b5989b49d7651552c909b4ad66c7868b0c24a95154d9688d2b23688ad6595be91b0d4b56a95))))))
(br 109 (k 6 13 0x22a5494e4d9662ccaa2ccea32af4a10b35ea544b94255966c517a4a92686a3a0e6bd475664b865155129d) (br 125 (k 6 13 0x813245d4f49899e8d9a9c2b526aa6cb46196a9d206579315a64e49e7a998b35a54d96af46195e6b99e4692d4cc96a667fabd7a64b7455c59c9d8656cdd5e8b356d4d5f99f05) (br 129 (k 6 10 0x3149d0875a93a750c35a8fa6292a811425aa3422d566396a539522d4c72acb34d93abd13a508ab1ccc32cd8a6399ee1) (k 8 15 0x10f54c9322e8493b2acbf93a3e475454ed2143e56b30af2d4a129cd615f4b31c97ad8762123ca5c4b99c5e9fc358feaf5587f31d3628659aac578c54b98f5b0ec449663feb68b14335d1f6e8ab449ae6620559324326861375b1cd665f9af27192539670f0c94b89e25ce63fc7e764848ca42af55cc712e5987fb14bd98c3e56c30960a715d5e48af4cf2d90f31cc3958a129cd62f48733ce616ac931505274bd272448a1274d73152e30b0d1617eb51665097e5eb0d094d92b4752630d0902b61c9d0f1526297aa4ccd5713)))))
(br 51
(br 76
(br 109
(k 5 9 0x2fcd12cc5f967151565d9670d22e95a3e8985d1febd5b45e8ee7d2362a43d13968b32ee1ac5)
(br 93
(k 7 14 0x8b40cd69b045a7e9bcb54513f32a8a5a8f24ac35054dbec4d92e2f85f8f88ba1b4d22f3f7db1413662953214251749df653c8b98d4330e764fe664f4939c30d91b5c82a2a4f491a4f15a991d2c29e9f68ba5673a28fb48d0350e6e2469ea067da6d6d2467d96da1895c8c9ca93841e48b4d90ec5869053158eb30a924e9586a3a828630cc4314d330e140a6eb31fd6a24e8eacd8abf)
(br 89
(br 135 (k 6 13 0x48d1310c6b24e1a6391e9b28689aac2ae6644c6b22c9b91d6c154d6558c65498a56d373b1263599f2b) (br 161 (k 6 15 0x4cd3f31c21b274feb66b24e4b98e9f8c581aac30c572ac5f938e690a3e9195e9fa069b0cf93a2681ced2b) (br 31 (k 6 12 0x1051d49d2d49515e99a0a52a3a4e8bf5ab847da562d9546317e688c33bb1457864c4c6330c8ea1a6ec8d8e10d47819569b) (br 18 (k 5 8 0x374732ac93a0640cc72ace69b24e6398c8fa261dd614ace6c512d40b82cca923692ae1) (br 5 (k 5 8 0x2d4638ee959cc5798e81a6c6320a8e96ae12067d8eec5) (br 57 (k 6 15 0x384c51f72717a82a2a148fa6e91562d847d8fbb08565851655e5c49e76359562f0b5275c2318c754cf417afb1399e3589d558c6771c231a2491a76a98af899168192340d8e9b306a385e35a3f2b) (k 6 11 0x103095415ba5aaa47d98e81a26c511348d8e2a55e314bd81a6c374c54b4c9ab27093d64c35f63ec5b9d8d63746292b0d4d83c8e5412455727)))))))
(br 85 (k 7 14 0xdd2749b93f9592145df689a3e40c952a47f4db143758689b5c4693a22b6126d1f62b44af1ba9593343d2b2573f629364aad4375865ab3c09d61923034cd3f2e93f4ae8e33d027fafc4a877628411e4954d97ec7) (br 129 (k 5 12 0x1f645b14554252726d4a26d52c308b18c9523d524d942bf1362856b16d26c7) (k 7 15 0x11393a1e578af434bf18cbd2a67624e579aeb6638bf1ae5644cbf2db0c2fca1424c761a2c629425f96a234b53255e2a4792447f1ae8b14a5eb1d869b15e4d85a98a6894a50952c32629b1864dabcbf938939f89726cbf45a66fb))))))
(br 156
(k 7 13 0x15b53c2cc8b9a9356390531e924ee2e08badcd55986c4c3070f618c733d2622c9747d0f598bd8b64595ea8c3d572b166526273318a9a91a4e89bc552745d0f5e9134ddba256bd18645cd61b030b3578fe4149aab30d939163766681bec2358a4e92b47d7a22ebd2061adb)
(br 166
(k 7 12 0x47c21f5b5997e9b863cce3edb1430971ce87179998e50d3336e1ec322e7f88a92ec35061f2b1569d9b614543d4ac3506561bac3186d12a4bd0e161b3c4db1e9e4250d4ae6e4ad15424aca766dc757f0325a3f9164352b45e0611a57992bd41666fb)
(br 176
(br 36 (k 6 11 0x4b5412de93cd50526a86a0a890ab999274851755d337d8ab898bd81b7444d3b9398e81b3c2cd8a5e936549134ad6b15) (br 46 (k 6 14 0x7da5705434b79524ce4f5b20a86e845998e399524311335e4e5f18a6d863314a9385663edae9717a25e0a8940c9398e81b3c7d9262a47f55a06dd29e59a26958bd6da0715) (k 8 15 0x17a93cd496b2aaaa8b6912bb4c14c543462a0ab4a1ba113b6190d898b32bd337da06dd1134ee4e63a06cf17e59a3e899b643e5681c548292d4d50d416b625c732a5272f8db4494141486a6a82d6d664153526b0dd0a0631d03678fb266ab24d036e9bf43c8b1d62a35186959f66d93509e93af50559887a66972a459a27272f92d414a2da54a4d50d448972a430d436adf699c9f5e22487a5c86c9ca9d0a061f689c9c9da1f6f2a5036e92722cc740d9e21e8fb6d1321f2b1524dc0e2a0d)))
(br 186 (br 46 (k 5 10 0x87a86c313345a1ea1acc25d0f99aac9998e87b6c87cacfb2b240a822cca95e9c28e93b03) (k 8 15 0x30c61aac45957131fe8fa1edb13d87a2b2b2ae45a66fb17a52a3a70c0c26cdb4ae1e63a062adba5bc36cc66293684a1e971b6a9ad91d9899e26c4a8f2ab2862a491135588cccd0f50d86544a951521959152a5b64cdf627463314a93860621231666972a46140c5595281b746ea3b3133c4489554943152483470a1226cfb2adba0c66293687a1297184a9ad99e476622a4a18a8c34ac5b13a8b11695acc959170310987aac99a06fb14a4eb6c6a21)) (br 46 (br 216 (k 6 10 0x1654750d4b431e5b6924e63a06cf0fb44e4e81a1e63b743166687d6cb4aca90a5aa0c545f9a2958a4ccd031928eb6cfbb78a52ac9d2d4d6315055c8b337531456439d) (br 226 (k 6 11 0x8b266ab22a8c97f130d155917031053764e458dd99a06fb18a8eb6ca2a2a90cac958c0d6d69456663f8db2ccdd8793b44cb4bee4e36d8e435152760789) (k 8 15 0x61a2c27a8caccbf47e66ab156458c78c97f130d155917030c31846f1f4d1506062ce1e90cac2fcb3938fe4590554d21998dd81bec295315592e4e966db23a49d0f82a1a1de5a2a705434639b686cb6d249cc740d9e4151d4d52723a86c249ea1b0fad8b34ed0324e81bedba294c925cd73748d31481af4bf1026e92a4698aab25aa92269ba56b58ae2456cbf23aa2acd1f9993d2fe261a2ab22e0617e59c9c8b40c6eccdf625d312cdb621b0f51515486564d496d454127a4365aa0da5a124e63a06cf23a4d64e84a1f5b0fb44e4e81a1e63b745a5819e903a0c5713d9))) (k 6 12 0x204a91f495274c512b47d7a649c30d414465f6899052d4c5476668790d476135b0a95e92a4688d255564ad6b1520663b3c61913599562ae064b50940df6dd)))))))
(br 46
(br 76
(br 109
(k 6 11 0xa90fa6896652ada46c544e85397ebb2ad1b0d17ab2845d4f4c47d909217f92b45a684eb0c693fe1ac5)
(br 93
(k 7 13 0x17aa72248d2d40b67f234a953a549391aa10872089a528fa869274a97ab30653fd6a35c694aafc1e96a4ed3340c59beca65472e5150547515329454569e1023e91a3ca9c9731d1f3ec639c28eace5635d7ec5)
(br 89 (k 7 11 0x9eccd3f344c722a82915187055291d2544d5a93144cd76e93aa9097ad8739d8973591340c47559f72713d2844d5a8fa8688aa2cb54352a294b54eb848187958d512747d8d6774ace64fc9d1dd2b4b98e21a8997a8eb2516c5) (br 85 (br 99 (k 4 6 0x9d254c50da3191639a84bf) (br 90 (k 1 1 0xc5) (k 6 15 0xee5490245b1495186dd2844ac6b3ed3744d8a1303cd353f3758a509d49108b43d8689b5c62a3e6eb444a9bacf24e24606bf))) (br 97 (br 99 (k 1 1 0xa1) (br 69 (k 4 6 0xb518a3149d5fb2499b5c91) (k 6 15 0x15252a5c9ba3e730a193a7facf0f4cd03538ee5f96d5b10f3fa066b079544931549d538c5284792752e5f83c93b0314e54c3c7635cac3ca124864e4f606fb))) (k 4 9 0x16c8b6394e6797e5aa4c6788b49c7f5f94efb))))))
(br 109 (k 6 15 0x3151d0bd474653154e6394255a5c89232c9952464c72a4ab8ea6a4d58aa50c5638c599a1e4bd6c314bf818bd3248d296129ca1f3118a689525598e5fc541f733398b62752eb3) (br 125 (k 6 11 0x242a2a7284890d84894f6dec32ac0e12369236b0d2e3fc9c2fcb3a5a268b226909ba9392f331352a57a4693a52898cd5455a9091e5bb03) (k 8 15 0x54af491344a1314bf17e13a6b8185fc0d0f95a4c2d4fe2f4c55266645853af4b53161e2fc68922679425c97f091a35117e8b1e60614a489730325c629425a922689730f95aac8798e25d5618e998c58795628c4d1643d27a590f0a5245164ba2644e1e93cce7612f3b16c3caac44dc28b819032066493c12e060dd5c9722a90b1c49c3e56b30ff49d0f1fcd1a194f818639544b8ec8e96a5ed447913581a746386e5609e3f98f2bb5ab60c5236faac99252a5c799d85a9cca7274296069696a4ea4e7f0611b45c9fd4a4eb1cd62740e5666b8c69718a4a8f24ead42756a8ca84225425a89743e322391d192690caa162a9452a265a97e7f45848c0c790bd2d4c67091a2198a3ca5c9588ba275117f091e6060f32b50d138794340d13939fc3155195a6a7f87f81a1e226c529a90a266399a2d56c3))))
(br 41
(br 76
(br 147
(k 7 14 0x5f9aec30ed5b24d3305b1fcbf35d8630ce73b18e286c71fd869da6c358e615154d4cd1524634dc4c4d9439dc0c6195e5f8971cc2559bec51ca53fd8637509899212cc737daac7d97e091a1966fb40e7e678c9314a598a2abb)
(br 112 (k 7 15 0xa52a59512a54d356d414284658a92a6d1d44554a7d2344567a46ad45269a3eada40b1459a7e63cb45598e3e8ab62c74176a1458a7548ee2bcc74fd0f117034a895368b33a8fa828a2c550f22a91cb58b0d) (br 98 (k 8 15 0x1d4612670544cbf21c7f9ae4ccdb3eeda4cd233ecdbd9923a1cfca6a8a40e3b510e69f8ab2cd2e3f859bed0f5d9135fd8f2d14aa29a24889a0e9594161a21a91934a5a6863dfc611de3a23c731b6ab2d51a2fcb326cfb31dba12aa51f691accfa790de5f91e3f98e30c39926bb186b31a8639769fa0b0d2f49fc752d3085db2e50c541bc875ea94b3a99f6550b348d368e92e4754a1f6b3438972ae2644dae8b) (br 161 (k 7 12 0x5496a3ec748d254549665a8b34a92d4dcc7b29534fd4140d21aa8ff4dcc7a68ff31e3abd17668855a5abb31cc94a84fccf53966955e8b319ea15ac34a5ac648d4b4ad8e9f84db0d2b44e1e998b381b746197705) (br 168 (k 6 11 0x98a7e294b59692daaacabd535451365496a468c75ec7461a067d9034e5362bd522ad1add18647cdd7da2705) (br 84 (br 203 (k 5 8 0x40c86a0a5e91a4aa2c5da1f2d1214ce2e89a1eaf) (br 210 (k 5 8 0x35ca0a3b631ba4e52186a3aaf0dd89ac68ecb4599a26ba2c9989b2ac8b899b64cdf76d) (k 7 15 0xbd4152d1ba8696aaaa0a434dbcaced8153c86a0a2bd2d2adbb1325aa6a1a6eb5c4b66e55a1b1d1ae5a8fa2fca75e91a3edba6ddb44cd45579169faea9c89ca9687a4299abca0d8c4aa2d3fc4f049da3a31d0f22d338989fbed3311713b69b7b3))) (k 6 13 0x23b5541436d8e3997a458fb5da94599867db744597ab50e6999f68993f4d9563b8a1459a22fcbb2f5b68d1ba7d868bfc6f36d1a6314a5e96a22cbb2d51a7f)))))))
(br 156
(k 7 12 0xdb18a549c30321f4b5bd3314b4ee0695a66899576306b9589bb0e26999f62f48d5153d435b6af19ea6a62414b59e9036ed44628a51d69a18b15535055e8bd9e8d731ccf3e94d4161a8b14920b0d186c789966a590d7d9b72d)
(br 166
(br 129 (k 5 8 0x314912ccbf26ca92845490f45ea2b18e184916a5) (br 125 (k 4 6 0x243570af90d2d2d15e8b0c733) (br 153 (k 3 4 0x10f0e68fa1eb3) (k 6 15 0x7fa1e4dd2d5b21e37a3f3b18663aae015abc79538963f8d6c324c9b22e1f2b079a195e17a45c3e56ab18659a86b798e45a1edb))))
(br 176 (br 36 (k 5 9 0x6297a828b32e4be25a99af5054499f5b09b61a667d9335995681b7489a66959b715) (br 6 (k 6 12 0x62a1a4b52782da461a26818b62a5f6358794d92655b74b1a3ea5a4e8792d436124f6675b1864d966a5a66315b62cca926e0715) (br 138 (k 5 8 0x256c326cb352d33212459370311a4dada5498adb) (k 6 15 0x22ea9b0e76a592659a667d8bd8189db0d4b3ec81a6f962046b1dd4b2bd56dd12dc4b2abe92da092d82da4b1a3e87a963754b436123ee4e374c52a69acb6675b)))) (k 8 14 0xfb30cdb0955ea0a4ad6a564e162b42b3156458aa36e5a234b584c5463a06cf2067d8fb40d6655b74509034c4cf5a8754a87533cd74557a52d032ccfb4ccab6e887a66ab2268b1cc87a3e95acc43caf55a5689b0c2a57a8694a31d8adb2aea5a66fb1266d9163ac0c6a2063266267ad49522a67af47d96655b744cd56459661acc74ad136194b185152a5b6485337d89336c8b1d606350683266267ad4950e15999e2562abd296819667da6655b743856a3a98a2d53d4754a25c5ac0c73454a95e8ab6e8d44375)))))
(br 36
(br 76
(br 130 (br 163 (k 3 7 0xad9ba8ac4d4b4acfb) (k 7 15 0x113115898dd7d956314951b47d27499cfd153774223e35acc8b1ccfb4ccd0aef66812b68a9ba3ecbb37df449c93e4d662ccbb2acc38a9ba4ce7f6b26655a564fd4d22f5b7d91535e269309d3169a4b8fb2adba59e2a0b549bed434ce7eff)) (br 110 (k 7 13 0xaf3452b03f9ae963267695936c30b61fca9284b54d84da9ca12d4d62a4b51425ab0ce63ac0c818bd192af61bec5656b4ecfb2f4c993a561cc3ca8a47abcb54d8b55355230cbf18e9b62acc3f8d74084d98a81ac9138ea9a4adfeab) (br 98 (k 7 15 0xff0c2c3192d738440cdb2fcfc4b4e11f52f5b05f5661a708a2aa9212a42ac369a3e855c0d3f8ecc4ac9319087f98f515945eafab2d65318e8386ead293b0da6aaa9c844d4e639f49d474b53865b2309b30ce18693a5e8e1a6aaa22cc9534e196acc5e91a968bd234551e52d6188da2a6293853d87454dcc72ae3a154794b62623a790f2554b53f7f8a92cc3d3e91d14e59a5b0d205c315) (br 78 (k 4 9 0xa688a70c352d186499571d17e3696675514b5) (br 94 (k 7 14 0x1a3234fcb306ba3abb29ca95d6464b8bb40cdb31e7e3259e651364797e4e444a6c551373d4b566b5093c8cb333d3fa4921aa8b3225099e81ec369a22cdb15e45ace5a9505dacc5da9cd14d91a9395315) (br 74 (k 6 13 0x84a4249e62aa8cf4fe8a24ec6a876524e98ad5552be98dd447d9e49d6745ac8c91766395e5994343624a2a355f28aa9a6c341163caccbb2acb54d8a1469411f5315494f4cc68c4e4f15) (k 6 15 0x22c619b6af136a711639aa421c5b1cc4f36cca268db44aec409524692b40c9b2a4ab35e3a2fcc322b2710993db51d1375f50c8d2a44f54559b261a2cd3f4365ab51b6549f4d1)))))))
(br 166
(k 7 13 0x52c9b0c790a2e4e5fe20a5eb0e1e8acac325867fcec4550f95a76ab03995ec52350f61ccc465175ea8218a8aaf63a6491a95a3e56c8d4ae1edb11a30ca0c257a515151d63a315c30325a6e94b4b57a2bd16818bd41666fb)
(br 176
(k 7 13 0x272bd235271134651f5ecb4c525a70ab29aa730d17a9acf44b98e87c144b57a2366a25abd4e875234e18690f82a24828b36f57acf14b15e87ced861ae264d9337d8bd184c52d4a91fd56234bd81b7470a1217f0349d0f31e26a5855952bd1d48d99a56505b715)
(br 156
(br 152 (k 0 0 0x0) (k 6 15 0x63c14c50fb9aa0b0d17e5e83aaf4c73e8bd449a25c9522f4db24d3a103053858a4349dd0acc0ea8b5e94216d37267635a91a2a82aaf4a1ba863c4cdb96c5447d6a5e98ecf0a95e91a1f67d5160add))
(br 206
(k 7 13 0xbd41482a3a3150547666434c5879355950d476135b16655a967da06dd2da5c6aa90a829e8aa9689584c543e92a4e85582935555055e889a3e8ecb50f426b62f49d448ab26d133ec8e97b036e870c0d9e152bd324c5284958aa6375)
(br 216 (k 7 12 0x1334b50f17ad093a70a2461a267d91d81b7481b3c5e9426e92a84a5b151c3310b92565a4e98a2f4c93861a8290d4754b21a8ec9c8eccd0f21a89ad895206b54159e2969db0c89acc89aac96a12fb40dba0e15a9924a98a8b2dab2a83091664d8bd255565acb62b89) (br 196 (br 110 (k 5 7 0x2969db0c26d3b89acc57aac4855193a1296bec2aaa28493b03) (br 103 (k 4 6 0x52d2708d5a92a5ec0cc7) (br 138 (k 6 11 0xb32ac5a992548fa628754aa2c54d3d5e92b7511a6295499a6a63a1a6dcb45e936558ea3e89b5a91b09) (br 89 (br 208 (k 2 2 0x1351c305) (k 6 15 0x1354349aa1b0909aa044d554692e4895e8752d4fa1278caf52b4a86daf4e124d3a13b353858a25aaaab2a4a42bd324e18693524e0b93)) (k 4 8 0x6ba5c5be6aaf31c7dc9d4b23a86c250f))))) (k 7 15 0x11d0bc5b3244d4c93856a5c8b52a60a4a8709f49512e8140d7ab31025484b9535b5ea2426cab2a57a508b32aca12a52b15070c0d6acf1c264a1216a753847d628c94acc436d2e878acaf4e159a74a5a264da067d89b3ed66112972a47f2bd56dd))))))))
(br 76
(br 109
(k 7 12 0x294b3176969669512396d545292b4d27a3eada548bf29cb32a57a26d6d46c548ba564c63e8982a9169faf49f8f56d0ee9f9f48d8a8b347d1543c59c4d2396b145393659a8611357a4681afcd12ed1a11a6525459c557a5153a13a59b0c9b18f1313a96bfd8b0d)
(br 93
(br 98 (k 7 15 0x35c6b29cfb14335e7e52927599174354dada4640e2b6112d91896a632361ea693896c8e864685f61a0625b232cdf69b0fb27a2e29e0635d1622d2740d3663d3c1e5514fd4e63a3e1848d14e434d91d0de9b599237dcac24791454598fca78687a2ce5a8e91abf) (br 94 (k 6 15 0x4b50d414989231b48d21c8925c86cc4ca5295f8a93f82a9c8284496c449948d53a5449d239ea9a8e9272a61a82b5c54c57475369b82f8de43a6d6d8683ee1a7354e4eb3) (br 82 (k 5 9 0x3e8a9a6a5a49e7b0524e1b44d9527343d275989b2cce153c5431d034d8fe2cd531d) (br 90 (k 6 8 0x4fd2d4142a46f4db5c469c215cff4d88d3f89b49afc26d0586a8425489408a1a6c3192f272a61ab3) (br 130 (k 4 5 0x8b2a48a9125982d9f50295) (k 6 15 0x91aa8f26d5144d8709546113d426ba2ca9136b091a55952938b305f694f2c499132aaa9b17b4db241b5368d192a92aeaaa8a8a8b364c9e1a950bf29cc986cb51d))))))
(br 85
(k 8 15 0x45a544ab74b5116a69bac527e4362a4b43ac25ba37475414c52253a112b3374619ae70b156a4250d4b4dd4aa046e96a6290d5b4b50eedd316b2374c5a68c52d5c28289fa5ac527e9d0bf619366bb746ea55022d5153144e91ae112b40c1462d342b4706e9fc4a9aea926d8624e7da272d27e99a4f1d0d232a745992add6291d4b4dd678a93855e26d6a1527098a7722681a6d8ea50fb40d271fd9e284952cc9d638a75f96a12a3a92d274953ca943ca6c89b5d8a9309d3161a5492a4592743d3f22da23ed5e4ad3f5a93349d7e44c89afd8eff)
(br 97
(br 99 (k 5 10 0x61244a93b8fe3197a9b077598b32a4bd4d96c4e97a8b) (br 129 (k 6 9 0xbd17b4d24e62aa23cb745e96a2347f6ecf433c84b75755368b1d03b16c48a6ec63861231475244e145c3448e3aa6a8a48e7a235ba9d) (br 153 (k 5 11 0x6323c7329e5fd2c2dd6c485173995ead9ac5992a1672d2f51d2758a31a122751a45dc28b) (k 7 15 0x24284bec8b22a6ecac274794b5097d8b621b1f56d4f23a828638acac64ad625d4a40ced174b11635a56a38fb2428acad47a58fb1a25fedc9ca2aa4dfd47b7867a42a1c5d23b1abc5f95e3986924c2b18c87166731fcaf7d84bbed6b58c731d8b32fcb616c6b0d67d9cc7f9d88f20537270a7242689ac6494ab344cd79d93b2d88291f4335e962cd1622c459fd3629a98a3c8127498a7a9cc3482bfe570f))))
(br 89 (br 98 (k 6 12 0x3eeae43561c3adf034fc26c8f21c7739c9c8990d98c3c87a564f0bd40a1a4e86f4cc871dce687a2cb08ee95a5c49c399171340d3648656c7) (br 112 (k 5 11 0x14d1165792b63c34268da3e94ea54b495a9699c151d23a82a5ab52748296abf) (br 147 (k 6 13 0xb64349d23d5e4ba6650d8f5b089345152fe474b153398bf638b5c34284e687d4d4918f5b89a6d032673b19224621a8e99af4e6fb) (k 7 15 0x95af4c724645484a2b130e6fb57a7e1bc8b0ec86abc86aa6959cc959a28f878b52448b1ce0628add4b5154349697b8aa550563a6c8ea2a2a8da3aa1a116c94a89b5a9ae8293a0fa2aa3d0d275a2137134cd2b6389d2d57ea9)))) (br 129 (br 69 (k 3 4 0x1363a922bf) (k 5 15 0x1f643c43cf2a88aa732a47f4d93ac5344bd021ad4912a48f2047f4dafc93b3c5f8bf28536c7)) (k 7 13 0x18b2b1ac1530f2457a6898a5a97e154794246ea12bd2fca16395b17b8696a6898c19edd2561aa4b1ca2a2b2b57a6c2bc934cd7e6ba2c344c59c952b785f98a9354e9624e4e998c649cc54cce629cb52bd2e0d15792ebd324c50c52767230952bf24649b3d16fb)))))))
(br 156
(br 109 (k 6 10 0x8ca3ebda69133ed1fadcd42a519528cb3d23f2d1554f44d5e8bd4b4ea1a481628c546c54628c5a685ed35152ce6b0d) (k 8 15 0x9322e93a1e23e7fa2d510bfb1a42af55c5d62a98c3cc795b0c8790f47e56b32b659d66166adb0d164986b43cb355ccc2fe7631ccf9585290eb51bd3614ab32d4bf1335994e6baf5161694ea6e8b08b63a6d1721b3b21eabcad861ac63a6d2b4982dc3d634cc61abc8796699a2d57131367095229a9ea1a41086bf30eaba4e488e663a1ec6454c522aa6a7a48af50d458869c34d11add4e8dda8c0c5360a9ea5a2748d5654d8682cd4ac32a4cf2d5bafb))
(br 166 (br 26 (k 7 14 0x344772fe964cd0f55887b1463458869166397b0f51455943159588ca94c99db0c1870f95a7607362c7ca950d0f99acca1a6629709455338ba5622c7f18631b1e3e87b6c8e850b0c7d4692b11b1d43d4a314cf31cb370c0caba969691681846a86bd41666fb) (br 6 (k 7 15 0x16f4844d8d6a5c3cc721e37cec4ba765798e358b60ee6897ec52a516498578f2c511c89234a955a9f3315e278b63f91650cbf22d4f9998e30c638b7332ce3e56cc387b6c638af31e2e1618aa96c3b0d79276aca63175061ea8a8a3fd0f90cac9091699bec4d4c52a57a14e5f95650b0c7d26d1a23a8ab452b1164ea134f11a54a254a455094d50f475c303) (k 7 13 0x2bd0f26cc721f3b15e638e6358b6314632a51631d0f2cd26116578f2c5234a955ccc5792e45666455212865f8e7338b88b1fcc78fa1edb1fe1870d1670587a8a15659abcc72c29dab30f38463c7e2b2b07f4d51511da7a56b2b154a2acd133cbf2a51a3151d709b5275355f54736ca95ec0c848b7c855e3f94b47e5a52caf45a0611abd41666fb))) (br 176 (br 6 (br 16 (k 6 12 0x414c518a4e97a82905b4b42b308d5a97a890bd96a0ab4a94898459571359a9624cb3958c56d8bd44d0981c545e94a46b3c2bd8649879599567da06dd) (br 138 (k 3 6 0x6dd9da943c8b17a75) (k 6 15 0x31eab4ac5b1acfb22cdb40c6284f1545b244b522d035e93a27742b3059ad57a9aa244165ab2aaaa2a6aa518e81b3c61a26819f6499032bd56dd))) (k 8 15 0x1054344b57a49e6a8698a82d6c49e0a2cabd31493cd505ada941664e96a7a86a0a24f05436d2b325a82ad286e8436e5a2698a0f4551d4b50aa5aa12811c2892a57a152bd564e1868c535cbf46c543ee5a868b35e90346b3c2874b17b3b2d5864d889cec5b26d6630d132d4a955854abd337d854af606dd1c23168282893a5abd31462c3493cd505ad8c32ad0336cbe31595414e117a62a6a82d6c82a6ba1528b2cb470c3493cd50532a4b545a09275d50f82da496a1a4ee856649d036789db0d1340c17d86fb29681a4c16e4e9995e81aadba6fc6dd9c70c3c244d75ea0a8b0db40cab5e9d62a35)) (k 7 12 0x43cbfa5b0c59a3254a2c10f62a333361aac4b966498a4ccd0f55c4c9e8c58aa8a476432b26657a1e4b50fad8a9b4a622f4c92a4c58ab6c426aebd92da59134851999beca0aa228259af4a13749d9a8dd4d54a2e4a5629522cdc303))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, false), (147, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, false), (151, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 0 := hmem (152, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.main
