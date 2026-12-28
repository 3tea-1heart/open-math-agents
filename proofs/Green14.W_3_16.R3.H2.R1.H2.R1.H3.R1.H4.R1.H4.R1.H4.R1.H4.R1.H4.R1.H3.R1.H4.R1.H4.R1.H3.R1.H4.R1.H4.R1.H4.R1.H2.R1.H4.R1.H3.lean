import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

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
    ClosedState 116 238 (0x1100080000000000000000000000000000, 0x25c769201000000000000000000000000) := by
  exact (br 106
(br 99
(br 109
(br 110
(br 76 (k 5 8 0x7da2eab27ca328612a49c66264d946af1464d912bd) (br 100 (k 3 5 0x5d936a528c8993aaf) (br 72 (k 5 14 0x10d4542947d27c9d8f9967da267f15463176318aa38d0c5e93a9b1770b) (k 6 15 0x9b4e8d239adcbf17626cff0c22baa48b2b79ca2a6921cbf2ed3a890610c3651ad1dc681898539ba8bb434aaaa93a286bb25cb740a94af0879fe438da8323d464a86b1fd3626c8f4495ebd))))
(br 101 (br 88 (k 6 9 0x1a4893fca5143918651ed7446569368bf988552326d134bd4490d529cc4c54d574da5ea1a4ece43fd179aa3315) (br 94 (k 5 9 0x2dc7f48aac9b0b21fcff21c9b44a74a31464ea0499) (br 76 (k 4 8 0x12f45cda3e93aab294a3) (k 5 15 0x16eab488aa7f936348f643a249f04da62ab44a94a311d4354a4fafc44d6e5294681)))) (k 7 14 0x9d11239af49f294c926460d138faac8f9234cd1f3ec454da2e9154e9c6a21e4c911d4a66691a26fb12f899fe919dc51e277f9a86d176991e4b114a89254264da64db45d11264c74bd8c89190649c5444d3f3fd17bfce4734d83baff3915e4f09d5794a612ee16bf)))
(br 125
(br 88
(br 95 (k 6 11 0x48c5ea5255935494ab2710e3998c56a9a71196bfaae2991e7f05eb267393a3ec1a675f272bfaeaaaa4aa6c64bfad648d13a6a4b0b) (br 104 (k 5 10 0x4ce6a7fc549fa671916b29e632ad5f9a855cd617271ff1f07350e9a67c8c9cabaaaa9accb0729) (br 89 (k 6 13 0x49c4964e7713a4ae143fe6aad1352a90d1b4e2890773687a4aaba208fa23d3a448c956c2c25e3e2f94a7fadcb689751c7da69355694d2ad3b19) (br 74 (k 2 2 0x1a4a5) (br 71 (k 4 8 0x1124b94a8b20c2f51256e9e3ba324ea1acb) (k 7 15 0x1fe9f84e9f4be44d33358e2178b72ac9d28c822652328ccb731339a9354a523938e25bd3c3b84c9dc8232e144ea9a5ec64518870de32a462a26443a8c43aac55a4469368912ac8b4b99e0e285a1c4fa875f33d4aad29e5ba321e4cf2dc6916e9121d5a8324a28cabae85a09e8ad74ba268989b44da691942d7a1222dcfa528ab410a521c9f9a9e43cc655a89))))))
(br 137
(k 7 14 0x2ce59e9b390e653673490e629256d36736d14d9cd95272cea9a93452a6a4933bdada283394ce325264f152aebd92948e865b864922a4ac294aaa9cd1c2ce52a4a2b5926e56d3798a2aa4c8e4f0d0b713e43a75120ea43a74cf408892055a262ab15b2933d222634d4a5152057b5d06b4cca548c9cad75b33e9e19f4fbf94f50ca7ccd63bb93958d33a39159b8d3ae2948b55edd491ce64f35)
(br 95
(k 7 13 0x1632ce6a58e3a94935a0c9c4d51d4a64e7fd3c5593e599274d49b51d1c948b1d1d414a64f3f14993aceaf95b599a35cd63a39354c5274a4632ce7f0b0d587ea513ac927e9a4754d4c456a9b3f59c3fc344da9a2723d3227cc92665209e891cc859857b2323ab693a535392bf5722a91a528cdd66aa4a7e64cbb32ca3147254e557b388ec650b49f0733)
(br 81
(br 193 (k 6 12 0x464b716e43a1625d154da4e42c9f1f163a495bae887b38fc93dfc93a324196e4a9a2659bca3923a1a6215a8cd1d434e64e99bfc439fe3449593a322456e9f) (br 179 (k 5 9 0x9fccd232474f3fd1f13f2756621d5a5ec6491a3e278de47dff0b0a568966b7) (br 200 (k 5 12 0x1434c5255e93a3c9a264d744793e7fcd47fc34a89173f) (br 207 (k 5 7 0x11f2335b42c92aec6b29e53d2351d3e7f95d3463f75) (k 7 15 0x122949364650b2050ead29431a16ab2dc5b9344cd1f9f83ea789e7f8de572f43794f7fa7e4faec47e9a949565e9ac93a6e918254eabd4788fbf9234dd470bb68e4ec3dfd3e244997f8a697b494a44a97a3c9a35d8fdd44cd6316e4f23e9ebf84d549a7a6f3351d3e51d2353d337f9498f88b9f93bad)))))
(br 74
(br 179 (k 5 11 0x14a4392e8b252a1b746b2ba4b9ec8311652b44731129a96e55e32b3) (br 78 (k 0 0 0x0) (br 193 (k 5 9 0x2acbb93b0f4323b3311627cff5dc8c4da3e8ca0c7fa3eb3) (br 200 (k 5 11 0x2acbb4fe4e8cd0d251325e94a26577232469fa3e831195597a73112b3) (br 207 (k 5 7 0x5296b5dc8caba4a8fa7e264bd27cbb91a0c3a976b3) (br 214 (k 6 9 0x2aca52cc25c4f1ccf62ecb3264757f9e4279fe610ab4d891a4e929e55a6ea44216912ddba28a32bd) (k 8 15 0x1271164f9065998422c679190699966bb09f558fe5d9cc5596e5d8bb2ac83568895993c5fcb713d435d8b73a85c2b4bb1d4e24d8fe8724e2f4bb2ae6623eab2f4e623eb74dc7f419ac4fe86458ab2ee6626cbb918ff4dd3f47d062f4e62ed6611f6f1231ce4ea3a7c56a3a68a323bbfd7f147aea32a49a31fbaf5c409a21d493976398cc5693c418e66b3c8331ac3c8caad34491b75221a42e8969aaaca52ccdbc910b4fe8611ead2f4bb9989b0fe4b8eebb918b71fc3fa6d0626c8faacbd398892ed67bb)))))))
(br 53 (k 5 11 0x409924a51f68ccd3714f3fe4e858e64dea60f2ad2f48123cc90ab43b44dd998912f50759) (br 172 (br 46 (k 5 10 0x1124086e4fab4b5324a507f33d5a309764cc735299226cbb33d6a2457a87) (br 39 (k 5 8 0x2648916e91122972ac9f12e598dc6647b3255a5995687) (br 32 (k 5 10 0x1024793ead224b532486a9240a641367f33cbb5689b5e8cb26d6a264c95995687) (br 25 (k 5 9 0x12750d3311e7f867a94ab2b55db78ad4f8891846e79) (br 18 (k 6 10 0xb53249913616896308aaad10db7a9429473448ae308dc418e69f16a5d88933cbb568995995617d6722d4a87) (k 7 15 0x47c8f33c266462328b252b74977647ccfc185d96a99296cf6f19e20c81324c2370c63090639a7c4c94a2c899388d23c992488811bca513e5526d124fd4f3fd1f2b89f2acbd3099e116999965313e5d98c733fa1c2955a4897a26461324911fe2f9e49f5d8a52ac9b2b91f21d9e17)))))) (k 5 8 0x196631964594c7326a8c8e2830975694ad13742670b5292eb3))))))))
(br 133
(br 156
(k 7 15 0xa6a949aa8aad2ba992f4574bd5349d6591e9b93123d1f568aa9b4aea64a6dd5664dcb3cfac48cafa1562ad46cb4dc7f95e43acc4ea6eaa45d37146cb26e8b8315a29b559f8aaca4cf5366a29b1f4956550ebb5913a9aa9aae88fa534d574a1967355688ca8a8f1fd1f658a6acd5d50d1f68c4c48d33a6a8a2f298a534d5159126e328ba94abf55ae93349e2e2525ec9d174cd479a8aea9b554d67ebf)
(br 75
(k 7 12 0x1465b8bea191e2328948cb556c7c56ae68fa6c568a30da5693ab121eda07243c3d2724f1f2873fc185f67c8749d1f278952c5212dca37f96749c8f17cb3ab73f0beadbfeaeb323e5991e358afa3b6747d3f4392725293c7c6f4fc8f5191d5355d16abd2747923a5ea6642cb)
(br 93
(k 7 14 0xad21cb1a929fa4e21e6e7750ca9891d9d6b5858b5fe7e21e9fad767998cf47c4f9b88f9cc875de86b323e5990e5191f90a6c52535b79274cc8fd9d0e2cca52f4999084895a7f21cb3294932756227e93c7c6f24f0f27eff51b2c574815ceaa4cc43aff3f10e51555c193a27cdd665854526694d34b22d6a6cfe3e29a64b7662bf)
(br 147 (k 7 14 0x48e8f554fc51d71baababfa7eb0d256515d5d66e9fca4a4a7e2d75d376ab312ba47d59a3a2e90aa2486929fa671d2e28b99e5e891d6d3315bbea6f4917da4ae69bd4d47ba94758c8b97b6bbf8b332d5948555abcd4a393751d33ac9314d5335f899accbf47e4325) (br 57 (k 8 15 0x19f1316a255571f0ee51a268fa6ca2899324b5136da21c9b224952645292a4da6931263455f491dd56d25291d954d6e9234cc59c77b7d0d7f47e3a50d4748523524a69bb3128b292e6899ff33db858d356d2528fa4647e7edd23f1dd283aa64d132435ad48907ab1c096126c77324d1224b1aeacca1aa6aba6620458e25319f86e8fa5ba9444aac5ea649bb793121eafccd1f0f258a633fed93352535155c48b12f5033f29a6ecc7924a5494c5352de51a1f33db90f3fd1757d1f0b11e87e98cff4a4951f54d29525350ab3f4c702287314a5354febacb) (br 48 (br 183 (k 6 12 0x57c4cbf06f2feff2bd1615a68913576651e44cee3843122444a550eb306b48487599ecb197f69d43898b34395eab2265f8fe2cd0e2dd1ecb) (br 201 (k 6 15 0x1dd3a348da388ea3c8fad1224c929a2ce3a6ea643c97e89ab4bd1fe708992249532566558c95b8bf5785193a55afccb5e8dd644650d2793255b5d) (k 8 15 0x8f21d3a3a8f23eb448932492a9a8e9ba9913a6e992448f25fa26ad2f4899fe7088eb448907a3c9ba9932566244e11e48908e70a7499558c95b889b44652fd5e1e434b74653259d56855b74ad32d7b5d26692a529ba629a94358ca19162b6c7314a5352ae43cdebbb70fa708f224ad14e9126491d485324d4bf44d5a5e91d13a8e8c93e8c9569a4289831ec89245ba2a8953e99256e744c9936511665af6bba5))) (br 174 (br 21 (k 5 8 0xab156cb12ab30b39babebf16e578f64991355899324952b4b15999e3d) (k 7 15 0xdd2ac4dd463d956bf26aa4a62cb13a264d1224c92c48655d0f0a4dd325464def6b3025646d3a6d5a5789b5b9623589b3d843936ad2dcb1659431c313558af2c526384cb59433e46b29c28b2ca435ed663d)) (k 5 10 0x294bf2dc14a4b2bd1e358ff3b89543acc21c4a90e5f92c775999e7b17d1d6264395eab))))))))
(br 137
(br 101
(k 7 15 0x14d464a9ce54949ca1cc41375d456468ca6259e6653d555b42fc5765d1f6eaab5d4cd4993d04a4953436724c519c0a4e21b390b78cd35414c62a2dd6f50e8b2f0c653533267558c9c22a7391cd36267554364f17133a68bd2d4996e8e1598b7988a9ce54f4c4aad0e472914fbe8928784fd4d2729aa4d3dbf3585569e5154997a876f218ae53d2754f2e24f0f2fd2f4988acbc98a2b273f88aa8caac9e6735)
(br 77
(br 138 (k 6 11 0x91d6c54e6b9b26ab4daca39539aa3226b6ba0a932716b56d539aa6291a3e4d55397e1c4365ea9b575713791a4e23f535049cc365e2fc67ace6b7b) (br 57 (k 5 9 0x294cf29a50e5249d6ba0a8a98898c35535165edd0ea23d121b4a567acc49946bf) (br 147 (k 6 12 0xa0acd9d50c4096f3115b66e8ea19474a5179ca6e56d5d55d394de624c529908ad2cd7ba4c344c50d3255a689673513a8693951d214a5416e96e28e94af75723255d056755) (br 21 (k 6 14 0x5ece12dd430a9a9f7d1d4b751b86ad94356d4f47c4c9032fbdce428c4b6545297a57922cf9ce4d810a354e735728625f5333e736f) (br 183 (k 5 8 0x123485354c543098df4751668ba98a52ccee2b489294bd2459f39) (br 192 (k 3 5 0x4e97a5693339) (k 7 15 0x5054547c5bca5214d5311532a79b33ec66a57d1d59f70cb6124569d4b75191652535146bfeef2619f6370d93559a928e752879322ca4c7d2fad9294d523287171668686ed1cbc97a2e91c7ef610dada8ea35fd53ab9534649ba468ba3f7b132409a24889d244b7aad8c0f39)))))))
(br 85 (k 7 15 0x48b3c3696948c54a6891868da891494362a36912b5135534fa5361aa514a62d7947e2a9d0c6b6aba13f8b0d50d16b319a81587e97cd4fe296862748b5b98b50e32ad0b74655a9528294a2e97927089aea1a49ca5334bdc28c9935ae8643486a668916ad15bb742dc5e26aa1cbcb71f8438e72f278b72f8939c4632de1e20c9367acc868c64354922b5d7092f5fc673f856acc58cc50d9aa32bf) (br 69 (k 7 13 0x4893ad120c772248f254938c659d9d62e32ad23293919a3a664eafc11e559393538868cbc8f17cbf70957534571ad332c687a6693d6c9aa67bb32651eac5365e9aa477b8c88f0fd0f5bacc3b97e9894a4492a43cb7598e1465ba93) (br 73 (k 5 15 0x771152d4b333ca50cc753596ed12249523c70919adb74bf) (k 7 14 0x49e1e8f112479dc9a8aa8c9355564e1d62a5fa8c4e95e4491e4a8e111c5551a0c8c89d204c9244a52dda23b8b1375372449d4491e2dd2a464635681f562385025ba744ea241cd12a5254ab92acda1d666b))))))
(br 145
(br 101 (k 8 14 0x488b2308d240af4a513a6894ae10937f935436c6a78939393c8f90d4d6de1b95b464b72953e5354924f0d4d65e50ce14d6ce790e145d4a26d32184990c2911227527493a6a8c9c23727d7a2946f1d41ddfe93a6566344792249f56a8c5a45da8d360be9926cfe45e32149a6a1aa52f5c222a5da8e6a0fd5d64cae8668f4c4b1c364ebf22e0bfa6a4e94a2e9d4894d24d4a1f469134612757a21aaea3aa7c9c7f24e9b29e4dd0d194c9a32114315c7f47c4cea6b494f3bdbc9e45cc4a9a92a5ee11fc3badd1916ba7d0d76534a6a2f352dd198a8bb4547fac7531fea39c98b525312cc4a6bb55286a4a7f0d16686c564eb1) (br 93 (k 8 14 0x4bd5b4f1cc28d5a4a90737067cdc795697c529464e90614611d3c4b3fd5a2b4bf1f12a979464852f56d4328dba9b0f6a189d05b52a244da329932444ab5461924c8823fc9e511026493220dbe5e2750d1f4892b4a1c65621dc9b1bb19909191fe9b4aacc53517528a54a9324f8411369aacf5b2b62749456c6495519730fc9bc99632c73f5dd6f3fd1f53c9ad6cce49c4364e3f936c9a6486abae1b589895b4d24e9916240b865ebf) (br 77 (k 6 12 0xcf1fe9fa3e950679cc973ccbca1a6f2127244a4e458e6bf1665e8811e55a0f299154c92dc912f434a5e3cab4ea464bf4bc9ac9c8f91e9797f154e8510e75525d12a3) (br 69 (k 7 15 0x5897a27d5a8f1dc7093abf17e2fad69395e9b8754a4af5aece15e2ac9c5fb842bc9d51a5e44963191465fa5eb3ccc5181eb624ebf1dc5f25e3d8af5196f674dc70a3238d6e8e254b3a4ea3a8cb3b5e2fe2c7f8bf9725e9096228f6765d479b07fd9d6f6b077979620eaaf155475b2b8b14bcaf4848c9124ca8d9eb317e112952fd6693) (k 6 12 0xa1a3d1f11e47caf51828a8e5e23d2a11e1911e613cacc25d624a8af51a0c49d192557e23c89266a3a3e2bc8947eb6a313a44a5452912bf485663f9ec59870afc2a9024496a3c92a90accf693)))))
(br 101 (br 169 (k 6 11 0x4cc46666494b350cdd93cbc22a8762d455352799d053516ba2a9aaaa671718197aba8faae49451d564eff) (br 173 (k 6 11 0x93ac4879ff831254a64e87d64a8abea6aca87a1a4364a9acbc7fa536712721d6353d1f43e5e4bd1f5f9354fd6943eb243d434d6cf33) (br 177 (k 5 8 0xa1abaa0a6b272de9990d4d64f2f266485674365e94a631f11f97aceff) (br 181 (k 5 9 0x47766c59471f5dc97c3c9ca3ea0c9c4be1e8f94193897d445f1d493c3e2f43) (k 7 15 0x3172729e9fb0eafcbd672ce9fabea794693c7c5353f5df171721e7fa3e47d174d54123f2953562252a0c9d3330eafc7d0f62eb214aa8c5c1de6b0f49e4224ed99576f61c9357d4f978ffb3d0c23b335fca38f8a2a3a26f1e52d0e2e47dff8311d28e3e9a94993a2e505354a49aa2e52a7ea6ac42ce4ea6a2ea359c5bdfea7a4f2fa1dec99a5e2eea0a5f334fe4e26bab65c558f6c1aef338b92f49dff73))))) (k 7 15 0x29f0f2e644a4e418438fd2f59d0f5688ed9cbe90c7c8fa533710e3986128e3e385fe47d315ad2f93afc9fa6ec1a3e87ace49d351ad3759c93c7c9aa4f1722a9aa4e3b26eb392ed621c4e92e6b28c9521eb124e8bafc21f5e5fa3f2f59eb62d697c9d0f22e8788f97d6d3759d1650cc5aef0f0e150ec71f3fc8ea2a92c9c8ba4f355dacc505174bd218f9175f893c7d1743d66ab)))))))
(br 93
(br 109
(br 92
(br 133 (k 5 10 0x4d51728a2a8518fc554c49b4d131204fb6d17452a46988aa145028d0b31f9234fd031d) (br 140 (k 6 11 0x4d54555443c3d35885224909243d1e47e2ad341e4453e9036d092428aa8d24628d694cd45b98a5da8522547dc4969514d616dad5149da46851e5031d) (br 70 (k 5 10 0x286999671741cff08157495a2a7286c7c59a0f2102accdfe8793b83c9483a5e4ee6a1368723) (br 63 (br 175 (k 4 4 0x5f4a9a875d242224fb4d) (k 6 15 0x14c374a8d640a431d5f55d154ae9744e63e5fc341ddaead97e48c9383cd4868bf41e6b6d276b7ac69fa5e998898b9514ee0f43)) (k 6 12 0x499f42d21f0d17429e467fa0e23e97a0e91c750d0af8ed768648c92d0eda50ebe1143d26a4d154539465d23e7fc36a263)))))
(br 110
(br 100 (k 6 13 0x92515655750d30a3415575529c4469e48694a7d1995047b52a1481166518a3428a72947a1947b3ca5446a169d) (k 8 15 0x451650d5d4228fa2ca1a850a4429aca6aea86954a2aca4ed5f2431721d0a869595150d2aa044388521d02505654355d4a4ba90aa2acaaea1a81308ae984893493327ca525c42a04e2951331947b4a88faca86a94974491ab6a2a7922e97a824fa46516daae91748e2a504a4ce52914683a168bad287a535d455129d1664593353885a1e7d21d460833fa9c8516c53a2b3325d0f44af448d3143d2a86843a949f2ad1743d0748cbd5b4fe27483a4697d456d2f51a23a9dc7c9d97b2327717a1854d3f8fa3a91a66a1a94bd2669d28e1691))
(br 107
(br 88 (k 6 14 0xa092a0a326493a4a6a553ed341264c955891ac813e85b6d12948515b9b2ea7d7442cb750ebabe974858959a9352bcab8c9191062a92af41fe8aa82719aa165ba748b96f0d) (br 76 (br 134 (k 2 2 0x28351) (k 6 15 0x2f4791f4552741f49d3c9492551a43ca38ca834d29a4ee14a8df57513343c7f28e9b6d0909e5195069b6511ac8afaa0d74a6adaae95d254854694328c8d4ed544c497574954693b45)) (k 7 13 0x2165bc747d43442d5f495153896e43a742154e45941308f22695d214ba8684550271154b716ea34ea244d4771653a45c8698d028d0baa6a1a14391a0eb7089a6a2a7142c2c8e28d4ea444b8fe469165b95e4a93a25c85aa65b91a30ccc5bc3c9d08520d4e7f4490b23446aac972bd22bd)))
(br 95 (br 134 (k 3 3 0x247511ff35) (br 142 (k 4 9 0x4cd21244c92670b08e359fd6d12a64c6535) (br 78 (k 5 7 0x9a44915494e3512c699d7c979fe91a67352ff0b) (k 6 15 0x5cc4a96389154589ac15490a6b4d2059244865205514886b4c4554c9314aa3410e38a947924c9f2ac8924490a651b7d13240912589236d0654c8f24087f4a91248d742a2913254a4a89faeada5d)))) (br 74 (k 7 12 0xaf8ba168fd0cb48fe18d2323123caad246ccd530af47d4f91aa647cb71ee663327e57ade2d31d2f48d998a5a994c488fea31694cd0f38907224a8d85895ed1a14c8985a6a1023c9131d2aa9aa8a8d29a42a6a58af632b3) (br 68 (k 7 11 0xb242aba7d2050d0fe9990aa512386a3a912ba94a2a9290750e6a2c9029d0fa438d21f50a4eaf45e87d9d83f13d071bec61bc9f7f8a7146b4a7d633fc53ccd0f5290f124a319c6f3990d1f4a52f50eb3) (br 89 (k 7 14 0x2350d07115e269641d07a38c851a486ba0815191b190f36141cfa2876186a641c6a2a1a163ba6a9d0234835142ec242cee83a6a0fb15494535651ab0ab68853ea4a998caf40aaa890230c64bda4287c1c90b3240aba86d851a0e28d1f55d4750a0b2308f238a34989f51d4354ac90eea19438382950a4c926409f632b1) (k 7 15 0x22c871074395e92a2a13f8cac2a3214fa86a6457a1610a2c9a4550d4652bc839f5328d29410269208ee2060e9d1214cd3a2753271090d451a86883aa240a351d0a632c354a1dca51069193f074ea4441c57a05514687d4750d5284141d3ac9))))))))
(br 153
(br 94
(k 8 15 0x50497d84a0d4d314e5170b18c96f4925e8aa82254b152d31a9ae23854342d15a490b8b883a357d244b190d344e65e49c913854652cafa16913869add12fa4a2f6d14d979192752a519624647091a488f48ca744494e59ad6a611a3d27483966b52c49190c94aca5e5ae2e29e81246431d13a27596488cb2c60e27cb110e54d62d744883d048d4a844bec46963075688adec19502568d25d41cab12a438ba89538bd9c3192b42c6f68941d6735)
(br 89
(br 154 (k 6 11 0x10717144835455925ca3492a2e949c36d10e28d272c62e70a52ad1731d0932c4dec993e5385f59caf50d5a5353b385295f8b3a1f3b3863229a59e7694a360f7b) (br 144 (k 6 15 0x2a694d542166bad6ab7d04cc8d6b54cff5c453c5d29aa9629d5d48ba52dd11f46a62a18bf85d345864e9ba864dd7f1d) (br 164 (br 138 (k 2 3 0x9dc6527) (k 6 15 0xb5a868d0b5469636d2d683a869d0815862ea99fe6556d5f4ada896245d5954cfb3fd2f5b49d70a862fe165f50765553564b5cee334522e3caaadd12f70a864de1650e2f4d)) (k 8 15 0x94db57d274dd28692a0e5f9624965e13b19374ada99253751524b3fb08a324abf2c44495b53bda048c88e9bb192aa8ca35432c30b9fa544093a6e93f858a9ceca9a651d376323764f852c2c29274a51556915376323ec94a3b592c4a89c2a1cbcaaa3abde0e7f71097a5345c690bc29bab688cc8d6d494ddaa9255156d3862a42d438e89dc64e15450ba9d9c9386f63cb0a62a53245c9625299395b8852d45b0b2a9d1125b57ea5a5e3ca3470a725aab4a2a62dd17ea5ad6a1a5f1d262a0a4f154096d17ea5d549d1f4dd24f15534b2274dd14b1d085a05313993f455352b17))))
(br 144 (k 7 13 0x4eafc83d345fa6f1d1f4838e2a735c5fa6a35ca72fc5fa769a468bf8ea54256169484aa469a8eb7465a9a6b92aba883d55ba465439a8978ec5c14a4a97335144974693a29c952e4bfa68bf8e89d244711e51d6ea7c5f62eaf899acaa645c4ea66467f835ea29dd8497d3d3722f438e94f5554341e6a2749d92a5ca364a81) (br 139 (br 74 (k 6 11 0x35c972868ca4edd1f4c6929a2a3440ab42e264d15ba93dd48f8a55391f11cad5f9af1d11f35d31a891aa1a174d14e5f9af35) (br 79 (k 5 11 0x70a4e8cb2c294a3468a34ea3a448f693afc65a4e49d7edd0dea1a0e4397ea7) (br 49 (k 5 11 0xdd29cd7034c754e8391d6b97e2e51a465072fd3a48d072255a0f29d25dba81) (br 44 (k 5 11 0x28c83224d72e456d1950d079a83c916a50e707a28a3aaa746b9727d3754d) (k 7 15 0x6e95a3e9ae450b12fe8a8aa9b4924f35107224bf4e8a2945be955c6adabf1e49cb134b12f2f468a54fd3141d5a07f978a52757f456e8cb1ae8fa7ea369ca8e4d892a36b27f434be3a2928d385278a86d6cebf62ca741c83d54839f483b5c87d0e6a81))))) (k 7 14 0x16243946cb1f68ea54b912a98a9c59e3e919f698afc112a31ec48eb76b5fa862e60e5386497389659074b85fa0e9d1f45397e6bc747f9234d2828cab52a2347d41ca72e4afa3a569222b47d5c50e9da550211abf1f693b2c2b5f6a9a4e46a551735)))))
(br 125
(br 134 (br 147 (k 7 13 0x17ab50b15a914a1cdd63324b30c93fd152f5464dd6350d233f8ff4d52f48d292acbd5a89c9c92fa192f48d594dd554e6fa475354e6a24bd8350e4a50ca4cbd6e5b1315ed3f2ce5e2fa5bd251554555386462ce3a2de524116fa1859d25314e65e2f4e191a52dd) (br 151 (k 6 15 0xb0ab6aca9ea0a923fa4b7b16a649736d15a52b84bdd0c2cc972b9322cce14d63a38652a1d2c458b9b0a5fdb726b39c217d67a1a6a286b68ab4d595352e64b3f16f39) (k 6 10 0x4fd1d4966a475c2a887f5bd6f372528ed0cb790a4f89f53d3f4a96f358cb5fd432dd6217a59b0eff53c9f2ce546b33f5194109b519973f5bcff53d7f23))) (k 8 15 0x1ff936cd5350c25533230a79ba4648e4e0bf37494ff4bc9fac71912f1d2c72713fa6a4f234a848d22a2a55173517e979152532551ad24be8a24b2f5a89d3754d5151d0b528e3aa2cbe924bd0b52d3711f4a5c20ad51c8d2f8ca173fb38835a545526ba4dc6732d2f27e97da4b490e3711f4a65f4511f4965eb5a992f13c952fc2b5c258e9a4fd2743a52a32964a64e370ee8c95a4fcff27d46491c2679154fd2743a52b5253459aacc24e6b1765e17cff27c994a90b46527455255884e9028727e4fa5492a3b2f10b91a328aa4ab129a8eb86d2475151364555a2092a3d13550d4d5890e534974aa5f41162979156b92347d1d4a9448d24697a4e2ae3a8ab75222b4852745763a4666a26f4148d1d4d62a92a044fc974d88d5055a4a91d6ea448a92e2156656ac48aa3a92a65462473f0b393a4735375151469ac756abd))
(br 133
(br 94 (k 7 13 0x81123353fc4fcafb4894dd61e29cad5d5913f8dd489754ca544a9ba5d26a7f90f1fc912652a374bb4b24a4c49fa771d4e4a1b3e9caeb352cf2540841936dd32d22535254ca8c4d92a6e94b50cb9936a7a3335474dd40846a32b5d348149533212325a88926c952b4b39a891da5195f432cca289668ccd69ab1) (br 89 (k 8 15 0x14d4948ea624dd3b50e2e9a8ffa991fc393554ef647d435867f4507fac55919e57d2c952fe8a516f6938dc8fa729a8ff91aa62764dc7c4dafe96544572fc1d1242b97f674ee7e25427104dd93a8c4feb213ccf4fe9647cff4fd4628a9adad394957eb5123a19199f9278b88cdd58b2be6b0f04d1f51d6490a529234e8815a82097e9d294b53889709d3d9fe813c91d29a8e93b612969fafc9b27e5367692c65325f44ba634d1371d5c89d574c1d356321) (br 139 (br 69 (k 3 5 0xb39cc5ae9e9bace83) (br 74 (k 5 7 0x449bb6b28625d478f1124bcd4c9146a9891418e6a5) (k 7 15 0x26c4e68aa686621d4c9ba7e59ea62faa8daec68316257d0f64e425467e29c9ba5d0c1fcbf9aa92908a72249b2fcb914aad0fb3527f1d4093750c4e554a1c754d1889fb2c44a9c98afc9ea314353642a58b95184ea9aa360d935f96450ca36251d23ba140893dd539536fa1af6320d9327f439a8973759263))) (k 8 15 0x8e95a328f29114e3e9af7b0ca5aeaa469748fa76a588d3747d2ba5154d6ea56a61bb5322953bd887d0d4b49d7b1d8972fcb8aaab2a6a55585625ba8ea05319f843a9c9fafcd72be9d93214e9f8ac714399e81278cfad64da44992e433d1aae9234e9456ea04b248d3f25d31192dd27e515554d51da18dd476ea1f49d92a04c7212feb7a4e5169e23aa2d0e7e35ca78789d2144da44711e4d72c4b927e374a54febe4fd31376e2376761af1d3755d288dd4399e81909dc5397e6b85b8c93da9c4c64649906bf29693b5e428b))))
(br 145
(br 144
(br 140 (br 170 (k 3 5 0x27425e7e9ad357d) (br 178 (k 3 6 0x13b53d635245ecd527) (br 166 (k 6 15 0x1bab335c146b33754f41cbfb3a866b8f25c8fc598fa6ba869a96389166a19ae972766baa6a4a9ea1a6a6b) (k 2 2 0x2f575)))) (br 154 (k 5 11 0x9122e9d122e294e94d74a5df4a1ceccf17d5548d488b9539ff4d4745f5025a922bd) (br 147 (k 6 11 0x48af498b24a1a5e43f7653d434fd49d09754dd4353ea635d6f0d1494eee6bfa9f6504ed45a92dd3ba1a9f1d2eaa1b4e2da2e9499f55) (br 91 (k 6 11 0xd29514e9b32c4bca31a5366b9554752a911c413c7b6e9ae7913ab2aba4357d5945ac757a475439da044d92ab1) (k 8 15 0x475654354d175a7a5e83a6e5fd5535c576d697cdc9ba5307bda6c9da9a98aaa9be5c4ed37a8e249ba0e6b93b4dd2fa889bd47127f17d4352f9ba0e53d372ab075352fa89514dd55cb94d437128d2765e89f2ccd496f27f2612f3f5ad072fa6cb49bad721ebface4dcec97d3e9a29e4daf74dba9612767727ea8a769b14e97d3e1a15e6bcbcb3a9aaedbd9353cb7aeeb3abaa7d2c5454db9a9f3f8e89f14d9f97ca7aa6b5b5a8ba9b0f27ecaad68bd46ab43)))))
(br 94
(br 88 (br 89 (k 4 7 0x50c4e9062491942a8ca6a4b6924f0f) (br 86 (k 5 8 0x8a84a18d0448ad2349023d194328d23f9164c95519) (k 6 15 0x4d1940ee67a45464593e4ca0e6ba327d13a831074b89146506459324fa241dc811fc9219a4a0fa4487a912d49d65a6ca1a4a9aa4e95))) (br 81 (k 7 15 0x9d234ad10612e46924190c4b53e8599967d2a9494bc289bb7547428a765523a312149d4d89b16c9d2324aacce68114913a83409648f99e3fa1e4771e93851256ea6909da4e77105961bc1de5e9f88e67b75363492a11a309ba6b4ed5a910cb3e87f3992227e1ba9ccf19c7f4d92a24e4ac64216327d07d37a6d6699) (br 74 (k 6 12 0x20416c611f50234da4408d72ced39f15a4095d5d6d21e8814ee3440a6a46a4f0f0735393e5693615e39a9c61409fc054492055a102ad26c7a2bc9d2889b50d276ea442b46167c852da1e99) (br 46 (k 5 12 0x224812744d845a7e9b489ba5a84da0c891055a20c415393a8392714e5693744c36932f) (br 32 (k 5 9 0x2444365eb393e50d2f59d226b20e0b77b35d64244813846b9969935ad50f) (k 7 15 0x14e8d2ccaf2b4539669d16a5993a56a24569ae5a93a57a44a18fe8ca64205363e96a568c24689b29d3a2b5122bc9d4890d4c90db794929f0d4d64e09b2b5124f96c26c4dabcb681112409fc4e90270ad45ecb65aa648389927cafa69492bef24ea46966b))))))
(br 134
(br 74
(k 7 14 0x5696d8d0a26e8f69124e5ba8d0f09bbdb122b33f4c4c4d06a213fb4a6d4fa18919ad3426d1ac4838a44795ba4f9527e2e4bf52cfe564b12fd4b4896b495930fd7f2df3e1f479184a4f0c30e3485518b32be1f3b10f59d3ba18a52348162541a89759a93593c5c9a96ec4a4e26d37a1ca40ce9f8f29b50d2715e5bbd84d91aa3cf84da8f1a49e1e5849b15d0f461216f687904fe31a51a6c87c9f2a99)
(br 79 (k 5 9 0x28ccbb0ab09964d94e7f14317696b38b32d56207b599929bc9d4f51d6cbf) (br 69 (k 6 14 0xb517e588a6de49997a4453a9f0f03dab4b12657e419122b499659362fd4e7f179659124d8b159d6cdd0b55fa96588bf26c5aa9e5f93) (br 89 (k 7 15 0x2d96a7943c3d35c1e61e411ae4f049074331044f6349adf4b4a7e1ae2ac6c94b62869933d255a9434d52787cbca58ad0d65cdf52543e5e4bd254ec7b43eb6136992e5aea30921e90a87ac427e99518a32d65ebf) (br 49 (k 6 11 0x38ab49b244468f6b92862089b2b8ad2fe9221506b13244d9ba1332526e98a877560d4632ca726e964c543495620e6579fcd75f89b49c53e865ba4f8324e993865e81) (br 44 (k 5 10 0x29c468a74492249936b5126c92bc1c2835265e57a942089e3857e99) (br 39 (k 5 9 0x47c9787f4bceecb224dd25ea714e4c87b32cfebf1624b95e53932d7) (br 34 (k 5 7 0xef4b1743b8bb2f1265c95a40ac41fd4a579264c936bf) (k 8 15 0x24e4dcfc56b84106792fe7e990fec3cec35870936d71fd465887f5fc5c1265b9fd464ee9632c3fab56219ea6a4ab1234b96b856936499e47a2d4c914e7f35d7e26cb70fc5295ae1136cf979dc2fcb19f8a32c4bf8b8449926b1042b836378f65b992a31365c95ab11921e9aebf3b87428cbf4d8a32fd67678ad708bf9d94b13641afe2e5887925e3f926bf28c9da5267ad497ae4194ad4890a5aac446b24ee2719e70aa60fea31e4b12fe2e14a791cc4124c5d1aea30d67099f2f1265292e35d364497256ac4649aebf3b8c44985b2e54a5b8e2648a5708852d56243d2726c1fd465f96317384518f25fa65023b)))))))))
(br 139 (br 138 (k 5 9 0x47d4f56c4dab6659ae56d664fa8cad8fe13aa6a8c7b6b996bf0d72ce6a70a4eb1) (k 8 15 0x19160c4d6ce1625fe37064a561a5a7452d3a7d292ad1275fa92a59674e57f296b3c1e6b7d29658b5a49d4b2c69241caf524b1106a329eadafe83afe6b6d0bca62a1966ad9a8c9cd6fb7505ccd4792fefa16335b6d94274b19ca6259d7da496141cbfa095b29f435fd392825f92a6496f56dd5079ad744a89f2c695b390f26a8cd9d62091b1e7db72bc7f2baa8cfd7e4d5431759adb6974d21eaa92a52e9a3c8d72547f2d57edd)) (br 89 (br 154 (k 6 13 0xad5d49da52770ad234c24e90a18485bc8b9324ad2c4a1cec58b3c4e96256b8483ca4b77b17520d491726495a588b12b67667a5224dc25bbd924569722b5c29da52b529a67a770f) (br 164 (br 90 (k 4 9 0x2fca31aead8a89174b49d0797c756527315) (k 7 15 0x12f2c49d962a6a547096719847e7e9ba4f1961d5b9d89d264ada892a18a8c8eaca28e2a28c595748d5b543a69e40d44d519624a8fa28d2f2c451cfd755743854683d8e9a11aa095aa32c62a6e9244ed4d33cb67082dd35155889da9a9d384b11e561d68b1386f369)) (k 7 15 0x4fcbf0b543c4fd698c8f238936594e9ba56a3b8522a4c88ca8cb1374589465ac567e28c4eafcb154e4a555415663a8113f10a4ea8d0fa6aeab29ba15a4ecfe4a635698ea5443eeaa59252556943e7f5d))) (k 6 10 0xbf29d0743d4311a56ca4539552b4a5195234d0dd2c5366594e5f8cb4dc9b254a72325aafd2915b5fb3e6a9f))))))
(br 161
(k 8 15 0x2d664a6b172ee83c7cac8a6cc42454e41b74b3909452f5214365f0f242acace192b2ad7179792f83abf632422eea6c863ec190f97acf6f25e2ca92d652fad955b4aef2709fd2d7527f274863aa9a9a1baaac9e822b290c7d8359e769a92154c4c4633761a494dd2b71d5e8b5af54159c9d3597886a8b2117a5361b2f27e98cd48ca4f41879274c4a5a4ed984f1ec519dc632cf1e64d44c7992a8e4c399394c69e4d5316ba4f0f25e90a4f3b14f87d9e2ecb)
(br 157
(br 89
(br 154 (k 5 9 0x4fd7f4e4432bc57a92ff17e474b12e68a2fd6b0749d0f) (br 112 (k 5 10 0x1194dd5d4352509f4bcbf3fd46b496b2727ea4a8a8e96b1f12f40945595154354b17) (br 147 (k 7 15 0x2fc97955b59fea34850f097d2517519492f5175aa1e47d25476424bea6272925853752551555295ad3986921ae9214be3a8a90427e6e879fe8f95b47ed69c90d45525bf88ea1a87d6e5e5b15515d494750297a72dd) (br 140 (k 7 15 0x4fd392ce29b459f997210b3d8d5123b3f518b0d254da2aa62e69fb0ab3a934d90c7c90adf370a4a4257972ff3269a536ca6ea2a8ecbcb5a5e2cf45b7a7f1705fcfcbd2d86e8b91f4753f45e8b07090a7f735e55b2be9a83aab0f) (br 77 (k 5 11 0x5ec515214cb6e19ca35aef6c4a3b1f0a4adf7b4763f2f14a47ed664c5ca292547529576f707) (br 49 (k 4 6 0x41c534b990bfc83d64c9) (br 42 (k 4 6 0x20ea4c7d3117aa4cbd1d) (k 7 15 0xe2a2a42acc7d3722aa6a3b2f43ca2a7e5f692aec1c8f88d90a7e87bfc5252f8fa1e1de428edec12e8d40ab22fd07224b97f9920f2d623a819784e1c54a64a1e24297d84892fdfe4fd5d8387423e9ba5e87a0e8d40ab2434bd7f8711a51264972390298ee5fa354945d3790a3a47))))))))
(br 81 (br 135 (k 4 6 0x13ecb1dc6592a8324f5b1071f) (k 7 15 0x26abdafcc8a42a5d3c1068ecd4e15f9976756c4a8ee4f97a54eb223642318bdc349545cbd4d99127cbd486325bc7c3254d5fcc9dae2e5accfb1cdc86898d44e14662e56d319fcbc4551f8693f25e421071527e9b254ad25d7a232cb4dc952fd3eff0a9c34635551727d9635865b2ebfc347f5549f3b89cc357e9b91d62d53524bd4863f27)) (br 169 (br 135 (k 2 3 0x11f56d2f) (br 147 (k 4 7 0x24a90b2d372dd392b6d7915cb8ef2f) (br 139 (k 4 6 0x4bd4b484556325350da89c2a52a2c9) (k 6 15 0xb3c951913165acf2114b86890acf5f3864a1934ba6c7ca5ac73704c47b1507b653755b5ea9a4592aa4a8a4c67e3861b2f)))) (k 7 15 0x13f167bdb0e4e67f17196adc3c87c1c4fd515154b83a1e938bda7e3bc7c9fbfd279092149d1626d273750f47c9fa3e25f3f7fa4287a0d7a16ba89c25bc7d374bc9c96e8fc9c65ab6a7c3e1b730cf5868ab2a9a5351d56d7a5445e8c6e18682b72f48567bea0cc94d490b0697dac2963e4bc83b39ce2e4bd554351547dfe2b6aab2cbf4dcac97ea5a431f939674755d23247d31a8c5e0f63))))
(k 7 13 0x2e294c9c4e9feae9ba8e897aa67fc9d1f26b0f86a04484dd57e4e83a1e8b09d93a1e3d8ff41ec6c189f87f3bc9d1f3fd4647cffa9af41fe94c9d0f47d46c1927a9a7c708c6939365456738527a9853e5e90a52a3c1c5c98851a431743e6a21d2133c94c7c24a4292a7d0f9392747dc2b3))))))))
(br 81
(br 90
(br 144
(br 137 (k 5 11 0x127a3a86988cf94a770d375652fa2c57b351669899e6e90b45) (br 133 (k 5 8 0x28a9d127a797f1d10258932bd1551fcbf408b2a28f2dd) (br 145 (br 154 (k 3 4 0x33d290ca269a2bd) (br 178 (k 0 0 0x0) (k 6 15 0x14950d510fa9b2dcb0ad2a8e54ace942c38b5cd372c4b94c64e4c537a896f7d16193a622bd6ea8e144364ea1894c347d2f5365bdd414a8552d02dd0b1264b93f89b2ddaf55))) (k 6 13 0x23aaac9caaa3535136475755952555531938bd4766a4d6a62f51d3768629f2747e66cb26a8b97aab))))
(br 137
(br 134 (k 7 15 0x1312bd0f52cbd9a59795e26294db6ae5ef129b10fb1af6b495eaba97431165fd43a58cf9c98b5262a50d5e2eaa194a59d2d3987cd4a4ad24c45e95747292aaa2b2326317065a04b16787f8b9565ecd6fa16232c92cf47f261ac93458adce569554b4cc5150554093258d24ea4e459cd53187c9c9da4e87992b7) (br 94 (k 5 12 0x136516851a4e92f1fc5f91eaf21c651f5033503fa066ae108f67ab69889b3462ab137499) (br 139 (k 6 10 0x2eab69974ced6a1d2d4f56c53d67b6889468d72ad5b4ed54272baa874b07f5b6fa94c9e6a15f3555d1b6517ec2ad2ad99e988cf13d5b45) (k 6 15 0x5f97208d25ead4497ecf2753b4a4c92e4e159cd411593a16cf4ec9938567492865b852d9e91887a96cf48cbb6d25f7d0f653a7467a4ead9a9ba26d2727256cd4b696e93ac2abd262ad1))))
(br 133
(k 8 15 0xadd3c53a244693a9cafcad10f4fd4e5597e7721e4fd494d49d4d84da74ddc28adcd46d2b68d275253529fc75122bc9b27ee12257e1354964e9ca04c92249756acc1363b91229c9c4f11a3e9ba852b73959a2c91aca9da5248d299a953929354cd0f48d1f4a52539839c75755b5650e687a47350e725c093747d234a565137a5a1e94a4735297251495463ab29239a97192e049e15b1feaf3526b6b2a7259389adb49d5f4ad4967211b293750ad11a294893a72d12664a1f4a3a349d0531fd4e479f614d666597e81322538cf6892e4dac66abd)
(br 125
(br 134 (br 91 (k 4 6 0x2949b0b63fa6e49c9cc9) (k 7 15 0x15bd1ae7354bd2362491db54312f48e6aa8a864de4c97a5291e1c5a65e9ca528aa477b2da91a6297a4a4d6533f1239aadaa8a87630fead8d6325260c6aca5e8edc497a6491ca42793f836b96355894a247f93f8356d661fc6b24d7f27)) (k 7 15 0xd72e4ad2fc4e9125388eacaaac9d5126ce1a4aceb30b96b95a3849d5f84ed1a528f643a528929d67352465c527948655b497c8c9caea56ca66a0caabadab896d9ac9c9193c7315940a922b66a978e853e66a5a6a9fca45992f1da291d0c64cd0e9c9573548e2ad10591d4a71ac531f48d2dc5521d02708a74549b58932bd))
(br 101
(br 77 (k 5 8 0x6f0ff0ff2745cef0d14e5885729e2e8b07f939278fa46d11151946d275622c932bd) (br 63 (k 5 9 0xad2fc17a76bca861cd92772a24ed25938b987b44439ae91a2c58932438fabd) (br 147 (k 6 15 0x1262532f47c53439fe399734b2b655d0c3ec8cd727e8b893a489799e9f97f5b53d319aaca6e86b24ccf8693f3fd0d19ed1929540526d374ad5997a391629997e2750f2ba3e358996792647) (k 6 12 0x99ab71714aada5e5c9af233fc7fa1e9faf643ec6ad85cc8ea69d9393fc4f2148fa1cd727e73a191743c3262f4348ea2632b6a9a8699a3e47))))
(br 85 (k 0 0 0x0) (br 145 (br 151 (k 6 14 0xa0ac28aa3a92ab22629b50d274c99f0d1173f24e709164d893e0cb105159a64cf86acb49056a3463599627093735125475c214ae124a8d67b444e91a0e66b16d0226d3226d62bd) (br 107 (k 7 14 0x2fd0d27cd14d51709accd5743cd76b0879aed78b292a987b9a83dc9d1586a2e49c25d27689128d384b75b1254550d46a860a768a9e44a351d287174a66a0bf194751ed03174a47733c9f3f8bf4d45399e5891ad117f1770d2c13277868948ea7fa2444a6486a3a9ab256645da29b) (br 63 (k 5 9 0x274ad14b5f94e4dc344d9dc29cbf86a2c2fcdd23c77195024caf49f) (k 7 15 0xb35cc9b29629d974dd3c8aa4a59d39495439d85995ae10bd5396743126bf53c46c7e9649ce12ded623e5f9feb32bc2fe8e53cfd274d8e12dd435cd4f06b59dac46c7c59a6f0e53063a1a4e469174d83e9728f98c8d10d45d5e47a6d353843a92e8f95c478aa5291a4d8f223dc24ca744694a8fa1e895981599723e4e42acd3747d9e23a2a93670d249390a8a8bd9caf3351618ac5d7f5b)))) (k 6 10 0x22b1747d7b3fca2a528ea4b4305f8a45fa76438b9ff35292689314be2a28ed12f64a45e3a4bd5b35e6b270bf25c2fcad40abc99358ea539fee1))))))))
(br 109
(br 135 (k 3 3 0x5bb5c8c93ab3) (br 127 (k 3 4 0x233431439fa9767) (br 133 (k 5 7 0x2957b4cc39a6c62c8b9fa4698a9c29da24da32b3) (br 153 (k 4 6 0xa54e4732b6b994f5388aab7194d56723) (k 7 15 0xa7b065b9364789b35eb659c8cb997badd1d6b2b653966b3a9e59d5b53e2ea3d2c1fd83aba9ea394ea48a752597345734c54f6be2f4314e59a973b1665385cb5d431925ca9c4668e53ace473f15b1fe969f94f28f4b2cea1b563fcfe472f)))))
(br 133
(k 8 15 0xbf50cb908f4c57e589315c99f17034a069e8c962709315f8b12451e29d3645d3f5c88d4655abd1315fa2e2e57a5296e95092a5290a6b2333ca5c793718d5b44ef623c6b26c67a9cbf0a5bcc4d1614f3d8df4d15aa533e2e50c39a6ca72aabf9fb444e8c90f270b3c9d4d81beb634852a53243eae442902beaf5a256d3944e321a2794644d53f45cc293b255a5f44ad747fab4bd1024ca74478f65715b4de4e999ad7eb3)
(br 137
(br 147 (k 6 14 0x1575eca1a2eb2d2d4f4dd5926267c845fd25391312cc92294b34594f8796f35262529495999f5505fa661aaa8f25b9926895590b7421cb3458ea26d6f15) (br 135 (k 5 9 0x4d4cf0d63d956459fc9a8ff6d2342ce6a90c64295a26b972b7) (br 165 (br 161 (k 4 8 0x1175fd3717f16da2cbac246d9c9194b4f) (k 6 15 0x12948cb3a2ea7a676d0cf8ba8e599160aeb44a6ab573b3e3d872fc6899f7f12667cdd4f31891ae4bd2fc6bb3cfe2cccf1e4b3afea7b251b35)) (k 7 15 0xada7c9dab74f0b39a93156e925362f392cea79cc59d4753e6a3756f1516b4db164bd851239dab73956545317492d699ab6c0c5d218c96b32f3b26d6e574aaced8ba1d5c55ab6a79435ad192dc59a2e9babe1c45c851cd363755ba191755549605218c8dd2956e0a53774a8529a8b9bb3929a9ae06677b))))
(br 85
(k 0 0 0x0)
(br 145
(br 77
(br 159 (k 6 10 0x1669d2c4369224295a4362aa725e6b915538ade990c2e4c9539fc24f834866ea79aecf0aeac38b317af6b8b36ed154ec90e2ee747) (k 7 15 0x26a63e4e55e2a9cb864353549f6e8b17233ce1a48cf4bda24ec9dd5e1a2aeb5c9ccf90a6ab329e9b98fadc5c4d566c7a2f9f17f21a9ac9cd723d668be1c53dcb5ad8b45e4c33cf270a5ec983e8573a93a6790ab30575999e3f89c5fa2d1793893acd171593525e45b45179c867acd1739dec49eb6a783fafca71934f4592f0af570ea2b9ae86a434733d43598b5d3d3950e2f4b))
(br 91 (k 1 1 0xd7) (br 69 (k 6 11 0x689628f2662338ba3ab6478993f8952b526264ad244d6bf0e11ff16878e1ab868ce485bd8e12354fa5a9c5e992568454cf5297a42c64568f2e1689331ad7eb3) (br 61 (k 5 9 0x29cd72fc649a23191718e671917f270834e94a5f8852457ae109d5997e539ae8d15a1ad4e7f) (br 45 (k 6 11 0x93a87193842728aacc638c8a746927a191549e6f3b1379c84798c8dae868a32b309c9f45e4e2ccd749e2b5b14314cd1598d6539af4b) (br 157 (br 21 (k 4 5 0x35ab6bf4dca5acea3af68f) (k 7 15 0x232468fe41a86a756d370b9b3af68f232308a65685729da229d925c99eb327e938fe53ab6bf3029c90a8a8bf45d5b53d4b33d0f70a4e102679322bacc8e43ca723c4291ebf3185f98c3f33cfe166a7a6e93c64631fd3e6b17e3590647a9eada6e1724cc64634d4e1235661b)) (k 7 14 0x67a2e99a4f193847f029d9d7e4784cd473f9ae67d9cd60bf708fe35d1b8b1c3bb04eb86ce6b53823dc246d9d6629c5317e8f35c9f1ac70a6a46acefe14c93a2e4f9ae9e45c931fc68a9cd72ce874b068afef68b9ae4f8cf15c8f19d662324de4e9a88e70acc214e1599378bafc8317e49d0f8ba3cd75b)))))))
(k 5 9 0x56c4fa34cba86e12766315b50e5e9b93b56f5e4df1f2711b0f1351ace1b9a86ff)))))))
(br 87
(br 109
(br 137
(br 135 (k 4 8 0x2629187b4c56e8cae4dd3448c9a2b3) (br 153 (k 6 14 0x64d351517b3513a5ee54295154c57e485ba3e94e4a9665e96e8d1babe96153cbfa694db696db7b02aa89f8ada42350b50cb7a694d5e8d159a62b9) (br 189 (k 6 11 0x5567294a82a1a932345d2f484167219da1650e5250ca52ce6a59d194ed3550e462beada939f2b69194b732065f6f) (br 195 (k 4 6 0x2534512339e35692872122e9794a91a2b57) (br 201 (k 6 11 0x10b1c450d1942e728ae3448a87c3173b126a4dadaa1a168cd145265e8590b94a636912f45d29af931a19315ba1757) (k 8 15 0x635694855725e4eed22628b9ee8a4d5194ec9db4f5f9084ee6294a5f5f2dd0bab9cc5f92f48c9aabec1cec85d5ce643132689695896f60515648469af8d2626ec844da17575e96e8b286a493116e85ca6ba8a92148d2f465355248ca6b3b0b743b7f0c4eeba8a97d4bd3bb794745d234bcafada85d5ce62c4abb24abaf4b745edc42c8fa39354e69e465619d89ad1d5b53ed69790babeac9d859e6ab6a176fd595f45d2f48d0b2be85d5cb62649529c932c4869ba42eaebd10ac92dd179f))))))
(br 135
(k 6 9 0x1232e4dd13137497a729799821d3c651325316ed191b5c1ae7b4c5729311a85a6a1254e90e47c2da2374bd27e8ba6697d6cb9ab647a7f0b4ee32b3)
(br 127
(k 6 9 0xbd93555e7659ca79fa16b327e85a4c85a1a273194749b9f89fc96aea5d0ca8a6ad797ebd8bfad94e4e68733)
(br 133 (k 7 13 0x12368d0d8b5fd5b123a79264e424d734b25e869b28649a662f89aae6a1d5d4f4ce465bc9b98848af52ed7246bd9439f835aaf4f5cd439985894ac92e526a717353e6649afc2736f50e8e2d66bd1c8f50e6617264a6c47926439394090a6497a52b46ae29699d0d7f2fe7eb3) (br 151 (k 7 14 0x59d5b2c28cab73353c25e9699d0c2329aa86b12cc5887f5291ac9232589922151ab92de9a2744663aa0aca86a2a811365fa443e92a4891ab92d2d5972b15e89b2b64da9f5107f4869b192974317ac2a9264b750d2a3154cc8c93) (br 153 (k 6 13 0x29cbf11a5c966a1ce414dae4786317f9735d66732324d48dc9b4e33935ab82f4d719235354783d91f194d56605347d9d574fdae69d5735eb64d519a794f5cd6f23) (br 73 (k 0 0 0x0) (br 145 (br 165 (k 5 10 0x13106bdecb3bf8abded6f45eb69b53cad925a7b27511223fa42bdcd4b084329da229e9f43) (br 159 (k 6 11 0x5cc9ba389b2b85326cfed72bac197bb7d0c64c5355d435e85f455921365f5ca9c2df55b988e29a9e64c7bc584755ece6bafcb7b5654519a394eb3) (k 8 15 0x56c53dbcbf26a5a521478f62fc9b23535ab9354649bdb96e8b16d5468ec189a91f572af67b784adbe9e732862cd43ab96ca7935ab96fab05fd5d4f218bf935abafd162de7c4669e2cf6929e865456d4d44d9ae53d0eaf93193a7a865396664c4315b76d4f21a6c5b14f4d9cc4da6ab3abe1ca396729e865fd43ada2e0b99a96ed114e652fe5c91a1583cdfcb92350a39a6c29a9da4aa4dfc9dae536167394697f235939aafeaf7b))) (k 4 7 0x3262d8c9a733fbd89f966b95a6974316673)))))))))
(br 85
(br 137 (k 7 15 0x20eb90912c4b520c9b254dd274c6d114bc7a1f0d05ccd4b731af4344dd23d6a0fa4ab457a5f9323449358a2c2349b4652790a9213950e8f2743e1a19ed120c9526c3d99e98a0eb99aa7c2e50735aba9399e9894b17) (k 5 10 0x4cc7324da37b1a26317f3f17e49a2ca1c5ca19434ce6a1a3351c96ebd))
(br 133
(br 89 (br 95 (k 5 9 0x2648b26c60e9abe895ae95a5e9841591e9d0e14a4f64851e93) (br 74 (k 3 5 0x14d4749b2f4ad) (br 144 (k 5 9 0x35d3f0d8bdc38d24ea6c529268989d29c8b24dae34b44a691a4e89d5eb4a4292f19) (k 7 15 0x4753f575492f7351272153a4592622e9ba4e4351d3626c5e23c9b51cf243ec22fecb91e585479ba8679569271e4834b07968a324f0b523479568a5d6c6968a328715ab2a9a4666a5e8bda4aba26735575a313)))) (k 7 15 0xbf44d21242abcd493893c8d6933f1ed107e950cf898734194d4c68717162ac8f250e425fcfc9097e1fb465b91e2fcb13441a2bf254b15e99f3517f3f0954669eb9c864629c56a3c479473dafcd7998a74c48c8d1999368f0d63c92ad73984ce6252a9b1717e5b9af21162a6af42528cde459a69aed189a2c9f8a51b52a2fcd7254b72b51614b7b22c53a969097f3f02b50e462f98da293))
(br 77
(br 137 (br 147 (k 6 10 0x91344b72724fa2e53d494e6b650ccdca49bc8d17bd94745e970d28ea4a8222e2f55117919669892f4859f3513e2d56715) (k 8 15 0x117b5ab7a914f39b76e1b56addf4434e6599358bb873b13b9aadab491a8b0b9234cf22e6a234cf5a6da5a6874b2762153e2721f2351622e45cd55fa5e7cd1a965a4b12e48d33d3e5a48d4585b68ab496b6f59e4c41e964bd661d94b8be1ca2a52a494348d2f3992f48c4ecec756a48b42886a932f53c91c5e7250c67967295045559f172ff23a5dec6895590a1a8b915244bd2dcb5264c9126792551a1a25991a98d74a3a7721bf917344a6c85550b3bdabe5bc357357)) (k 7 14 0x48490916ad86c39a962f172950b49728525e5fc9d39bd81f49d1607c4fae527398838521f51c4a92c5fdaeada87272e6966b0992e4d64a97e572420ac735f94b4bc5ec84bf68895235c29d1390ea94c9ef641e96930851e65e0f30713246b5e961e642cf))
(br 145 (br 89 (br 69 (k 6 12 0x3445a95a4a9c5351023c94d45d5a4297a4c92a4845638c648c95a8392a5f9028d1075ac4ccbcd6344f224c8f5f92ae1) (br 61 (k 6 11 0xc92149949d692e444cbf465324795b4d5271a468c653a1ad4e632fe9aa4e344f2465278989d2d4819097e710ad41c7389a96279199088ca64a52b479204935fa3423d6a4697a20e931ad7ee1) (k 8 15 0x8c89368c4c498f32f0614649d5ea5450d3549c83a364241c2f61453344ad3c907346262e4ad4a88f24d7e2424a97ebda269360cb0a276f51c5f95ccf15d2c5a99e34499ae65329b1990a96204992e52a4d4d14662651c5756d7f3b0e687892d0e96525179990d526f645c995250db68bf1264bb44b99391312733ef649e26719a9ab485271cd3326693dec5fa433b8c85e9324992a4f89f9da0f7b25e2b04994ed114cad41e865ee6a5fcbf93d2cc6264bd2b4a5296a725c5fa4c83255c26b))) (k 4 6 0x52c869a35b2969f1327b16e8ca6a8b)) (br 157 (k 7 14 0x1e487254a4cbd2125e838d62b85ac1d274eafc87a2e5265f5b2923262e41d579ad9c324c26789084768b2a611a24a8736933cb932ab499e718caba2f4b9324bfb565ccd4c648420ec92f4c22b99e539733546890abb0f31ad397a3ddbe8713) (br 69 (k 7 13 0x1214d57b1a252c9d0f2a29aa329c9973fdc24858b4de4e49c5a9a225c1d0f2390745d0fcd81aed6258f7074e50f49ef624ebf41cd125e5ae671921e93cd49aa4f7b898a4c9d0f45c68c4eb6b311a9aa0e32e9ac5d0f17e3d9aeada6f2711b135999f4b) (k 8 15 0x24e465279092789acc49da24aa42242a6a829aa2e7f9734de4e6b1574bd338ca4e4d51746c4d3f59dacb58a0c4c44d2f2156f4e4ff99a4e9fdad67431a29a90d344f64752759c5f93eb3c5d0f22e939ec52517939a28c93351d279a9275844726a93c64d71325e45ece3d919232d189d0d675b14390a82a4a2a234b91c2a1d84258763597e438b8a1cbc92ae69be3e4e4d5178789513c3da7c631ac94a0e8b831ad656d473ddfc52b3cb99a86311cd12fe4e51d3526a8bc1cbf46ace274b))))))))
(br 135
(br 101 (k 7 12 0x2e32516f4510748d3a4b89711d435692f44c79274ad59cd497a962e9633f2aa6ea8a979631720e515254e89da168ba53456ec84224b108f58a44ab0ba979a9babd1415868649e462866b09135c9c4d4aa3fae6962529acec3ba4e5cd2cf215fb0a633b50e42296aacd5272dc6ea63438989324f232dd4316f73345630d) (k 7 15 0x51455d4f6735d5b2b6319254d4f2286869af4b22d3b90892a4e8b4d65e0f252cd643c954349ca1a773528643d5666274dd0732248b5392e4ca1c25d0ead24a9a9e46eb0a68c8616b329645ab610e9fa42b32de169316e538a59169da5f35296adc9c9da96add0d67130d63c90e0b3b68b398a9f355549da5e2966aa096d56d414e6630d17b218991750c52926871e5212c616ab))
(br 75
(br 88 (k 4 8 0x8ab45566789f8c69b6b84dc354efb1af0b) (br 144 (k 6 14 0x11d50d3541c4d96e9985e902458ee7314c932ce4e49c9b8b93383b2c9aa764d5554352950d271fcb76592645864972b34dc8c6e97a1165e96733ba88b2ceae2f64b0b) (br 151 (k 7 13 0x8fa2f5324c93a6ab309393a3f4327e8b93b21d6631865a76b33586b39835acd164988facd1755ccc92a9217b259f8b39a8b3c7535689432a6a193e1a13d654752547c8224ed14d50d35bec1ac7312cfb598a1aceb60d639acc3333cb7459351fcb7658b32dca74dc8c218dd2057a5d) (br 46 (k 2 2 0x45cbd) (br 172 (k 5 12 0x47c9b2acb31664dc8d0b05e9fd964f99e559ae4d89f33d1f7d8b37fa1687) (k 7 15 0x4ed4345cfb42c5c9324092342cb3abafe51535a18cb838fb22c9326cab20e1dcfe4d82ecb0b94f9972342f5a47c8f22e83b2c7fbed0b1672312748d299aa928685eea29ccb2ccab42f2216667c8c1a2459666b38936cb1989386b8f9f647acc9b13e37c8ccf12633d0e3f936cb42cab208d733d2342cab1179ab2eafa861ae4e3fb2c9f4b))))))
(br 147
(br 63
(k 7 14 0x2dc8697a11258af489b453a2747b33d260774790e458875fc34bd4c845a865b8bf49c355acb116344499dc91af48b659ae4fa6cb98732de8649a66344cb2e490a62dd5945c9975525f1589aac458734cc9344da2157354957a33cab8bc2c2fcb124ca515a52adcd726c97a26ab8684994a5b9566e9ae4dc36924555b22ad148e6a24c7b22c9b35cab9f93efb)
(br 57
(br 85 (k 6 13 0x11f22e167471272f45e1ab28cf2ce6a8ac4d3b26649a7e8f8d12cd9ecb1755893547e262ce5efb08b67a7f0b) (br 125 (k 5 7 0x930a6d1132bd1169b13f22d3665b5c4cdae49a7c4c97e5293e2b92f44d3ab3) (br 133 (k 4 8 0x12347c8f9ae89acc4db2c59916cf1165eadc93) (br 137 (k 5 11 0x2749333c5f99e5b89b2dd9649e1c531315a5966797226d3559aca6e9354362b2f09927d66d7) (br 145 (k 4 5 0xd752c6b13622ee6a1cbc299aebf) (k 6 15 0x13347c1e53a32c871dc5f35acc7b08fb2d66d70a523d66cf133658f6bf0ae99adc5fa7c53cd79996e5f867afecb2fe764fa2c869a299a4c49a3e9b))))))
(br 161
(k 0 0 0x0)
(br 45
(br 69 (br 85 (k 3 7 0x448ea58927134ed0b) (k 6 15 0x6b9673354c6324d3b26c979fe47832a3c7718d966793e5b9264da6f2313599a4649966fb0bf599264d8a64f9966bc4c24d7e6b99f0b)) (k 6 12 0x3b90ecb266bf33cb727efb27c7b11f18c9f9989f34626ab0891d62626ce1204ad3c8cf27cd633c6b5facc25f13599136796e93))
(br 39
(k 7 13 0x15a478471ac6f1ed3a48cfb44d3eb322685966198c62b93a67962ab14a5995a5f96e21d56cb1969090247d134846f4fc89cbd6652d236796e2ccb74fa4c5b9962b92616693224a6678bf4ec7090efb42ee223d132c6cdb2cb733e5e112fb4c48f2b4b355867aacb31669d27dae8b)
(br 27
(k 7 12 0x12344c49a274b1232fd967d94954e2715166558f4559262fd2327d667d8ac59b06a99f69da4689f0c7da163d99632ccf4bd2655dec4d99e5b8f6558cf5990b49d8c4987f99f0b599562ce76156932cdf61bc49afc9f898bfa6e7da279d1ba3ad6c65cbe468b)
(br 21
(br 69 (br 103 (k 1 1 0xab) (br 73 (k 2 3 0xbf1bc9f) (k 6 15 0x16631afc569748719632ca52dc9f9193689a16599ac4f9365b9ae52966390d74c89f688f24d0d6570791ad1e7f8de4f9d4689364f96e85956b1))) (k 6 11 0x42cfb4c94a1ed3a3ed3eb316e4e8722b99e58aac479565b966cb2260af2307d3a97e4ec4d669b1a2869214bccf5993e93))
(br 15 (k 8 15 0x68a428b9498ac4d3b42c6324d5348c7d897acc931ee464dc5996f3521565374ad9ae5bd551589dec559969d8ab24e1615c757d8b144d2f8ad8c44d2f599ae5b89f15c9d2c5562ccbf6589f234b732d273307f91e5fccd66319264d95626b3317e7096e5593e932cdf621c49afca7927212c61609b3873abf059dcd37cec84b12eac18ea58d6c3ed6665cbe4628ea0cd4dd4555512656e6aaaa2b490ea49dd442d565b93665d7c8acce268b) (br 9 (k 7 15 0x21a9aadf1348c2f702da996b324c645664bec75123b3310b3ed6631aa62ccfb918a5c342d1345d26aad37565556262cc6354d1348ef611eb335cb732cab13e939981c6592332cf22e90e5062633d7e5892344efe92a5f15266498c617e47ccd66166cb4de764d9564cc9bb1e64a4cb37d849afcff0fccf858bf12252b2cb342e46434ad1666b134559d455ac6268b) (br 69 (br 137 (k 5 10 0x1624be92ba92699931296bf35242dd28e588b33589f49c349aa9315) (k 7 15 0x11e5f8bf3306b21cbf99acc631969ba4c10e5897e4fd6d73998c69bcec9b2ac4d6662fcb72ac9f4988759bec2ae662fc871ad662acc62fcb72ad270b04d9c39d5f885e764253e96588b311e6ea2ebf2c6b617a3ab2c46ace5f23)) (br 153 (k 5 9 0x13e4eaccd72dc5e966318ae4e962ab32c5993e93) (br 177 (k 5 7 0x2ac332cc931363d956435262fd663d2965f96289a5f15) (k 7 15 0x1ac3d21c8585acc59a169304f91f4b4bc44afd66fb06ba7f4b1aebf4852f5996e49893659f7230a5cd565457524848ba9735456fa27d6f132269da466b5214bd139a897cd69652dba26aa5c348d37595429233ed1342cddb68b5d2eca0bf47ccba5a16b329697c8e3a1270b4ecfb92f0c1ec9b32cab89a7619e42ace161138f8aeb37d8b3a986599e55d2c9f54d0b49a4793)))))))))))))
(br 153
(br 63
(k 5 10 0xbf35cb74e49327c4d52189aac6e890a530747d136890b475154d57a48d16cb09fc7d1d455a2fb)
(br 51
(br 69 (k 5 10 0xcb214ab12f4fd664f97ee113f5f92655c2c89a42b72162acad27cb37d8892c4973517e8d) (k 5 15 0x3c8f69d29487265c29aa16b310b6897a59972ab2fcb72165bb2c93))
(br 45 (k 7 13 0x4d626908f227ca7359353857eb32dd0b26a5ea165bb2c8fa5e9faac4093e9311770a6a3fe1654f3e2cd1a525172dd0b1a28395a8d4d6de56d553748bd15259c9555151d4285facccb2ad0b9f8e12362a8b) (br 39 (k 7 13 0x9d9f63d89f112bf3593f85acc4f90b59aac9aa168b89aa16a71ed025e8d15bb2c32cab6893e930d154d3f4d5f690a2e4be46544793248911aa9993351322995a5fb8566374b335d451226bafe162431327f0b45d562dc6bcd5968b) (br 33 (k 6 15 0x8d2f51d22f391353856635cb72ae16919967ddbc3856691a2665a17571f685cfc4bcff2fd665b95654d264f827cd69da8685acc7b2ad2332cfbb78fb42ccb25e5facd1754c9fab8cb3ed2342e7e73) (br 21 (k 6 12 0x11f2fcd67d8f685acc59a165bb2c5993eab2a64fa4c65a163d8b37d9275726a4697a8e8d12f4b345e7217e47accab57ccb24255adc55c2c8591b35b7847acc5bb2d1342eae8b) (br 15 (k 7 13 0x15b22f555b4dd515251666e91a5e917a2a3a850ab708b32ad1b150b37d96e858b32f4b742d9627d260bf709532e66aa1acc55c2c5bb2cfbb785bb2d0b2ac42d664d596559f76fdb88f96ecb2ac9348c97bed0b9f8bf41d876cc859f77135c8996e49cbeae73) (br 171 (k 5 10 0x3444951a2fdc22fc419a94b31a86b31ae5bc2d130fb54cb99aa865ba16cb) (k 7 15 0x14e4793e7f97eb32ac55a4c26a70a874b4ec7b42c224de859fe4797e8b59853916b32dc9f23d0b558b722cb96588ab45492cdf76f1254d67242e7caa9baa2a3a1ec8f96ecb24cab48ca1a5efb42ce61259089d4397e732c47a26a5facccb3ee2b3f)))))))))
(br 69 (br 171 (k 6 10 0x2b25fa6297a46fb2730b0b324e4a8aa6e5b4e189897ace46246a733c4789e67ace161f73526d974b) (br 177 (k 6 11 0x1672341d1742cab246fb09b2ccd78987f55a767f89a94b2326d5f41d13659135851d7d92945d454756b486174b) (br 183 (k 7 14 0x59959a9bed170bf599972341d0b2a68b9fe0cf5165e7fd4d834ddf65586bacf532fe1627e94a430b4bd1741ccb599455b50d4d51515f384ab9aa422344f8ba6f07898708a697ab6b31369ab2c4857e67c2e474b) (k 8 14 0x10e5facc5fc4c5ac8f8592f7d90b918dbcd4d76593c4992f45d07599472bf0b1ac9389897afc9327ccf9188bcd49b6599c4f99e4995665894d7c8adfe2632d0b919fc839265997324b53455f627297b2cb391a173f2468992326acb42d5f278fb4ed2342e7e52cab4ecfb48c6593ebfc4cffab24685890a5e8b99683acc931074e66220f3542e4294c4c4bd664f99e2949b65c8e979f22eb3a8eaf93e7fa5e42cff45d072bea7c4d2315fdb9aecb2788bacc9344ccb25f23cf8b32accb29f1348cce45cad95ba99268abec97c8d0b9fe4c455f609b2fe5eb31fe46858732ad0b60c9321665a0eb324294c4c4bd5b598fe89c8e977b)))) (k 5 9 0x1fe9d93b978539370d2f64683b2c5ea2f0b2522fe2a91893409294bd1f6893efb))))))))))
(br 110
(br 99
(br 101
(br 138
(br 142 (k 3 4 0x14924f333ecdb) (br 112 (k 4 7 0x49c518bb4397f2325e96a7a9c96799a4713) (br 172 (k 5 9 0x10e2296a892329c9369115d25d7a5688726d6a4892648c93544db2dd3a99) (k 7 15 0x13345d230a92d52e56a621a43295a5a9263aa447dc785f1f53a599274650e2a493a441916c54b127d0db3f9368ca1d7b412461525ba32a8a6475a0dc42cd525a89ca9ea9c4cfb45c4fc7eaec8d7a2f4eb65))))
(br 90
(k 8 15 0x14959d0b3ecbf2eb1348c8b9564393d44d024e50d288bf44c89cf4bb411419e8812269cd065a869d45f8bf2a682568ea90dc43a91224f1327293cbcbf4f6822fee29927aa2945247616257527a5d4e54a5244bc354525e9ca4f3d4cd642b50242ebe998aca7a1fc752e8f2732fcc2a4e85ae286a1c9b4cca49797e54d2989a425d43910449585392a49ca243fa667a2849986af493a3e2428ba5e7fcf490a5a97c9e860bb7512561264ad9993347df6484bb2a6471d)
(br 82
(br 78
(k 7 15 0x10d12347d27646aa96a7a64481a2d04b0b3a1a88125d339521a4f683891275253da0a5ea2df496a1aa2945a0dc458682a4899a28593467250523868994e67b5911991a260c23dc8d1710f2f46448c86e648415c99919b63f15229c48912a4892a96f22f392ecd644d7f45d2f4d)
(br 60
(br 172 (k 4 8 0x55095754e497a73455950d1033d) (br 112 (k 4 8 0x48c9927e91a2ea9165712050d) (br 184 (k 5 10 0x2324d97326d3125d17549314b4754cd3490a2e7fd150d) (br 190 (k 3 6 0x52472348a94cd350d) (k 7 15 0x2243a9a424289a6a1a511450f4650e232a4d52c283a25d31229454b61a434ea99132810a96141d1150d4c891288d240eb4968b2d2459484a9a6e841d4d25350d288108aea96145107498914a2a5b0d1d5322650395)))))
(br 84
(br 73 (k 5 10 0x171505894c44f6624ba655f0e23b912ab385171328b9c30f) (br 93 (k 4 9 0x3b9127b2cc44a8c44a7c7d2049b) (k 7 15 0xee6f1c5463d87b55a44378f63ecee970f69b312348bf4c83fb2a3a26698d35455051db8abe48d1f70a2e8f1464d9f45be8a1c88a1e84d1f4424f49ed15211aa042a851964fb4f6e608502891024b8fa1651257)))
(br 42
(k 6 12 0x384a2a1abea3ac4ab25e97417ab890250b86ea351a55d63aa2a5aad25aa2a7a5153d436b2711265d91612e499770b1d471488911c4a1709495c459485134d)
(br 30
(k 6 14 0x584ad1b6438ba5fa645ea8256a842e97eb8b44d288eade328917e2fe9ab28bfa2a7ae111dc9b52878535451cb12a0dbc1d15a972ee1623a4e26691cbc91afc8bc4dc291)
(br 24
(k 6 11 0x5351d435392b4224a127ae14c69a27a5fb86aa8edd4504ad1c512689c2251c3450710e2bf1a5214bd763a91291)
(br 18
(br 48 (br 162 (k 3 6 0x1c3855250d34521) (br 186 (k 5 12 0x17b525176d69abd665854755523ad109134489a6a3b21) (br 222 (k 3 6 0x28290d550d474ad) (k 6 15 0x8cc7cbb21a90a8389097a73a55569a5f5c2a094db29219e8e186dccaf9b62ef4d99a3a6b2fac4a3a2913248cc4d2a3aad)))) (k 5 10 0x12127238932590e62b5765d11942cd6510e2690d24d0bb49cba9c8e256a24858e275))
(br 12 (k 4 5 0x484ad2049e8ba90d1475) (br 150 (k 4 7 0x2ec8943c25dc2afa17671d48b) (br 162 (k 5 9 0x174bf359cc56a5d392167daec4085943682506e242dc21769a8ea4261) (k 7 15 0x4853150468919908bb3857b4d1a3654748598970949a08709368baf57161497b444894244c869a224d1206ca20541aa9675c493b45218e984509228e94d384514755968931556e20d6420114130a420c36f13cb98d698aec98a5cbaab3390bbb992f2ecd69c92e98e969a2eb4db28909863a384909861a0d)))))))))))
(br 162
(br 42 (k 5 11 0xe123ab8ab2b08e248a046754d2eca4d129a9d23aad) (br 112 (k 3 5 0x992a4bf17465) (br 142 (k 4 8 0x284bb0409959f2e9321295aa9) (k 6 15 0x1390beaceac90e5fa5e9922961ca91747d2f284bb41175584ada0dc42a68268d94568ba17c9b274ad24cca4fd3410e3ea653a6890221d5a33aa9534992b4bb29))))
(br 170
(k 5 14 0x27a378f65b975c2a95c5590bb4d0a1a7aa92eca4d12c2be8e1a6a744a51d558db264895b9a275)
(br 42
(k 4 10 0x204692449f2854d1c4b3344ad)
(br 34 (k 3 5 0x23aa9264509d4d1) (br 194 (k 5 10 0x5ece471264d1136ad1e41262ba651d204e1549a217a59a4499344eb65) (br 58 (br 78 (k 0 0 0x0) (br 104 (k 0 0 0x0) (br 86 (k 3 6 0x2052d5c4995351d) (br 76 (k 3 7 0x1491650d1e4a31b4b3) (k 6 15 0x1ad224484da4459326aea05462453e0ba1fe9b751123d0ba859b542102a30ee4da448927ca108427c93615376a136911a451936812249f2874a09b48a8c9f224a1caaf426c8f4091250adcb3))))) (k 5 10 0x27ca32049c8ba40a3a70aa4910911cc9b24d525593e44a64d1))))))))))
(br 91
(br 156
(br 148 (k 4 6 0x3447091268d54435f65dad545) (k 7 15 0x5150d574b2a5e919fea51a5151d4cb8a9d2889a666de947a144715250d2a53a968549a2a5ba8a5b2851c8eaaa2d34528ea0fbb3e14a94355d898d697854a95156dd042a6267fa46225b628c48e9a61528ea5aaf428e4622cab57626e1))
(br 151
(k 7 12 0x49c9716759ccd5326cab0418d73307e3e879369baec8f906599265193753d3620c50d3717a6d772313322ac312d4f8f93687b6c13ae12f62a93893d4d0d5584bc3423cd75315c8aae34724d360d699a5ca917a4ec55b713)
(br 166
(br 58 (k 7 14 0xfb36d0f42cab2cd37095076ea5d542264f2254d2a84bd1e8aa4e99225291ab513689849e95a4d912649a2971751252d4c97a649a27309525c4f4c9755093a5e9a23ed9212aad4870a23ea1224d12f6cb5d) (br 82 (k 6 11 0x23e4789d598974dc2c4daecc31525188fb3ab290c8c4b4448d73f4ce3e47e864db6c91a628f92342d1f9092e4f4a3274795dbec4c9124b95313) (br 42 (k 6 15 0x950a934912224732914448d3f4cd2a2549d2a546cf923b3a42898ad2770a254ad2a6eac91165db8428d4270af41a4ba4a8731688a289c21153a2a59355) (br 74 (k 7 15 0xbb2bc971e4a92749b2b44b952d1224ae87b505764b952c91a23c8695095264c742bcc23f84d95ec486e26cafb797544d57c09855a279921a47f36caf1f552991fe91b845d4773e8bb1ac973487a2bd126486d9464d9844f4c9c2bd) (k 3 5 0x899b699484e1)))))
(br 176
(k 7 15 0x9bb170b07fb3ec5ace176730d332f631699a7c3fdfe171353c504c93a8a34c92128d7aafbec89a9edb24e44d3d49d21aea1a4f4db8e8c923aacab470af48eaba64984a917a54956ead2870aa44ab24992524ca74275328e9a2449d6aa17695184709024caf4d12a6ca4b496d9490cf47fa830d17a55abf1d5285655348e429ebec87c4d6a4768b43)
(br 181
(br 161 (br 162 (k 0 0 0x0) (k 6 15 0x6dd3c85cf4d101f50244af4d13252a2f479384d1224ea4e8792556a4912d4a94a4f56a504ffaa87f2aeca34573ce97421aab57e82b28ea649c2711274dae6a7a7a185b6991415653d4752a5296aad)) (k 5 10 0x13759c5be468595d4364ea3becb3cccdb15e26693d071f131277d926899b74f))
(br 186 (br 161 (k 6 15 0x165a08998e9920c2691329b1f4af0f4509557a70a54385414753748d134d8bd325f62f499224d12b616559b67525a3caca4867a1e4ad174998ea948f9fea9a174512a8ea1ab3a269e95947642b5) (k 6 13 0x9528592529718e9d41472351d277d95d2a54748cfb89a6649d49576166da647d84aa4251bee668991328e164cd0b6daf4e11f75f)) (br 191 (k 7 14 0x147899464fd670b2175330c93a3a90a16fb13189a7edb3fc3452a286ca5a89eb7a96a54751c28ea94b516a9ea5b65514ba2ecfb62c7dabd5f23edb38851c2d7b30cfb36d324f4b547475694a55155b43) (br 196 (k 6 12 0x85cdc26eb385d9cc32b251a42fb53c4f95ea7c4cb9acea7a7edb13d4a454cb51d434a5ca92d274a53a8db565975cc8ecf4d1aa8a1344284924caf4a9296ca56438c8487c4d6b43) (br 86 (k 5 7 0x574858bb23b59a1a542f475616ba8ac4c7da168993e576873d) (k 8 15 0x152a293a5aca415eb5949d455a9491b8489b247da26055255925e93a5aa6c4853faaacab6aba4a68b730ba94b4519a1889a42d1464771a895324e14345d695652d51524e744da665ee2644e162b34944c89c34a7d9df626d4f6d8c909e938c254a545493b550c25493aa515d4a89a3e94a4ed144dad68624efb53c91a171311385af628df6565134d9b743d387da173d2171336f62225191368cd0f3a27426c75a1a8d6721655c4c4e8ea8ab6f2699))))))))))
(br 86
(br 156
(k 5 7 0x1155754d0c4b469aa529a52abb5914d0f52d529335662abd04550e8a3a97b29)
(br 151
(k 6 11 0xab166bb11f43e868b8a1c7c9b43d7693a2ac3055dbc4d896a949c64c56a650d332857b534a95162e22b5b30ecf130a9455664b5154d8a95185198767524f64b4b54557723)
(br 138 (k 0 0 0x0) (br 171 (k 6 15 0xb7b26aea65292f52a612324f25ca924696a2e25ca98ee1426299dbcc24ba944b53189966619f74511dbaada2e275ae8aed9e5a4b54a4752d5a851c2cc33ee8b43) (br 161 (br 90 (k 4 7 0x2b29eacf1d4a43f9129922675) (br 162 (k 4 6 0x8bd3559176619f71d1bd54ade5d94329) (br 82 (k 4 7 0x5644f6de285764bd349e917bac752d) (br 74 (k 7 15 0x17b4132498d353d4748994659a165dd9cb8a9a9ea3a25ece752ba2832344d1f4653113264d36ea5d63b93132264c9a6c3c152993269a9e9758ea53d50ea64eea8ea7a5361fc5127a09194ce9a9ea5a94a3bb52b29683095299a6993a5) (k 4 6 0x20499324972628ba929ec9d1d))))) (k 7 13 0x1844f11d2ba993089e57f024b8bd5d89954844d2d4c6ba54a64c9d283095244a647512244af4c9baa5442c7f26d5f464c24cd311acb33ec9b285764ba945eca5858a35edf6898623584adbcbb2a4baa793f45))))))
(br 81
(br 156 (k 7 13 0x12336d369116470a849d226c689b38519152708b69a4650f22c751e65a614d15253a4b54386a9470941149ad95b54c8d4b5523270a8745044e9aa9345454b54a0e24da953a3a8bb1ac755e9941746524c7d5493a26c7d0c2992857aac8ea4cd3f3fdc315) (br 166 (k 7 13 0xa55d855d3f52a5b8948552544c4957baa5aa9b28eb231c33309b548e655c4c648a13257a225322f74a38499a28c92f4ca4fcb19769f894b4dd491a635d4b545b28e1144c92650faa99313c8f91e89926a92267da5cbb09ba893a1d1767dd9c44d524b9770f528990aa969cc3257a5995696a5cba90bb2d74eb43) (br 161 (br 58 (k 6 11 0x11d10d4f6ea968aad29cc0fa4a9245d5857a5995697057a6ce14a9614fd3dad8c32cd134ce5e55c9c0fa4aaf48927492122bdb09335d) (k 7 15 0x5e9338d27470a7b7505e92499baace50c74709612657b5d17a87cb4aca53a513a5493214d5b27aa7a55423849e932b0c76a287d545e8c9264893449242d3fb38e187857cf5436523a949334523a5e8bd2489fd96ce87a8a6513647a3e598ab38489966478d45d1567113699a89512649d0e8b323ece22687264e12f61ea5)) (k 6 13 0x2ecab23c1cef693899c5527ad896a2b5b3228ad3d3743ca797e9b9cd365949fc54955dc8c99a3ec3097454ab5eca949d4586811f7b51d36ad9571525b27a995bb3c4c464a98f95b3fd36db))))
(br 151 (br 93 (k 0 0 0x0) (br 61 (k 6 11 0x295150c28ae547312cb1af67749c3fa324da4e2d6a8c9c7325e86c323e22e9959ccc5f9524da864e94357b6cab) (br 71 (k 7 11 0x1c28cc4d3750d866b48cad8f216a52c9c97a18a916a4557a6d0bd4356a52952992be269b13626d5e398529cd7e1436f26d7a1224ea95459c8a52752e2268babe2a22ea5254578e64493b6f14f4f6ce4751fa894287e252154b6c24a1e0b54c8da57a2f134d843a6e8661a66b3) (k 7 15 0x20cbf0a1a6ea4ace469b0a1a6ea7c8d37530975997e418514994349d9b26259d4ca9d6c54e3c0ce1acee1461ded7124e54c5d37134cc9997e514285023692a54d4d855c454a4f0d89aac26efe26c934cc8e464ee41acea7a868f915106a926d7edb)))) (k 7 15 0x4cc9b2ac9ea82fb48caea1a59d53ad85ce2eae945b1b269bb5833d0f4db0d73bd84116a5d1bc93246948be57a1e49abb7b4592945d5d5597b59df71309b9188babac9a6c8b89886d654d4a5f68717b5762622ab326e46bf1524e8488e2434c28f09a0ea6ca1152930b286a249d52823e55c669aa0984bd2249d3283293aa9152bd8a94d4a4eadb))))))
(br 93
(br 131
(k 8 15 0x56a871d53458d679795e10256aa54314a46ae264c666626719193439d933658814a565576471711d4a4815493b64864ccc934f9ae2a44a6669f65a96a1cfc6192d4fd5d45491a9699a7f3726eaee2d7d5bd0257491a87373289fced6f52c4b6328bccd564ed234cc4ad7652bd04f16b290c943d2a6345cbda185493a8bd34aa96b29998aa8ca52b24aea5abd534554a52357da6a749996a9ba872991c84518a1cb53d5547f234715291d505526488d534ad94328e9645f32a513fa1a9651af4a114a50df44be876f55854d04aaa824ad34c94e83993e42a042a25d5363a29481a0aa42447b8ea9aa0a849da28b4d0c5be141f4a35492a2a53a50d93550a1a196f650d240d1652db)
(br 101
(br 134 (br 95 (k 3 6 0x4e52f9dc9d1714b23) (br 77 (k 6 10 0xa1a72baa972717a949639d93b18ca9a195b50d3f91cbc17a48ceee6c992656e464fc9fa1c3c9790f17) (br 161 (k 4 8 0x514b512743d024baba2a4bdb995d5cf2e65) (k 7 15 0x624a8d357509795c83475934299738b12276a5e8549bf91d326ea14acbc8cfb45e9a7714a94ce42932f4e64e9d85bcbc5baa33149d298792f14b4d5d6477306494b2f27d3f1659787a4bccf27eb73b939394b52145ca5a428bd35293261e2769fc9c64db452b84b75445296a3faa25b8bc4e9c264906461293847fbdade5bcbd512473f25e94aaa9faa29cc9df761)))) (br 148 (k 7 12 0x13d13e909668bd34d0a7aaeabf7f0d659d85391664869abf8a6d3c9b4f4ada1a73450854091754842af49f2cd5d64942204b31f45d3268b6506b2fc878b850a9a8590d54484b345c4995a599525bd0d0210a8112459224a15ea72b5) (br 78 (k 6 10 0x24444c848b2cc4bcbf1fb122aa82a90b32a6828109f22a9214a42c5d024f516102a55551559952e129a1534d2824542aaa27ca952a2ac9) (br 162 (k 7 14 0xb9a62a0abaa9282b52845491621d6650b2452942a4ae654abae123e8c8c92ce1eaeaa6474fb47d3e16ca114a5095a64a630f14a54a448ea82b58b87dc74c990a044895a5a92424d3350e2e45d664ed2f90870a9a64c5d218792122df65714a286ad4084d916b9902a524d525051d5a8b9abaa96482a902aeaa4c94f8b0a3aa52a45490b4d3264265) (k 7 15 0x5e91659953655c55915250d345096654d048b966e124e979f68bb24a5a42486aab2885556ba9e85ea9259a4264cb65e2432d654acad487a4296a9493a5b65042a7b7590b2a49d175aaca596931d0a98ba4264d5442d76c223ab5155855d56554d55576fa25abeab2b527aa0afaaca9454e5b65574b0d56de81)))))
(br 86
(k 7 13 0x2044494254852b0c30e3e50ccc98a54a9978a99c887a54b50814a96a63a1c5c548a2aa69a7da72cf102a6a529c93aa1acc489029e90e205460a13094620d1d3ed22ab19425e5190f7596a7a8152848aac654a4948a1d044cd6f2996a3a2254faea052a10255cbe2abd)
(br 151
(br 66
(br 81 (br 109 (k 3 4 0xde3fc7d0f) (k 6 15 0x10d4845fa872743c8ea7e455a11048115ea61365396641af495294b52861a4ea6f2323e93a43330a5c356710f3f5e9aefb)) (k 5 9 0x8fa1e7da4648ecebd2469dcfc4ece12a57b0d0c648d338fa1edb))
(br 61
(k 6 12 0x50e1aa4a973b36d33081b094386a6f23286919b6286a6c8d4f86adc599063b9b66b96f0f14950d334a49d598b390c9d17)
(br 56
(k 6 10 0x919f6b31754764635df649e770d09bc8d278ea9a9491b211298fa1edb0815a94a2d4c935e1a325529f91543db6b7)
(br 51
(k 6 14 0x4d96e7710dbdae2a916e5493c6306386a549b8b750d3b13c638694db8af42f6465ba678f28a4e8fb86accc28a5ba8ca16f611756a3ed3ba2c84324d77da66586465bcfc6b91f5bb6d17)
(br 46 (k 6 13 0xa99569ba52b3af491cfc2a54ac292a614aa2a565ba93b3ee8a8ac34baa5a284a5a296b210d71de3e87b6c294b545494d9d7a2d4a5516425d595164a1224a921f4529515869234ee7e2671f43db6b7) (br 41 (k 6 9 0x1272671f17a3bb0c90a4e59a7efb0fe87b6c3ed0f5e8a6a95452c2b5908fb47d0f4ee1a9f899c7db6b7) (br 36 (k 6 12 0x18d5d53d4088d509929527470d14869b7150bd1292fe4f0d40840936bd70ad449d45454b58689527545a4a7e275156d91d51642b7) (br 31 (k 5 9 0x1451c30d2aca8a1e35cbf939672cdf76109d434ab3ed4aa28a518cab4ad345e9b739) (br 156 (k 4 6 0x36c36d4a9497a4fdc2a3) (br 166 (k 6 10 0x152a56149ba1b755954514a649425493a2d29fc3537274aa2a4fba28a54a51d1449d284c92f52aa3) (br 26 (k 7 15 0x2f4a12a4c92a655a8a54a1ae10bf9d98659c8ed46463861e59d517dd84938db3b8bd20a7a8c9274dcfbb0adc5d44895270ad4a55952d51515b0894a8a8ad86e68c97f9d14a28eca384915aa2a28cab436eb89) (k 5 9 0x384a55151536c36cbd0f2a9528a92a8bd3856aa2a2aa3))))))))))))
(br 156
(k 5 9 0x25291a1edb3853d123a68a5ac90da0a524fdc223e9b92353936a9156912857aa3)
(br 161
(br 66
(k 5 10 0x9527c2e8d64aaf44ac348fa4699b6c4a93e59885cfc7f27d1f21b0f5e9ae122a720cd748db6a3)
(br 61 (k 5 9 0x2a45aa8b214f56727c4f23e91b6c36e3e939664fa1ea3) (br 56 (k 4 5 0x954f46bc8441b6c909926188335db6a3) (br 51 (k 5 9 0x47c91a9a85a835113d4aa84a7cec51a3e63cc6278868e6bd4f92342e7e9e9b6b7) (br 46 (k 6 13 0x4345497a5296b2103fb2489294a14a96b59113671e44a6429fcf48fa46db09fa55925296a6b89521ed75484094248a544ad946510270942b55e9234ed3347cd76d93ea3) (br 36 (br 90 (k 1 1 0xa3) (br 50 (k 2 3 0x9d2f489) (k 6 15 0x64a8c5e93a0a34da7a8ce5451ded921465e9229b2273a28cbd276c216e1cb24bdd2a54324ab10243592b72852b750a34091a2c8c23c91248943652ca451465093b45))) (k 7 13 0x36c4fa1ea31b643d465150d12a3e8be28dae7dd869e147619ea322c2bd324ca3523a8b885a4eb743d17b094c3252a5293e5e93342db64fd4b2971f4cc5ec2c4fbec7097b0f518b723f3b4dd333ec86c3d17298434d)))))))
(k 6 13 0x3f89527cbd2954626ca535e432330c4ed6b30ca9cfd238fb6c9b855a8a4eb6d218fccc435298f9366bc3c475296d873294a114aa95ec2c1c2ab5ea1afb)))))))
(br 87
(br 131
(k 6 13 0x22cd11294de46252bdae8bda49332469ba8b4b90a8c11ebd89a6c90a2eae8a545edeab15645ade22e9da46e12771d3244ea2e43e32a51924494ab768855b848d4657a22c45dacab90b0d3f)
(br 91
(k 7 15 0x68a6c3c8e124e97ca52a3856a548a35289f12a486668b26c54a0ca35ebec518fe5eede99916ab0ea434732ad4a22c832425aa1e9b28cab1367da64a95ec4c23d4a294a926e3a25444dd46913328df689a1e8512a5598447a64a95eb6c2f50d0b52a57b217da1e21a94c8d0f6d85ea52db17a54a1f0d48626d71ae2f50d1d5157d8bd0eb0d45626c912932489295a28691320d0d45886a531309dabbedb6c3)
(br 86
(br 125 (k 5 11 0x49d2945448dc24d9524753d4b52948e864567293abad126e324cf2d4952f65293a2b3f) (k 7 15 0x244d12549f1a25e8bd3aa8a949fe1a26497eff515293599e4eacc23c570e26b59a2c5996a5f99e9308f1957a5a8f210aa34559267a6ca5a7612625a3c70a75293fd66458449c248a5430a95155e945294b3079478bf372969da9da2c311e32a523aa2a4dd5d4a46496a5f99f452762e4a465275a313))
(br 81
(br 161 (k 6 13 0x3fdd46d21b6513636eca4aa44a512a52acae1050c3545295662957a4f8a52155d6db24b516670a9a8ea521230d2ad295e8791c4a564b44d71738681da9529325a21d4a52d57a55cff4cdb6c3) (br 166 (k 5 9 0x48c919f73f27661c3d134cc2b7234daa270d2c11a8ca1491294e15e9a339) (k 6 15 0x53d5b2b6a7a6e1a4e9fe9bc8d3b2acc30e12349b5e96a49da26b986fb119649ae68986db24f13292294fb8693e6d865594a5124b514a67a44a0a52613857a595591f6e14a5a339)))
(br 151 (br 66 (k 6 10 0x48d921ccb35e85e91b235fb6c6d9364989b1ad6764c4c5e90e469265a9ae1ac3f4c592fb2265096aab24619e6bacc932fe1a558b326cab8b9231fe4eb249708d50e1a2a54394af5b699) (br 61 (k 7 14 0x895e91a649424e9d40eadb648935f9561fd862a57aa51363eda26b97f451b69c913b3a2f151a22257ab50469365facd6713c59868c633d524557a30e2e19365152a5193454549b2324daccd714abf14a8aaf5b699) (br 56 (k 6 11 0x912254a50b0cb512149d1752a52469c2bf35c3a87d90649aa54a50b244d956618c3868c92d4bf2ae7e21aa5284c935c8b9fe91afdb699) (br 51 (k 7 13 0x9bb454f464bf091224b52f58635a8f611174846b890bd2a4b3528bf3468a3a92b4d0912248d3249d3aa8a4a96a490e1a4a1a8bce4114a94d8a54556636ca5454b35e96a5588cacc89285861b7231865596693c4d7e2ad9e99) (k 8 15 0x70952d153cbf464688425a9521ad7e6b8488d4a95e8a5194752f593611525a89dafd4f4f5191f691b446b89089619ae5f9925e86d9664db24bd54861a94651d4bd10d34599c2549425a8e1689ae21b132cd274f48d5ece444d4b48d6623c5e99e64c4d367d8b318c950febd0b717619562323e9424db248c936b311a3ab5c4e8ca4a94abf129308da48af5b69906d9f661a657a689420ea44af499324a1ba86883d35d32bd274a14a861b6cb3254d1a28ab3849b5a9244ce2ea4a1a908c92f44baa4b5b08b522e908d7120ea3cb24a12f44ba4455966a292aa9a68bd2345e91a3ca5545324a12d49243459c5e7214b91a762f5f699acc6325aa2a2a2354386a92db2266dd0f6195667c5c7d95667cfd3253))))) (k 6 11 0x505132149d1949192655a2686a943aa2a329164354ac30fb86a7e4fad45ab5c91a7a30e86998b38985aa2b134d8ff435296daf427cbd899f64a646cf))))))
(br 81
(br 90
(br 144
(k 7 15 0x2c385525455d5551966786ba6e61a1d3b33e4615652b2cb735cc37da1683c741f71d42d0232cbf33d5371186679d40c52db08679a3612e8b08ba81c485fa047d26d0a0c2aab272154b695036113d409a389288c3214eb2924e4b9520e43f89a32aa6c20953994a81428ba1cc85174a268942bd)
(br 134
(br 156 (k 5 8 0x23e8a9a194df45b9d4bed04d0a82a4a9419532549a2bd) (br 161 (k 5 10 0x53c9b264a10a932936cb2524a57ad111e5089494a8ec9d0f52c9744936c3) (br 91 (k 5 10 0x89a6c4c8ea6897b6b1a3532af3b2acc325a98a76a4aaefb) (k 6 15 0x15947491af6a5adaa8a268fd04939372917a5284ef2ad685a0fe81164a15e8ea52d25154b4a9a2658677292b2a4a771d939413ed1d4a5532f))))
(br 104 (k 7 11 0x2aca2945ac959686fac4949b889f9c4898ea944b64e428711fcb742d278ea0442cb712cdc95449ec2c49f5024dca42732d25e9cc551d919562cdf61395d6a72d4f62685b8489a524dc1cd84854e65a8aa3a4dc95214ab2084a8d68133c92154a51f4b2bd) (br 159 (k 6 9 0x23a5fc8d0b2ac55aae8abecd725e85b3c4c94a24c4da644759e7f926a5548ff294ab27a8ea04992857acb) (br 94 (br 142 (k 2 2 0x2a499) (k 6 15 0x12d302a5a62998baa832752ca996d4ca9ce49692449e5a428e65114f4f53930ea6590ab44ea641d031513d5250745502e104d9aea667a6413315a99159ba52a1)) (k 5 11 0x2dd0b35cab3ec26d32cb24656a16264871d44f64ea1a1654a948fca51d6597eb3))))))
(br 74
(k 6 15 0x2ac4d843d3339d0d074bc9b3ecdb5396ec91263fa0e5b956d71079195a434d73fd6e55a16bf0551b59216ebf36cc2b3)
(br 138
(k 7 13 0x1a299c4d3f0649c30da0a3a96c8cdb11d5589f2adc223c573fca4a830d2ad7a0fa9959897c354523e53bfd92cb196ad276559f66dadc54dfea2956156bd344a9b24b76da6689c1c4357d2fb891237fd957a468ff4fdc339)
(br 50
(br 86 (k 1 1 0x91) (br 94 (k 6 11 0x9917453a14428851fd0633a6c1cd0b9510a20c674ddd44b154ba9168396597a3243c8b3f8b2b2d07678c27d1365f85d4e4fe678aaa5) (k 7 15 0x992243b91e9315c7f073dc8aa4d975188635352f1cc4b03f4c94e3fa6eca4283f2654ac908952a5264b442ea528e93225ea5aea2a8e652a8acb4ed1342d0764b3c4c8cb4e4ffb2aea5c55b2654aa289b15473295459da665592189a16bf)))
(br 82 (k 7 15 0x2fcdb3243e90a40af41dd2e479023e8810813ba643851e1d8e686b456623c4791646acccb648408f24c936cb27e86a27392429fc1d7e3456e1963ba0e7d2fc40a6d7a61087a0e9b5e89b5f92711965a732324640c3d6652d0f49e26858408fa47b2d1355b3c525672053f4850d5f886b44db5ba244790a32d926791293) (br 66 (br 68 (k 3 7 0x5fa426d9a2679965d) (br 73 (k 3 4 0x23cad29cb7) (br 103 (k 5 11 0x20447a6e40a1a39c8c6490d91cec40acc8686d62d071fd1e2ba1e4e52f93c4cab08f659570b) (k 7 15 0x36902399fe45a1a23cff436eabd2cc1ccff91a16bf35cd104c964e61cc6e408bf6b90e4d8fa32cd12acbf2dcba2fcad36d0f35cb734482389fc2dd9265a1a6895a18d7e4d16e689ae6d9960e2731049b35c5e95a68a1cfe57)))) (k 7 15 0x2fc679ae5f9295ba34368711b4ada2a6e8693b1c45727dfec9145468c932ccf2fcba17e5dc48e2810bf2dd1a1b4ad64903b51454e51a56e945ba8a2fcb717f452e95b9506d2b59216e5f97503850ad64887474e140dd4bd)))))))
(br 78
(br 90 (k 7 15 0xc4ac256e545995986a2e990195966197f0d1ae5fa16b345d324512f2dcbf4cdc456ac25249f2dd337d0a1a062e2ce929f92a4f85f9161b410c341cad409226888bb2c8ba1ac34c9d420489658712cd0b1fd328396eb89271fd7e0d6a893d9393685b2da2a51664092a838a294ead41da26b96ee1) (br 95 (k 6 9 0x10b08d1a52932465a0e64a04e733085454874c855215022dd154681a932cb2b50b64a2c2951565a5e9ca5327) (br 104 (k 4 10 0x14d4548565a0e53b24ad2cc8d) (k 7 15 0x535293844b90a409c213270914709556e0ab292154d264e1aa9131cc8b25d4138489a4eab528b725e89b862acb29a949c21dd410f2811133b916a0a94e11327090444d4a40c643c9b71565acc3fce12068a898f28aab4538348f34d0ca9914d909b63cb5a36f2a8521a9f84f2164226db625cf2a52264d89b6dd5436d33156584ac3c4da869dcfc4544165cce0e2aa8aa1acb22c9542cfb5b8cb2dd5ac9))))
(br 75
(br 90
(br 133 (k 5 11 0x2f4852b4a9e267aaca26294bd908a2d5eeacb11326d7ab7) (br 101 (k 7 15 0xa64990d45cb76196624cb7358a92dc9b0b8712dc6b19cbc619ae1c4b335cd73d1323aa825e8d64113f8ea5225f1521f3d4a57a1378f8b974448751bc5d294e2344bd3f9368712d4557a6884cca449a5e67a3f41868b7a6667c9ca926e2f132eaaa8a2c5d078e8a2c74ba2145d5e8c485d21d2db090a812f65321) (k 6 14 0x558e64d94e599332f15645926cf10d2cc9e90949484ba4a89a6791210f0d2f4b34cb0c266ab58d5722df644d3649986b70709228ebed1368ab44858707)))
(br 74 (k 2 3 0xc92ccd7) (br 50 (k 5 11 0x11336d211047f224c4a42930cb17539266cabd3441325d13d7acf113a297aad) (br 82 (k 6 13 0x81434484ba899b6ab1e596610e293122d10ab1e5961cd1347b3c0fb4524d0d08627a3d964f8cb23d9ec908f658ff1cc7f5e906b7) (br 138 (k 6 11 0x4cb6cd133cab0bd6d92664adcad0b72b5926baccfb2266d8f21e43310c832cd131551e1749344cdb559131e61acb) (br 94 (k 0 0 0x0) (br 178 (k 3 6 0x16164b2d392ccb7) (br 186 (k 3 6 0x14543596c92b4b7) (k 6 15 0x196c923d390b6b703eaacad658450aacb3856e15a49ac2cb534899372f216b736c7f0ad65a9d9211ec92cdae226cb4e4ad67d14089b2c99a2b2423d9644adcba3fd5b85)))))))))
(br 72
(br 90 (k 7 15 0x5250d166bd0c30c347966fb1329b938fb17e4994f333fa7e26cbd3861f2f09b0a63293699619a3430a91c49b458a550454d7a59a9268cb44cab2a4c54be902528eb0d149486c2be8a19fd5b47c75869ff1d939274547f27ea9967412f48b956a2c76662164cd64bd87b2c65a26618bd99a1f0724eac91d4592722dc21fca94ca1ead) (k 7 13 0x294739790220a426d9271c27f55b2c3fd964aab4234ad255160654590a990c23fa942b4c2e11dc8d4766623a448fecb4e4ad93afc545673f99e878cb27ccf4750d528cb21f2fb28aa22c65ccc44d9632d567dc9e2abd))
(br 69
(br 90
(br 131 (k 4 9 0x47552a88e24cd0f5bb2c9b2aca8936c3) (br 101 (br 156 (k 4 8 0x1ad6257d1675959443af4750a6ada8aa5) (br 181 (k 4 5 0x1335922e7faf489a4f4121aa29ff1d) (br 186 (k 5 7 0x45d2148c7da428994129e47572828baa6a2ccd0f) (br 191 (k 5 9 0x1133fd2347c56d1e5f9fe8f9413fc9c7daa248ec33f099948ea5297b0f) (k 7 15 0x205525b8e24da1486a7e8b96624d5299089af4932643ca95524cd0f5b90f4d84f5132ddae9926ca593965a8d84ad081b091d5061aa28872fdff9d052c84bf44d5244d6e4d8869ff9d17f5b16ed793e4c919fe4364e49e2e152909a2afd867e17b2144e1f89))))) (k 5 10 0x5e952a4ccc59c8c619ae4f97f132acfb136899577d95622686937574fdae5f986b7186ad)))
(br 131 (k 5 11 0x1211e5025f8e6556527fb2c9b07348d135f99668a1e17b0f5bb6c5f9268999eab) (k 7 15 0xbf2f44fe167fa769193348db6898c98784994eb314a649326b97b0b22687b6c3f8ff99beeae44cdb2f4bf9cadc6da26133aaa8b29536422254a4fca99a33d11f43e8a3294a24d0b2114a8a926539153fb6c2a90249c4d92253331b70f1fc998ff1321abaa53215e8a51f452c85135985b4847fa9c89246cf22a7f5fb2c255c24d90ead)))
(br 135 (k 8 15 0x1074db6cb729cd110ab293244dc223c894354a24c2e8934c99435126551268510d49a9592cb09b2849f24c49a14a565a0ecf0932dd929c81cd4a9920d2928452a4d9668895538730ec5290e8167acc29b45385965ba265992aad091d954b07f1845586c4d2165a161964cd94872ddb611e409fedb112cb33d4abd08924d3365899b2cc32ce5e83826e1a8b966cb33c24d66196531948926e1ac34c8c33a824e1a42e8a9e88ba3d453fecacb0a765a0ecf09b59b0d4a1fe2649b1061acb42c6593683b0cb35e9c2b5) (br 147 (br 63 (k 7 15 0x5b95b1307b5bbed0b2265fa424cd21a89424bd131e4bf4762a484bfaa89b23c9f5f51532b2c344cf55a1617a992949521ab72b5862b5361564b6a6bd0bf48d7b3f0359dc411e4872fd324d91d549430d1424d97b2134596b5) (br 90 (br 103 (br 86 (k 0 0 0x0) (k 5 15 0x2cd331342c44d32c3059a64d12a47930c7d224bf398993d8599cd1e43942cb)) (k 7 15 0x2fc599565f850c35211cc5b61cbc3fd1f27a8f619ae68d0c4d87316d561dc8f26c9561adc38936509323ca5e08523d022c8e2a51e44391e5ba64a135b2c4d9965f986ad0bd508f2549c22666b4c9345b9ae11f359cc9b6588f3fc736195c6195613652942bd156d12a44391e24942816584db0cb72fcab32d322dcab1b95a11e4c90ecb2fc4caac9e102cb2fcc310eab2b4b689)) (k 6 8 0x5b095224b67306525489399b452a2aaaa2ea9ccc3292a2f51297c844bd9632cda32e420e6cb42eae9c95acf))) (br 63 (k 8 15 0x27a97a4291b2cfb1970b1392dd2161a16345f6142bd345973308ccbd51285671e5fe54d434bca1aa6ff45db61b690b2e4628f4d58436d97432b6163245ab2cad7d81cc816d90644d567dadc5e9925fcbc5a9452aee6214651aeb540a62cb0a9a045fdcd97071967dab666a91b69ba5e8b83fd52cb918ad2d6167d85f992db3ec8aa52cb0d1659f6b530e67571965697a5f856a42c342cfb1a2cb5a81e56a2d543918ff97a3e7db2c65a1655ab45596aa1c1e7f4b) (k 6 12 0x4c9c4e11a25e93eb742ca1a9a388cb9ca0e294b5106cb1b65ea6507b98cb23c525cc7e14e49add4311250932a28bf52b2c6593e5f95691c1d02535434e662a910b1c596988932255285))))))))))))
(br 112
(br 99
(br 101 (br 94 (br 133 (k 4 6 0x16507d96a954d474b39625fa7b25) (br 137 (k 6 11 0x25a6166a86a9450e6aaee4c9aa245292f10c6b1fd339ad3462cb39fe6b230b3a1b4d97a4e55c2db4aa6dd5cda0a7a9c8a6cbd4f33b279aa6715) (br 145 (br 81 (k 5 8 0x454a50513a9624ed6c52a4abb1423eccc2feb653d762fe6637) (k 6 15 0x25c8f02ddd54d9aa5a92925cf8aa495025d24a41089529424d53a87272b6a9aae8a5868a192d643094abf13543515baa9a9ca4ab1)) (k 6 10 0x10d4754d27a5361aa519756dfe93a3f2513f8ba1f3529222aa0cd64e273154744eaf23ea869ccd62e2c61f3322a9aa7a4f5357fa2f53)))) (k 8 15 0x55e4699a174d24699a172d1277fa173d25e2762e4f64e12f9faa64e53fb3a6b4d3124ba6b2d135535395894697a76460b7a947f97a3e5055193d4c9794153e6767052cbe9a93a829cc8c6753a4ce9b35576271512f54c74a2a6a25ea6c5535918772d296b444ba6c2b9321c4a1a4c8d4a176a5344a914ab117e58c8cca23e938bf2a4972c646a53689958448e5eb390e58a7aa53a8a6c55352e63592e0a646a53e935246505435265e4bd23a694d9aa96270d)) (br 91 (k 6 13 0x51a7a0f2518a34d907235d89635a84ab12a4556a869152944e94a5aa6c8aaad4313041aecc32ac8aacf1350ccc22aa57fa4e4ea3a28cb9a2c9b9198647c6f23e26b3) (k 8 15 0x13a67ad49591acc4645e94a5a89d8aa6d4241845a1aa52544e8b667ad567130c348d1d1662cd4f99a762a255432ec4ab0e1a11691accbb4ccbf08b5991e4a9365d97f0d5285d62699c54951d4bf5857a54cff45d3f4cc89aee9f8b399a742b6a3a467fa2e99a7f1550a5abd9ca8c5892a17f675c47d2555d476165e8bd6181168f26e4648d3d49d7e2ceb326cbf85a951d1770d2165faf54725043a951359893a16b347c8f92829567231671386a3a12397acc59c4c44d668f5a859ccc25e8b59c8c2acb597c4d0b4a8868b392a16a524689ad53648c9542d1d44d0d21689ad57e99)))
(br 90
(br 104
(br 133 (k 5 10 0x4e428dad4a53f9ccb56555451c7467851b3d23146b3a9894b02a8a6f4b5bd3343ecf25) (br 125 (k 6 12 0x14354c97a4694aaaa28b38e92f9aa8c851952345d97a3a49d439aab409d1f6533551893a26a1cd55a9ea8b391474a65aa2a6a4b55591a3ab7) (br 137 (k 6 9 0x5d67248d6e4be932d0a3215339c8a3215379796f351274cd352165e9cc541569bd2c59dbc2b6fa53e52b7cce6b07) (br 85 (k 2 2 0x3fd07) (br 77 (k 3 4 0x9491e4553aa3) (br 73 (k 4 9 0xad15a495151cd2954c9d4dd4723) (k 7 15 0xad2521152b55e9d29e2e93a8c4955e4b97e47497838af25c875693936a0f7674fe4aaaa3a52d6b56e2a4ed8435d07a5ab7532fa9aad2b6aaa96ca43d9279dcdd47230a74797e9493a48c9d0bd8aa5292a468ec1c3c97e8f0d64eab5668b)))))))
(br 103 (k 6 15 0x13f525354751791986858b345e26a327e14997a7a268eeb323c51afc9f96a3a992924dcab4be7e4f94523d2f25e89acd1727d579a9178eab48991d91c1c28cbb2bd2759893acca348e7f25) (br 100 (br 139 (k 5 8 0x4bc50d8556cd42cd355190abd0ad1c4859aaaa8ec1d15) (br 154 (k 5 11 0x1f4650c3839c424efb2ed7ac687db689f94afb4cd079ea3b25214c0859abcda48cfb44f0aad) (k 7 15 0x171614811b5463d91e4bd5a15a3ca0423d3f26d074683d9e8fa5916549e7a56a564a4f49ea4b5323d078aa3ab311d214ad9f96e83a2aa904fe4a9ea3a8aa8c7b23d4e6b9535d41d4a52049551c947b599134760ebd))) (br 95 (k 5 8 0x4caccfb44d0b2c44ca4abb15a54966474839469bcd57a4bd1348c4d666b1c1e2ec3) (k 7 15 0x3ec2b44567a41d3a2a46d41d5a959a88e8d6b2a7aa2cbd3941c24e7dabd5a55e0f3524e99a3e8395b535990725e25f3383cd451a0f158bb0c28c8a932a96b95a9282f13cff2647b42d664faec4bc4e65f3d2669ec1ca9c551d0774f51e83c954223d661372342cb122692a468aa3c99a4642a2707035c8d3d5d9f689addaebd)))))
(br 93
(br 86 (k 8 15 0x4d51708328ca92ce5e9a881215754d6467dc349a957391534dd295150d59c944b57a8b8655a4a14b4a1a5b7586850e5248c892cdfebd14b4f54943e5e4fd41a197da6c351d9a91733c9723ab323e9aa5a879fe7dc368a1954d4f54545c389421c47719481488993090b0d528ff4a4d2a86be93b969430d0652861b35102949feb392b2c869f68b828d0f91d0d391369bd3453512fb33e6a24e7705094e49448be3d8cabd23e9aa2e4ac3) (br 94 (br 97 (k 2 3 0x1254549b) (k 8 15 0x4dc55250a693a8326cb38a88d29c6b3ec7720c9b2864a52a8cb4a1487985247536557512e418f691aeb0d42851a163a9e97d50491d34492464b966a691375233392f6879943596243946859a8409f46513a4e5ff3523296d348787726d4643c34273174b66651a333d5283f94625a8ca0522204922b842a044932d4cbaaba1e9223243d42ca448af651a1eff1425292242c364a13f2759d4f4fc93a7e8ea972f45ca58ff1f2ea4e9068ec8c6753d4ecce2acb0b14b8be8a8baa9a21e7232cd43590e58a14509364b96725267156584896650b2d0b3d89aaca92a2b2f13a4d9ad6ed7)) (br 82 (br 146 (k 5 11 0x22c7727d9632c9f5f99f0d10d5188c9132d1f53d4d50d6597e2459eb3) (br 100 (k 4 7 0x9d1529ad3416c8b4ca1e3f83bafc9f2cd470d) (br 101 (k 7 15 0x13ab34d49f45cd192fc1ae647ec6a992f49df6153492664643d274d51747cfb48f3ac98a32cc8fd4cfb17f23bf92343f1247d533ec2fd4687a8a9928ba162cb9ac349b59615ccb9a6d3da193f43c5fc7cfb25eadc8e9b0d) (k 3 4 0x166509f72f)))) (k 7 14 0x549425519523132534999dc545150f13626d664fa8d926b98616667b24917d963251ae8509b30d4642d0c548091919dc9f2cd621370f54ac2cb868a11546521535648b728d862dc27d62312b9ccd4554b2c26596429465b93650a9ac930e2a9d))))
(br 81
(br 87 (br 133 (k 5 9 0xa525686bd2fc5eaab3933c4690a16636ab485255a26794b25) (br 97 (k 5 7 0x11712ad14b5250ea4aaf4a68bd928ea4aa1f0d17e53a0f15) (br 125 (k 5 11 0x4693a42af45e8a28b1b4a50ea2346d5e94a53acc9f0a58688ca14a55e92a8ea72d121ad7) (br 85 (k 0 0 0x0) (br 145 (k 7 15 0xa52b46894a45892ab51521a3ca95668bb24b125422d663590a4186b478ad4d93a5390d4742694e58c949cc5430a949568af4b706d5e95a4294a8b847a1a851b4912949568afc1370d568b32b50752b3c4546d648b74e92ad7) (k 3 5 0x4d45293a56b44d7)))))) (br 94 (k 6 13 0x14d9aaca8aa9cb73ed0b09753436c8d070966a4d4aab28a6c3491bfcab5862a21b2d4546d41cc94287d52b2c2852d9aaca2862ac3) (k 7 15 0x5148501ba764fcb49da0e2ab24a19a9454a48f8e84a32c9aa3ab321acf19e83b0cea10d96b2ca1234d13250aad029cd7918da599f6c92fca692fadb0e1a950c92ac44d9255adcd125ec34a8c383a7265c546891348d9223d452acff658c92c4cf04d33c7d4c90a09ab333ec249b2c1932f65d343456624d93432de1aa5)))
(br 78
(br 87 (br 133 (k 0 0 0x0) (br 100 (k 4 7 0x29d074544fd235697a5bbec9b) (br 107 (k 1 1 0xb3) (br 91 (k 0 0 0x0) (k 5 15 0x1072b425b351947521c9556a728393226ab0a8aad5349986a2ac32c4619564d8c326cfb4790abd))))) (br 94 (k 6 12 0x2dd0714b4f4b16592d324f62bacb4796f4d1864796e6596339123328f68391264a141fc3fa67132c59655850b2d871504792f2f1393291240c4d96a5) (br 138 (k 6 12 0x24e97a261fc8f49c14a2d62cb29c22c9765acc55966d71336595691a26b70399072f1e513658cb4db244cd1749d1f65a0e2cd32c3) (k 6 15 0x7db0c9327cb32dcd1325454f48721421e93ab4b7619ae689132c444d5a16297c3e9b3522e8fd148565c3416245994971f596162cb215a2a51665b9454d49acbd971d))))
(br 87
(br 133 (k 4 8 0x5e99e4a97ead0b31ecad3257a6794b25) (br 97 (k 7 14 0x4de6aa290f287350ca95515612dc87d361a2529ba1b355165a3449526e9798d33e4e87c364aad1324955a8d0b74ac543d86b2555621a9491632cd52508d194c29556957246a1a2e7da728395a9122e7f43ca19f659865569b51ebd) (k 7 15 0x494a10bf47a950711ebd1254d65e679575a49133d0e5fab49513550d4d568ad4d49f9290a528ad50c854957a5b9232cc4d559919265992aad4e4a1ae691926b76884796ebd6b82c64a3dc3452d0e52cd6ad67bec24a8eab4bf235664a868ab4b70c9568f6b35e9af3316e6899eab)))
(br 94
(br 97 (k 5 11 0x39a3a86891a0f7508496d3458ce66ab2a2acb24e4a61ead) (br 101 (br 88 (k 4 7 0x13f48d075353d43493a6715) (br 95 (k 4 8 0x10a8b23e8593511485454fe30c9d33) (br 137 (k 5 11 0x16d1f2442ea7529491c56ae9aa5c4b9fc8a9153fc9d33156949232961b0f) (br 32 (k 3 4 0x21e44cbc61) (k 6 15 0x49d434cc91a5239a768b99f5ee961fe7e50c3fc8e4e0e7532ad2999899cd61e0fe2acd461454a5048aba5d3322d0f0b92718c409cd0f1288b49c23e469743c672f))))) (k 3 4 0xfb0b789aad0b)))
(br 82 (k 6 14 0x3245352d399895cd161f52ecb04d91e41cbd3d21f1319e89926ab658c4a4e42b2d625997e19258b2cb3a183c962cb2fd6f0d) (k 7 15 0x8510e1672d458344cfabc34ff4ba662872923cff4dc32d7e8990e247495e5419793b44e9aa1c366a226cb226cf324872fd0a13f25d076599e599872f21cbfa28659f6859868b26b3310a9ac9c678c92e90e978eab422d8612e36a8ab30ad5dc898792e5bb0c61afcd786a542dc99187074a99715)))))))))
(br 100
(br 90
(br 131
(br 137 (k 5 10 0x2cc27537a5a422cc9b30cafb789d4a66735267550a0aab3343e6a4d6432d26a4bea715) (br 97 (k 4 8 0x974aa2a5d953351968ea4a9ac845d95f17) (br 101 (k 6 14 0xa8a6b3b137830a9a5dcc535ac932cc6897a59a436317a54a5249d6c9f93549697531294866aaa9414d4a9969352de4a8accc908baca4b92766a92a3b23) (br 93 (k 5 8 0xbd27c91c85172527facc398a6519373fd669526a90a7e59a6c494859a96626b2390a2eb9) (br 77 (k 3 4 0x4b55517a4fc951d) (k 6 15 0x2525ca6f352f51d2a65b97b250258f6359254d4b954e468d2a654e6a714de9626a5ca6f4ba1835cced64d5439d87b5ad3b33d52b329652d6693))))))
(br 146
(br 97
(k 6 14 0x9707b2c5152964e32d2e2772748d1f3fd465797687c342ca1a4a8af35ace9aacc59d3d5c9665b91556b1c65a625282c9d46b32d6721)
(br 133
(k 7 13 0x2c4a32544092a27b2933e6a15aa3256e2614adb3acc1164d9664cd2cd629c54e7a4dacc529f659d9d4625c7b2cd2abd2ce9e962c7059eae99a8cb125726638b1256de4a56719e59d4e962964ed10c75ea5a1364cb5ccb1379325a98e15774b8c2a9f313d8d14b47d4f4bd59857ced5f144991323fa6abeaf54a28d9f21)
(br 125 (k 7 15 0x14b55d3315a176919463d95e9b29ccb5ecfc4689ea34ad9f857cfd3693acc4ff261668b28caf14b33a59332dd764de4f3522a116ad9672f4dd43a58a1a774b4554625e4fd2d761664a973732629b2b49dd864e584ad5a56725555177292c54b4d67f0d126a185bdcda961451988f61968b27cbd5295107d2f65e9b54d3d4d53b5999f2113d26aa1c85365c95ac7) (br 101 (br 89 (k 4 6 0x9d8c67fa3b270ad93a4735) (br 144 (k 3 7 0x1274ed434cd3543cff) (br 134 (k 5 11 0x1432dcaf97a51a6a8e9599d92f476872714628e86ff159a1c3ca1a7655d3f9a96f23) (br 154 (k 3 5 0x54d295ec8d27) (br 159 (k 4 5 0x13b1d127979232fa2abd) (k 5 15 0x50c57e96aba6614b35d3156d4f50d33978c6bd938bd7fd4c2e635d4c55528f77b2863fd6f67)))))) (k 7 15 0x528f673151a593c4a97a851ae53a7697454b72b67fa3e5ad5b5ec559195b318344772b51b23a587b1cd6b52ca7a1868ae64c55b239a9359393550e76b314e25d1526b2759a4c86aa62167e9a97a26aa321c86a6e399726b24d669b0858f9611dd852773d59891acc59a14b74d84aa5f234cc9aa4259a8d4ebb)))))
(br 101
(br 138 (k 8 14 0xdb0d1752d47454886a472f44f62e2a646c51e32a8a7fa1430e1a434994e8b3345fead11e4d53a4fdfe31671141b8a661b9d22e91867d2d5993a2699e4c93aaa899f622e7da4f3d22e8e9949b3451e45d554e8b6a5aaac8cfb24f138690d10abd2ccd17fe24475179da46939fe898b7c9d4547cff1fe8ba7f532b6b3a3ea7c8d1397dfc3fd1f48cfb2b89d24cad15f16214ad1fc7111ea93684c64e5496f0d2a686af454a4eb3247174c8ff8e8c49328f275452b6676b) (br 154 (br 86 (k 6 10 0x5144b50e619726d614a5cc48692e598fb49ee244ebe679134c62f2f10e519724d86d4edac4ba2e5990d2e553274db43) (br 66 (k 5 10 0x409726d12e3446d5c902a9a533d152689372d09b28cb2329024c54394af51d) (k 8 15 0x8695cc5cb55f0eea79b51d045e5f4b4fd3d5049ed5c68a7b438690d1f52d4768b9d0b923c9b28f162e6668e8ca434b9369621770d5bd0225f2325d3a2667d1b52d21e93a7a97a867da270d1134f59e438da9da675338e244b94e5192317c7b4d84d9f4b92883e944aa4348b18cb3988ca10f3d2e42a872239f4da588a323c9b30cf21a2a7a7a410aa5b88e7d408a1cf52d171a59234c6870d32a4f59eafd4c86a5a8ed142cd31a1ca4e375))) (br 134 (k 8 15 0x11311747d55a089915d7594a3a25e9e96289d05751f689d5712a925a9494b988a5ab3611532f44e82a2db4ad9315dd6956e969f8a94b8fb47cff5f15b94a422eeb5d2c67c4e7a91a5a52e624f6aaa99594f5212c4add5d2f9d91d27b955567f271134b92791820a3b239fadc98a8236a3a5c52f316af8da8e9c7121b49ea8a8e9c73a2dc328fa9b1694c4ea22a3a7111d9eae6688ca35ba83f86b4ba7ed49dc476eaa0a8aaccf43f9765ea6d324a55948497a433d4752d1294764664d0fadaeed0ad37555545b0851c9c3d0ee59a5ca2aa55b43) (k 8 14 0x21673286a7bfc9f92f28c532b53d44d528589fd84ad4f64eb30fe5ba161dc4116442a6ca733ab090a7d5483eaa49b246b7458a942d672114a102850af615d6caca8a91c4b090aba8ba5685a7d2765242efad103a52d1359d75b6a4214c411a9a25d45353c9b3453f3e84ec5cff54c87b2ac2cfcb4a7f2109b2a499ba9696d6c3299e97159c9f90e35a267d614350fa1ac8442aead12424a67ea9cf6cabd12e16769183a1a669d972554b94e9ff23246cf9089749c99a17691775b23eb315293a16cf8b8b315b290b364e1699afe9da3f45286ff2b685a7699a467fd5ca2cbe7f1d))))
(br 151
(br 125 (k 7 15 0x14f93aa65c553aba7e2f57d0b7bab0a56ca6d22cd3f33ec2ac859b6aacc9c93ab3572b33f9e8bad84b70b3b097d98a66430d2276551493a2610ea2a8c549d55f3895f4299e57ccf5696f350a5d65614f5a55161a2a2b2c8ccf9095f33e6b1d) (br 93 (k 6 11 0x436c2c292705eb3cce7a25cee4747791acc25a990bd235328ecec85599869b2dc47533518872f646a7) (br 97 (k 6 9 0x9b4c8930d4d49a92752d3b98a2a4d646ad087c8e1a9aa2ed709b4c90d5153d455353a98922a9a9d55a26cd6b3) (br 137 (k 6 13 0x5989928cd75b1525bcec49cb7868cf2f55f9a9ec6b94a4d499c9ca929d668b057ab4a3468aa5496e93093926b329caf869525e8ad2dd8e2e515274c768842af55f9a8a716d98a830d514afcd62e9b) (k 7 15 0x1ae770d64597a8f254ad2e4a5a9cb3a3e2648f2b49ae6e464b4930969d51649c8eb619e2b4ae8fa2c96a6b3324ed61fead15a2b50f232591f1353a94f233d856a35353591f10dada3f234de96b306b3ba7e0ad5150d4f4ea5b0ea7b29c4d6466b59d0c474a72dcee45a7e48445a1f2d0eb150d65ecd51d24d669b24f3b)))))
(br 91 (br 176 (k 4 11 0x16f55d21a1a76a0a5aaa93b8ec8d3f) (k 7 15 0xa326b1347450ee28eabe3453f9d8bb9d12d25d454553d688fb44d0b6ba14991157d986ad21a484d1918abc8e6a8e90b2ee7e4b851bec68c4cc38ae24548a1a7b0b3ecc3288c5a3b233d8be5d839952a349cbb9f8a9bed1330e2a4bdfc8685d94e6bc355529f2d2b51d9192f751a2568bb2f8ad3da7e44cfb30e2b6b)) (br 76 (k 5 8 0x3bae49512e5849b4f5764353d3aacc618f67da2ed725a2b30d9ea8a8e92ead) (k 8 15 0x2343389abc87254988c789a6c4d6260729ea3a55e1a42d8e9735843abc24a5d26b318e53bec31d5293b0c85a4e89976b19f624e5daccb2aead12c2b8c84a5a4e5da673f9693f4853baa9214fcd1a289194a59c8459c5c5da473f8e92d26e4eaa7896c59d153b39231bcaf53d31248ea5161f7525a9ea3a711665492ead9a82a6469da9c1369eac35b2965494d453a8d6b314efb14e9d9727daecc324e599524bab61aa3)))))))
(br 99
(br 86
(br 133 (k 5 8 0x28e5a8e9f659d0c28cb333d31ae8b347c9f4b9535c64f25) (br 125 (br 161 (k 4 7 0x14d4951d4d447552939ec868ca8ea6aa29b4a5) (k 7 15 0x45937151ecb32de8e93f4cc2dd6757e6e9ea3a9989448e6a2c5334f67e2dd5f868fc44cc39aa328edde2a162accdd313fc456469ba5286cfc8ac7ebb4d584679234fcb333eba4f4bf28cc254d1f4cd3748e2a51ca3aa29ba635d4fd354764f25)) (br 137 (k 7 14 0x5349683ab31468325ec30a6c54979aa321c64e8b2f6456a26b12796812d4e2a2c735135adab2a7c9e1a2eb0d4b423c9920e5f1527aa0a9f27bda6c30e2a4d4c2067cbef6c3c55362cc529669b9385054d12b2287a6d536b1679697b49e1b611678a97a14dc4aa52786d5c24ec31f497458bda9e51eaf1549c974dadc032c353675ba94aa292d9a89b254a55e8d743) (br 153 (k 4 7 0x22c23c831ae3ea1b0c9389930916588d6b3) (br 89 (k 6 12 0x1e4612c46b0a55197e15236a5425e4a79116d5a1c6259760d1f4d8613d93549d16a33a88f22d620f28aa4a2047951a6d9f23) (k 6 15 0x23e939ec5f24f3124ea50a3a188f1dca39b87b0aca312d7b8f97e11f8a8c293b0cbf4595913243cbc45c2be1a5091ecba3e457067522a5291e40a4acf08f8aa7712294975ca8d3723))))))
(br 91 (k 7 12 0x3ec25c6b2852a26d3d598fa5d891923a686a3da54b37d854a56270d0bb4bd25508a32cd1f494509672354c59987331a2599164c93697c4d2b1504ba8d369989aa6e268589aa4b230994da4b154c5f642d133ed72bd) (br 146 (k 7 15 0x50966992e2a309928e7a2ea3a4853509b4c8f65997e68cb4b39b668a6b1d2a88ea64f2a5146479b611e52c9d377d85f9fc8f2863ca95355b6470d14a7d23a5292e8a86da6693c545da954614ab9344f60bebf23d329d045a6c87518438af47d469b7d8fa28d062752a146fb42c28d31aeb6d7221652a8d7e13a518d63bbec7d20c4c8fe1ea544c92abf3d8db19efb2fd1ebd) (br 81 (k 7 15 0xbf2a46d9f6bb1ac5d952939366d92121c9945c1d21767a1889aa52736c6da1eb3d0e1a44d274766a59d0f5348b96a944a9f65c9427517e26cbf52aa65d94d254a161875999b71522a9a9152ed36938754d4bb2948ea7a9694b27a1a743d94a0c23293a48d353aa6c4d9acbb4cc8fb6c1449d4f4ea23c9b21e6a4ad0d4249c8686b39aba48d333ee4f4325d7248d331ad7ebd) (k 6 13 0x30d332ecdb14a9a84d9523fa5452a3d865d89b2fdb650d6d4d44caea9ac9c2fd32a989c342cd322953661a665d8a56d84caccbb36cf7151272a49b44d1e9d054a64674d8b626c83359163d976bd)))))
(br 93
(br 134
(br 101 (k 6 11 0x26c65284a9155154d4328aa8aa6a8724eaaa6a3d8a216f254d6464b9455a4a38aa742aa6a929454d53a7d19f5ccfb08351a1e90e255223e3c93e9b2a68624aa343d219398920d1d4966aa5) (br 91 (k 5 10 0xa1a4e87cec9da1ea70c33b9361dc0f2954549d288be9b53c8c12b694864693a2afb) (br 146 (br 61 (k 3 4 0x21f434d42fe7727) (br 56 (k 3 4 0x952cc51a947d) (k 7 15 0xbd2944693b6d2772705f29536a7d0c5984aa6c412fd1a254f2308ca50d355289b10477194872957a2fd152953aa313b93a869a8ca3e94a5e94c528be12e67a34bdb684b94aa33ed0fa193b3ee4e5d0bd1e4be59ada3ee8617e59cecc393a6a67))) (k 8 14 0x6dc54652f49d152b6a4e0f654a5465274bd296865d0ca5e94a4e8a2aa56d1a543cb1e352db2a8b4302ea54a54b6ca4f5318ac9e5e990a34a829a9477598954d8ca0a551aced6065454921246230a8d1a294fa7122a25f231668abecdb1ed2a3edd4264c2a95459792f7d851a547d1c491994a5539430532954597accf6294919b6952757f61095295154dada2ccbf5496d14b4fe46879f73514a61aa45052a328955e93a52d0d462545992aa31468d1f4e21663f17e554c4c356d4b5b491a1f434d4f74d))))
(br 94 (br 101 (br 138 (k 4 4 0x1329d21451af6284feff) (br 154 (k 4 8 0x12342d27083328a1928b24090a9d10f29) (k 7 15 0x6b0a92e8d67d16427e40a15759eabaa6aa76510a4507d42954247855b65ea58871cc6b3ecb41a84d9664c894732688a328d23fd42097a9dd421c4a22d752d3e89b4a4ff1cc3513e4b8d67d42887a465f1ed0725d3b2506b4953a4865a8e835c857b10aa343dfea5))) (br 89 (k 6 12 0x1374a4465514a92db2aea4b54a9e8918e6a31ec854de2a9acbc2686a235424a94a08b5d5d515136614c87a3d831204ada4e529647d42c942b335949ff07) (k 8 15 0x2d24c4cf90c948aadc8a94aa32522553a0aa9513d3fc55322ba96a2a5d44a2347f1e88d4ea664a13a39a5439cb4a6aeb3526e4ce0f150ca46932438e648d3b255187f9021887a1ed3a9513a4c91a3e92b2520e919f7155ba9c90a664944bcff150fa3493a955b861194a91354553a329a4a51ccf609435254651369d4a4ff0c4612a441e2a9a95445465288f6735181cebb250e6952943d0bf151078a95532a1))) (k 8 15 0x1965393f21254a98aa0b32d1f6e22290bc282aa65074a91950c9b49d0b90acc41d2f43d3348e3248d3da8a868593adb0b93d93a53cd4599b641ccb9087fb2d522821a8ca5ca8ccb5166a48490a9452aa450ca583c5cdb16e83cd442db69ac953a28cff495072e448569839071ed4620f212a49b4d4fb5ba752b1d0e647e8a2ccdb7f9239b8994e8b8acc4f52d59a549d23e5f93a91b6e4a28cc358c7f4d53309f4edf4b34fcff166db83891a549b20f355b84d53e4cd4554a7459bfd9715)))
(br 81
(br 87 (br 82 (k 6 13 0x4382c9851a45acc3086d2f5a28f24e8321a18a4abf03291e469866ea29fe2361a434ff38ab44797ea28ae1a28f1a3611c55a0d6b32fdfe850ff5697e792161fcb11b4616891a9d) (br 94 (k 8 14 0x814342cca72491a2172d5681fd5ab696f75869d49d10d248ca1a849408a589f754b46d2175d49d5a296aed35074ecd420f3dba98550d6d20f3db294341eba36d2da687dd751736c8396e85e146d9f7658e9312ccb75350721696a969fa4f371729d2b21b531a1a0e5bca66a850fb36d0b30a1e42c3082a32a6c7fa58830c2753989fa62fb9394b49c2c88232a4e398411646530d741acb51a0952732ebed752d4c89fa961663d99eadaec8c678ad16597ae9299aa430b172568c22b8d6fb06159b6d0a574539067b49d074ec9424f234ed4b3ed139b8db7fa1b15) (k 7 14 0x246d145c9f1b50707fa5325514948ae4a51ea2cd5664d54547423e4661847a156693c95a28bab44fd2756afa2b4b11f658a15a28b9b6a29ff1508136cf65687511a650d4c213492a8aae8f249d35569d566679274d4b714b49c9da2e97d5e6aad8a875514c4cd41a91744e2a93ab44d54556d0cda2469ba5e7fc94650d50f49c9286a3acfc9296f150319f6ad9aa4e4d527a19b53b0d))) (br 94 (br 82 (k 3 4 0x3a8c2cb0febf) (k 7 15 0xa6a6d2d0650e4411855a1089ba1a351d4d3350ba1ed5d474ca9ad9426c4b408538fe69478a69a5233ee1b150ca3f95a23d534dcd2258ea8526aa6a5a136818a8a72fcb750ccb3ee1a5506948d3336cfb8a8ca42acaff1064da5a07f2eb2d4d264b78a91d328659b74d9a8fb429cc0fb56cd46d9f715539076790a87)) (k 8 15 0x12f55d4d1948f18630d2397bfc9ed14b71352150232cc37f89b4794d55cfb41c812264d9f68f226619968f9f7453fe2aad115187171fe43cfd3556c7444e5e3fd454de9a2cd311753723cff8393d255373fe5a2551a19e9a90e8b92e8f28683cdc30bfe3aa516624289accbf52891a2d6b13545712d1d6d1a14a37486969d89b47c93c4cbaa6a8990ea72fc33f129da262af1343acd5a254874ed132467fa3e89a1e93ac2ad295864d495295f629ca2ab44d8a726d8629df6952945292a2554556ace864ec7b1ccc33ed6e0767519491a2e8fa2693c544ba6cff30c23a772cd16113278de8793e774988ba626d4751e23e7541a95970d)))
(br 78
(br 87 (k 7 14 0x10d4549291e1eca9568bd4556efb1355ea2a2b5f69b2c248d174555a4c91545d2183891a0ed19296ec30bd4864b0b10aa294a26e2a09b5e91f6162d291ae3e94253a5d0d14ea54546b83fc8d0f4cd15479ee4a17e4bc94a511a3f94b0d45532db) (br 131 (k 5 8 0x4aa6b1d2b489c54a9a76a1cfc2a7152f596919873317a4a94b0f) (br 91 (k 4 9 0x1ccf62f92e44e2acb22a2f92ec317b0b22afb) (br 86 (k 5 9 0x3ec1a49b24e5e4bcba45626cb0cb4cd169392387b0c4fd16bf) (br 76 (k 5 13 0x19444e2a41398aa1945d1e54a294facb11529c7d65b6cc32fc8690a5eb5c32e1a6b97b43) (k 7 15 0x4ba6687b6c933ec44e2a28a96a3a55d458a91599a2c4beae90a8a9991589a3e971338aa3e7f9fc5466a949fe86a5b0fa691523aaa88f0fe8b0ee9711f338a974a6aaa2668b49c978a8d712cb05503fa6a2e1644d1f63aa51947514a0d0cabd65d842c852b2e3a12fa2a664ce4e4cc7b3fb2e2a85))))))
(br 75 (k 8 15 0xd68aa6c0816894e8f6d86b1b68f59c942164a45a2a9923235937072dc44c6b4d9322651a5bc341d5158697248cff27c3891a93c356601e61a47dd4eaa290a8ac4d364951385ab46895a83a942661a65821e7586acc86a4d0b13509e3c87f514ba7586a3a8ab2d5a0e640b2cb72b41fd0f65a430d01add4db1fc7565a0e5b95b352ea4510d6590e6dc557a23a3c8570ee5d4841707d2b9e44f28a3b86890a465d44cdb226cf47b2d4aa9) (br 87 (br 82 (k 7 15 0x23d3736c64309f64c9fc5986a8d1b649da236e2a711a2344bf38aea1a97a3106d8c8f6264fe468f4126a3a62b3479233ed4768aa43e94e790b3344a147a1411e7face4620e864352606124e1a329c48ba36263fc46ac293c35431e58685ab42f4c21e95a22adb4792343c7f42c7fb6d0b25046952234a9a5a768f599ff07) (br 94 (br 109 (k 6 15 0x11a2364a40924359022b8fe42d0f2663f8ae35a2a8f10f3ed37290731bc6b598feff9290e4591a852c242aa40ff4b21f5d92835c947f42a2a99) (k 7 12 0x2428b9d5352425fa151515a1ad134288f06d3a86b44d0f42ab66a8a88ca1cbf09b3596d0f92acc31925454a746ccc3a8d62ae99cd55a8a8ad4c88f2668607a42a2a8d10b191233588f5fa6e4a48d314556efb0bf4f5219296f0b)) (br 134 (k 7 15 0x264da6503c953451b532751331517f3509aa2b134d81d5528aa6b1322b2726d265ecb0ab29fa969dc9d3559867875a6cd5159183ee8ac6cd57b2469d9670f49d616180db7b55d2da5ade54cd42a6267dd1686ad17e56899246a1ab5f661923574ff43d156dc942ae92c55f64d986b7) (k 7 13 0x2151556461a17250755990b13e6d1fe6e44d0f42e8a2fca587ac6c96525ccd44dd614a646879fe455257d935454fb899351947549587672962cc9b91943495f652d3d8597f5d0acbfd299182fd67252a5f685cfd17)))) (k 8 14 0x2ccc31fe0f332dc0ff0728a8eb2e66a504f97ecb07365a0e9b13f65c2cfebd0792fd967d986ad1970d17a86a7e13361d349b27cbf0ea49acc59a173f568ff24c9ab1a33ca7908fe99af42ea5a5ec549aa2a17324ec2195329ad2d4b0d0931b8b64547b4f4bf3fa66ad659332b489a16bd4356e8b11330e2a4ec4cc4cc38697a2ae908ff0d2f56e2fd1321a4366b2f5855a15d4fe7a8ea6abd1ff150ea8aa6a4856152c3486a3a4a66a8aab59623a3fa945baf496a1a8eab687270a6a55320824cacd6e6593f345352862831330cb39a8b72cd2b0d5688b92344d166196622c4f2c5264fb2c95116d113165a3d4a0ea9ea5a4290d23d4a4366acb42c23d9650b6d7b0f))))))))
(br 99
(br 86
(br 142 (k 6 10 0x12d11f8cafa5aa5acb11749cb325aa5a1b0c408c21e4953a99f2319624e9729523a192d4669afb12a4964e4f49528d530b) (br 148 (k 5 9 0x1250812c66a2a481a2cb42470d515353889226a8727d5224bb909f2d49d02b5) (br 82 (k 6 14 0x4340954bcc2b71fc9b0cf2c647192323f9962a2732f48d0b96a1b4d10d494ca0d23fd233094d33c7a2ac563233c34a465b3519685a461957d0561b59) (k 7 15 0x11321c6b2542bc9b1c9138aae254972b52e21abb2d09e4a2a1a9682a8ca4acb48cc9496a33159a88ccd569c484bcd6fab10a95a8f233d625d22a4b515589a4a2aba8a92d4949aa325bc55634d09792d64464918518d46567b432d139c2b42b51759c91348cc397c566a0b549672ae8c335be848ccf5bda15acd6b281))))
(br 90 (br 91 (k 5 9 0x9ecd47da46b8c348992a4fd159ea055912d43556b893d434eaa519649ac4859f68aa471d) (br 146 (k 5 9 0x10b22d2326c24f339aa3a4ce52a99274e6164a646cb) (k 7 15 0x4752916242d4a295291d4b17144e889924b1b68712c4a59ee242535b3e89a5894a96dd44b54a40a7e91974afa52588ea48efa0fac2a04b1b695f96ce66a50d1348c44e6aa52c61a189529179ccd46266a54ac62a4bd3d2fc45712cf9025d1668aa47610922edd63acb))) (br 74 (k 6 11 0xa51864d9572f2463a956b70b7c2d2352c9408c984a952d34619f6b14756e11348e5e9ea951d51a4b15) (k 8 15 0x5d5854d51426b0bba9454f6c248cfb4ce9a0ab5190e47a7a332c2a6d4686a50a99e9d42a59624e8f6184652da6a96472f12da6ae218491558eab725e9e8ba40946534ab12797aa6a6a6a4f4b17fa1ecb1675ed35c08b326ccb2dede93a730b13d4753593a1e7fb0c17e611cc97368aa216bf1e85f9843d25d3a9c87325d3996c8d4b2524a5b92db2819719196a913f97a6c58ade462dccb7d91926ca94cc97a66cb12f30952b789a9465a4a5b9d69a22e224a90f45552922348513ab2c1f53d4b54a2ce9d184492892d34902a325a9eade6a246cb29aa33ecb78ec5413645a95461365fa94b11d64a5b92f4f4b14749791d9aa5a2c43896e2a9442c6aa291522a99414da52da1a959625ea52c5390ee47936a32dd860a593a46cb2ddf6139c8b4236afab49354e65a57a95292de270d))))
(br 84
(br 142 (br 86 (k 6 11 0x10eb519453507a58fb2ce5e9e9e49512d5f4b51c8b5c4a525d12a2e9145994632865659a41467dcd49fd165e2ce8683a9a8d) (k 8 15 0x51a324644a51cc362642a52745e57111aaaa5b612aa90ac2bee254a1f4439d56a25acb4e884534b741ccb52a1a4add426e7fd3446a33a1151554ca46e241f97e5f56e6952a522ad0b2dc26c8b1487e2ab2c9fca5075aa1a0148b35519712cb4a5074e97441c7f29d6a14a36ad4fa1e830a94ca17f554e92a1686db2cb73a811556666321484aaae5a28c9532a94448fe328fa3aad43a85a9db88b505d23eaaa2a765217d5163232a5aa5434d271)) (br 138 (k 7 14 0x9ccb50d2e252a7227ab513b7dc48a51ccd42faaa8caa5274adb88aaa957dc4886a5a32a94ad1cd34b88b8a9495a68724505956196a7aa51c8528e6fa1355a93b7d5571214a3915552e269a5d0a6c64a6cb46195e6552865569a44651ea2919194fa9e84ba3d37968a39f52d4f56a16b355361a26645a4ecb292655a1a6b13074e8b741d2ab1) (k 8 15 0x2a92148efaa3ac45b9d4839894a5552276d9c8fb44d0a8d1556d4afce485948615799ace467a0f75215622c4ba2c3a128a9bac4b0a477152cb4b088d9492f2e5299acf455897e246914ab14a422d4b46afa9d8b32acb9a19874d4e448d6252ad54614a586469fa9a8d2d56e2c5291353282a5569abea5aa5091cd56252ad5970d0f2155454688d948584727528c14e871e4ea2e833355a8952dc349455b55d586524d545be8652e6e2dea341469546d344a4b5469765aad)))
(br 81
(br 90
(br 94
(br 88 (k 5 11 0xee3289a871b49d2349a91a5526a9ea1a8a90a7d11e8394eaf11a9b) (br 40 (k 6 12 0x10a92a733707325e6a0ff3556521428b2cb6724e67a4e62a65d2f4549b92d4ca4a429e86793b23115b8cbe5a3ed25ac9251263b6124a208fb2b8fbbaa3b0d) (br 36 (k 5 11 0x12cd6678e6851f45991e5392a399274e4cb8596e2a88f29c9d438fa81) (br 32 (k 5 10 0xa71cd154095e4dc9421115409744086b86a6e85) (br 28 (k 5 9 0x474408a59ea2b612521f48d9ea6a8ace421d03252545d) (k 6 15 0x7f0fea51354f50d9cac2551f45d1b4166734293e4b8da216811b4731fd3a2a90b154b75283fa149d4d91a23527196859fc4d3e9643695e2dc5ba94552344ea6cb229065428aa1744d3e94a31))))))
(br 142
(k 7 14 0x12f2b52524f1f20e9288b2349f494b7318d72cc9308d26e96a7438b74552750e764dd2767c8cab13a5c8711fc971f459a0e731614350e55c9d0220e7325d1512338a4b3519e2a9af388722e6ae8ac9d4a4db2cabac6224a525cb393923246972cc5d27865d6c5d2953b2ce9639a2afb123a1b4a5ba4a4dcb3c96964964f0b)
(br 148
(br 70 (k 5 10 0x42cfb24b8b24a6d272a195a48c932b52f2ad0b92a5b330d791a2639a8a428d71ccab4ee4b07) (k 7 15 0x928fa50d074e65a9e93a495572687d56cd4274819a9362056f7d12d5b4faa2a7a216b6a04da92d941645541e6a938ad4b6164356e2d038a732d3ea8a9e8da4d55a928e44ea1a16f895d42c4fa2697596a1b3913b074966a2744d4f50dca93d0af41da99c865a06ea2dec32d496ca511b92767256a5a938255032d428bacd69620f2db29231b4cf41eaa9e8cb2164a5d))
(br 88
(br 178 (k 5 10 0x4544b59ea1cd53b4f4ab25a9ea2b133ec96a7b45) (br 172 (k 5 10 0x2af35ce935c4aea3ee730d4f486d1443646939564f4ab2761725) (br 190 (k 5 10 0x42d450cf224a53983233ca541c9e48e72235254b89c8ca7d1762b35) (k 6 15 0x175a9a6f2d5b50d45549514928a19977155579495395d61a21643e26cf2ad3ba992f41d754966e41d152da53a2b13a2cd4a189bcd5f658d0f89a179504eaea9ed4d371f691a26bac366b89))))
(br 70 (k 7 13 0x4e52551492a7283883aad372724295b45434f644cfb4dd5315b451c93349f8a4e42b539899f6ab2865690a92d4c7dd150db689da17532473743545ab88726d4f352721a186a8b9d316d0a67892dc5d2b5399a9332ac2737d24e1691a964b59) (br 172 (k 6 14 0x85df5274f46bd579393649d432bda162e26485f691c342bc50d5742a0440e25395d525868a549d2f28b394953a49d259e87b2cc20873a11f55b3527a27b534de6a5d) (br 46 (k 5 11 0x2c865274e24f4a233c679cc5ca6e4f22691a5f79544851574dd9f2745433d15bece50335) (br 40 (k 6 12 0x2a61f42db09721b4aaa2cb49293996a7a62539495a18689c9534dce27d2a62dac2d16729ba4a9d31224b5292b42bca7231242c4eeb0d21aba90a92cf50335) (k 7 15 0x1c87d4088938cb492cf44349d4f71204aba9c485b89724483890e24887328aa1954a2dc5516c353d18555553436722ac6338a4a9d2a6ce820b5b7d0ab4543672156ea41ccb1649d154318de258926b389f42150e42c5a4a8cf1ecca1c4653e972ad409250a2ce4fa22acf4b4e29ea4a254939f4b956a047335)))))))))
(br 94 (br 140 (k 5 8 0x56cbf42a4e9cae485a269fa6693cdc998e6b286d1a49152848a762b7d) (br 50 (k 6 14 0x27422e463d9b68533c6d5441ec6d296869ca4b0b02166b07294cf8992d45e9a86a3a479b633d867f13991a4a274311b5255299f27) (br 40 (k 5 11 0x12524a9eab29c849215254e65a4b6d337040abaa6a165a8e96792a2ab4d84588fa1847f2752ab9) (br 190 (k 4 5 0x2944894a4ecd49aaa315) (br 150 (k 6 15 0x14d1294ddb14350a9c88556cd455a1a14eb3534cf41d0b751070a67d86b978fe471bc8342d94d0ae26d0b90053736907a688596285b2c949a8723f96ea524a8ea6a5bc544e8b71fe0e1854a95) (k 4 10 0xb886b256557510792d3442d950d29515)))))) (k 7 15 0x9ccd5258a83ca4e8c8ca92cd49ac555a19ead428894aa04475025c9448a8caaa9394964e4752d0e68625a71554391466a4cd271b65353f91c9447ab4c0a4f1d23a48956398c86d9164eb0c89b3cfe494ad858612456ea50ca4e896ab50a4a8a32924e36883cd52726e2a1b423e4a86a754ab1)))
(br 78
(br 87 (k 7 15 0x1230fe87b6c1032343db69b0754f66a36c83242b35ec2c619261c4631ae461c4471fdb636c932c5362f5f649c588c62390649a33231b641c2c162db91a6c2fd7a2427136d0b52ace4a4cd233ec288bd2c6b22c653259ca3c23a529c44657a94a3a63598631234ee3a71619563fc1cd084294896a2a869191e5673507959ad55940891a1ac32e50b0f227acc9b1163aad) (br 86 (k 4 8 0x11549c559264f94e59a3a810e23c87d40a5275) (br 131 (k 6 12 0xb999846a99334ed6649a8643cb324e462344910258a667189cd432edab4ac2aaa8a57e4b2916649a471d) (br 101 (k 8 15 0x1251627142c319662cc7a8a8930f47f90eab26b9d5c4e6454b32e255a2a599cc562cc1fa3e359cc6e0e68f21cbf0c693126b32788f26cab204b32dc9c8988996649cbd7106659d6e4e2728a91327318a5a4f231cd134d893c54e28b1435cc7d8f65f54c3d902934ce7e17b254d51d44844c7b38cd45ec762a7f092b13351572742c9b5c54a949134e57a11e45902a548d630f1352e4815290e2f4813f8a54d819a46908e689a9529204e297) (k 4 7 0xbf24c8792eb31211e5662cd364992f25)))))
(br 90
(br 101
(br 75 (k 7 12 0x4343890e44e1a5d4854967a56cd486843a4b0d2b66b71038aea9e9f66b6525e9e89b43c742466a5b8fe4d90ebd26a489724b53d19f2144c3aa1ce25b936a50b71c49e0b90d1f51d2f48249d1f1125733c930da5e9fd0e81) (br 135 (k 6 13 0x23ca72b49aa5a1ac6d10c4d15ccf5c61aa504dcf4ad9a9d44491e23d564dca453886a951e55936b125e90a2626d62bd) (br 147 (br 86 (k 4 5 0x8b07f40c7422d032912645a5275) (br 63 (k 5 10 0x12214b5caa65f1f4cf45526ab0e649a86899129b) (br 69 (k 4 10 0xd69e8ba43a428996ea510d52ac48fa269b) (br 45 (k 4 7 0x11e5996ea50d61789a3a9129133e9b) (k 7 15 0x368810c46d3896e0e691a3cb32dcaa11eb71c48e955122dd0aa521a226979d48955a442c4a510273238c65ba4c29a2615ce64983e9b0b31dc811f45ba154a2ad22294732dd264d8ac22556589360cf39dcd9f0e66b498dc04e730d6b32fcab11eb7528ab489730c66b2050b2dd264f))))) (k 6 13 0x26d1f42cfb137531224dd0c8e90256a4c24689a9ca52b49318e6a29cad24d133f91f44d3648d6e8b047cd551389265b93f23e1621c912ac8f2c49323aad3f89da2639adc53962711fd1733))))
(br 131 (br 145 (k 5 10 0x1c44ba34ad9a8236fb35529255e8719688d8eaccb7) (k 6 15 0x2c491294e27d174b710f22d33388a59ca34ad55cd4bd1339a97b1507129490a2e1569ba8a409c62642a352d2b66a4b4ab4ed439488d495155eacd1d)) (br 86 (br 142 (k 4 7 0x93a2a96a042cccf97a86fb08159c8d0b) (br 172 (k 5 13 0x8d05f33ca72acc2acd572dda150d03352fa6847946c9419e2fa066a5d) (br 184 (k 4 6 0x1023caccfb26b0b26a8d) (k 7 15 0x17561523495450c49c70a3c879d08ab2eea1bec3e90a1eacd022daa8c4c4214bd0a042ce71206738594cd41252df0a8aa05299a8b44a4e23c8b30b39ac8d03952724b8719492326ab340df4157293889f216932dcab0e2b3409149190f67a7a92a2a5d27aa2a4a25d574966a8d)))) (k 8 15 0x1275b2fd6747c25a9ad6d69998ab2be86a99272bc27a5c935999efb10f25d66359164d927232524d84fabc5285d21497d86468aa728b14a8a88b63d534b89f57a6c9192e55e2a937d9132277711386da44ce27154fd564a41d647352949caf49ccf51d85adc29d4a11f531ed9ead8bd286ff47d270ada3d0e4a4d65f887486fa3cc2d662bc43929564d65f8f2b39187b15e93c2d2621cbf15e3dc2d3614a8b49c935b82947b33cb385a3d5725))))
(br 86 (br 60 (k 5 9 0x13689a1623d86752728aa4a868c38e8cf30ee249465beab281) (k 7 15 0x8f21c9f09e4f92a43a0c3586b488915384f52a7a56d4352cfb4a8fb43b0c41d4b61a2c47495295f69308b9790e22a96a549acbdf6a5c8c9b0719687a29499a7b2d359371ae3249d510e252cb447c650eb314d2965a8ea4a9eab24ac2c18568503350819ae549adf65aa68b729b2d52929194ea26a2292a52cb4654657a0ca86a94812f62b13)) (br 131 (k 5 11 0x45461a2a55c7446646ada969995621515898c344cab476863f96ebd) (br 91 (k 6 13 0x4853f2552385847c8d0f6d8854d4429073d247157d8954d496a7a8cd351589af4b125a12a9acb57b1d07f969232ac8abeed30d1274751548cc3435f69b848c550d899060f6fb10247b6d0aa5) (br 74 (k 4 5 0x85af4930972957a36cc33ee2a8f) (br 146 (k 7 15 0x24e858fe6d056328ea23936358fe42c91a6c7f4494a1ac891fd22bd12d2057ab124e58c541ea5a3287f52c340db8ca6a35aac97e6b0dadb4daf64648d4387891916bd99a4e4b441b4a1e8ff4dd6128a5a32af61685) (k 6 10 0x59922368fb1d25a9a8c33fc341fc6a9c8a5454da4d4452466524af4233234f43a94e21acc834ccfb5ea2a85)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, false), (111, false), (129, false), (132, true)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3.main
